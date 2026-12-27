import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s1866955 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123158187999296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716973658265) (lf 9224362949183415074970) (lf 16846250203)) (node (node (lf 117108525703317) (lf 16644915306) (lf 117108525703317) (lf 117108525703317)) (lf 46734143692867) (lf 123710025179297) (lf 3391797)) (node (lf 53330676293657) (lf 129207314784459) (lf 132506789404901) (lf 1089590)) (node (lf 11611234469) (lf 1531274456545656852) (lf 8855504637150434525356) (lf 16644243480))) (node (node (node (lf 581639) (lf 16644636744) (lf 581639) (lf 581639)) (lf 139101174472877) (lf 139103053766869) (lf 140204578824383)) (node (lf 84626873552489231146975240) (lf 125908377247941) (lf 15504007363) (lf 3342673)) (node (lf 55528088969251) (lf 14832738501) (lf 136904835670185) (lf 16107217008)) (node (lf 11745452199) (lf 122610110881991) (lf 132507192090831) (lf 138549740404776))) (node (node (node (lf 1302673) (lf 128657222615126) (lf 1302673) (lf 1302673)) (lf 140200686117039) (lf 69825498701915) (lf 8389402689)) (node (lf 120407194837147) (lf 127008023060679) (lf 130307766132901) (lf 3514795)) (node (lf 8412526040113757855876) (lf 16040714439) (lf 9224435015574619766954) (lf 15435874311)) (node (lf 8855301943827497287824) (lf 53332287332377) (lf 8855513644349823500462) (lf 139650057355316))) (node (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (lf 869299194305118384) (lf 140202833862863) (lf 3211535)) (node (lf 4228112407) (lf 110514274869385) (lf 1071984270166999238) (lf 3482023)) (node (lf 101716705222821) (lf 14430150867) (lf 132507057873101) (lf 15435874321)) (node (lf 103366442524836) (lf 136904298930377) (lf 1085497268139327664) (lf 13422362682)))) (node (node (node (node (lf 1335443) (lf 131954281152576) (lf 1335443) (lf 1335443)) (lf 136902151184537) (lf 68725987057755) (lf 1711436585126035516)) (node (node (lf 7822122132367603810436) (lf 138554572243056) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 55530505183301) (lf 123709622460577) (lf 3547567)) (node (lf 123708011454617) (lf 981897982156300482) (lf 136905372803303) (lf 13422362629)) (node (lf 12685025453) (lf 119311307415701) (lf 1957999) (lf 11274731560))) (node (node (node (lf 1630343) (lf 119860995244116) (lf 1630343) (lf 1630343)) (lf 864795044384964764) (lf 123709890928845) (lf 140204511707326)) (node (lf 101715631349911) (lf 8412670172895966150788) (lf 8634112179769926238370) (lf 3473749)) (node (lf 99517145063587) (lf 5436465227) (lf 9150666052579047833768) (lf 10201653272)) (node (lf 16040452263) (lf 999917878962176150) (lf 132507192058031) (lf 105565196386356))) (node (node (node (lf 1433759) (lf 139652339056726) (lf 1433759) (lf 1433759)) (lf 139650863194270) (lf 52232909938719) (lf 3219847)) (node (lf 10805813403) (lf 7896134315035445444742) (lf 1044961022799544484) (lf 3457381)) (node (lf 56628540153895) (lf 53331750412361) (lf 68727060930667) (lf 16107233392)) (node (lf 483383) (lf 119311441764553) (lf 1974385) (lf 14227767350))) (node (node (node (lf 945840594210685075) (lf 126459138850916) (lf 945840594210685075) (lf 945840594210685075)) (lf 869298094524989600) (lf 122610245099679) (lf 3408153)) (node (lf 12819112095) (lf 119311039013061) (lf 1071983720075411622) (lf 3219847)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 130307900350637) (lf 10200989720)) (node (lf 11437260579666835849238) (lf 9150593986187843141784) (lf 16779067602) (lf 15033172026)))) (node (node (node (node (lf 303109) (lf 116561655005256) (lf 303109) (lf 303109)) (lf 68723839311931) (lf 68725718605853) (lf 139105000063164)) (node (node (lf 47830433718291) (lf 139654889193596) (lf 47830433718291) (lf 47830433718291)) (lf 117111478853827) (lf 1013431976714698912) (lf 3457353)) (node (lf 1335331) (lf 5436448837) (lf 136905372803301) (lf 14630821978)) (node (lf 15906349229) (lf 972894631594852500) (lf 62129856897103) (lf 117659019165736))) (node (node (node (lf 7379454313395251101828) (lf 128657088397396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1135011022027194524) (lf 139103322218653) (lf 8523849841)) (node (lf 101715094446217) (lf 56629748359235) (lf 13134568226422339960868) (lf 3408215)) (node (lf 125906229436579) (lf 14027448523) (lf 1630363545496281130) (lf 1105974)) (node (lf 132503030849705) (lf 1777753) (lf 131407411994831) (lf 119858847760436))) (node (node (node (lf 663569) (lf 128657491050586) (lf 663569) (lf 663569)) (lf 4362477601) (lf 105784551419033653416149022) (lf 3449251)) (node (lf 10805813397) (lf 99135754527527676485877828) (lf 1612349146718330950) (lf 3408231)) (node (lf 1035923583082487942) (lf 123709085573325) (lf 68726792478797) (lf 17046757502)) (node (lf 483347) (lf 136904298930391) (lf 132507192074449) (lf 15301640246))) (node (node (node (lf 46731190542357) (lf 138553766936676) (lf 46731190542357) (lf 46731190542357)) (lf 15235326147) (lf 140202699579551) (lf 3522841)) (node (lf 14966579355) (lf 8560262138234951729288) (lf 57731273498665) (lf 3473789)) (node (lf 58827831877675) (lf 14698569875) (lf 132507057823949) (lf 116558433779736)) (node (lf 35737953558569) (lf 122610379350219) (lf 16711876792) (lf 16107044922)))) (node (node (node (node (lf 1351813) (lf 125357748158536) (lf 1351813) (lf 1351813)) (lf 68723570810909) (lf 123709890977997) (lf 2089087)) (node (lf 711652314142883974) (lf 125908377182403) (lf 15772459235) (lf 3244363)) (node (lf 15235063971) (lf 15906480331) (lf 136904835899561) (lf 15436128358)) (node (lf 11879702699) (lf 1540282755513507910) (lf 69826438291535) (lf 126455112319016))) (node (node (node (lf 1679517) (lf 119861129461846) (lf 1679517) (lf 1679517)) (lf 69823350956091) (lf 9298154428528259072156) (lf 8523751489)) (node (lf 50031738724379) (lf 56630687948871) (lf 128108474425509) (lf 3539287)) (node (lf 6641602578041397330052) (lf 13893198023) (lf 9224444023324234498250) (lf 14228185172)) (node (lf 132504104607913) (lf 53332287348809) (lf 140203773452495) (lf 128654940913716))) (node (node (node (lf 1712273) (lf 139652607492186) (lf 1712273) (lf 1712273)) (lf 106115691389089) (lf 123710025195679) (lf 3383707)) (node (lf 14832345237) (lf 99135754527527676485861384) (lf 131407277777123) (lf 3539303)) (node (lf 89464347826477860678582280) (lf 132506252353737) (lf 68726792429645) (lf 1187894)) (node (lf 103916265447589) (lf 123709622493337) (lf 1085498367919587536) (lf 2031670))) (node (node (node (lf 99516339626131) (lf 16644882534) (lf 99516339626131) (lf 99516339626131)) (lf 14161633475) (lf 6510223393) (lf 3424553)) (node (lf 8191210140627843104918) (lf 58829979607107) (lf 62129454227529) (lf 10201636888)) (node (lf 95669055742114) (lf 1531274456747122756) (lf 139104127590605) (lf 125354526933016)) (node (lf 35737953443865) (lf 9224371956933029675210) (lf 16980599019) (lf 109964048269376))))) (node (node (node (node (node (lf 1204359) (lf 125357211287616) (lf 1204359) (lf 1204359)) (lf 136901614280873) (lf 9224371956382669815962) (lf 1144052860663447770)) (node (node (lf 117110136316053) (lf 138554169589866) (lf 117110136316053) (lf 117110136316053)) (lf 55530236715075) (lf 123710025113761) (lf 3473717)) (node (lf 123705863954589) (lf 120410416439491) (lf 136904835916005) (lf 475141)) (node (lf 12684992683) (lf 121510330785941) (lf 9298240007368015970476) (lf 138548666662936))) (node (node (node (lf 1122439) (lf 138551887888456) (lf 1122439) (lf 1122439)) (lf 139101174472861) (lf 121510733455517) (lf 140204578693311)) (node (lf 84628054252196339615170568) (lf 7822338331541218279556) (lf 15504007331) (lf 3375445)) (node (lf 55528357437477) (lf 15906480325) (lf 9150666052579048063176) (lf 2031749)) (node (lf 12819226795) (lf 122609976631495) (lf 132507192090799) (lf 139649252048936))) (node (node (node (lf 1302663) (lf 131955757547606) (lf 1302663) (lf 1302663)) (lf 140200686117023) (lf 69825498701911) (lf 7584096321)) (node (lf 120407194820755) (lf 127007486173379) (lf 128108474179749) (lf 3375461)) (node (lf 1368103) (lf 16040845519) (lf 9224444022773874507946) (lf 15436144742)) (node (lf 450613) (lf 48933972287513) (lf 9372026984762365821102) (lf 475190))) (node (node (node (lf 14161191059) (lf 16644833376) (lf 14161191059) (lf 14161191059)) (lf 869299194305118368) (lf 140202833862815) (lf 3260687)) (node (lf 86441664369572614550798358) (lf 119311039013063) (lf 1071984270166999206) (lf 3252619)) (node (lf 128105521160357) (lf 14698586323) (lf 132507057873069) (lf 15704342545)) (node (lf 103366442524820) (lf 136904298930329) (lf 2056419) (lf 14227767354)))) (node (node (node (node (lf 1597587) (lf 16644571200) (lf 1597587) (lf 1597587)) (lf 136901614182553) (lf 51133398294605) (lf 139105067180221)) (node (node (lf 7822230218758660702340) (lf 139654083887216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 55531042054213) (lf 1013431976714764496) (lf 3178821)) (node (lf 7084274890716363292816) (lf 1053955576194228418) (lf 132506789404873) (lf 13422862408)) (node (lf 15906250925) (lf 121510330671253) (lf 62129856929895) (lf 11274764328))) (node (node (node (lf 40134926082057) (lf 123159530176596) (lf 40134926082057) (lf 40134926082057)) (lf 1135012671898681516) (lf 139103322218709) (lf 140204511576254)) (node (lf 101715094462601) (lf 8412670172896167501956) (lf 1876069) (lf 3490133)) (node (lf 125905424130211) (lf 5436465223) (lf 9150666052578913616040) (lf 11275395112)) (node (lf 16040583343) (lf 972895731106496662) (lf 140203907735759) (lf 109963242962996))) (node (node (node (lf 1695903) (lf 123159932829786) (lf 1695903) (lf 1695903)) (lf 139650795946142) (lf 69825364451407) (lf 3227907)) (node (lf 10537361557) (lf 8486430125394151096454) (lf 1062975421309026468) (lf 3506533)) (node (lf 127004935774371) (lf 62127843418185) (lf 68726792478821) (lf 2031623)) (node (lf 450595) (lf 136903762043093) (lf 62129856946257) (lf 14362001462))) (node (node (node (lf 1220629) (lf 128658162139236) (lf 1220629) (lf 1220629)) (lf 5033730115) (lf 140202699612367) (lf 3424537)) (node (lf 14966595743) (lf 128107132035269) (lf 1908841) (lf 3391869)) (node (lf 8560118005452542083208) (lf 14430134467) (lf 139104127639757) (lf 10201022488)) (node (lf 1515577) (lf 1558297154291458122) (lf 136904835801273) (lf 15301640250)))) (node (node (node (node (lf 565253) (lf 117661166649416) (lf 565253) (lf 565253)) (lf 68723570860085) (lf 68725987057749) (lf 139104999932092)) (node (lf 47830836387863) (lf 125907571876035) (lf 1013431976446263456) (lf 3490121)) (node (lf 319523) (lf 14027432139) (lf 132506789388489) (lf 15033475168)) (node (lf 8707709976289488486564) (lf 990909030104334484) (lf 62129856897071) (lf 119858042454056))) (node (node (node (lf 9887797121271134814212) (lf 131955623329876) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1564735) (lf 139103053717709) (lf 8523849825)) (node (lf 7969822186296669536392) (lf 47834058006599) (lf 1603338648727093284) (lf 3424599)) (node (lf 99517413531813) (lf 14027448519) (lf 131407546245323) (lf 475143)) (node (lf 132504104607919) (lf 53332287348821) (lf 131407411994799) (lf 123157382692916))) (node (node (node (lf 1187977) (lf 131956025983066) (lf 1187977) (lf 1187977)) (lf 106115691421881) (lf 123710025195735) (lf 3482023)) (node (lf 12684894365) (lf 99135754491495030974873608) (lf 1612349146718330918) (lf 3424615)) (node (lf 1035923583015338118) (lf 123709085573321) (lf 68726792478765) (lf 10201735192)) (node (lf 1482805) (lf 136903762043081) (lf 132507057856721) (lf 15435874358))) (node (node (node (lf 46732801155093) (lf 139653278580836) (lf 46732801155093) (lf 46732801155093)) (lf 13624729795) (lf 8265145767599913156766) (lf 3522847)) (node (lf 12819095703) (lf 8560262142083443769480) (lf 62129454243913) (lf 3359103)) (node (lf 129204361732267) (lf 8043744303020015894674) (lf 132507057823917) (lf 117657945423896)) (node (lf 35737953558553) (lf 138003676373211) (lf 136904768684216) (lf 2031674)))) (node (node (node (node (lf 1613957) (lf 126457259802696) (lf 1613957) (lf 1613957)) (lf 106115557138605) (lf 139103322218715) (lf 8523735135)) (node (lf 963853893275631750) (lf 117111747322053) (lf 15369789635) (lf 3178833)) (node (lf 11476983971) (lf 14027432133) (lf 128108474212521) (lf 15704342533)) (node (lf 11879702695) (lf 1540282755513507862) (lf 69826438291503) (lf 128654135607336))) (node (node (node (lf 1679533) (lf 123159664394326) (lf 1679533) (lf 1679533)) (lf 69823350956087) (lf 9298167940976408625308) (lf 8523620417)) (node (lf 50031738740763) (lf 127007083520195) (lf 130307497681093) (lf 3359067)) (node (lf 8412490009117514285188) (lf 14966972619) (lf 9224444023324234498218) (lf 14362402902)) (node (lf 7084346957107568115856) (lf 53332287348761) (lf 140203773452463) (lf 131953475846196))) (node (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (lf 106115557171377) (lf 123710025162959) (lf 3178765)) (node (lf 14832607389) (lf 114912455614661) (lf 128108608643271) (lf 3391851)) (node (lf 89464347826477860678565896) (lf 8265082710607389065360) (lf 68726792429613) (lf 475153)) (node (lf 103916265447573) (lf 136903762026697) (lf 1085498367919587504) (lf 16912449590))) (node (node (node (lf 117108525670547) (lf 138553901154406) (lf 117108525670547) (lf 117108525670547)) (lf 15235375299) (lf 123710025212121) (lf 3457321)) (node (lf 1318945) (lf 12175328513094859710530) (lf 62129454227497) (lf 11275378728)) (node (lf 128654538801323) (lf 12544200349672429617172) (lf 139104127590573) (lf 126454038577176)) (node (lf 106115288703145) (lf 8191345281055680184474) (lf 16980599003) (lf 116561118134336))))) (node (node (node (node (node (lf 1335431) (lf 126456722931776) (lf 1335431) (lf 1335431)) (lf 136901614280857) (lf 1810525) (lf 2072701)) (node (node (lf 117110136348821) (lf 139653681234026) (lf 117110136348821) (lf 117110136348821)) (lf 55531042021443) (lf 123709890961617) (lf 3522871)) (node (lf 123708011454623) (lf 129207314800843) (lf 128108608659657) (lf 1089594)) (node (lf 15906218155) (lf 121510599237829) (lf 9298226494919463764140) (lf 139648178307096))) (node (node (node (lf 1237127) (lf 139651399532616) (lf 1237127) (lf 1237127)) (lf 139100905971885) (lf 139103053766861) (lf 140203773386943)) (node (lf 84628054252200188107210760) (lf 8412634141899923931268) (lf 15772442819) (lf 3391829)) (node (lf 55528894308389) (lf 15906611405) (lf 9150666052579048063144) (lf 16912523388)) (node (lf 16040452267) (lf 122609976533143) (lf 140203907735783) (lf 12080037940))) (node (node (node (lf 1433735) (lf 16644751446) (lf 1433735) (lf 1433735)) (lf 105565935485086) (lf 52232909938767) (lf 3162371)) (node (lf 86871888846994) (lf 127008023044291) (lf 1062977070778040516) (lf 3391845)) (node (lf 56627600613411) (lf 8781650092566125297862) (lf 1941613) (lf 15704342535)) (node (lf 483381) (lf 53332287234073) (lf 9372026984762097385646) (lf 12885426230))) (node (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 869299194305052832) (lf 122610245099727) (lf 3326223)) (node (lf 10805829787) (lf 128107132035271) (lf 1044962122311188646) (lf 3449251)) (node (lf 101716705222793) (lf 14295916739) (lf 139104127639781) (lf 92369177608216)) (node (lf 101167217803412) (lf 136903761928345) (lf 2056403) (lf 14362001466)))) (node (node (node (node (lf 1597603) (lf 138551351017536) (lf 1597603) (lf 1597603)) (lf 864792845361676440) (lf 68725718605909) (lf 139104127525053)) (node (node (lf 7822230220957885309060) (lf 16913465468) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 55531042086981) (lf 8302034753247350751392) (lf 3375433)) (node (lf 8264866511433774596240) (lf 5436448843) (lf 136904835915977) (lf 14228168788)) (node (lf 12684992677) (lf 990910679573217476) (lf 69826572574827) (lf 105564391079976))) (node (node (node (lf 6198790635083801870468) (lf 125358553464916) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1135012671898681500) (lf 123709890928797) (lf 140203706269886)) (node (lf 101715631349909) (lf 1630279) (lf 1603340847951945796) (lf 3539285)) (node (lf 99517413499043) (lf 7449747535) (lf 1925227) (lf 12080701492)) (node (lf 62126769446953) (lf 999917878962077846) (lf 140203907735727) (lf 116560312827956))) (node (node (node (lf 1695919) (lf 125358956118106) (lf 1695919) (lf 1695919)) (lf 1581121) (lf 69825364451359) (lf 3350935)) (node (lf 12684861595) (lf 8486466157489772093574) (lf 1062977070777794724) (lf 3539301)) (node (lf 127005338427555) (lf 62128917192777) (lf 59930565189709) (lf 2031751)) (node (lf 450579) (lf 119311441764505) (lf 132507192107241) (lf 14630469686))) (node (node (node (lf 46730922074131) (lf 131956697071716) (lf 46730922074131) (lf 46730922074131)) (lf 13356277955) (lf 140202699612319) (lf 3473689)) (node (lf 10671579287) (lf 128107668906181) (lf 62129454243941) (lf 3416479)) (node (lf 8560118009301034123400) (lf 14430134419) (lf 139104127639725) (lf 105563317338136)) (node (lf 31339772813353) (lf 1558297154291458074) (lf 16712007896) (lf 15435874362)))) (node (node (node (node (lf 1122437) (lf 119860189937736) (lf 1122437) (lf 1122437)) (lf 68723570860077) (lf 68725718556749) (lf 1139548160517701820)) (node (lf 47832447000599) (lf 117111747289283) (lf 1013430876934635680) (lf 3162443)) (node (lf 11208532131) (lf 13758980293) (lf 132506789388457) (lf 15301910628)) (node (lf 1433647) (lf 990910679573102740) (lf 69826438324327) (lf 123156577386536))) (node (node (node (lf 1679493) (lf 138552693194836) (lf 1679493) (lf 1679493)) (lf 35738356244535) (lf 139103053717661) (lf 8523849793)) (node (lf 7969822190145161576584) (lf 56630687899719) (lf 1603340847750348836) (lf 3473751)) (node (lf 125906229469349) (lf 14966989007) (lf 131407411962059) (lf 1105978)) (node (lf 106114751766697) (lf 48934106603593) (lf 140203773485263) (lf 125356405981236))) (node (node (node (lf 1319057) (lf 16644784218) (lf 1319057) (lf 1319057)) (lf 106115691421857) (lf 123710025195727) (lf 3514795)) (node (lf 14832378013) (lf 99135754527523827993837576) (lf 1612345848116068390) (lf 3457383)) (node (lf 1384489) (lf 123709085556937) (lf 68727060930661) (lf 12080783412)) (node (lf 4094074917) (lf 136903762043033) (lf 132507057856689) (lf 15704342582))) (node (node (node (lf 99516071190675) (lf 128658296356966) (lf 99516071190675) (lf 99516071190675)) (lf 14161600707) (lf 9371954918370892693662) (lf 3375401)) (node (lf 14966579351) (lf 8560262142083443753096) (lf 62129454243881) (lf 3383707)) (node (lf 129204227498147) (lf 1744981) (lf 139104396091597) (lf 119856968712216)) (node (lf 31339772715033) (lf 122610245066955) (lf 136904768684216) (lf 16912449594)))) (node (node (node (node (lf 188423) (lf 128656283091016) (lf 188423) (lf 188423)) (lf 106115557138589) (lf 123709890977949) (lf 1720444884026638398)) (node (lf 963857191810515078) (lf 125907840344261) (lf 15369789603) (lf 3211601)) (node (lf 1017906985415508131) (lf 14832771277) (lf 136905372803273) (lf 15704563818)) (node (lf 12819243183) (lf 1540279456911376406) (lf 132507192090855) (lf 131952670539816))) (node (node (node (lf 918828892453732484) (lf 125358687682646) (lf 918828892453732484) (lf 918828892453732484)) (lf 69823216705591) (lf 1826911) (lf 8389533793)) (node (lf 50031738707987) (lf 118211393167559) (lf 130307497681061) (lf 3391835)) (node (lf 8412526037914533249156) (lf 16040714443) (lf 8781713157805590528170) (lf 15033491552)) (node (lf 8855234388183685070992) (lf 48934106505241) (lf 9372026984762366017742) (lf 16644472884))) (node (node (node (lf 221203) (lf 126458870415456) (lf 221203) (lf 221203)) (lf 106115557171361) (lf 140202833862871) (lf 3195149)) (node (lf 8117414157133615939732) (lf 119310502125765) (lf 131407277777095) (lf 3441003)) (node (lf 101716168335525) (lf 8855378520966094717072) (lf 132507057873125) (lf 1187898)) (node (lf 101716973625493) (lf 119311307448473) (lf 1085498367919390896) (lf 17046683702))) (node (node (node (lf 117110136283283) (lf 139653412798566) (lf 117110136283283) (lf 117110136283283)) (lf 8338874188302428700867) (lf 123710025212113) (lf 3506473)) (node (lf 35736342749209) (lf 120410416455883) (lf 57731139051561) (lf 12080685108)) (node (lf 128654538793122) (lf 1531274456747122708) (lf 9298240007368016167116) (lf 128653061865496)) (node (lf 106115288703129) (lf 9224371956933029675162) (lf 17114816747) (lf 117660629778496))))) (node (node (node (node (node (lf 1597575) (lf 128655746220096) (lf 1597575) (lf 1597575)) (lf 136902151184553) (lf 53332555817045) (lf 8389501021)) (node (node (lf 6641530511650192507012) (lf 16644964464) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 46734412161093) (lf 123709890961569) (lf 3277119)) (node (lf 123708011454621) (lf 129207314768067) (lf 128108608659625) (lf 12885426181)) (node (lf 11879686309) (lf 121510599237781) (lf 9298240007367613317292) (lf 98967321215016))) (node (node (node (lf 1368199) (lf 117661971955796) (lf 1368199) (lf 1368199)) (lf 139100905971869) (lf 139103053766813) (lf 140204511707358)) (node (lf 84628054252200188107194376) (lf 8412670170696942895236) (lf 15772442787) (lf 3424597)) (node (lf 95119098552483) (lf 8707854109071898132676) (lf 8855486620552901755048) (lf 17046741118)) (node (lf 12819226791) (lf 999917878962176198) (lf 132507192058063) (lf 12080070708))) (node (node (node (lf 1695879) (lf 138552827412566) (lf 1695879) (lf 1695879)) (lf 139650863194286) (lf 69825364451415) (lf 3195139)) (node (lf 6241361941) (lf 127008023109831) (lf 1062977070778040484) (lf 3424613)) (node (lf 56628003282983) (lf 1712209) (lf 62129722712165) (lf 15704580202)) (node (lf 434195) (lf 123709622509781) (lf 9372022478413690945710) (lf 13422362678))) (node (node (node (lf 14161240211) (lf 139653010145376) (lf 14161240211) (lf 14161240211)) (lf 869299194036617376) (lf 140202699612375) (lf 3375385)) (node (lf 10805829783) (lf 128107668906183) (lf 1071984270166769830) (lf 3187075)) (node (lf 6789194545579406164104) (lf 14295916691) (lf 130307900350669) (lf 98966247473176)) (node (lf 103366241058964) (lf 8265118743802991411352) (lf 1859795) (lf 14630469690)))) (node (node (node (node (lf 873787397950718084) (lf 139650862661696) (lf 873787397950718084) (lf 873787397950718084)) (lf 1548349) (lf 51133398294557) (lf 139105000063196)) (node (node (lf 1237015) (lf 17047683198) (lf 1237015) (lf 1237015)) (lf 97926681115943859833552900) (lf 1013431976714764448) (lf 3408201)) (node (lf 8265006124671490523280) (lf 5167996997) (lf 136904835915945) (lf 14362386518)) (node (lf 15906218149) (lf 990910679573217428) (lf 69826572574823) (lf 109962437656616))) (node (node (node (lf 7379382255801213173892) (lf 126458065109076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1135012671898615964) (lf 139103322218701) (lf 1148555359906676926)) (node (lf 119307817394325) (lf 47833655337027) (lf 1603340847951945764) (lf 3359063)) (node (lf 125905692565667) (lf 5302214727) (lf 1630363545496281162) (lf 442375)) (node (lf 106114751783081) (lf 999917328870719638) (lf 140203773485287) (lf 117659824472116))) (node (node (node (lf 927837191354318982) (lf 126458467762266) (lf 927837191354318982) (lf 927837191354318982)) (lf 35738356162593) (lf 69825364418591) (lf 3416479)) (node (lf 14832345243) (lf 8486466157489704943750) (lf 1892455) (lf 3359079)) (node (lf 783718705347707014) (lf 101553901350691461298487312) (lf 59930565189677) (lf 16912539772)) (node (lf 483363) (lf 123709622509769) (lf 132507192107217) (lf 15033172022))) (node (node (node (lf 29139004497941) (lf 16644866148) (lf 29139004497941) (lf 29139004497941)) (lf 13624713411) (lf 140202699579599) (lf 3490073)) (node (lf 12819095707) (lf 7969930299079227113608) (lf 57731273498697) (lf 3441021)) (node (lf 8560118009301034107016) (lf 14698569923) (lf 139104396091621) (lf 109961363914776)) (node (lf 31339772813337) (lf 122610379350227) (lf 16712007864) (lf 15704342586)))) (node (node (node (node (lf 1220741) (lf 123158724870216) (lf 1220741) (lf 1220741)) (lf 68723839311925) (lf 123709890978005) (lf 139104060407996)) (node (lf 118208171532435) (lf 125907840311491) (lf 15504023779) (lf 3195211)) (node (lf 11476967587) (lf 14832738507) (lf 136904835899593) (lf 15435874309)) (node (lf 7449468967) (lf 1761367) (lf 61030076833839) (lf 125355600674856))) (node (node (node (lf 1417373) (lf 139652204838996) (lf 1417373) (lf 1417373)) (lf 35738356244511) (lf 8265136760400524181660) (lf 8523751521)) (node (lf 7969822190145161560200) (lf 56630687883331) (lf 128108474425541) (lf 3490135)) (node (lf 125906229502117) (lf 16040730831) (lf 131407411765419) (lf 13422878792)) (node (lf 132504104607917) (lf 48934106603545) (lf 140203773485231) (lf 126455917625396))) (node (node (node (lf 1450129) (lf 138553095848026) (lf 1450129) (lf 1450129)) (lf 106115691389105) (lf 140202833862875) (lf 3547567)) (node (lf 12684861589) (lf 99135754527527676485877768) (lf 13208364209916567142438) (lf 3506535)) (node (lf 89464347826474012186542088) (lf 132506252353741) (lf 68727060930605) (lf 442385)) (node (lf 11363464596172608667668) (lf 136904298930389) (lf 132506789224625) (lf 16107044918))) (node (node (node (lf 117108257235091) (lf 131956831289446) (lf 117108257235091) (lf 117108257235091)) (lf 15235342531) (lf 1843297) (lf 3408169)) (node (lf 14966841503) (lf 1663051) (lf 57731273269289) (lf 3441023)) (node (lf 129204361715875) (lf 51132995510293) (lf 139104396091565) (lf 123155503644696)) (node (lf 31339638497305) (lf 120410684874907) (lf 17114833147) (lf 17046683706)))) (node (node (node (node (lf 319495) (lf 131954818023496) (lf 319495) (lf 319495)) (lf 139101174472885) (lf 121510733455565) (lf 140204578824415)) (node (lf 13745439023113) (lf 125908377215173) (lf 15772475619) (lf 3244369)) (node (lf 1351717) (lf 15906513101) (lf 136905372803241) (lf 16107044869)) (node (lf 16040468655) (lf 12617996333166656798742) (lf 140203907735787) (lf 16644374568))) (node (node (node (lf 9961593105864873607174) (lf 126458199326806) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 96114251527134608856825886) (lf 53332690034775) (lf 8389533761)) (node (lf 87421711769747) (lf 127007486189767) (lf 130307766132933) (lf 3277151)) (node (lf 8412526040113556504708) (lf 14966972615) (lf 9224444023324234301610) (lf 15301927012)) (node (lf 8855301943827497320592) (lf 53332287332425) (lf 9372026984762366017710) (lf 138550545711156))) (node (node (node (lf 10134659219) (lf 128657893703776) (lf 10134659219) (lf 10134659219)) (lf 106115288670369) (lf 123710025162911) (lf 3244301)) (node (lf 4228128799) (lf 128106595147973) (lf 131407143297191) (lf 3285391)) (node (lf 101716705222823) (lf 8855446076609906966672) (lf 139104396091627) (lf 15033573472)) (node (lf 846777897163456660) (lf 136903762026649) (lf 1085498367650955440) (lf 12885426234))) (node (node (node (lf 99516339658901) (lf 131957099724906) (lf 99516339658901) (lf 99516339658901)) (lf 1613893) (lf 123710025179345) (lf 3522857)) (node (lf 35736342732825) (lf 120410282221763) (lf 62129453998121) (lf 442373)) (node (lf 11879686315) (lf 1531272257522401300) (lf 9298240007368016167084) (lf 131951596797976)) (node (lf 136902151184565) (lf 9224371956933029609626) (lf 17114816731) (lf 119859653066816))))))
set_option maxRecDepth 524288 in
private def p1866955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c44de80f313ba266c1b582cb075a0f541d8869501d22394121803512ff1f8c332c1c90f9100d61cb875d13ba26f4499893d13be013c23889b70bee24844f28665125a05442f389cf13e217344bf80db086e00d401d889502f627b408e49f1925a17bc106860d13df25fc2f08225037518363068575086e03640f389ed823e27ae364828b13d31f844f3c1c90f8d27962fb897d0c2617342f7820d044e278e47a87118e0a072438046658bee10144be86130cca17342f7820d044e23d438984070e21266e23880f30bee277c4de89dd1335276e47b82d4927b277c3ae85f7072e119c1b4862b136e248449e85ad009e03bc07983fd08060ebc21289da93c307143f549bd93be1d742fb85a5137a23f4284862908e20e8427388ff804e23fa4efc5f708de22aa4eec3d311e5276e139830a93b3144426649cf8b9e273a4ebc5db0bbe15d41ad49d583861f0a4e9c36107960e3a4e8c5d3139f0d6c18e860e939b1d34027499b93360eba4e5c3fd07fe09e41854907819a10020abc90702ad271e137830a90ab21541ed88149237134448d84ac938b005c06b88f48ccb17dc4be8613138a19941b089c711ea272600b801b0725271e1b080d7044e0e3c1e587bc8ccb1c3c33287ae938b1eb438686648d930de436484b293870dbc2f448d789da0a2c16888d706f11b961b185e88ca319441bc46a78dca1a9a363c6e50d8d26a61b485e88cd71b9433543c9879226a2342c6890d09270609a8166937f15544b349bd8b4a26da4ddc8a90d6926e628184e2936f17dc31349b5892e17a24d9c2b513630d3416849af86c20e9a4d6c497026a141c2644373801200341b949ab8bd6099a370c2b50dab0e6435a86e10daa13424d4c3611135269e2a384ae934b020c05b49a38b1613424d0c07d03cd267e4c885e8933b0494257499b859609dc2f4499987aa248a4cbc37911821a8a4cac14909a5264e37b86d38dca1b4a4c8c009001612a24c7c2b5051622861cc88a106f1247e48f837c931b06b40ac498b812a0e6a4c4c2710bd1261e1fc83ff06e20312486c90d095d261610185ee930717ec20d861293030c2c201497f8bee18424bec5f70c1d25ee15a89798b2a13424bbc59509a525d614484ac92e70a0c15782d492e3152c304496f829213522a6c54d051a12b24b6c5090bdd191e37486468ebb1d640e4875c92d701cc1bf496980e60df24b3c28b0959259646c84ac92c70ad41cc49618516257e256895d8d920de2116c26f062a0aa2115c22d006e08aa4adc36307f925663098611086a23d2355c2230d55255e18f831b098925562d4814d09c525464a88953885e15e4307495191e2183c30884310d55253e313862b048622ca492c2c712492536192803d086216124a5c3210545252600682c509c213942d4814e928f216c1e8883c928b251440b83d1102525161e983e11075250e19082a8925f24bc4a0878f09f620624a0c4ff09f21e5a49fc5a90bbd24f60128029075e1cea497c92f10d924e649a85790af624e249dc497099124e632e803d126f088c30949358c1e1844110865c9267070c498c1c50f8524be40f84fd0f3924b6495881b09fa1e62495c4ef09e21e3a32ec4270cb924a610f81e2857f0afc27049278a16138a348c6e10d2124962d384e0924708142f846f3840a17ba32cc6c30b1e1964379861c8d5f196435783989243167c31346b38dca1aca48fc8a10731247637a86ae82b706b40ad491b91821b0a343c6630dbe1a1a332c227044a199248cc2b509a1245e24c85e8922b0e2c0f346658aea00f2326c03f0c9a1992367c6cf0dea1a3247cc36911f1244e13682ca922318042f4490f8ae200f233fc21f0c25195e32b867e8cf31b9433c490d91a61b0a485c8d9117923d62ba88f48ca3194435349098b1e1342483c6c50ced241623789038b72189a480c2c109c1236e31488db0c5523fe0d3804e91fb14242f648fb83fe17c2340c6ed0d0123e622983a891ef1a3c362c6ed0d8923d62bb803c8cdf1b0433748f38a3a17b233dc52111a9194e329867a91e315ec01e48ef8a1e23b610385ee91d7169431446eb8dda1baa474c3d10bd9239e1e585f291cb0f4422e849307520eb41b583330bda0b9416548e386c20f1c470c45d0751237e23483ae91bb0d8c20b83fc91b711c42d6804e8d57088401e46558caa1aaa46cc37f0d931b2437086a891af1a3c352c6ed0d49235610185f291a71bd437948d188ce0eba467c6930cf9233628185ec8d27195434948cb8aca17e430848c987b617b2463c1ff0bdd231622282b90731230e1b083c90755230637a86ce917f0c8401e48bd851612ca457c3e30be11b9e18b88ae8d2b0d841e583a88d171a54373868a9177132426383230ae600f245cc4c9098e0c8c15148b3868222ca45bc14b0a1e139245ac54b0a5d22ce0d5804e9163162c42e48af8632183a456c49d0bd122ae2d5862691531b8436a46618cc20002453c6530d91229609287949143228435748a3893e17a2327c64f0d4a0df2450c6590d451976212803c8c9300cc324865c8cb7162c2694645800200cc32286e70cb51a6e34a86e70d35227e2b6856b00792276182846b07f1226e16083a68cc300fc32386e90cc12266330803e8ca31944377489784e209bc29c489586d60db4007489381060e42020c01700c2032c06280410079) (ReplayFast.packedGroup 6 0x241c2b28579007a033406b840107260cec4e349078bf61084309860f03220d8c4e489d7120e035c01e86e7080229660308948920f06441b18421139217ec1c7839307b60c8c152803d04de241a52bc59d09c129561ea85f094a71a443364969878225a2528c3cb0bd9293e0a381450cc129360e487d894971324262818f027129264ab81c0948f05244bb4a4583921f72521c1c90f9d290613f811f127528fe06d8436947b053c0068115117128ee51d882b076a205a51dc3b30772204251cc1c90fb528de0e287c0946b0d041644a33892e140c2704a318ade131213ec365053209f2517c497098902f605e8644943b0f7c50e4a2d8a1a17b2515c5f9142e10d4219889f0d561842514ca21144f24cc3d34a2587ca17c2511c1c90f9528860e289e4943f07143d74a1d841217c250dc1c50f6528663fa81c50f7d285e2fc860f0c26088c44f4a15851a0de23dec7f3038a1ef2220ca150882212c223883a888311042218838942b219c424843f10b105ce0b9853e94270cd419f82f2942302541cf4a0f8faa152c3e84a0d81d604324dfc2a1099526760d281a90239263e0a684e892df27e429c4961809a0cec2a1818502f1255601480250755253e11c823d0f89242648488850a9621ca297c58b0a5d252607880c4921312b443948b18a9612b239fc73f10fe152c4364751869a00ac16b474f8f4621f44b787dc8e9b129c2f4474986ca12942f44747894213823a1c8b110bd014e2f4811903c100c602980308e7f15242aa886a8e7b07143d2473b8eea02543e64739894a129c0074737872203641c6473586ce17a2393c75d083e1c9a398c057031605fc29d472984de0a54394472580121c92396c03901891cae014802709d11ca629c81850b0d1c3608b870c8e4f0fc4211818500791c9603e872383ca078c0c6813a8e430d8c183830107e20a941c6471d87b61c6628685f28e2b0c1c13e471387b61c3e28b85f2830b14e40c285428e1b060409c470b824612ba382c4a112911c061da898e8dfb13b4484400f8e42003a37dc70f0e611be6386872c8deb1c0439546ed8e4a1ca2374c7130de91b8e39186ec8dbf1c9c37446c18e3a1b8a35ec70b0dbd1aee37e86c08d6f1be435e46978e321aea344c7150d6d013e37d869680471c143444015802a008a018c015006100b600a802c805f00540174007800e013a002c005009d000e001804e801f1d2400747318e76003a396c739001d1cae398800e8e531d3c00746f58e7a003a376c74d001d1ba63a8800e8dc71d1c00746df8e6e003a360c72d001d1af6394800e8d771d0c00746b78e7e003a34bc72b001d1a2639a800e808b011400740438086003a014c029001d009e013800e8047008c0074047808e003a012c025001d00fe36f803e80031b8c00046738dd21a5a338c6ed0d79198e37a86ba81c71a24071465f8d1219c2325c6c10d6d038e33980e2807f198c01f40338cbe00ca000c64b000108fe2c7823e929713bc4b04949800e25224a1c4f3137d244e014894e91db146447648e589e2267245bc4a312a90a3e009828e916717dc455489d8c0222721a7c4a3116d0146028834e914717f4451405980b223921afc5fd12410d7601489128037006c4a5435b8036250a167c029059d0b2601482c8859b00a416642cb80520b2a153c01b054d00c60118030838301641ad41bd80b20d7a043c05906b9005e00b80868117005c0454089802e022202bc057037906ee02b81ba8217015c0e0405580aa042a016c0230059043e02a810e805f008c017410d80aa0432151c0291165026601280988137009404d4151804e05420a7c027029d0276012809c837f006c151408d802e02320a0c057037d006600c814082a7009c0a942a980360aa2152c01b05490aae00d82aa827f006409f413b803204ea09ec019027904e600c8138938f0c544e34a0b91ea1f9a116c01b0459282618283f8940f0c142a04a058bb60cdc2f04a03831609a2500c633105527fe13684e493fb050c15684e48db71bb436d49fb8192098a4fcc5610ac600f24fbc45d0c5527d62238398933f1024414468789121782323c5db063e177a2c9c647000116462f283a8847f16442c9803f0d0e08fa487c5190bdd15fe1ac85de8ae715cc487457d8afa00ec2bf406780ce267a4f9c6010a75277e01c80370b01275e1b184210c26256c4e8c3f903220334373803c849303cc07b8694848f09240248246939f02541de839c937b10d4219803c933710bc218803c92bf00e401d8228927b07940f080d7011123d62ff87f6917322e400d84c891cb0c7c1ad48db843e091201ac0350e62072439a48958a3e261201ac9df0eba17dc01a88da8c1b0efc4af40358bee1d744ee89df126624f401a85ad033a189c22e89d713de27442ee84eb112a1e9438087c70f9e23d4113861312b2101430687c8912b17dc3ae89dd13be24cc49e80350b5a0674313845d13ae27bc4e885dd09d6072438287e10fd21e9c47a82270c26256420287e30c1b0efc30640358eba277c4de89dd0bee013c238824301d203cc4db88e5139e266c1b582cb075a0f5401a889513df14444f84895926622543ae85ef041a27bc2b789f18fa207243f548958bce147c2f782030dfa1ed444a856f0256131a01ac933006a147c2f7820313db1e9c4f2c1c90f4900d64ef875d009e)) (q (ReplayFast.packedGroup 6 0x1b925bac5ff0c4d249e2d2892696e7287447d8016958b295404c4abb958a2aec1794b71822a04ea547ca8f07f12dbe13982ca96db157c3074b6b888e258a394c2990e512da620a828706f12d9e28185ee889f024c227839a96cb13fc0adc02b03f2056a5b1c30707f109de13b82ce96c3152c257408d87ca0f6c0464b5f84e20aa24b3c4f912cd2d7613882a496b713cc5a34b2f84e22cba5acc0b7016a017c04e4b5785e62aec17a4b5584221f0a586c5fd16192a7e44b8a9e96a71f0c3fb8a470fdd2d460058088969b07940f080d716992d3e24e81e503c2131c26480d706462d360c8803c91ab143c46a4b4b840608140164b498356092c02585c2968f0ef437049678a8e259a5a2c36107960e325a1c37106de1bd25a0c32501b600f2064c3fb01ca03240624b3f8bf2227c113861292eb15644ba4b3d836e098259dc5f7120a2b5c2588b3988e22cde121862a95af17dc3acc5bb048218a2258c759000a000c00386f4839b126c24e86f48027004c00884b0839707340e580008ea70d8c56b895a8d6f1d4c002800700061ada561c2f515860bc259ac06301152cce2c587b8966307243f248bf83ca018c49e47118e2222fa55fc711157d2ad63888ab491e31c444784ad18e222b4235fc7110d7d28ae3888a2a84bb1c4412e4a738e2229ca535c71114d524d6388893494bf1c4452f49d18e22274250bc711142d0116388804492df1c444b747278e221c9a021c711008500963888024808f1c4402340278e22009a4aac71112a900a638880288e571c4439549bd8e2226f22b9c7110ae5266e388899a93f31c444fc493d8e2224f24acc71112b12536388894c92731c4449c49518e222542355c7110d551976388865c91771c4445d403d8e2200f244fc711113d2cbe19182a4965b162c3704b2b819a03120c0c18102f12ca65698580963f087c12c8b1e964f03441324b2581aa0432591c02303921bd2590c13b03c12c7e06881e2938307ec4e04b1d893e13a258dc1e303ce080c09d49c98e222722322c4af0e16191258cc1230c8b04843224b178a3a08da58ac3e114592c2e0398b0a96270f8457b4b118a3e17d2586c5af0c512c2e27e828b11b22c3211bc3e10bd9038e16583ae817702ec11b80e2843313c415a828b1511075e0158b0a80df086403781d6961f18c40074b0d824a22f2585c2b105a92c261eb85f0960f10fc1cd4b0587f20d0c29c462f8b6a11ac317432b86560142581c2810c892c061db898a95ff10341be4afd81ce027257dc50f0be52be62f885ed0a3208321bdc3c306f52bde28e85f495eb053c2744af386c60e4a559c3e31565094e0f2825303cd2bc612c848e95df08244574aed8bca189a575c2b5139d1aee0e186ba95d307240114ae7833e015a572c4570c5522ce23088b295c70f4447d4ae189c22b7e27285a9029d05060b5816f0336050256ec20b0be1268e15a89a295230bc454882f495b70a2c09286c895b314842f94285851a0a143224ad78676100256ac0ef0489043e0878055090203a43154ad3831e0782568c5690ace00f2567c205159b020c0f14585807200dc2c24acb873a2b264dd84d4958f0ad427b802b09aa1b3c16b424f8292025415a84f70056273c35a86b90ca6197c3428159014a093c0f44ac58a3a0bd2561c27506660b3a560c2b70572198255fc225044e00f245fc6110c1e089411388be957b070c3ee4abb84da0b3a390c135098d0e563008363154e105c54183fd0e42100212ec42b0c1e184c0c88395007a0c7c245849504ba1d7e0758054872b034c06b83948dd31d7c00280030dd1295e24f8a56957303b404c4ab7855e0e7255ac005000e0092559c109016d2ac61d5833f06b92abe0db85dc955b029432f86b8872b10ac1ca8495091e0cd418d85ed05d6021a555c19104512aa616f826d05492a9e1b18417071d294e5298a5a934f13ec4d34aa58862184a4d3c125134d298e1f08a629393285c21889c891e315e44784a8188560d841c749c9942e1afc110899a8d7f17e44e4401d804200741ce46498a8e12b2228c497150100fe01f88990d7e1144324828708160de2551c29f09892a861378a9f862a0a9254ec2b505a12a6e54a82d095330f943874a97898e132c28b81be952b24743464a938a0617ca38cc3e50e31226e1e9889a95230ccc0de4a8f92921002546c3db14ed2a1654283f895171574262470d89961c342a04a8980560b52543c0f100d12a1607884009507032c0308016950314144804a7f855a0b5a26bc8a909ad0d261a482b305ad29f62ad870a933f07d43d24313862607023aac7550006001c00286ba81c3104c4cf40df81c2037c0524a7b89e212ca027c005009d29e600286e294ef0a7c1c649d785320e324e8c5fb0842183c309836313ae274253ac7b90b1a1eea053c071014d29ce2fd86130c2215ec32e4a7190ba165442f4a6f90c2163442f4a6d892e28cc16288b88237046c0bc4a6b926e227c49a4235901e08d43ee49358bf624d2534c28b0961299e1e98a2c94cb21b42c6886a86f70a2c1bd4a638a2e17b249bc5fb084e24da52ac20914a929861e982f494bf001c001802694bb12642b484ca94b700ac16c4a59892e140426349d784461aac3738323080229641c949d18bf6184c30789d107f9272644f8610920f17ec21086130c1e06441b189c913ae) (q (ReplayFast.packedGroup 6 0x128c2f44c579122211c441886510f62f245974c559086222c43b887f189e314e2ca86d498a3208c4448847110621ec5ad8782989f21dc15a881e989b054408e4c4b9112224431b88649893311c445863310c1311e3188c458c7a219a621c88b0c6a2022620c44310b530fe31f863d100130f661e8c3f0ee20eec4154c3f87660edc3bb4c3d9076209c1e087728d9321b4419886108261b2261dc7d70c7a1f3a5edcbdb11192d8e22c80e9091914fe43d840d109d14f629f85e30a7908c601c803b04612a96300836f16c5254655289508b2f051c2cb84d298730c6c1908494986f08942bb8610986b0d8c3a989c7080130ce2ee85d9033205fc28a81ba9863202c31a888e982700f46088c12985f04ac45c452b81060f3205ec4e909ce125c29540b9817202f24b4c40712d130b62d686288e6f043413340ff87221cdc00b40a781fe029a615c06d002130a62ef85d9031606ea613c30717a5309616282c7000600a2611c0d300a930860038003000a1bea195c0d901110b6616a832b05b1307e01e82a10719307649e8089183700dc09d4c19830e015a60bc3330591305615e83ac935b21f43d187c1135a21ca5e2c4591789304e03f81e29823087410d803c8647274c5a280d7064600f2607c5e50bce150c0c2811a981b1bcc49183e50a4d302e1e589ae981317dc4fb475f892a1d7c2454c0792b22ff460348f387b623ca603c6110c1e10cc55f4c0583fe2c22601c12b0991300659887ca97ff184c3078bfd8aea2afa51ac4e3146a13925fdc02d05dd05de0bb800497f31794576862901ee1184120800497ef04b411281e696f713a42718505059126fe2dd862887070e0c1128227137d0e0e2f281e716f60e0c478861496f702140f349bf8bce00f447889be968301dc5bd475d8eba2d025a5c75d16952d363ae8b4c967f1d7459f4b4f8eba2d3a4e4c75d13911c463ae8710957f1d7455f48f18eba23c2568c75d15a11afe3ae86be94571d74515425d8eba0972539c75d14e5241e3ae8906926b1d7449a49d18eba274250bc75d142d00163ae800480071d7400140078eba001a4dec75d137915ce3ae857293371d744cd49f98eba27e24e2c75d138925663ae8958929b1d744a649e38eba278a49cc75d127125463ae895092271d7448946ab8eba1aaa32ec75d0cb922ee3ae88ba805b1d74016402f8eba00ba151c75d054500f63ae803c913f1d7444f4a4f8eba293c0018007000a00a42734bf58eba108c20f803c97e710fc4b143cd86c20f341c84bf181a62b325f7c18d027d2fb60c781e694f31d740038a7897d7180429c49cd8eba11ac23689cc97d3152c4a54be78eba04d439084c906462d325f2c8c1178d2f8e3e7814910b92f862478493063a021a5efc45d13ee189c0d58245175603a41d682e509252f760c8818f03bd234603f81fd03c5013e3ae8007009d019619e8369080601944684bdb90c618f44434bd980be02620abc15714f52f5e0d4814e91c30f4447044298eba10a4216803c97ab107c2004bd38a8214e40d2817880471d740028003000e008a5e8c53917a214fa4b7c75d0b3e25bc29f862917a3129c5e7c1a302f12f363ae8425084e2afc35f4bcb8eba2cfc3074a6b8eba29aa53bc75d053e29dc26284c90e6e0c940c7803c97931b5c32583b90886258a5e3c14909ee1352588c20716210e7e15a83bd165e26ec1cf4a878bce03d45434309867209cc1844bc58eba0c0401e841d01820ff25e1c50f09c52f062ca87b89577090c1208754836f06dc134416595761d740b2802c977f021c24544838eba120c08389f90bb92ef61e883a697670a2c5d94bbb856a2bde2ca891a8aff1d741f086350c621ea43dd851d15ee15fc1048207036600b4509875497730a2c1da89630c0e1ac25dbc40d06f1186e14583b5056a13bc30386b10da2258c30d84d08c0f1b1435284ad0c0e0de25dac28b056a2ece277891a97630ed44a54baf862e0c2a5d6c7eb024a1e2a5d5c0f304892e7e2018b9f07f12ea601b843a974f1fc42aa87ea94db1d743158a6d0c4d2e9632087a8936313e414583bf13612e8e27784ed103d2ad63ae8003156927864f087b4966724cc3dd8b330f6d0386070882b081a212a5d0c40300cb0fe40768065173f033c0624b9d81da01940624b9b845a100c1fc80cf064210ea5ccc46f172f16d43134b958b6e18a254dc3b309da0ad4145834d1536258a5b7c1ab0b812c663ae8005000e000c3764ac185e20bcc18d82a894db03cc1514a5f8352293e3ae8a5e849f0ef412745bf8a0629b22dec5bd009a16fa008c0111631093e0f8824e80430084560401f803e293a5adc58b16b508661db8218958f0ef45634a6d88a229b2394c2710e510d261dc83488e1713c4385496186862582393c3f30e4d29f62788a7c965f13cc4d1462f8c0218ba4c7c4a3131d2c762d78b1c95030f1c540427d893609f208dc1a1023512ee19c8b6e830312ec5974117822e060255cc06515711a5e3ae80050006001c34b42bf857e2e4e3ae8003000e001439548ff8eba23fa52fc00514bd1ab632f86ac9723083c03581e2971f17ec4d44b8d801204c449e4b8b8a2a1c825c4c36311452e1e37983e6970b0454272427984f20c225c1c511118d2e061b985e896ff04540a74b7d83fe28a25bdc3dd071d23461b488d096f317dc33f4b778bfe) (ReplayFast.packedGroup 6 0x28a2452cc61189a1b0c46088a5157931f603e804498e70b7c62f4a9d900618d44394a37946e23d2291c47f0bb9049e0258126878f02f41d98363009a01240d581a7138e0fe41fd85e301960e3c1768a9d0a6e0f5c1e3852309d2317e13682c8953b0ecc1b1804901960e3c17683b10bc606740d381ab009a09fc2758c6f07ae0f1c2ee834706360a9413684e918be1b2c3498821108a2a7443c4c6f992e177261fc1e314511ef612380bd87660d8c00c85ff186a03bc0658c7308d6189422b846711fe325c05e8007000631f406240bd81de032c0ce82410bba262405e43e9987e20243208860840320643e8886b10d220f41cf8778817b011405e838f00ce17ac28787231432080461f8c6e84031eec31f87a8817b1ef439a838f00ce136c17683e9017a0a94599820103c5325e175831b038131ce1d985ff186a03bc065836307f20c541378c7295eb143c57a4c8f877e20ea641c633191e20aa32dc1490cb515fe442888b1906212443e88250d86230459743b3803215fc64b860f045a31a4275824b045a326c13f872d0765326e23583f918cf0dbc1b880468767319c20083fb000e000c58c836908ae1be437d86e90d821a241d98413193325744584c978afe325c2ff80ef04951cb600380030e5a0aa264bc5ff0afe08b41fd80f7049531164488c451115280664b8a011069325e50c8c8f8c66205c42e885b177220ea643c45514e12a3e12a84948aff2a3c3078049045a2a3c00c8c890802032c63f82ed07f206ac62e827f09d6321c6478c971916143429085050a6e125412a8107018a002c154803b163632543188c6f0afd032e03080ca992f08b4644840107f2091c647c04918fe322422b8bdb0a1a323a64aca390fe9323e03385e904e20112644c36f06e20112547c1a70356012462e875304fe178c2ff85fb09d2323c6438c89151e10f429b845319220bb42f88c9384b21252648c53709d6149c10385f107c6314457b863110e620dc412887d17722122547cc5d045a0fec63f82ed151d192643888830c922222647c5fb0bfe32366438c8b911a223c3188886991317fc1234c878356067462e85dc990724244484c7f854e0aac005872c98bb0bac18d82aa986306740d58c1106361772599c039007608ba3a9c2df04da0a9a292c1291122222431c880c8253310c59940198ea604a40938005034623fc00c849d098604721cfc095073d058e1d082c8824f03dc077895b07f618044e340198032129c30086c8803331fc0d181a7009204a41b1800902c60bb464381270a420e3c2f881dd003200dc5b98246824f04a402481a70346058c1768c8700120a6c1758c8318fe0d8c62e819d035617ec61885dd0a4a2f6c0938495020e00f2643c3630012321462ecc5d186932162f1811c98bb032c1c7416399061d4c4e38c7f033a06ac0248129001a002415280390636031461a83fb0bc6317464285dd0a4e058c2f883cb07ae11d2642c19d035617742914c838356320c16f898e9907128c3a989c7035601240948363001a0024152803900760c6c62e80c5186a0fec4c782c908a60e841c78c830a1e00640ee85f096c71cfc5b18870990717ec5ed8c81833a06ac2ee4c7f8bfe31fc25386c898ff17fc024812906c600340048c35018a032c63ec03918e731c41524c438c62310a5b1c8830a8e2222547c48b0a6f312462545058f46224443e888511161f7448481490d86230432d4129801a002409485e30bce12dc154822d00722a3a094c75318e60bac17681290986141428d829d0a2e144c62e89c70c021b240028b6301ee1804364800501de0ff429b824718d62f6a29bc6c902a2047429b8aec8d9306ac0d1853a82531d4c63982eb05be0bb4006827f055208b4634803918ba00ec0048005018a06ac1fd8beb0d92263c0948521003223ec1234c7b91222cce407863f111504a60ce81ab023e08cc27585dd0a4a04a4437843d09661b0c469888f1666187263cc5dd17b51b2600480c507f600140ce81ab0bfe090422b84670bba263c30786c9003231de29087bc8d93047c27581290a4a303461e8c77187e1b2263bc7f5111207243e28c758c861f3a639c00d054e06fc24e84c3062a317662e8c6981ee03bc1fdc3fb0bca0ffa62ec00511fe068c08e40cb819603123a9c04b009a1d4c125417b806e05ea538cc5d111d25ee0158156914b18cc53888a512f531864848c610c66216a626c7b30c661f023a9cc4d06c6012c00485ff08d60fe43a982fd018a032c6348c7185da0e3a637c1c50fe131a62ff8363001a22b41524c4d809a012c0068c69093a130c62682fd06620cec54b81bf05da144c125848b12fa2f6a636c7f1038a1eea5f1cbe30f293136026804b189a092a635c5fb0d561852626cc6909861274026804b001a00242358c67018a00e401b81bf05be0bac282851b068a16d40bd8c4c98d30134025800d00120aa41168039018a092c633c5ff08d60ffa538ca710d8e1b4c259897a98cb20943d18885112221cc424887d0fba0ad44588be50d8529c637b861d0c6629c2631c6c70da631844bdc86b107a21a44bd881898c312cc45887b9024a1e6a62fc88110de22c4446425784ae177262ecc5d111930c6618888c98bb18cc4314c579046315c4444c47988e2bde39f888b10ee21fc4368843189e2bda620cc411079316e55e87c098b3)))) (q (q (ReplayFast.packedGroup 6 0x4a643c801902520e2c05e84c3045921e609480bd108b0d8c3ecc4b719451ef63f280950ed51cd64418823108e21ec5978888825302f426184b70252006229acc1103c108b665782468327064c55f8a2882eb218c4438643101504a61908a970dc502f600c81290c0202f407b83f102e605d444b8343000d05d60948601003202f41f8817301ee08b45fa817506420a9417585350496108420b80f708d6211229ac0f7049603dc3128aaf048908b6190835b16be00344b08006817b04a43008019017a0bac11682910e6a14d420b84210a6d05d63008175000a129c503453586c618043de85a30a6a092a3dec247155e2fd239ac0190252180405e822d0522108420b87bd0e6a090c12087d90b6a0014422cb190006003c374473586c618043ec81ab048a14d607784030a6a1cd43a680429043084c10887a88fb31804313422d845a0d6c005836f0b791ef6094879f8c0224823c0c06900851b8e52687f2817b0c841558aa1054a0d8c2118403001602f2282cb5d0bd104a6282801902520e2c19086e31452091c0ff8c1103c51d4e39688650c762032396c6350c662002371c505003204a421086df882e29c2289c8fb1451141600c81290842105c190850501ee18942358c970a261b7c00380031632001437482a50a3a003e31e800e8dbf067412085dd0cb30fa464a45138c4a27340ce8c788a0b17fc094836300321414005826f0b79141609483630bfe144c00c8bf50842108c20b8321054a0bac28286590dbe1434313833d0806019c06246df848a2f6c2d58aae8cb3144c4e380030b7b049c2014513809603bc4e384028a0b17fc1e3c1ab0c4d04a600c832106b62d7c09485fb138504a600c832105562d7c1ad8c5d04fe0f1c09480f70a0a001c64384550a3a14da282c43d046613ac3c0851d0a42143428285131112192432c887a8a2718c41a2c7f104b307243eb412980320c84116875318ba0d6c5af82ab05da0f1c12c85130a3a14342de8129068a312c00380e90925144e1e38c8b0a16144c2e3804b0495144e1a2800701d2124c538425980320d6c19082ab05da1d4c13f8c5d16be0f1c27581ab034e13a436f851d0a4204a444886490d86230428941298252312424982590be11b7e00c835b06422d7c64683c786de328a093c0cf017b03bc0624019803202f409384b706c6244200cc0bd0c02049c25b86c900320f1c07b8961000e04f428b80f70a53000c53c43c7817a180409384b70d920064552813d0a2e0f1c371860106e2282400143c781de010c1b883fc827b0c541e381be824f04f400c80bd0a52049c1258019017a14a4093813d06c6227400380030046180416f86250dbe0bb437185f1038a1d540ff82448dbf2a7c36f82a485bf0d8c1fc83fd1542032c638413d803202f4294812706c6180402681ab034606740b98897153e0c0402282ed05be0bac5a0838f019601f402f807b12b6230c01e872d08ea1e7c290813d03262a3c3af479f8f0231ac1234781833a06ac2ee8c8a8e5b01f40ce81a30482183c6508c77027914a6300822d18d205cc2948c6707f225841a18b5f0dbf00ec5e84529845a1804396800708020aa42f383c780762f4a0b9c1ab02e62f4212bc6ed161e1b7a05ec3b3194e1ef405e84c3003213ac12b85110a06145c1e38a29087a2b1c12581ff03c2304414b88fb008a0ec412980750a6e114c6288b2d0a2b18c462a451391061f6c43d8a470f410f1e563824b009a271c658429d875e0e9c1ea8ab884af28a400c80bd0f7a329c6598ac70496013464484c3196a095c28982ed05d60a741e38c1108ea324c0f04513833a069c261852903f627040f0802f18220a5c022807504a50f1e26182ed05be0a4c4aa83ab00be094a12bcca7158e092c02681ab0f7a02f426185130a2a30c40f081fd04ae0d1c64b8453104221e43cf87d9108a0f1c3c04cb58a02322a659cac7049601344e384c319630fec0658caf84a628a25a9c7ed16a61e2a656ca450fed31ce639883694eb29d43e04315862a09bc0df4cab973a0fea653c0bd0032329a654c4b70bd1329e25b8ca3194b0dbc1b88ae91685328e2ff85e88f7b1ef41234ca180fa01ec11581930079287e50f87e498e720941da8848965b2214412888b10922cb443e4b4980f201a23dec5ff017a12dc00c87bd08ae183c5a4851118e617a264fc7df0fca1f0c3f087ed0f163276127876a993720c441387c9102220bc3b8839f106531ce1b7837107d21bb25a4c0bd096e17fc00c8b490bd131be3fe87f9100a2cbc4044b4986de0dc43714ac78096271c63447bd803217fc3de836f06e2322402182448f7b0ff41fc80ef138e148e0268244878f052456340bd817a0ece2fd860e817b0ecc0938363017a1ef4291824b169201340d383c70a6e114c6398c8b07ae0e3c0658c350bc613a42f8820719260bac2934bad975a1e9a47bc8f714b531361b18c6f07f5148e3de80bd0766049c119827f09d63134125804d0356069c0ce83c70bba148c21e845305d60c6c5ae8c9b193a147c47d8c651432318c37b861d12662f065e087b6993b0ecc09380bd049601340d581a7078e31340ce84530bba0bac18d8b5d193609fc275888f10de22044468821108a21e45ddc54b1775326e63984e898df032c1c74c61856a246a626c0bd0766049c125804d035606746374abd80fa) (q (ReplayFast.packedGroup 6 0xaac200803b0276264c2f583e3090224f41188cad10c6223a4c9c2ab007230e42f8851300aa223c1028a368baf2b9428485110a3e14741b7800b04fe13ac1eb838f015a12542eb8ac718ca264c31a8803100e1ff44028bbb0ff1264e441882310f6211c11c8595132502b61b7800b071e17c40688b73015a0152563cb2716e5223e5638883104620d443d888f108d2b1e31a88030ff61ff44028bb90ff11dce55d881307861dca55dc3b5076e1dba547c61b0ff12a163008c4a94e328a45958afc948f220c43d8595158d223e2ca8a1890c7115413281b3000d202e447880b0c76218a50cc2b5076a1b5219ac33506861772504c36f150a2c146258006936731cc59649778c66217c5f1897710b925ee2d68a70924321f43d1882510921f74407824f0f091cd643b863110f91b3e4d986cf0e690806100886c914b200c2a58806908b17ac1f1893c871322a452342ed97d6312c2e2425f84be17ec42242a794861fa212fc0670dc6097c15385090a6d0b4e01582d2854f097c37182a70036019c176838914511b9650c8a270c66312445243898a3a248428f836304fe13ac37281ff0be20e241ef83cb03ca1c8c08f81190bd218046328c950c66216c40b885d0f2a1ddc3e78be303ea25ea372c32100722a8413f8b330dca0e242f581e28dcb2b3c1b1838f00fa03c43728bd508d21194165809907551b9630084eb0ea6319229acc4718ad0bb6033853704bf1b8c153806704be142451483d711f6149212fc6e3054e0f5c553801b14120d8c033827f09d60bb428e851f12422a8401c831b091612540788535087a18042f880ad0ebe07fc12f8c650bba16245638c630dee187455d86c311822d4c11e873c85db1b8c15383d70036019c17685270a4a081c2f842ed94520a9c14d86e307ae2a9c00c8085007a0bb40ff8c1104c2061c0f042ed80ce1492153ca290dc6006c153851d00ce1494057c2ed11f5006e25b80af0bf61b9405785fb0dc6145c00d860e8a6b114c547413d87f6122c19889c6815f28a405782a10dc6130c09e81ff0a693216043804b066a313262ac1c90fa904f637180670a221492057c6e30a2e140c28884c3096e019c00c8a97003604f40578a2889b317c42458209087a3152057c4d9063600ec28b8315003614642818511098613ac29281ff03ca23ec0578c8515c614da642c3b119120f9a057c075015e099c02b8199033632140224c8995ce30cc06583fb087a31545964bd599560ea226cc03b0072145c18a801b098613645ea8a2898ab314464d8631103e210c1da8c5497ab145c18a85190a22130c25b81ff03ca03c41b88089124602bc13380570332066c08e8c8895cf0f8c47d44d980722ccc5148cb703ce0dc407840678dc600642ff8ae700ce140c28682a706c617a426c862895cf17fc422c6e3120e183c308832106b619740c684b7152d019e00c86e315ce211403382ed0a26323a033c3630bfe2a841528a7900722f54236846b129229345ca8066991f1b8c00c8ae7108a323a65dc7e90c821f7a647ccbb191d32f60e287b699770d8c2ff851d124218ac550803917aa18a4236846b0b5a293265cc1c90fa131c60e484b0908b2114573439f8fc21fb43f887e50ed61f0c1cf87ee95cf00643718ae50bfe31c415482a7007200ec176851d0a42323c47d862b0c5208c42368ae704c20994104810c991f2b9432c4c718dc617fc00c84b70986144428b85e90c5618a4236846b18f231c42e04a3b9476204c647882698ef31dc4234cb783ce0784102808895cb17fc57249b390f6211c44488651366208a659c5d704cd32c619f82ca846b08d43fb48df86d2237a657c7f50fd2104c3f140ed81ea03b2633c6330fd103b607683fa9867116463383fa93e730cc4f94c6781ca1242582c601060a2c1209ec601062a06fc09e85390a82312c01c800918ce012c2e24ca78c020c1422a83f8994317fc1fe840108d6271a64bc85d1232205a649c83f13161dea4fdc0cd13f5323615a8bc6990f1f1c4b187d298f326746444b2781ae2c9a63bc83b0826209a638c315027a312c002472b9726263c395402580be0092635c1c90fd9319e30080c502ee0d0c1ff4c4b8a7206942a04c49847a1f3a618c13303c12f4631887d6974b06bc13042df8bfe0b7c61a838f08da032a11dc7df04761f0a5a0c4a702ee27ca078c3f901e21002587c1e714512bf606581e681e303c40654ac7904621ec4238ac7132724644c9861c958f1fd411e87da95772a7c11e8aba8e4b02dc3928afd01652aee55c87ea953f2a7c3e84ab991621fba54fca0f09592a3e1fd848d01ca313253ccaa1054a0c841fc42398fea08e44064a7183661772526c0030189282620b835a85bf0fe416f804b138d281e36288b093872e943d949c19382163c2c68874938321dc2ca887e92ab07fc0f148c386c6302c46183aa9243144428e82a49223100c067843a9187119455a4781894e1e0244ec88d10161904431488781e62ad2430c1c30f4d16f655d81c3096104a61b7860100160c1c2de4127824e04a44308639100104a631b863b1011049e433888b0c86203a05ec41d0079006600c80bd024e0fcc1f78ca8824f02f42618019064204a4005836f04de0a6409384030bfe221c51448978fc207143d54887845a091c1298c11011207f40f04879945208b606c80db03cd) (ReplayFast.packedGroup 6 0x1b0437c82b50a962eca032c5ff0c4e019431545798af2109430740e58bfe2dd42e880e480cb01945b7493d8482090c294412f8af604bc2654911867a0c2a484c0390615237e3f687f10fc21fbc4d187e49187126c2f445238096148a181c04b00160c0c06284029157012c02485c0912706440f3489195a214cc20e80c107f501962ff834100c912e625c81e0911f04c402148878356090c43ccc710045218e2ff862b035617fc1b480c904be0a8c0328ab48c9b09041218b188b3700e41928986815b126405641798bfe12642cf855d0b36193429d8b4113e62abc4bd817881cb105c46e8af30922032e07280ca908b1fb4405c1c90fa51f662e885ad09221e7e07482448f23256c57980ef01951c564ad80cb15e51c2e00280070d111b3e23387150d9d153e2a7870a8e2b17fc1b485a104be042c31585ad110d1b963f687e512c61f8236fc04b009a16ac122862c8db3293400389808d9f17fc1b484670b42042c31585ad015e032623385ff01e603bc201825f01911a8622b841d020e1242326c79f08d607022cdc0390076166a076c03701d916862ff84670c4d166e2ff859b00790bae1b782ea8b370c044b74167831a06240b3408181022a9a0fdc1fb043e30c432e4599837a0bba2b0c5fb179a2f2a29ac0d101a6078a1aac41906aa122a285c8330c6220d2282c8430c62211a189c5dd062614f2241c1b30b46120a26cc6d909a71a140f444c38bf610844ac8b6d0c1e278c4e280cd186a2bca25fc5770442185a25bc0070dd1109e004808887bb286c3f442e786ae0b9a193c601001a129461342b98b320ae426843118006013a176cabf0c290b9e2b0801905cd0bae2528714828f051c2cd84d285cf15841808419064d0a36146855909590b7e3f685950fdd0aae03e8af285330f7414c42a98982159c5a6407f80fe077a14cc3631125097e1d782e7075107f61b885e881db0d8c0764193968617a2076c08501d905f632686a105aa0b5c1888050803712fc00d410b88d622aa076cbf50725038e0fe8c12817b106405e40c989760eba057c007156a038a056c3050b422faa033c03b1751006605683210036006428482eb0842105c14c80ad0642006c00c85030a1a0bac1b185048033006407680670bfe18aa033c0ad00ce106c0644067803602b403383210dbe0aac2858c8a80cf32d400dc0af00ce02b4190801b05520dbc2fd82de815f02b4190806700360aa41b780ed003202bc2ff8ae5173502be03380ad0642006c15586e304be02ba00dc0ed003213642fd862b015a1364033801b01da0dbc371842704de17ec201832104be24d428c800b018a0124085800d0096197426184b705da05f40c944d9803609bc1b7806701da02b4190801909b217fc572891089b31b8c056832100ce097c00d800b098621e42928a29182232da234c0e717c10fce4a78234870b1e4441f89950f95019e1b183850bfe019a1f7c13303c90e1637180ad082e10841c285130ea50bae281850d05550b7e5af85e8852f217c321880684bf144428e82aa846307243fb40679312019a076c0ad07e60fbc4c4825e819324d440540ad8032097c005836f04de09c43718863046202b41fc80ed052e032414cc5ff0a6d03261fd80c909220bac18d808718ba012c2618a70852f03b4137836f07f217fc006800b019209c4136827f09d60a641488c0b052a0a5c234852705be012c02485c315e90b7e1fd80cb165631342f58c3e852f0f5c642848c81db09bc1b783f90bfe0fec136827f0a22147414b8c7f18ba03b446f8c3309d6144428e851f0a1232b464a8c8312ee18cc62086d1140e217a14bc26f06de0fe42ff800d07f6002c064829505261d4c28f8511143a28dc541838f0bd627ec1318267031200f2149c3d7091d08c62fd85e8815b08c412f826f04e2218c371836f001a002c00c80ad0bfe3284235846d01e225245958007006e0a4c14b852102762c3a14bcca1129200e42338ae50bfe09fc27582ab05be0ec42f589bf111e0fa4367429386de1f62056c23104be09bc13888630dc614dc056843d001a002c2298293052e02be29280af14510a5e13f82ab052e143c6488524852f00ec09d85251452211447d429388a602b429a804d087a002c27584c30526140c14b89b3010e1494514884509b1175e0ff81e0815b14dc29a804d05220a54043804907ae02b424a4535882614da234c50f0a6911961e588c28827115422c800684cb31bc40342318766175c37185090a3e1474288843d04be09bc138886304da0dbc006800b003209fc27589930ea628241558039046220dc4428891104a219c439887d1212152c2098bb9114e2124378846508d229543048007021a083c0d98264846300ec09d8753087a13ac11881ff127a23ec1ea8c83148d08c601c875309d608c4372843d09d617ac1318a0d07aa2802372c753087a1b942348ac5075528264c9875304e209b41b7800d00160a5428f8511146e328c5048c5a946f30440ff8b3d16412826284851f0a3a144421e827f09d628241e586e49413142428f851d0a2210f413f84eb071e2b1c0d986e508d2230a4c9c5ff08d611b431485ad000d223e4fd894890c7180450447538ea622444338641101d175e1d9825f04de09c422c8455000e2a1400c86e315ca1424229851f0a3a144421e836f001a002c27585d718fe))) (q (ReplayFast.packedGroup 6 0x17c4608838703bd01961b18294802b1b8c1b185ff0e9a080c032852101da0fbc14c8043004e005438a8bf502ce30c20dac6e30192013c01283e90dc6080c2908363004a18040da8295954229e400c83f9052a161c1c58bdc836b1b8c290860109a6080c1b1802501da0a640da83ef855601f41f78bf48533180417583030599032602786e3004a149c1ed80c9053215f400c80af11f6196214dc62b0c4e148c5b742998bfe0d8c3a6829900320a6c14885870322063c4d08b2285330d8c2ff874d07b602bc14c838d072200b420f807d0e9200a402385988193013c371802501920fa62be801905fb02bc29b42579382162c44240c9804a149c1b186010192006414d82910b0e06440c789a1036b1d3412b40c9804a1b8c29383db06c60e4403e86010e9a1d2412b40af86c6105c1eb838c809f32540da85ff0dc602bc00d8025009e1c94572862716de22ac19b833d0a460bf435081ff11f6304401e8987097204dc2438a030995013e0da85ff0dc602bc28c8517003612641f486cf15ca189c2db85b5059a0bac0278245112217a42658371111d013e57282330bfe09345778b37019200140018c21009e1adc35e843b856a10ea1f4c0af093206d42ff89a9036a17fc37180af0a2e006c012834516ea16dc2da82cd05d60fa431e862b04861ba2065c0cb0d81097e608853504c506d648d8c94832718044d440c98f8a064c0ff8b8c815f06d4285806586d21b8c01285ff04be148431580650c4e03245cc81ab015d097e2ff83690dc6009429383d304be29b41d3455585162092285c1b5004a1b8c2858ae30a49142e0128536830f061c0c481e6836b32543a780250aaa15f400c81b50a1621b43188872836b1b8c2ff8ae50c4e22ac5b782a305fa0cdc19e857f040617c42918c110d4200f44c381b5090e09a22bfc527181a0f845fd450b8aaa009437184eb116214842bf86310a16207c1458af68aff20dc412828b0afd22c6012890b0e9e1b8c2938887116231ea443c3e111f515564f886010e9e1b8c01284eb1326148448d8ae50c4e16242da8887068a15544bb89a30fca25243f049a393ce15541458c61132f18fc3fe49938e9e0094371852707c223ec4c089898fe218fc3ef498184b225ee31f80e492ef18fc3fd491b804a22d645a890b816a1fda45accad116318c412c474f992a1c960128725004a1cb612c863d14851c2e001870a8e4b1fc431e87e88d8318ac3138241048616d401140e583921f12065c62b0c4e090412185b518e102d631887f0804b2114072835f195a325407286010dc60d7c01280cb016a1d4a26cc083040a0f7c39240b58dc614740728601004a134c065851f0c66205c3f4883b056a1e542758a1d17c61f3c3bb84d5047a02d2269c3cb00c112ee5e389bb142110ee0a48bc7016b02540fa84d8804b1b8c07286010a22147401286cf0c6a02d440187fb151e1ff205ac6e30a3a1804367851108761fac28e8511103220f415a851f0f2e1f4405a823d02920c9c3bc443b8dc6147430086cf08761f943f1861b0fc110ee28e83af93ce288c30d8664864f273c04a81f509a61ae214ec1c90ed104f61f18922819f07fc6088066816b147428f8031041204241f180b509262d640798cb280cf0a2c0f181e100d6047c48540258dc61444072851f0a3a04f43968633102e20ac30d883b004a0f72030c3690d820ea2012c3690c0207fc3a680250976100c1fc80cf00ce27e409d8327005201840f2402586d218043a68b9b075e0a741758ba107fa0094180843b01b6078a09ec9ef0dc5039664a80e5195a04f463385d38c66290a211c4430e0104f6371813d06c6105c1eb848b071a174c00c413d827a0394211887d10f618d44024423827a1b8c28880e50a3e1474275829306d22ef4156897f192a108c41286350ff1108e54e864d0516108a326cc550fdd108e2a588b112361b0c2ca88c10e9d0a4e3268422827b1b8c149813d0fda20fc5718cbc827b0a4c3718511116a179409e80e50a3e1474275842312df2b8c51448f9859603cc46ec00b01310a4e3718511116a179409e80e5052504f620b83d7143a0e3c47d838d150604f2149c51d052522d607286e30a3e144428e84eb0d9e032c45a82938c9a2112065c363082e23741eb829301960e3a45ac83f0847204c4238841104e20f4211854b051612b436188c107091b3e1e8836911f21b061d384bb1741193665689e9192a25fc30d89f0884721242ca884088332f043e042fd809600e420c82fd130d0396371851f0a22147427585ff0c561b3c08586270b1216b42e6801901ca19341b18791083e108c36c824301de100c17b896f116a1f9442386c1070925be42e887b12b7190440248b5916a3252344c6d30d1122d64ad86d10d821b6c3f788b50fd5256e64b89190fb319043fc46c18da21b6c62a88b51971193607286e30bfe189c367851f0a2214742758a3b0b12193463b86c08c9b211451d89590fde1f8c3fa87e10fd632bc5f440e58bfe189c2e6801901ca1b8c2ff86270b5a162408586cf0c56144428e864d0a2217442d685890a3e147427587d9048a1014074849307620f8c360884512b21e2c3f087c3193a1f7a4acc66503921f6c3e887c7141e25261458c608d8316244098827107a0e1414589968d1324644f4464d8486193434b8c21000a000c00386bd0d12) (q (ReplayFast.packedGroup 6 0x17fc448888f18e123d649988f50f4e1fa43ef89391293190c3f849398fd21f7c06489378c821fd247ac8f51486096432180e4925714842f7491b947207243e289198c6a1f7247ac0dd147203943208a4291af081c56c48d19092230e3188842827f081c09f8b1080b3177c02c85da91631fa4456c63d0fe9227e1208b94912317fc235846d0046223e1208c2c8df3000c00386f88d7b000c00380050d7920ae105890e8df3001437c4821863e06f23ecc7d9102d1ece3bb86410ed91e0641d86410ff9004e27880128ebb0874468474f89de246232dc4f50cb51c56252871484af172412b432382ce0c8a3a4c5f917951c9661b899b17fd19164a889530d550c262d785fd0c4e115c24f84610c5203dc47f84e91726068c2a186c906320c22009c0130c8905e61e78bde815b02b40bc4303877e0c0a0abc4f102ad09761eb825c83af13dc0eb414789e2051a38ac5e70f011ba61e18b0a87b318045e2408187b2020236ec3b512c51b3e2318b3684af133c12b410b8bfe042a094c12915490c8e0c883228d830ee45f946a18bfa2e62097c49d025d15e62fd85788d1317ec49c43e98bce31e2198c6191885058e19f816282cf06443ae40ad8aba02b205ac015016a059c1f4833114d6049c53585fb083607dc4c1860f12be227c06680d30bda0fec24883e1060a021a0bdc4990aca13140bd84c68d0f179c1b788b88ca3324c3e94563863216022b0c3d50be50cc605a8561053317ec20d81f71306183c0c8829912be0cc41144561816a0fa40b3852f945204cc09344d38bc228140e04167816a17ec00a85ef07d228a42b0816687d302d406ec0c9145102d600a80b511d20fa45be80dc85370a6c27b84f30f390a6e40f84f50f1d06c60988b4e816b005424480b51929045e1f184d2816b02d406e8a29022e149408b8015046e047401781b1193e00bc0d88921129e0a6c21dc8050ffa1f143b687f908761e3214dc02f036218d449041b1826a080c5a7816f02d606c40a9411d87c608142fa41178bfe2b9431381ab022e04741224117802a17b41f08ae50bfe189c0d5829b048a126444884c5098e0c5408b40dd992a03743a943af8c0212642ae84c5098e0c5409b813117a501d603a81e281bb32ec5148659002a1bcc06e422b826222e20bdc31502db312c08bc1170a8105462ff829a81bb17fc31580b5002a17bc2f683b10c4e16ac2d6835f048a03a4077866501ba04762ff862b002a189c2d585ad06be22540a8816d0bce0dc41b78043026222ec0bd811c82db03bc0b640dd84562084106816d0bce0dc41b78b35008604ac45d84c7099203742a2827f080a1944304416d87fa100c18b88c3061502d664a80b50a5e0f4411e416587c608242fa40b587de27c40b681650a5e00541d787ed174e02d448587e511ea189c2c48bb5046e1f821d7c165075e21dc31f8804875f0ebc0b68165068a18c42768a450bfe189c2c489a2875f14bc1f0823c82db05944bb883282cb0fa45be852f002a23a429783e912fe05b43f587c309721f7c3f287ed002a1dac1d787e107c20d640b284930bfe2b94313810b01d216b401143af876e0a2c15a824f139e1e2c35882030d4a25ac3d3416d901632e40b6823d802a17b20b2c3590926122c06a80bd00aa012c02481650bc2177c2b185c682db14bc1f48a2307c20f8c23b823d1452080c0b6423d8bfe0d7c31385891452080c4958958837302540a48aca835317d41e883e307c200bc23b81a9108a05b611e83af148904fe0dc816d02de04545f7813f04d2063c343423d928e1f443bc881910e61e5c11e843a8913231c51441a9837205b40b7811502a606a40d385df0912099a297c3ef0a5e19622dec7df0b6b07143d4452f8a5e17fc00a86270c56042c2d685ef0b6a07fc12185bc8b6b325415386410b3703943ef45998392161e32087c48aff1f7c4018807104225c2297c3ef0ea5142e0c6803c89a7082c2f944b9840a28a21bdc7f90eda01cc1bd4423840628a21ffc7dd0f8e1f2c21187d087df2df41f44385864a0e121f4c0150bdd0e1618e85e086ab13dc3cb4303856a0d3446b4015802a28a20dac7a90c861eca00ac0150dc606d406485610bf604cc14d41b5802a17ec0da83030836260c2bc860f0aca23c4198c0cd01a6272c1ff833109210c0e00a86e3036a17ec49c8511024d0bf62fd8a730af22afa14cc983083617ec49b86ab0dce0c7c6198986836b06d451442958fd207ee31d87de83db20dc415863b0ff506d600a81f7036a03240f6812683ef17ec20d89830c1e2afc18c831f1866166a0f6c5fb03f619fa0dac6e3002a03242938133024e0f844c18355157d04ce2fd893503fe087c33f8ad30cb903262fd8c370cba2ffa032cbfd0c25005600a8844809f1eec31e87b2804b07b40fb8768802b28a40278015003603242ff8133019217fc00a801b009e1b8c0128bf5026e2974032816783fe0a6a032c04f17ea005400d86e3026e297420f8517019217fc2698363115a03b428c802509d6019403e829509360c0c26582cd0a8a09f417b83450c9a14bc2c586dd0da61a241c240c98dc6013c00a802500360bf2032c13703c9005602786e3004a03242908203036a17fc032801502671e443154015804a013c06481b50dc6148410185ff00ca005420f8bf50266059c14d42958086011c02286d882cf) (ReplayFast.packedGroup 6 0x17fc313862908da091200bc27d003600a42618c95002e0f7c491859b0c820f7200bc01b04fa00a447985ff0b5a1684616819d00b2189c21e83630bd2130c28f8511192a13ac4c883af002e014c202841f038232042a287d90f02085c4ad885c842f1ecc1de82b507de1bbc30482170fbe166440042178c8208443f4405386c60e341c980f10bd609ec022830b1666014a00bc991098632541b180ff002e0ec4202841f038232042a287d90f021ecc10b86c70da617142578bad197a0ad41f742178dde270c2bf82170c110fbe35982a71422161a00bc363072603c400b827b12110ebe0c0801884fb0d8c2ff8417015e115c4e383f884030d1462a858b101507361ed87988053006c48386588037006c014804f8bfe11ac48140298bfe006c3ac88c310f1006e00d846b07dd006e02789d108ca00a44618a1d0bfe000c120889f0c52067c00d41658a2e232200dc489157a006a027c8c306c617fc027846b0401013e1d78b7713a2119401488c3143a17fc258824102ca18ac314802d087a119c2c4819f04ee0734022849d009e0f6c1798ac70035013e293804e839b2ddc2ff8a1d118600a41d784b1048218ac23382770c52067c2c4843d08ca05944e883630936073413e804f918e013a258c005000e2ba425843af96ee00a439c84a5094e28ac37680470bfe227c1d78465882e0f5c22b8ae515e22c221d7c8c30c7a12da100c627067a2e7a00dc3630402006c188c57d003108061c98391164a26aa0d7c3bb09ea0eba0b2c207048205940d7862b04ce034c506404f98a231b414d820116c6013c31e8794809f0a4461d8995009e1b4436288e4852318f442e427d86c6149c13e801b07e20e4c1c68b270bd61cda0e6ca1d05220f6c47d80fe8053230c50e83630bfe042c479888f129e0014188800700061af435b802908ca1bec2f4888f095212ec0e644a98a1217ca0e6c003000e00142548b830d76073225dc3bd111e000c0038005093e0d7c34b843d056a12ec37a48c38bfe11b459b4755859206620dfc8b9149604e401d81be8e631f843f884ff0f151c66099827303311c2e60e87228df31f943f187c316021daa2d9c5b30a8517ce2d28a4e84e3081438c40ab892e179c16083d304e20eac2f980ab00591ba619f834309c113e6445887309f22092344c19f0336138a0d2c47f0bd906860d081a509c5123623d85ec86b32aec1bc425f96c2097a1a0ca6510e50b6e16d848c86730dbc1b8802685cf066447f82a309c5009e013802909c9097e534881c836329bc433419989ca297c2704133867a0ce427040cf89c60d0427240b5819e15c422b80b48213147c08b40cf8ae2033c22980b4819f15c40848933016a06c44f6845503fe04cc1ac825f019e06620d9c7c50c721f5a084c571021224cc05a81b113da10f422a845903fe06cc06787e50fda1f8c3fb87e100461fac1da84ef05ce0b7c3704355925a0d5440c45c5907a206443487d1191a1e5a09fc51f027e045c017435586aa21a229dc7fb100a1ff43fc8bb51005145635b83110e161af437c86e90ea9092e0068a4a821315c449981b113da0424067813303331fdc3f886310fe904262b88933036227b40ff80b508b2115421e8689021200bc5c68153053625fc0cc8c511326230c4c98abb0a29066630084991346092c0cc819d0d9209a40838ad0833312641318261020e067c0cc8ad10a75092e12585c50e6209824d1c4990c02304410d83010ace2f4a0b2c207174904260b2820902120f8c5ac8519006126860688268932721f4412888b09e626ca4c1cadd0a4d25c6264818f098925ae0d487dc92b3211c43d88230f061e8412787da92a72e0c5144951826628a22c1c3250b05253e103851f0bdd24e61e98ad891eb17842ec819f03751efe41a87830f7e21c43d086e9104522ee2a587b886f70dec4014891912220441e0876e91230efc1e287708ac3082c2b042f385e60bc418d81bc90ef0f4c3ccc67b14511d461ea870f924628a20a9c5190406054a14ec29d0ed505ee28c817a8c8f070c3e0429b853621dc3cc84ff103517762018baf07f909c617882711581174e3e887d50a8e1f5a2e3c2091531168e01b81371175120e28c820317cd12062658019098d0ebe15a8750852714442e9425f87c21c3a0d9c0b508b211540ff84570a220d642fa83af090211fc12f81b304ce06ac2ef425f8b8e092c12f40cf816a115c0678133112106a65e887da819f211433280b508aa0d64099845703fe11640678847107a308440984ef05ce0a4c28f81a885cf06cc2d1848304d230441738646819f02d422a83590266116421e81c90fb61f4425887c703661b7414584ef076a1ac406786e10d8a00e41ab8589153e27e42ee41b183621e9c47a87de92371fd431a87de91eb02d422b87f711ea032431c87f091eb1fdc31a87f486b314741f083590bea2d2c5ab41b1945202d422b81b1019232b4458c259039218e43e2489184b229140e486310fb506c605a8457123505ae2ff816b0216273449e8c2c82d717fc315810b1279054e09a81b102de05ac0cd81528e5b17fc61b865d00cb01944be45718ae21b8a2e9c499151515c647a8a290e5a04cc2e987f70fd218cc3fa425f8a2207fc2ec857104be15ca2e9c72d026632542e98a448e5b04cc448872d11621fc2396c72d1471224605a846d08d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2411787c684e71fac3f0878b045f0a2c27e8964817f00242c28cb7032208ba001c509092e000c00681310bda02fc1f083d7117102fe05f84030b4a1424001813114b215bc4638752817f125c28480030262132424188b7001a231c2f682dd1172294460b82c9004f169c61440038006125c28488c7130a17b4013826d05760b0c262856f017e0f5c5248059185216943a940bf892e000c2848985004e09d413685e9098a15cc2b78293058609cc15d85ed0e0a1bcc1f380bf09c616942d485cf08ce180c20e8c32817f000c2848985004e0aec37985ed0e0a0f9c24b826d098a15bc15684ab118e074c2678143029e137c0d38059034a18b405f4327901a10343fd40bf817e20944d687dd10921e1411a8326817f08e405f87c5075318d43ed4239908e18d43fe40bf817e18d43b687f90fbe1e341f98326817f208c3c187a104720c9a04bc76b0fc21f94193878a8007125c2848483000617b401380bf07b60f8416e8a31012d02fe60b82c900b2053c06740978a12125c24180270bda1bcc00188c707ce0b8c02c814f124e1d4a02cc689127d009e24b8adf0805000e2848497004e249404b80bf0332000c52f82c10d1223a402c40bf892e120c024814e812f142424b802706da138c27285a9184a025c1d480bf0ae612da05fc0bf16910ea622f83d1075112de24b85090582249424185a3118e292447a40ff86c20eac1d380f501fd10ce2198bd8895f0f2c02f84af09630f2c1b084b082a30f2c1b081cd14a217c40a885190a1e080c02f84af09632ac434a44af87960d8407f8433809603d41ae8c0a81ff2f6404c838f001610cc152405f86c20e4407f805f00161a5465883aa877702541dd8b0680c30f7c1b3806089531a3448e86c081c3038442b8865080e20d223ac891102e0f0c3bb447388b63052185c133061511b6239800708e911ae192843688af11bc1d3442f8c1e0c7c24a4317866e0d0c24940b7810a08141ef8bf1016d067e21084c5009a067c18b85d88843131450285e1062f0ba452442cd843e1842155c6110c1e0a662178abe84fb125c28180cf059905ae00387e680ef0ab44e7401589322b44265813702622f4c18b803c801f20dc2aa8872800f00542ff800f08ae1b8c05a8077000e0c2414c804f04b2003c00a86e308ae02d418482990bfe01dc003816b12f6013e4c487f4800f17fc371800f08ae189c00a80b5009e042c18488c31226001c52f8003000a0b1c2f384e511de2bbc286851503fe1c2a0bac421106505ae00786e308ae005405a830905323252021c5070e41001e00784570bfe001c0028042815b15442a9803280a70f1c4fb400f802a17fc02980ad016a013c0b5800f08da230c03b8658801f000c0038005096e12a40078b1882d71d644df85bb034e067432c8509055502b6029889d02d62f6a029c01502ea02d4027805311862b5c43c4053802a05d405a804f0bfe09f428488fd00ee1694056846d00a618a447f819d127e0b8c273427d8b360a9c321834482eb05d4235827d0bfe013c49e862a88d700540ba857108da11ac56b852882eb05d43968a2888cf001c3aa44658a1e2612210c9771069107e1168cb68087000c2ee8b9f0006010c1854403892e140427043f9898a25c42c143f189461c8a1f7c13106710ebe17587ee8627128c0a580ce86231f8c3f487eb13621f8217fc7f912ce200a175c7e112ce1faa166c49716f50b1e281849703310aae47e84e700b20b8c49f427d802a15c20d1c6130346183a061c00b01861b6213dc16717d9031628d8c02808700e417f8043018908f644487bb04261fc2022c4a10946011210bc7e10fd61d3c3f241c191e200f430a818d098d068e4ef8aaa8187030c2ee41818942128c0214015802a1b8a00bc88110de152c4464015802e0054014c3db1459006e39e87c2802f00541b185ff002e119c34a8c0b058e0b144518ba10616177401c8b9c802f005c5c48014802f00541b185ff136a005400d81a3005200541b185ff002e03bc53c4017805206045508015003617fc235846d18be06640e08b5d186a005c01c8a4d0b7602b20e0c41f08422d742be8019033100a600a801b0052068e28485a5015a17b2014c0af005102b602785ff0c4e18a42368245034e02b41734181920e0c420b1c2730e8d04a616484e0821716ec31340ef894217a2076c50f0bdd02b627384a102c501de2d28626802f0d8c00b406180ee0e4200bc0f1071d00565148907002a02b400d82031612196200ac01507ae115c11e40159452018400b80ef002a03b45a58a25005901862ff8a5108ce189c1e5886300c103be2ff862b0c5218bc23685b710f100561b185ff002e1d3448380ad0036148c07683db0bda00542368625048a068c077838d071e1ca463e40ef97ea107c1f88727037a14f413b82ef02ce063c48a40ed8036148c1b185ff002e0b3448b80ad002e006c1b185ff0a4e17b40768627025216dc53c824517561e442f480ef070e1c52076c3630bfe1d3400d846d0c4a09140d180ed02162a840c0853c82170bac155804481db2fd41f883870a7a063c44940ad802e0d7c22b846d11e602b42ff859f0c52042c00d80530346067418989f9030203b45144181954206042a1415187be2b7200bc01708d6006c0858150802f005c1b185ff10f211b431580ef0806177413d85e880a7) (ReplayFast.packedGroup 6 0x10e24b8203026a010c0b7818b026a05022bdc5f9122d08ae006849d045515ce07b846c88730aac2b9822711e1108628c898486af087c4f185d51342078a0ecc55f087106ee3078a3f0c2104e624e8138833f07642b78b830a2217b42d183570842067c0dd45758af6089411388f10ae915ee2fb857286af266c47a861706ae2afa2bac99b12f900562fc85650e92232c38880db002915ce30886130af6266a03cc0791645139623084e480b717dc58a8c0907a2117420e890500b515ae10283e315250a8e15183ac8aab098c134819d00ad036606c8954803317e424c85651196183c06d803d031a006454b43a98bf215ac30786e706420ea2272c46310f1092e06784e5146a317c125436b86da0dac591447588ea277461e40b387be081404180b28aa307243f04541927200ba29ac81f0c861fe21b9c37318b110a64ef861080f70f5c214838f13ae01ec59144438bfa110a294c5350219146e1e18aff06f22da4038806d16051456121824110f1095612a8c2288fb128c0a6899d09c506661d58199074d10a62148c1e885b0214216838e86b7266c24587490c1e0c7c2c042ef86b611f4177418f831e04ea08dc49f0b5e046c58e44c38f9a101c3e7445f8c0203c2169c5a90b4e21e2158c45d0c5906fe0df848a83b315bc5c5411b8236150a064c47108de21e204cc6cf113e21e42308b9680ff01fc463401b8f861f743e9809901921c943e887cd0bca17e444a87d50f1213c40ec851d00361f241eb842b05a617c40edc1db03b9006e3e380990fa21f4c27887dd0b2a0a2c15887cb07a226643b483c300361452158c447143107662f688e907620f843e58507056a1f1a04cc0990a2215bc39285e30b46131c2f7899b03b2185a04cc2fd0f9a1f743e987d70132163c53181ff15c61f1c2f887cb09e60ec422386e083670f5c2f6409983661f72029c5f71812117402986450a46016e3cf8be080371f742f885ed00361f4428889310f4a07fc0d9401b8fa61f1c15882ad0fba12ac00d84c30f861f542ca873d0be2130c3ea85ed0a3e1e243ee81eb09d61d5c39781ff13321c943e282350ed2179401583a7075610f422f80990c3a016c37b86c70cd622f42a680a7002114564bc86d7038a1a4c3d282d5133200ac3b44507888e314a00dc5ed0be2149c101801a8a0313fc3298691131a27f416a44df83fe17d2218c5f90c2610c435f44c38bf21c9451444bb8a4618a41a1862a879300dc06c8b1a85e70f2c160850d0792284c17944b783fe166a254c7d512ce1f4203fc5f703fe0b3410f88fb16f201fc254864507c2149a03fc21f0bee0b340ff8c0d11e2130403f44a98952098c31580d5141912a61218241164a09a40c580568887227c3508b3910f110e62fc82cc883b117402943a98aca126438643a58c960e6a1c9c4d9145102b6140800101590b4e215838e84eb0ad45e486fc83330e9407a819884e717dc5bc82cd04df277c235423b851613f41e0834d11ee259a117c497146607ee5eb84e483d3122c24981bf81aa01520c1c3e111ad00660b380db094a132c263832104de006401e8439030617e42a041af888610fc3ee80070f99057625481ae826728cc1628451092e140c2df811502ba06fa094c3d7154d04060b18047026604a2023c4a3030201140238a4e81c3225420280270a12231c07081e903f6001c4b685ed0b4a23cc0f5820514a20ec411782a70762001c30c840910aa1f343ba87ff0f2620e40158101012a0294333891d0392282c313843d131508be3c187a110ca20343ed88571046211c08083bb0056025455641fb880a038411d81e980061424463896d11fa0f6c5ff85e503ba08940ed860b157e23d418d839283bb2ffc2f286170aee278c2ba808507262c6c00682a481c3009c0c38065880a001c07085f700c9069e3e681c90fcd061e0138509118e053e153814f03f61fda0a7c0e5039218ec3ee411d83921daa013c0030a12231c08e88e9130a17b42f783b107c20f5c0f58027001600342508187034e077439280c9046a09d44bf85450aee182c58d806b045e09cc5118a4515c20ab422389f50d661bdc30e858909c6050c0a781e9068e01620f4c6b50d721a4434281e90fa21e243e3876909fa0a2c16941dd8a122614013800d094208ec0d3c5090b4a138c0a781a700b20694316419b90461e0c3d087db106a211c43882c30056273c27e8a9505a9061e0138509130a00342f785ed0006231c0ec81dd0276061c0c785db0bc216942428617075102fe3e28b550fb5009e28485ed07c2261447488c7004e02fc0cd84a31709066e2848003130a231c47485ed07c2009c05f819b0b4a2b842f187250475066e27084e70946053c5b8819b031e176a013c2c9182e013401343f3883a08ba05fc509130a02fc57085e30e4a231c11d85a50c4e18a42738463034e091211dc509118e0ea205fc50914ae17bc2f683d7130a04744638009094613842d280bf04ea0ea211ac23507e608ea1d4c4b70f8a0ea43ee44b78392246c3fb4467941e1f6a0f4c1c90f7a07a220ec84d10ae152c42844038e7620e216ecaff06fe0b0e411828b10e108be42688290f2608bc40a42bb8516259213ac27503ce089455f835711e909d60ed808901b2185a05fc5090bda0f5c1f083b1130a000c4638545017e15d455f81e700d625fc13981c90fa2)) (q (ReplayFast.packedGroup 6 0x2c32e8a29044a241c2fd85e906de0dc420f812d1645002e0048907016a17ec005804507c623342f889230412068a062c80f0c86219a022c5fb008a0582044c007195900f641b8885019a222a005c0c5007a002c48380b50bf6183c0778503092e0bf42bc88f10bde0c2c044820c81df002448380b5000e00f406285fb034611941b8860f0c2606442b180f10bd20fc425b834501bb18e465640cd90ce1e14412887304761e8a062c5fb008900f62fd803d008b19fc514403d920e02d402385fb007a140c02288f10382185426385e907de257a022c907016a011401e80470112140c17e820d0bdd02260048907016a140c2fd800701120ce420080cd14e50226281800d01ba04ac189814b069e03145e182e10b861a240b4403d807a28a2023c4a109462c8a01ec0090bf600f401c89df05d900f648380b50bf600f4591836f01dd00f648380890bf602d4022800718b22fdc01e84a3171e003402384eb0a1a058415581f70a8a10f422a8459059221e43958235195a0fa42c489f1023e243430e41618012001c09340478012241c05a800709462e3c00683b3063e049c58a81f7186611543aa40458bf6183c0048907016a17ec0038319008a140c2c081910c2501160228163008e0c2a022c33d0b86244402480450e31055e10580ec829f070c3c3405b8a2217b2029c8e90012016c0298526826b04d418b8337037d04ee09a80e917c1029e053840f0c9e19a209acbe104420152091c1a304de069a08ec36d06d6179436789f707a211745fc8ac5054504660218119002b005400c411986c215ea06ec49d185d010e0218a290a3215840a982030a81010e24b88ed0a32158400480dd14660d3c1b58199005e010c51440dd8582054424b8519058a22e409a8a28811b1f9c3f1876b12d21e9a032c0f7031100fe00483d704ba17c201ac76b078a1fa200dc2b51592258a004c009011a14740b0801b0a3e00c41c98751003702342848845145202342848009180e17dc01f80350f8a006c16987dc806f0f2c07f4035811a14744f4808d0a3e00d401b403f811a14740b081ff043e24a40ee88fa806f048c08e8037056a2cc201bcbc70dae192c4e78c00806b28a40048c070bee0f2c0cf85f103b60a54656400992fe28a401a808d0a1200fc1ba80dd0a3a147c275816103fe076410f83570c2e078c20281e111f601ac1d8806506fa00dc351813b118200245a9832b0392295408c4065890e06da01ac5f7007e023401a820914520d5c1664035811a00fc2fb888f00ca21e41ba88b3006a14741f3851280cb023401f85f7030e17341668a28807f0dd4046850902c200fc01a85f7029e055c25d8a290e4a019423a818113e2061c145858906f21a8c4608c010e9e21120abc1571451069e308895f0375055e0a7803f0bee00d41ba80dd011a147428484eb02c204f40328a3b097606040c3858913e20a2c1bc8c010d46055c460874f109d055e153843f0dc221120a7c08d0a3a27a201fc08d0a3a27a401f80dd034d00fe1748397068628a4171808d0a12147c275814f08ee1c941e8801b0bf217c40f58231023a31ac01f812383921e2a01fc2350516052401581c902ae1f7c3ad87330e060b7c3f78b53024600fc2a682290dad0ba61a18a2905c60374046851d0a12147c27589210b360d5422082e886ab023428f8509003604740e4878b0fda093c3f2434394520b8c06e808d0a3a142427589990b3604f42208cad05d30dd451d863b10ba20ec15a87010a0e10143a4885e85c705844f8422983f20f0c015828b0caa19bc349837f014e075c615403f83f20f0c01586c30d96234c46086550cde18740a380a70896113401f4037807600dc21b84be83b7023428e81610856076c54040ff874e0eac07f80f517b20e420eec38703b9067e50e808d0a3a14240b083cb11f612ba0c6c2290f99023604685f70bda067c1eb818d0bdd067e2f784b9011a17b42f785f7033e0f440c642d38c761f3a14ac1c90529096e0e487cc8453070c3d8419f945202340cf85ed07ce17bc2fb8027112a006c0ff859b023a07243f2878b0fc207b612787ec833f02342f785f7162e063651481ff029d02360468bff145101a60348b22831312ec23641878c5203dc4db418190f211b42d6862682331f4c1ff87ce81b71fb43f0894b0fc5023651485ed011a15dc4de865d02c2157c4a6816713c6231c44a8119006a036a08cc3b1080a061c06d83d3045a047c656835503da27ac42d863b1005036e11683c902322e02061c83f088e213a046c08d0c1e184406d85ef0bda063401e8abf0d5606242f0848509a60f941ed82e3037615c42f48339069e0832046c60f0c22036c2f385ed031a00f455f81890bc2176c502848509a60f6c04682e3037615c452b82d30b52060454380c2831b17bc06d803b070a0c7412d88f5112a08a20b0c5110ade06340cf85e30bde183c30880db0312096c01e8321063a27640b088f4831b06340cfc19f145106362b785110bc2178c2f6860f0c2212141c280db09a600f4174818d13b106661e9850d0582226c1a18198875b238422e8aed09ba0eb2110cbe1007203545df41b7933608840db4429822613520fdc1fb09c10ea610f8616844f184c235861082df089c21440d9843e285c06c86be82831d2421881670555014e47483d10a2e014a00cc3a90031) (q (ReplayFast.packedGroup 6 0x105c13f8aa108be2ae20b9c08d0796036400487f70f86246c07cc8fb10c103663fb80f90fd2023406c816987ae144a07cc1690fed036e4c587c2811b1f0c06d80b5011a1fdc3f687e702e61dac3fb87e301f21f7c0c1890b0fea064451487eb0fe213b43f181ff043e019c47d83e10aa106461db87e515c621820c1c7eb14522b8c0ff87e51626060c3f041738fd218dc31980e281b702d404687f70fc61fb40c880d981f21f7a046c0db011a036408d817307c21fa20b9c7f50c7a1fc428e8488823723ec51340d9811a036c06c87e9162e013a06cc08d126e1f7a046c0db016a00243f880230fd2036408187ef0fd200243f887eb04e61e9c0c2808d0d52229c4d3878b040e24aa06cca2700461fa400487f101b2040e32187de8047008c21887c303861e9c14c874881b702d43f387e30fd61fb43f081030fe205cc06d87f50bee046c20284070c1e1fa40118b3f144d046e3f1894b0a8a151c3f7811b0fd2064c32187e508861f7a06dc7e30fd62e9c20680da8327101c18141738fc20ec41df83b507861fa43f2876b130623a2081c7e10fc61fac08183b107861c3c3b54103816a1f9c3f180090fea10343f0828b0fda252c1bc85450a961a8c3f7891d0cc60d7c2fe859f087a18a41f586e505ee05cc08141918fce1fac3fb81850fc2060c0c4ca550fc906161048a248307111c2778701143210342c780e381c61fd200cc209003214442f7401984121fb43f88a1d0fc602d43f386370fee17bc4878a550b8e13ac3f287e1087e1b7435a863d11521fd446f807f003105b60b6848082ef18dc3fb41698c6e1fc2098c1310fd225243ef415b81f21fda098c20b115d008e2fb87ef021e04c43f8802315ae107412087ed0fca1fcc577862b0ed610f45ad87e1030604a603f8a26804717dc08786450fd61fbc09887f10a8e13943e180230fda04a42c587f30bee19143f58aef007e244c3f1815b0fca0f4408e845682b72ed40e187e1110e1e9a098c0090fe504a62fb84e50a2a18aa011c4e512061b3c011410f8fe6043c3f585751451043e00487f10fde043c4db843d08ba1f943e18129080a10ac24687e309d604c458a85210fda1e2c2c5899514521b5c09e864b0df104c625587e105d60a2c1da895c8253043c06789b708ba10f42fb8187095600243f887ef0346184c55f813d04aa00fc37c842f0fc61ac41f086c505d5043e00487f10fde151c25585f70b12046c4ef81290346184c55f813d063e00fc3af87e307c20f4408787e10fca12445da84e50c4a26fc3f64129823616243f784ab00121fc42fb8405064a10ac0b387e312661e9c09e8b290ed61f0c25d82030f1613ec0948b150fda17045b78995083a18ac60086d70f7a10f41db83a4825312ac00487f10fc20bac14583c312b9046e3e185f70556218208ac4050e91040e23784710045032e1c18131019504063ef80090fea19043f488e90fca17b458b83e30fc21dac5148895004e07b43c540f9849a246c3f9863901c700243f840d3810e0ccc22d89ae81a30a4443d40cf8bee18a2053c071014d020e1cb8082816716bc05940cb86ca032a03ec07d1645018e0318b2281970d9c59140c1864e1ffa04ec5fd0195022e5c08960810b256440640838ca2321c1cd8963012a1dba03dc07b145102060ff855480f701ec56885670aba020428b84c1055217ac11681ff010a020c06980d103cd02162b2855d0cb102062b2855d0bde07fc32c80850bde07fc040849900f617f42f48483000a15a456885670aca15742a288e90bda12ec1eb8087045609e404d8bcf0116150c20285b70c4a12440818878813717f431586290b6e1392045c1ff0bfa12ec1198bcf087625642a185b70c4a022c43c811f020608b4248408b8116026c3f6878b0fca1f8412787c281370a6c10886090dde19e44f483450392056c3c4408b8c7e1dfa042c2370aba17bc2b281ff0cb102062b485670aca157409e80e30cb101ee2b2855d00f60aa42f7407b83fe1492020c53f105d00d6134809d04c5001600385650aba001429b400d806a1f82002c6e30c0212640fe8569017a180424c800516460dbc5528307082601ec05a8503034216ca002c00715a2159c006800502622d3410281ff048e010405a8085025101060988601093217a4281847d03260d8c0b486870136046c08180f8801b15a43008ad10ace126402080c1025202d428185e907ee022c2d88c0f019d00162b480bd15a21264040836306d202d4281816907f60c142998101137228cc00683e1022a001449d810305b505a6300816388b211541fa808b90f205dc2d940818ad202f43008ad108020ff465383d90a66114c43c800d016a02040458128801b00340a6827c81172b440688569017a329c2b3855d01162a341eb80870929046e43c85b1057d02de1e784728167127c0c2811a813b067460c4083891e1254230808680c3020c1028031016e01844cc84d905422b3428581e480c302cc10283df134a039c030852b013905861ef85f082bf03dc173414b880e0a2c27e860c825b070c3dc412b8a3e17b2078c7cf035e1f2a077c8d5145103361ef820b15f501d6271815f0bbd011651484650169002e004800b0836001c09380450016109420d865d126a1aac0c58b7d008f09a413080e91649011625c800b0cba241c05a8a29044a011403a8046808b) (ReplayFast.packedGroup 6 0xb2c46e824901ce0ac42e88492805f1b4401740c78f8a147c32081b30f9d02ce3e287d111e61f1c27787d3007202be32087ce81470584102809580461e92047c44901260e6a029c4d5032e1342027c3cb11f5008e0e2800c802f1cfc302801700a6013c01f873f0c0a005c28481c50046231c32088a480a71cfc3028053002d0236206891e80cf23fc27340298c0a00a2027c04f10b500a60148016809f152c42f402996c6119c0e4803e804722ec3da401989ca18b2006c029001a1f8c00c804f0a1a1f8428187eb051600fc3f8802300ce02343fa83790d52229c34883af0bf227243f483110c6e0ab43fb80b308860274586833b0ae5023600687e3003214343f085030fd60a2c01f87f1004618f431887e90fee0c244ae83ae80cf013c00c850d0fc200343f183c3076a06243b5404f891200a601f804f0fbe00fc3f886430fd200a40ad403f807e0064284808c80a7009c514403f803214244638a2680730f5c47e400d801a28a2014c0190612043a006c019001a03341388060801b006400681ff0052009c02780190052009c3f8800d03fe1f7c0718094805300340ff80f8801b1dac3e1801912da1c743f88b09001a17c41e587bd0052006438e87e101da1e2c01587c303ea17c41e587e50fd225b43f88039000e1f9c1dd86b90cbe18f405280a30fea03ec035821f006a077a01cc0530fe100a608187e880471f0c00c80230fc600a41eb88fd080a2c542f688cd0be21f84275850f03d61e2c514806111f61dac03387e50f7a0ef401c838d0bca00fc027403984fe023c1b282a500720c6c3af408f805610b41c7875f00d60d1c52980a280cf0f5c47d8361168a10b43af831b01a500a63e180290fe200640708860805300a4029c0530fed00a63f480230fc6101400c80070fce10243fa85f70c1e184c19187e5087e00a43f083b900ce0f7c3b5808f0fbe2de44778a2b04461e9c3c587ef11e21fac4d386c3123a036a033c7e90a26040a029c6370fd1008e1ba802308ee101c65787e70012001c297402380321fa458a8a2700321fa401387e1004623ec0ff83b108ca2d9c39887eb00a61fd410f806680a71fa400c8a27004e1fc420687e7000e18c43fb40238032289c3f480230fbe009c3f880530fea103405787e680a700641e888d50fbe009c3f88053012902be00380958c721fda011c019144e11943f087e5076a0dd43ef80190fd2289c01387f10f161cc40d680230a06125c2b5822b0ed600ac0fc8095015e2d940ac811f028622e44ff84c8815f00643c585030ad61dac015867d0d260b54156822e812b006451387e9004e1fc43ef83b50f16140c2b5876b012e19b40fc802b06ee0254051409783f200ac24b86530a0229045b240238fbe1fac3f48a270f161f9409e876b0046025604a87c28047289c06f87e5076a0a2c00c87e9027a1dac01581f9012e009c3f8875b0e66008c06380af0d6a04045b286770d8a12ca080c7e50eb61ccc55b801081bf101420a840b0fea1f9c3a4800a815f00ac329869116ca25cc52d834b0021025e048806d00470dfc35680a28033025c07c802314c6006204bcb7d0046006428b85ee811b04043e1402f8b2e028200cc0190fbe02bc06c87ed0f8600643ef87e100461dac01781f3011a0f4402d87f109e6289c0a9878b0056052408c898c811b00643ef87c30ed61f8401787ed00461f9412780df0f150066011801912a61fc200cc023012e1fa400c808c812f2bbc046c7c30fda046c126808d004600bc04b80df82a6218204bc7e10ed61e2c01587e5056a1f8c1da84f30eb61ccc0a481f517ca273c04b86670d6a037c11f84d68237046c4b787e88237172401186370fee18f43fa88ed025100ee14f8821037a2a8c266803b027103e63ef80af811e1fa2046c0af0fe202343c580f90fbe1f0c0f88a270fda13d40a4802302ca1f84030876b0056093c4c687e5023319d4460865b0fde046402740f9944e07fc5848023144e07fc38987e1143a1dac05787f1011a1e2c3f687e902360f2c3f2817702ba05aa057c9d50f4e008c28887ed011a1e2c3e18a5102ca1f943f080610ed6093c46387de811b108c487802280fb126c03e402380461f0c046889510c10236011808d015e0f2c4ea85f104061e9a057c08d015e008c0e687e101f21f0c098876b0fda1fac3f884ed0fca1ef415a83bd073a1ad4454821711be16242fe86270c5212ec07b846d08462c2207cc023015e001c3f3808d143a253c10381cd0fe217c458483cb0fd21f9421f839f145622b2071c5f7007d036609e8a2880471fb43f5878b09e202bc00387e7011a008c1d883d707960f6c3f487e50fc210fc00d81490f85008e01187c281430ef415a868f0d620e74462809302f9023e320864301c5008e01187e9011e00243fa864101f21f7a047c0af0fe218f432187f50fbe01fc4304023815e023c011811b009d023e04688f3011e0184514408f815e023447987ed0f1617c40f587eb09e21dac28987e100561fb40a487df049e1f941b0845d11c60e9c36f808f055a0d745f283910cea199c035815904a20282057c08d0fee036400487f502e61f943e1863312361fa41eb8b110f1628743b581c30f4e137c28e87e1077a1fb43f584f1011a0f5c3e181730fca036400487f50fee1f8415a8bc70da21b5c362864b16d61f9c1b18aa7015e)))) (q (q (ReplayFast.packedGroup 6 0x13a440c80770fa1005e043801f061228a40138b6307c21194497800d00320f441eb83e30762001c291859b002e0ab403185e30bce128c25080ad0166042c56a8bab02ea01a40358cb916c624bc4b282bb058618fc40f40b388c6189403340ad88ca00341d885eb07e201ac4f889e905761992031c00707620f441eb83e307c2006400f83091452009c2328087002e0ab405680630a46091447f85bb09d1005e00b859a80c7006402485eb010e007c514846507c60f5c1e8800700c60dcc31084e916fe07840f280d7084d018e57a86210bd21c8c45f806318362d42056c59b000e02b427081fb0c420dca056c2ad002f25fc0cd863f002d021e00f8a29004e0c2400c83e107ae0f445b38503092e15d40ff80df0a460b9c0af808718be03a41fc84908133007c18483d10172211a04bc3e30539021e4ab8086803f0f4400f8c00805f0b0c324401f801a0f5c1f083e30762025c017868f0d621b440e48083000e1f243e387cd0ed21d5c37f87d3056a1124222839d012202643c484f700560b54140801f09a902660aa8519015900be04b800d00320f5c1f083e3018e1f243e38769005e1f542fe807b0932026436487c509ca0d7c3eb863f0fb605ec00a402f800e1f3439786ff0eae00bc51485750fb5027e21087a8812f003465c83d1001a0f5c1f083e30762001c04b800901c2027c35289e7018e1f243e687db05162eda04fc009000e1ac4041843d06be043c4f382b509de0e7420181c90f92040c3ed4097801a202c1f183e107ae003412c83b11746025c0e487c90f8e1da414582b5073a02cc34786d105a20b543a7809f0b960aea059c28b0d8a1a944a184a906f228a408a87da812f0f5c1f083b10d621ad436286911152031c3e487c705160ad43a782d10b9612b2020c0730ef5006600c8a28804b00944cf8766803b092c00e804d009205343aa82c704da292a00eca3d0495006600e80db0032003404d83d707c20f8c1d8800701661ac435286eb012e152405f881b0e82073c02040bf87ae003400c80db01661ac4375800707620f8c1f0809b003a025c2a4863f0d4a02fc408881501f21fe205fc6eb0d4a1b1405f89670cc902fe31f80e5105a02fc3fd40e58a9218fc072884d05fe03e62068aff03fe2e4430440e596ce07fc07240978d621a9435a887510a22074418877d08ca10343cd8379051621ac5b3850303fe025c40340c783920032020c6050e2e1d84427882f0ef6010408082150c1102ce1d883d707c6007406d80190136001c07c80b30efa1dec3ba877108ca10343b284ff0c7e01643b68779017f07fc5b340b3801a026c62a80f907620f5c059801d01b6181400c85c9001a0f840038549108a031c23285e301f6231c332810501be0ab44e787cd0f1202fc3e2840d012e1bc43044105925e32e402c840d04b503ee1d883d707c60f4405980db000e13ac28180fb0c5a10f41cd898b08061f243e88103881a016207dc5eb08ca006406d85c9001a16ec2dc887912f6015e082826304ce086c02b40f9801a0f844f3401d81b6006400680b301360f5c1f083e30762001c26780f9003a020c21e862d0b12043c08186d101f5043e40e877d15d61f52081c6db0d4a152429881c9039e05c43e687c70ed21d5c37f87c90203103428d40f98d6a22a407c80fb965e279a07cc6b511521ac437586a50e8a1d8c38d8851103a20c43be840d056a13cc214851b042a155c30440db801a28e405980f901b600642e4809b07a20f5c1f083e30bee033c3158589087a11ec3078545193628a421c89f1176a27a207cc0db01c3202c00640df88ca08ac0fd40db818e034e2fb80cd9472003200cc019014d005e429840d0c0a207c43f801710da0a2c02c8379125e1a9c23286ef047a1822053c259001901661458c98805f103435286eb039e146c10a85530c11006600680b301360f841f183d7000e002400c802f110621d4428881d10621df42068059038a1ee444a8b830f36201c12787d480b321ac0148bb0805f0064006802f101500662d288eb003218b428485e308fe0162017c0b307a20f5c1f083e308ee0ec401780a6815b1e240e289850f49029e0068a29039222543c4402f8012003400380a7039200243ed87c70ed21d5c39787cd0f9213dc206802f0d4a0de414585ef0a221f42053c00d000e07ac5be8155099e0214072821103921f1c3b487570dfe1cbc3e687c909ee00ac017840d014e1a9437583790c1207440e780ac818f26fc272862a817300341e8884107ae209c003883907c2204c1d88477081a02e4014894705160de435486a7114e1bbc4b386091086084c01387ae817300341e88b67038a1ebc01381ff132e210a059c3d1180102be34d8050807f00a43e887d5015e05a401f8509118e025201fc7d3007e13bc27887c70f120f6c46b403f807e253c3c4403f8fa61f3c47987c7007e1ac405980070f9a1b043e5804f145100fe3e787d311e61f1c39786ff0eae1b143388b61095a23942a789750c66048414187a50fba013c00380f1007e1f3405c840907d902ce31987dc815f1f443ea80a300521f1405980c7015e1e243e287690e5e1d5c2e4847700721f4c31a87dd000e23cc3e687c7019a1f2c01786c50dd612b44ba82830e5e1d5c302803f017e07443048411002500be015802e819b0f5c2f688f30072238c22e86df1816) (q (ReplayFast.packedGroup 6 0xaea021c043092e114451987a309c620941568143078a13fc015834d05ae233c4c6407d868a00c44428011052d018601682f2808f231c1984031868a1634326400f810e00c4007803784020032007c00f0b1232b44db80110a1a011c0648ad7006e14d440b4037801e162465689b7008e032456b85f7001a1434281850f0022002c514899900c2263c1b58037010201f40e485d30f121f443e7814b0f91020640188090f1a201c400876d04761fea03ec8530c86212a030c3a309b617a2026c5f70022002c09140478a1a140c287800f0b1232b406785f7030e26dc008846d008e225c0268344808f17dc008800b00c2011a026ccad0022162400785f7030e26dc236850d0a06143c005804d00fa01860308273097501f6007800b031a32b4008850f0a060f74026807d0ba61e243e8814b0c861f2450e87c480fb140c4f08cad0a1e00441ee804d025a053c2a380110296070c3d68a1d036901360078cad0b12033c2fb8187136e143c281801108da28a4023c04d0bee00440b788db097628343098611010207fc0c5804680ef20941a687a306c20f2c03b87c1134e190c365880f0d2629543c280ff00560f1453f4077879623ec062400f801e02240188076801f003c03bc87f110618f4318885f00222212007c0cd001e029c31e80110097290c006400f801e00c62c68344801f01dc281804b010a143c01887a3188a2164412834100fa1b2c32a808f106e003c206837907020f0c035878504122aca047c7dd07ae23ec323407d9116269c4b38a75180a20da03bc34500ee2704047807d04ad023e43e801101a102161a28085010f315400640858a1a01dc4e0858b10fa01f6008863d0e8501de43d88890b16220a034c503145d018e34582fa80ab087c01a81e080a30ef45b5403b853e145c1ed82f505e20ccc01d402f818e1f12010c9bd044a26f409b81e7137a04dc21a88f10716132c097807c803f2f6446e82a5072100660088c5a802f2884006401181b2005c2898011002e17b428b88cd00b6006404d85fd00f6126429186c909ca04ea00cc011002e17b428b88cd00b6006422e802f115604d200cc017002223344228011002e17b428b88cd00b600643fc87fd04ca1db415a86d70c96273c3e24019801a004400b85ed0a32145c466805b039201dc00c85750109006600b8af90023005c51488fb003e009c0318011003e16ec2728a29027a006400b88fb0b72009c09d80d30c55007e51480170be2080c2f684eb11f6006401080110b12007c29380090b5a167c2e884e5091610140068c9500520144063803e80a314ec10886090dde1b1c25689e90516199200cc023001a279400680170be20144008801909ca16dc2dd85ad0c3e11842318021027a2d2c0318a3901c60aac0b78055010e184c4cd806916a209ea043cabf02ce10ba034c2cf05dd014600b85128033005c289801100d206ac0288019145101a631585f700a32c5c025c00d00c628e2010c011002e11742f880510042012c15e8353016e0c5c1d380a9023a07a2010c05108ba23a400b80210b22238408e817880430144474850d002e004401085f108ba01a443c841d0bca2ef41728493015225bc0f44069915603cc04d4051802e0044474802108ba01442dd85b9075a11a443c4051802e004447480210be2108c293402188ba16b42d585d110f2124c07480e70b2227da008c017145223ec09e802100221174316862715da2ef401786df0b22009c47c4011804228a400b85f1040617b4275813d11f6007c06387890f8a00443ed80690f92014401f80778c7e1f5a028c01f018e005c51480110fb61f2c09e876900421f1c1de85f104061e24015872f0dfe17b4275800d08ee0c242fe85270fa6189c2e482b5087a0e6436a81d1039e1ac435a86c50d2225d44b982d70b260cb434e805080d31f2c3b487c7077a001c3e6828b081a0d6402c86a90faa1a4418482190fa5004600b8a29018e1f2c09e876900421f1c1de85f10406003400f85f700120aac07181410a8a00443e440219452005c47d8b1700c6008406780cc8043005c51488fb0bda13ac58b850d027a01a4031807709ca065421e800d000e188c06387d30f9a1d5c37f87d70f8a1da43e587db01c605043e487d5076e162c36a81d1039e008407e808f012602ec35c4077936e3252034c01708ba05e43168aed177a164417280f303d1018e4c0800c805f18b4291813a803f32e40064019802e23ec2fb84bb0556002409e84e5136e04ec1ad8b150ada170200bc00d010e32e41e883d7001a007c1848a2908ca021c00b85f70cca0aac2a2802707c20ec404b8c01002324bc00381c90f8e1f343ab872f0fae1e2414584a90056259436586cd00e201b432a86930cae0de44b98405081600445bc8b650b35005e00683d70cca007c00c80170482139412188791206178c2dc8a2903fe021c184802716c602641f08465125e0f441eb83e3076200bc03581e303ca083c12a8c11023e2dfc1a884e909220ab4202819b0c121bbc04b86c70d66097c40c89cf0fa100be00f8a29004e0f842328087125e0c241eb83b1000e0fcc16e86a9114e00bc04383d70762007c18483e11452119400383f305ba1a9c37786a9114e1a8c48e8019002e0904272824310f2240c2f185b903fe009c5b18099125e103404b8609041e078408f8b7f04be) (ReplayFast.packedGroup 6 0x14040840d0c0a0cc43fc8239100a0a4c22382b504fe2282024c047002e003c0088cad07a22b8c02d8330808f005c0078011195a18c4023851118d9011e00b804300f60dd402580050102103424c800f002232b42f684c507620f8c1e8827f06f21a8c48e800d197a071402840438096005c0078011195a18d42818035003a16f201ac00f002232b40138046802f14b40078011195a18c4025860506ea11dc0248017027a00cc47d8ae3118e0ec42758025004e127c3bf881f10da013401a88d105160204044844706f2228435186a9055e0acc331869107d6296c18680af05f50096007803311f604f40258477004a20643bc88690f2e251c03787d0804b0dd405a8081081a003c0198011118e012c27588fb076207fc09e8cad08ee015c384876f10361e3c4a280430d861b2c012865500f9010e206860514fa0a3401286a305ba0de4035806d00e2010c0888722804b111c460891d0cc61abc0a382b9089e0fac15b802480af0dd405a8081081a003c57188fb076204f4025828b06f21a8c48e8057002232b441f80c30105015e0078ae3002232b430d8c008067003c09e8011195a18d4318804b0c0a0dd423b83310ff21c1c401878d0eda0184013828b09fa00ac05a88050182252c30385590d1e0b640eb87c500661a7a024c00f002232b431a804b06ea00f4024849f0a1e045c07688ef0bda0cc43d483d10b3a295c03a82ad034a121460b8aa50109012601e800f002232b431a8049040e16f2024c03d001e0044656863500961814024813f0a3e1fe440188050bea186c1e88238809300f40078011195a18c401187ba807b003c0088cad0c62012c3028203112a11942f8881f10da1cd41e8861b0a0900d605a88ef15ce07fc02481e1006a041c4aa842700790126300821b1822087405e83010bd2019c4c3804918d2015a030c76d07861fe200ec4970a0623a400e404b801e2c5c302800f00220f8400b867b00c1003e0078a2900d21474463804b0b320032034ca2906ea023c034805b0a222e1a034c0691452225400380790052031c0484079811e01a45148895000e0dd42fe835f0b3e18a407b8181013a27e404584a7094a063c03c82530a4502761af833b0bfa167c31485390a7a0cd4253817f179d023e034800d013a110c047409d945201a40068895000e027401481c9012102765148b830139003e007804a81431eac039876e800b02d424b800480d3012c3198cac809f07543044005800a029c18a8068805f00bc055804e80cf329424f8162809f03340048344805f0334027800d005e019c0508a2881631f543b487c716b61f4a00ec8ed0a0606cc00e40a1997207fc47d800911da0154243810711e20ea2033c9c9001a00242558a29180a23ec46381ff076213ac0e4806712521f243e385d3023e01ac05040ad8b6a0032055c01101b9013e066804f07c2144a027c011195a0024458800c803f0f2c027801f0bd902a61ed8ad8814f0014300816c81430a2c46c8a68813b0034047c1c9012500662fb8011059a006404785f9001207fc10f80550e920354113409b968a026c4e94087856a141a031c26b061e018c043409b886612c202fc29f05e20bd41998277158629da00fc3211552007a012c02505f5006650e8018806f00dc1e5836100be32a4528403782a20024531803b006e00b200cc0190cfe062c4de409988da21e41e3862a806f00dc01d40258ce6009204bc32f06520b5a043c30f051d01be27b806e80a31ebc3d8876700a21eaa03bc1c30f5e1ec43b387ab0f0e106422384f7168d01be15a83bd037101363ce86310f4100c604380770061010e0438077050900ce04381ca8003021c0004025810e01dc44c401380ee021c22382b50f12049437f80250ed200ac1de804d0086006c357806f05120a0c0e386c30066004a049c7cf0f8a190c32087d700121f6a048c7cd0fa21f3c3c4814b0f8d023e0038272811b087c2fb875d044d0226429840d1065021e3a580c70e5d02160e187cb0ed21f243e68073076e111c0464081818e1f3203ec415142901de3ab81c90eb5019e10f85d680cb2c3404e86e902bd00960e980250f1207bc3b240618a4a221c29b81ff030a006410f805503c214a40248c18806715642ad8033038e044c000404f879623f4027805e803f0d841e58c0b075603d400f404d856a1a0c34088a900a60282021c4f713b629ea01ec601194a17a201bc517053e239c05883cc8063024c0488660803307fc10f826104d203a458f810c8017002c0088042801f18f41a2400b801e162400580190cb226dc2fb8065019d0066093800f801e1222005c00f14a2006401b800b00ce08240078a6700c2081c0ff83450062162401e804d0f7e003431e8a1a8033002c03381ff00620062033c00f0bdd01860078a510b12003c01b800b092e138c2f781ff0265002e007800b0bdd010e0188cac8017010c008800b0cb1010e292800b897201f40f58037068a00c4007858911d201840058203009a203c3c281b1104a010c4a0834100ee00f2026c5ed0bee26dc0678187120a0e84033400b801e00dc474800b0b1202042f685f7136e033c1e581a7120a057c02684bd0b7d02062c4800f006200dc25c806111d201f40f583450f82203c3c281b1008602041a0406191d221dc4808061015502062a3882509f20f14528883700e6))) (q (ReplayFast.packedGroup 5 0x1f3c00c80170b9200a431b87db0fba17dc121862b01d628a40ff80548033005c01187d7002a00a43ed802f004e25443e786370fba17dc04c85b912061f0c19f8a3300321cf2014c6310c7a1f7400887ce804f005401187d70fb600bc59d87cf004b18dc3ee4023801214243ed80050f9200e4001803f003b127c3e780930c6601943ee4003800628a200bc01d002e23bc049401d805e005c00287c907ae03ba00bc017003a1f3c017801107ae04ac302896a803b005400e87db129e18f43eb401d802e054423b80f1002a005c0a887cb00121f5c0058207145602a40584017802a1f240058769000a00bc3e783c1016a130c3ed80090fa6081c47685f10bde1f4429080170f8e0f9c4a584430ba5005e29087c70a3e1f5c28c87d10fa61f74007827502a21f2a005c0a3001500563e28093005e004448c400b8f9200143ed802f00121f3c3eb84b900161f442f885ef07620f941ea84eb0f8e03c43e58a9b0fa6055c3c4863701261f744a8808d09862b6c3d2400f8fba1f24002800d8fb600243eb802f0c6e1f3a005c4b915321f1c3e480050fb6002401785f10bde2d9c415801507aa13ac3e9800b01e228643e54005801a003c0088cad0c6a005c0028033015900160078011195a18d4025800d0ff2005c401828b000a0cc4014860506ea011401e810901821ea41bd86a90d4e229c377804f0969003600b800f002232b4318804b001a00f400e400d8046003c28983e3076200d40028017002232b4318804b08ee0034040840d004e07fc46384eb004a010402c886d0f2e1de43e8883d12da01bc43440418ede207c3c789450f8e25b42238b0110360e2435a4025802e00140078011195a18c443f896d0049009e3d587b50f721e1c27e8058801b0dd400680b51452009c12c403592de003a00ec13f0689005e0078011195a18c400b83d100b617c419881ff18d9005e0078011195a18d400b833100b60f8c3b6860500961fe400288070472007401385bc803b0ed41ba80b5100a020406082b5010e111c48f84f700e6027c3c64017800a003c0088cad00960dd44768017016a020400e805b17060ec41f18a1f088e020c35886b50d4a22a457f80a1008600d402087b6806b0ad401a40438f7201cc3be403592f213dc03b8788803b003c00888b4802f012c0078503006a0072002c00f002232b4318804b0c0a0dd42968017000a02042068043008e04f421080490ee601445c1877f103e1c7c39a804d053623440158c4f088e2dac357891f11421ac435a868d00da0a1c140867111520fac214809705f60006000869880a3012c0078047027a01243b98017002232b431a804306ea) (q (ReplayFast.packedGroup 4 0xac00c86b10d6a051401f86c50ce21a44296897507d60fb44b9834905f6017400040138a260052004c015000a00241ed8512801300243eb800d0fba00443e780070f9a003c00280030fa6005c3c4800b0ed21f1c293815d14a21f2a006c00d002a007400187d3001e18140d48b170f8e00141eb8477007e1f4431880170f1213c40058c050f4a0e543e6801f00261f2a00fc01f0135007631987ce801f025400e87dd001e1f6c00280150c6630143e7401d800a000c0058017005a004400e87c70a2e0f6c14f88f300be2984548831d1689007600787db00221f3c00387cd081212ac002837500061f4c00b878900161da437f802b09ee0f1400c85110bde29440f587cb01e20ad436086b10d6a19c434883eb06922a2403184f700560ad41e286c10d6a1a4416b83490d72197c454801b00a6051417c803108f2029200cc0190fb5003e00280030fa6002c00b802d0f121da43028009005e1f5c3e7801d0f8e003c00385f70f9a05743e5809b004200da00ec605005e002401d83db053e0084065838c801f181401787cf001200943eb4005801e000c00b87c9000a1f6c00e87c5001201fc514401d8f9200143ed80090fae00bc63a4003800600bc00287c90072006601487d6800700643eb80090a121f6c002801d0f92000c01f4019802a) (ReplayFast.packedGroup 1 0x37180c70dfe002c3b480170f12000c3e98005001e1f44278800d0fba001c00887cd0f9e00243ed840900260ec41e583db0f9603c43e386c10036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866955 : (runProg 6 (evenMask 217) (s1866955,get4 s1866955 0) p1866955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  intro h25 h60 h64 h91 h93 h122 h123
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u89 := (R u25 Z1216 25)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u25 Z2918 25) 57)
  have u59 := (R u57 (R u25 Z2922 25) 57)
  have u61 := (R u57 (R u25 Z2925 25) 57)
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866955 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4094,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1415,Z2327,(R u121 Z3148 121)⟩,⟨⟨Z460,(R Z4159 u60 60),Z460,Z460⟩,Z1695,Z2468,Z3564⟩,⟨Z758,Z1886,Z2674,(R Z3910 u91 91)⟩,⟨(R u70 Z1089 70),(R (R Z2142 u41 41) u58 58),Z2802,(R Z4029 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4110 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1522,Z2361,Z3252⟩,⟨Z548,Z1736,(R u121 Z2528 121),Z3696⟩,⟨Z849,(R u70 Z1949 70),Z2693,Z3932⟩,⟨(R u71 Z1148 71),Z2201,Z2835,Z4046⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4127,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1569,Z2385,(R u64 Z3280 64)⟩,⟨Z610,Z1780,Z2580,Z3763⟩,⟨Z897,(R u71 Z2003 71),Z2751,Z3967⟩,⟨Z1214,Z2236,Z2855,Z4062⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4143,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1635 u128 128),Z2416,Z3384⟩,⟨(R u7 Z703 7),Z1829,(R Z2641 u123 123),Z3830⟩,⟨Z988,(R u121 Z2093 121),Z2782,Z4003⟩,⟨(R (R Z1317 u89 89) u122 122),Z2266,(R Z2911 u128 128),(R Z4078 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4098,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1420,Z2332,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z469,Z4163,Z469,Z469⟩,Z1705,Z2479,Z3620⟩,⟨Z784,(R Z1900 u69 69),Z2678,Z3915⟩,⟨(R u70 Z1097 70),Z2158,Z2806,(R Z4033 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4114,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1528 u93 93),Z2366,(R (R Z3259 u123 123) u128 128)⟩,⟨Z559,Z1744,Z2537,Z3712⟩,⟨Z873,(R u7 Z1962 7),Z2698,Z3944⟩,⟨(R u71 Z1155 71),(R Z2219 u123 123),Z2839,Z4050⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4131,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1583 u91 91) u93 93),Z2395,Z3320⟩,⟨(R u70 Z661 70),Z1794,(R Z2591 u122 122),Z3780⟩,⟨Z907,Z2016,Z2755,Z3972⟩,⟨(R u57 (R u25 Z1229 25) 57),Z2251,Z2859,(R Z4066 u91 91)⟩⟩,⟨⟨⟨(R Z417 u89 89),Z4147,(R Z417 u89 89),(R Z417 u89 89)⟩,(R Z1639 u128 128),Z2421,Z3433⟩,⟨(R u71 Z720 71),Z1836,(R Z2646 u123 123),Z3868⟩,⟨Z1000,(R u121 Z2102 121),Z2786,(R Z4017 u91 91)⟩,⟨(R Z1347 u59 59),Z2274,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z4082 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4102,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1485,Z2339,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z478,Z4167,Z478,Z478⟩,Z1721,(R Z2485 u128 128),Z3656⟩,⟨Z792,(R u6 Z1918 6),Z2684,Z3922⟩,⟨(R u70 Z1103 70),(R Z2167 u122 122),Z2812,Z4038⟩⟩,⟨⟨⟨Z190,Z4118,Z190,Z190⟩,(R Z1532 u93 93),Z2371,(R u64 Z3266 64)⟩,⟨Z567,Z1749,(R Z2564 u49 49),Z3718⟩,⟨Z880,(R u71 Z1988 71),(R (R Z2722 u49 49) u61 61),(R Z3950 u91 91)⟩,⟨Z1196,Z2223,Z2844,Z4054⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4135,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u64 Z1607 64),Z2404,Z3333⟩,⟨(R u70 Z670 70),Z1820,(R (R Z2615 u49 49) u59 59),Z3786⟩,⟨(R Z949 u91 91),Z2039,Z2761,Z3978⟩,⟨(R u57 (R u25 Z1235 25) 57),Z2255,Z2891,(R Z4070 u91 91)⟩⟩,⟨⟨⟨Z434,Z4151,Z434,Z434⟩,(R u65 Z1676 65),Z2427,Z3439⟩,⟨(R u71 Z727 71),Z1849,Z2651,Z3877⟩,⟨Z1013,(R u121 Z2109 121),Z2791,Z4021⟩,⟨Z1380,Z2304,(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z4086 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4106,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1500,Z2357,Z3211⟩,⟨(R Z521 u91 91),Z1727,(R u121 Z2519 121),Z3665⟩,⟨(R u65 Z828 65),(R u70 Z1941 70),Z2688,Z3928⟩,⟨(R u71 Z1139 71),(R (R Z2191 u41 41) u59 59),Z2823,Z4042⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4123,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1538,Z2380,(R u64 Z3273 64)⟩,⟨Z590,Z1763,Z2571,Z3724⟩,⟨Z892,(R u71 Z1997 71),Z2747,Z3958⟩,⟨Z1207,Z2228,Z2849,Z4058⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4139,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1619,Z2412,Z3341⟩,⟨(R u70 Z677 70),Z1825,Z2621,Z3792⟩,⟨Z976,Z2054,Z2770,(R Z3986 u91 91)⟩,⟨Z1306,Z2262,(R Z2906 u128 128),(R (R Z4074 u60 60) u91 91)⟩⟩,⟨⟨⟨Z453,(R Z4155 u60 60),Z453,Z453⟩,(R u65 Z1684 65),(R u64 Z2455 64),Z3510⟩,⟨Z735,Z1869,Z2659,Z3904⟩,⟨(R (R Z1051 u69 69) u93 93),(R (R Z2138 u41 41) u58 58),Z2796,Z4025⟩,⟨Z1392,Z2323,(R u121 Z3136 121),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4095,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1416,Z2328,(R Z3155 u93 93)⟩,⟨⟨Z463,Z4160,Z463,Z463⟩,Z1696,Z2470,Z3568⟩,⟨Z769,Z1889,Z2675,(R Z3911 u93 93)⟩,⟨(R u70 Z1091 70),Z2150,Z2803,Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4111,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1523,Z2362,Z3253⟩,⟨Z551,Z1741,(R u121 Z2529 121),Z3707⟩,⟨Z858,(R u70 Z1950 70),Z2694,(R Z3934 u60 60)⟩,⟨(R u71 Z1150 71),Z2207,Z2836,Z4047⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4128,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1570,Z2388,(R u64 Z3284 64)⟩,⟨Z619,Z1784,Z2583,Z3775⟩,⟨Z898,(R u71 Z2004 71),Z2752,Z3968⟩,⟨(R u57 (R u25 Z1220 25) 57),Z2238,Z2856,(R (R Z4063 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z403 65),(R Z4144 u60 60),(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1636 u128 128),Z2418,Z3386⟩,⟨Z709,Z1830,(R Z2642 u123 123),Z3854⟩,⟨Z992,(R u121 Z2096 121),Z2783,Z4005⟩,⟨(R (R Z1318 u89 89) u122 122),Z2268,(R u121 Z2939 121),(R Z4079 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4099 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1421,Z2334,Z3193⟩,⟨⟨Z471,Z4164,Z471,Z471⟩,Z1707,(R Z2482 u128 128),Z3632⟩,⟨Z786,(R Z1901 u69 69),Z2679,Z3916⟩,⟨(R u70 Z1099 70),Z2161,Z2807,(R Z4034 u93 93)⟩⟩,⟨⟨⟨Z161,Z4115,Z161,Z161⟩,(R Z1529 u93 93),Z2367,(R (R Z3260 u123 123) u128 128)⟩,⟨Z561,Z1745,Z2541,Z3713⟩,⟨Z875,(R u7 Z1965 7),Z2699,Z3946⟩,⟨(R u71 Z1156 71),(R Z2220 u123 123),Z2840,Z4051⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4132,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1586 u91 91) u93 93),Z2396,Z3321⟩,⟨(R u70 Z664 70),Z1795,(R Z2592 u122 122),Z3782⟩,⟨Z928,Z2023,Z2758,(R Z3973 u60 60)⟩,⟨(R u57 (R u25 Z1231 25) 57),Z2252,Z2862,(R Z4067 u91 91)⟩⟩,⟨⟨⟨Z421,Z4148,Z421,Z421⟩,(R u1 Z1647 1),Z2422,Z3434⟩,⟨(R u71 Z721 71),Z1837,Z2647,Z3874⟩,⟨Z1001,(R u121 Z2104 121),Z2787,(R Z4018 u93 93)⟩,⟨Z1375,(R (R Z2297 u41 41) u61 61),Z3098,(R Z4083 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4103,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1488,Z2341,(R (R Z3207 u122 122) u128 128)⟩,⟨Z481,Z1722,(R Z2486 u128 128),Z3658⟩,⟨(R u25 (R u1 Z806 1) 25),(R u70 Z1935 70),Z2685,Z3924⟩,⟨Z1105,(R Z2168 u122 122),Z2813,Z4039⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4119,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1534,Z2372,(R u64 Z3267 64)⟩,⟨Z577,Z1751,(R (R Z2565 u49 49) u58 58),Z3719⟩,⟨Z882,(R u71 Z1991 71),Z2729,(R Z3951 u93 93)⟩,⟨Z1198,Z2224,Z2845,Z4055⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4136,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1614,Z2409,Z3335⟩,⟨(R u70 Z673 70),Z1822,(R (R Z2616 u49 49) u59 59),Z3787⟩,⟨(R Z950 u91 91),Z2042,Z2762,Z3980⟩,⟨Z1269,Z2257,Z2897,(R Z4071 u91 91)⟩⟩,⟨⟨⟨Z437,Z4152,Z437,Z437⟩,(R u65 Z1679 65),Z2430,Z3467⟩,⟨(R u71 Z729 71),Z1850,Z2653,Z3880⟩,⟨Z1034,Z2112,Z2792,Z4022⟩,⟨Z1381,Z2305,(R (R Z3102 u122 122) u123 123),(R (R Z4087 u60 60) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4107,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1518,Z2358,(R u64 Z3219 64)⟩,⟨(R Z524 u91 91),Z1730,(R u121 Z2522 121),Z3689⟩,⟨(R u65 Z830 65),(R u70 Z1944 70),Z2689,Z3929⟩,⟨(R u71 Z1142 71),(R (R Z2193 u41 41) u59 59),Z2824,Z4043⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4124,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1541,Z2381,(R u64 Z3274 64)⟩,⟨Z596,Z1775,Z2573,Z3733⟩,⟨Z894,(R u71 Z1999 71),Z2748,Z3960⟩,⟨Z1210,Z2230,Z2850,Z4059⟩⟩,⟨⟨⟨Z368,Z4140,Z368,Z368⟩,Z1624,Z2413,Z3372⟩,⟨(R u70 Z679 70),Z1826,Z2623,Z3803⟩,⟨Z977,Z2059,Z2771,(R Z3987 u93 93)⟩,⟨Z1307,Z2263,(R Z2907 u128 128),(R Z4075 u91 91)⟩⟩,⟨⟨⟨Z454,Z4156,Z454,Z454⟩,(R u65 Z1685 65),Z2462,Z3512⟩,⟨Z739,(R Z1875 u5 5),Z2660,Z3906⟩,⟨(R (R Z1054 u69 69) u93 93),(R Z2139 u41 41),Z2797,Z4026⟩,⟨Z1412,Z2324,(R u121 Z3137 121),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4096,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1417,Z2329,Z3158⟩,⟨⟨Z466,Z4161,Z466,Z466⟩,Z1701,Z2472,Z3579⟩,⟨Z775,Z1892,Z2676,(R Z3912 u93 93)⟩,⟨(R u70 Z1093 70),Z2154,Z2804,Z4031⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4112,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1525,Z2363,Z3257⟩,⟨Z552,Z1742,(R u121 Z2531 121),Z3708⟩,⟨Z860,(R u70 Z1951 70),Z2695,Z3936⟩,⟨(R u71 Z1152 71),Z2214,Z2837,(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4129 u60 60),(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1581 u91 91) u93 93),Z2393,Z3317⟩,⟨(R (R Z627 u69 69) u93 93),Z1786,(R Z2588 u122 122),Z3776⟩,⟨Z902,Z2005,Z2753,Z3969⟩,⟨(R u57 (R u25 Z1223 25) 57),Z2241,Z2857,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4145,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1637 u128 128),Z2419,Z3390⟩,⟨(R u71 Z714 71),Z1831,(R Z2644 u123 123),Z3861⟩,⟨Z994,(R u121 Z2098 121),Z2784,Z4015⟩,⟨(R (R Z1319 u89 89) u122 122),Z2269,(R u121 Z2940 121),(R Z4080 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4100,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1422 u91 91),Z2335,Z3204⟩,⟨⟨Z473,(R Z4165 u60 60),Z473,Z473⟩,Z1710,Z2483,Z3652⟩,⟨Z787,(R u6 Z1909 6),Z2681,Z3918⟩,⟨(R u70 Z1100 70),(R Z2164 u122 122),Z2808,Z4035⟩⟩,⟨⟨⟨Z188,Z4116,Z188,Z188⟩,(R Z1530 u93 93),Z2368,(R (R Z3262 u123 123) u128 128)⟩,⟨Z565,Z1746,(R (R Z2562 u49 49) u58 58),Z3715⟩,⟨Z876,(R u7 Z1968 7),Z2700,Z3948⟩,⟨Z1181,(R Z2221 u123 123),Z2841,Z4052⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4133,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1587,Z2398,Z3328⟩,⟨(R u70 Z667 70),Z1797,(R Z2593 u122 122),Z3783⟩,⟨Z937,Z2028,Z2759,(R Z3974 u60 60)⟩,⟨(R u57 (R u25 Z1232 25) 57),Z2253,Z2886,(R Z4068 u91 91)⟩⟩,⟨⟨⟨Z425,Z4149,Z425,Z425⟩,(R u65 Z1670 65),Z2424,Z3436⟩,⟨(R u71 Z723 71),Z1839,Z2648,Z3875⟩,⟨Z1002,(R u121 Z2106 121),Z2788,Z4019⟩,⟨Z1377,(R (R Z2299 u41 41) u61 61),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4084 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4104,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1490,Z2346,(R Z3209 u122 122)⟩,⟨Z484,Z1724,(R Z2487 u128 128),Z3661⟩,⟨(R u65 Z821 65),(R u70 Z1938 70),Z2686,Z3926⟩,⟨Z1110,(R Z2169 u122 122),Z2817,Z4040⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4121,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1535,Z2374,(R u64 Z3268 64)⟩,⟨Z578,Z1754,(R (R Z2566 u49 49) u58 58),Z3721⟩,⟨Z886,(R u71 Z1993 71),Z2738,(R Z3952 u93 93)⟩,⟨Z1200,Z2225,Z2846,Z4056⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4137 u60 60),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1616,Z2410,Z3337⟩,⟨(R u70 Z674 70),Z1823,(R (R Z2618 u49 49) u59 59),Z3789⟩,⟨Z951,Z2048,Z2764,Z3984⟩,⟨(R u25 Z1274 25),Z2259,Z2898,(R Z4072 u91 91)⟩⟩,⟨⟨⟨Z450,Z4153,Z450,Z450⟩,(R u65 Z1681 65),Z2433,Z3508⟩,⟨(R u71 Z730 71),Z1851,Z2654,Z3881⟩,⟨Z1037,Z2117,Z2793,Z4023⟩,⟨Z1383,Z2313,(R (R Z3103 u123 123) u128 128),(R Z4088 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4108,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1519,Z2359,(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z526 u91 91),Z1731,(R u121 Z2523 121),Z3690⟩,⟨(R Z840 u89 89),(R u70 Z1946 70),Z2690,Z3930⟩,⟨(R u71 Z1144 71),(R (R Z2194 u41 41) u59 59),Z2833,Z4044⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4125,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1547,Z2382,(R u64 Z3278 64)⟩,⟨Z599,Z1777,Z2574,Z3735⟩,⟨Z895,(R u71 Z2000 71),Z2749,Z3964⟩,⟨Z1212,Z2232,Z2853,(R Z4060 u60 60)⟩⟩,⟨⟨⟨(R u25 (R u1 Z385 1) 25),Z4141,(R u25 (R u1 Z385 1) 25),(R u25 (R u1 Z385 1) 25)⟩,Z1625,Z2414,Z3373⟩,⟨Z682,Z1827,Z2626,Z3805⟩,⟨Z979,Z2060,Z2780,(R Z3988 u93 93)⟩,⟨Z1309,Z2264,(R Z2909 u128 128),(R Z4076 u91 91)⟩⟩,⟨⟨⟨Z457,Z4157,Z457,Z457⟩,Z1687,Z2463,Z3514⟩,⟨Z745,Z1880,Z2663,Z3908⟩,⟨(R (R Z1056 u69 69) u93 93),(R (R Z2140 u41 41) u58 58),Z2800,Z4027⟩,⟨Z1413,Z2325,(R u121 Z3142 121),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4097,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1419,Z2330,(R u64 Z3172 64)⟩,⟨⟨Z468,(R Z4162 u60 60),Z468,Z468⟩,Z1704,Z2474,Z3610⟩,⟨Z781,Z1895,Z2677,Z3913⟩,⟨(R u70 Z1095 70),Z2156,Z2805,Z4032⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4113,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1526,Z2365,(R (R Z3258 u123 123) u128 128)⟩,⟨Z553,Z1743,(R u121 Z2532 121),Z3710⟩,⟨Z872,Z1952,Z2696,Z3938⟩,⟨(R u71 Z1153 71),(R Z2217 u123 123),Z2838,(R Z4049 u93 93)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4130,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1582 u91 91) u93 93),Z2394,Z3319⟩,⟨(R u6 Z651 6),Z1789,(R Z2589 u122 122),Z3778⟩,⟨Z905,Z2011,Z2754,Z3970⟩,⟨(R u57 (R u25 Z1226 25) 57),Z2250,Z2858,(R Z4065 u91 91)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4146,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1638 u128 128),Z2420,Z3432⟩,⟨(R u71 Z717 71),Z1833,(R Z2645 u123 123),Z3866⟩,⟨Z998,(R u121 Z2100 121),Z2785,Z4016⟩,⟨(R (R Z1320 u89 89) u122 122),Z2271,(R u121 Z2942 121),(R Z4081 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4101,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1481,Z2336,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z474,(R Z4166 u60 60),Z474,Z474⟩,Z1718,(R Z2484 u128 128),Z3653⟩,⟨Z791,(R u6 Z1912 6),Z2682,Z3920⟩,⟨(R u70 Z1102 70),(R Z2166 u122 122),Z2811,Z4036⟩⟩,⟨⟨⟨Z189,Z4117,Z189,Z189⟩,(R Z1531 u93 93),Z2369,(R Z3263 u123 123)⟩,⟨Z566,Z1748,(R (R Z2563 u49 49) u58 58),Z3716⟩,⟨Z878,(R u7 Z1971 7),(R (R Z2721 u49 49) u61 61),(R Z3949 u91 91)⟩,⟨Z1194,(R Z2222 u123 123),Z2843,Z4053⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4134,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1595,Z2401,Z3331⟩,⟨(R u70 Z668 70),Z1798,Z2594,Z3784⟩,⟨(R Z945 u91 91),Z2035,Z2760,Z3976⟩,⟨(R u57 (R u25 Z1234 25) 57),Z2254,Z2888,(R Z4069 u91 91)⟩⟩,⟨⟨⟨Z433,(R Z4150 u60 60),Z433,Z433⟩,(R u65 Z1673 65),Z2425,Z3437⟩,⟨(R u71 Z726 71),Z1847,Z2650,Z3876⟩,⟨Z1003,(R u121 Z2107 121),Z2790,Z4020⟩,⟨Z1378,Z2303,(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z4085 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4105,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1494,Z2356,(R (R Z3210 u122 122) u128 128)⟩,⟨Z513,Z1725,(R u121 Z2516 121),Z3663⟩,⟨(R u65 Z824 65),(R u70 Z1940 70),Z2687,Z3927⟩,⟨(R u7 Z1129 7),Z2170,Z2819,Z4041⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4122,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1537,Z2377,(R u64 Z3272 64)⟩,⟨Z579,Z1760,Z2570,Z3722⟩,⟨Z889,(R u71 Z1994 71),Z2742,Z3956⟩,⟨Z1204,Z2227,Z2847,Z4057⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4138,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1618,Z2411,Z3339⟩,⟨(R u70 Z676 70),Z1824,(R Z2619 u59 59),Z3791⟩,⟨Z975,Z2051,Z2768,(R Z3985 u91 91)⟩,⟨(R Z1295 u58 58),Z2261,Z2904,(R Z4073 u91 91)⟩⟩,⟨⟨⟨Z451,Z4154,Z451,Z451⟩,(R u65 Z1682 65),Z2435,Z3509⟩,⟨(R u71 Z732 71),Z1852,Z2657,Z3883⟩,⟨Z1043,Z2135,Z2794,Z4024⟩,⟨Z1389,Z2320,(R u121 Z3132 121),(R Z4089 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4109,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1520,Z2360,Z3251⟩,⟨Z529,Z1733,(R u121 Z2525 121),Z3691⟩,⟨Z845,(R u70 Z1947 70),Z2691,Z3931⟩,⟨(R u71 Z1146 71),(R Z2195 u59 59),Z2834,(R Z4045 u60 60)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4126,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1558,Z2383,(R u64 Z3279 64)⟩,⟨Z607,Z1778,Z2579,Z3754⟩,⟨Z896,(R u71 Z2002 71),Z2750,Z3966⟩,⟨Z1213,Z2234,Z2854,Z4061⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4142,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1630,Z2415,Z3375⟩,⟨(R u7 Z694 7),Z1828,Z2639,Z3823⟩,⟨Z982,Z2061,Z2781,Z4000⟩,⟨(R Z1316 u89 89),Z2265,(R Z2910 u128 128),(R Z4077 u93 93)⟩⟩,⟨⟨⟨Z459,Z4158,Z459,Z459⟩,Z1693,Z2466,Z3515⟩,⟨Z751,Z1883,Z2666,(R Z3909 u91 91)⟩,⟨(R u70 Z1086 70),(R (R Z2141 u41 41) u58 58),Z2801,Z4028⟩,⟨Z1414,Z2326,(R u121 Z3143 121),Z4093⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866955 ok1866955)
