import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1850364 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15235342531) (lf 8121147495) (lf 9518817198302440767492)) (node (lf 810733705035423876) (lf 12544200349672429731860) (lf 3162411) (lf 810733705035423876)) (node (lf 1368103) (lf 1859683) (lf 3219847) (lf 1368103)) (node (lf 1507494) (lf 128108608659657) (lf 11274977320) (lf 1507494))) (node (node (lf 1220741) (lf 56630687948871) (lf 8389615723) (lf 1220741)) (node (lf 119309428007063) (lf 48934106603545) (lf 3162443) (lf 119309428007063)) (node (lf 128104984289447) (lf 13134568226422340206660) (lf 13422862408) (lf 128104984289447)) (node (lf 12416622745) (lf 132506789159081) (lf 1835092) (lf 12416622745))) (node (node (lf 1417349) (lf 120410282221763) (lf 70926621089857) (lf 1417349)) (node (lf 12684861589) (lf 1117015867454570696) (lf 3342685) (lf 12684861589)) (node (lf 1433647) (lf 13208337187768711561254) (lf 12080701492) (lf 1433647)) (node (lf 1540266) (lf 139104396091621) (lf 136354877866086) (lf 1540266))) (node (node (lf 10134659219) (lf 62127843418185) (lf 3178765) (lf 10134659219)) (node (lf 11476983971) (lf 12839492372788972978204) (lf 3408241) (lf 11476983971)) (node (lf 8855301943827497320592) (lf 62129454243913) (lf 12886089792) (lf 8855301943827497320592)) (node (lf 16980091037) (lf 111225898279994892218925104) (lf 16980091037) (lf 16980091037)))) (node (node (node (lf 1204359) (lf 55531042054213) (lf 13872528070710259417176) (lf 1204359)) (node (lf 10268893331) (lf 1761367) (lf 3424565) (lf 10268893331)) (node (lf 96218610196643) (lf 7181492323) (lf 3441021) (lf 96218610196643)) (node (lf 35737953542185) (lf 132506789404841) (lf 15033860148) (lf 35737953542185))) (node (node (lf 319495) (lf 44535120453701) (lf 68726792364093) (lf 319495)) (node (lf 7969822190145161576584) (lf 48933972287513) (lf 3391829) (lf 7969822190145161576584)) (node (lf 8560118005452542083208) (lf 130307766132963) (lf 1835013) (lf 8560118005452542083208)) (node (lf 16711688377) (lf 13355992207901063921706) (lf 16107044948) (lf 16711688377))) (node (node (lf 9961593105864873607174) (lf 6241755211) (lf 3219847) (lf 9961593105864873607174)) (node (lf 1302683) (lf 1794139) (lf 3424613) (lf 1302683)) (node (lf 4228243495) (lf 128108608643271) (lf 14362402902) (lf 4228243495)) (node (lf 1548349) (lf 1080994217999302828) (lf 1548349) (lf 1548349))) (node (node (lf 14161240211) (lf 1728595) (lf 3326221) (lf 14161240211)) (node (lf 1351717) (lf 1008927827197264028) (lf 3391859) (lf 1351717)) (node (lf 11363464596172608782372) (lf 66528037642341) (lf 14630920282) (lf 11363464596172608782372)) (node (lf 96718788228421268288241696) (lf 1085497268139327664) (lf 96718788228421268288241696) (lf 96718788228421268288241696)))) (node (node (node (lf 1597587) (lf 918844288368394372) (lf 113643749955258445145505848) (lf 1597587)) (node (lf 7895918115861830975622) (lf 103367511405016791359471638) (lf 3277117) (lf 7895918115861830975622)) (node (lf 15503532199) (lf 15369789635) (lf 1106053) (lf 15503532199)) (node (lf 66524279119913) (lf 136905372803301) (lf 15033958464) (lf 66524279119913))) (node (node (lf 40134926082057) (lf 99135754527527676485861384) (lf 14020088513050138345532) (lf 40134926082057)) (node (lf 14698111123) (lf 123709622509721) (lf 3539285) (lf 14698111123)) (node (lf 95669055742114) (lf 1062977070778040516) (lf 1089642) (lf 95669055742114)) (node (lf 136902151184565) (lf 68727060930667) (lf 15034171482) (lf 136902151184565))) (node (node (lf 95668115996806) (lf 7315497029) (lf 3449251) (lf 95668115996806)) (node (lf 123708011454617) (lf 14698569883) (lf 3359079) (lf 123708011454617)) (node (lf 1433767) (lf 127008828350631) (lf 15436144742) (lf 1433767)) (node (lf 68723570810925) (lf 1974447) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 46731190509587) (lf 5704933395) (lf 3424537) (lf 46731190509587)) (node (lf 55528357437477) (lf 1843359) (lf 3375481) (lf 55528357437477)) (node (lf 103916265447589) (lf 66527500738601) (lf 15436226662) (lf 103916265447589)) (node (lf 869298094524989600) (lf 1007699) (lf 869298094524989600) (lf 869298094524989600)))) (node (node (node (lf 73733) (lf 56629748359235) (lf 16712007864) (lf 73733)) (node (lf 84628054252200188107210772) (lf 972895731106496662) (lf 3178821) (lf 84628054252200188107210772)) (node (lf 1384489) (lf 1035953273856082082) (lf 10201636888) (lf 1384489)) (node (lf 66524816023577) (lf 136904835899561) (lf 15034024008) (lf 66524816023577))) (node (node (lf 1286289) (lf 8560262142083443769480) (lf 139104060407996) (lf 1286289)) (node (lf 4093878293) (lf 136904298930377) (lf 3473751) (lf 4093878293)) (node (lf 11611234469) (lf 1062977070777794724) (lf 1187847) (lf 11611234469)) (node (lf 136902151184553) (lf 59930565189709) (lf 16107962480) (lf 136902151184553))) (node (node (lf 1319057) (lf 8707854109071898132676) (lf 3383707) (lf 1319057)) (node (lf 2617548835) (lf 68725718605909) (lf 3359083) (lf 2617548835)) (node (lf 62125695672361) (lf 66527500755045) (lf 16912539772) (lf 62125695672361)) (node (lf 16980123837) (lf 13577380161132188991568) (lf 16980123837) (lf 16980123837))) (node (node (lf 46732801155093) (lf 14698569875) (lf 3211559) (lf 46732801155093)) (node (lf 125906229469349) (lf 123159933796510) (lf 3473785) (lf 125906229469349)) (node (lf 103366442524836) (lf 62129453998121) (lf 16912621692) (lf 103366442524836)) (node (lf 5033746499) (lf 679987) (lf 5033746499) (lf 5033746499))))) (node (node (node (node (lf 1204357) (lf 1613893) (lf 8121147479) (lf 1204357)) (node (lf 1237015) (lf 12544182333624451366932) (lf 3195179) (lf 1237015)) (node (lf 56627600613411) (lf 6913040483) (lf 3375485) (lf 56627600613411)) (node (lf 1507478) (lf 128108608659625) (lf 15033761832) (lf 1507478))) (node (node (lf 1351813) (lf 127008023060679) (lf 8389615707) (lf 1351813)) (node (lf 6789122479188201341064) (lf 66526426882121) (lf 3244363) (lf 6789122479188201341064)) (node (lf 128105521160359) (lf 13134568226422340206628) (lf 1089620) (lf 128105521160359)) (node (lf 16711622837) (lf 136904835670185) (lf 15301640276) (lf 16711622837))) (node (node (lf 1679493) (lf 13691871426) (lf 3162371) (lf 1679493)) (node (lf 1302559) (lf 1117015867454570648) (lf 3514795) (lf 1302559)) (node (lf 3288719399) (lf 108203214755541699262988326) (lf 12886007872) (lf 3288719399)) (node (lf 1540250) (lf 139104127590605) (lf 1540250) (lf 1540250))) (node (node (lf 10403094675) (lf 12396576851988690042896) (lf 3195149) (lf 10403094675)) (node (lf 15235080355) (lf 139103322218715) (lf 3441009) (lf 15235080355)) (node (lf 3557187619) (lf 62129454243881) (lf 13422960712) (lf 3557187619)) (node (lf 139101174472885) (lf 16175177961) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 1335431) (lf 55531042086981) (lf 13872528070710259417144) (lf 1335431)) (node (lf 10671562903) (lf 65426780905495) (lf 3473717) (lf 10671562903)) (node (lf 11342766243) (lf 6913024035) (lf 3473789) (lf 11342766243)) (node (lf 35737953542169) (lf 136904835915977) (lf 109964048269376) (lf 35737953542169))) (node (node (lf 1237127) (lf 48933703852103) (lf 14020102025499227553884) (lf 1237127)) (node (lf 7969822190145161560200) (lf 66526426865689) (lf 3424597) (lf 7969822190145161560200)) (node (lf 8560118009301034123400) (lf 128108474425541) (lf 1835141) (lf 8560118009301034123400)) (node (lf 12416524441) (lf 13355992207350703931434) (lf 15034138710) (lf 12416524441))) (node (node (lf 1302673) (lf 7315497035) (lf 3227907) (lf 1302673)) (node (lf 1302679) (lf 12765696388745191374874) (lf 3457381) (lf 1302679)) (node (lf 11879702695) (lf 15638257831) (lf 14630838362) (lf 11879702695)) (node (lf 35738221977645) (lf 1135039063399170220) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 1220629) (lf 5839167571) (lf 3162383) (lf 1220629)) (node (lf 55528088969251) (lf 1135028616763637916) (lf 3424627) (lf 55528088969251)) (node (lf 11363464596172608782356) (lf 62129454227529) (lf 1835025) (lf 11363464596172608782356)) (node (lf 96718788228420168508112928) (lf 1007735) (lf 96718788228420168508112928) (lf 96718788228420168508112928)))) (node (node (node (lf 1597603) (lf 1026932878448541828) (lf 13872528070709319761976) (lf 1597603)) (node (lf 1253401) (lf 119311441748119) (lf 3350935) (lf 1253401)) (node (lf 11745419427) (lf 15369789603) (lf 1187845) (lf 11745419427)) (node (lf 66524279119897) (lf 132506789388489) (lf 126456722931776) (lf 66524279119897))) (node (node (lf 79791760533807327459983364) (lf 7969930299079227113608) (lf 16980476124) (lf 79791760533807327459983364)) (node (lf 981871590655615122) (lf 136903762043081) (lf 3359063) (lf 981871590655615122)) (node (lf 3288703013) (lf 1062977070778040484) (lf 16107217008) (lf 3288703013)) (node (lf 101716973658265) (lf 62129722712141) (lf 15302656100) (lf 101716973658265))) (node (node (lf 1187857) (lf 7315628109) (lf 3482023) (lf 1187857)) (node (lf 7084274890716363292816) (lf 990912328639266970) (lf 3408231) (lf 7084274890716363292816)) (node (lf 1450033) (lf 1044962122311188646) (lf 1106026) (lf 1450033)) (node (lf 68723570810909) (lf 1892527) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 46732801122323) (lf 6107619411) (lf 3473689) (lf 46732801122323)) (node (lf 55528894308389) (lf 1794263) (lf 3408249) (lf 55528894308389)) (node (lf 103916265447573) (lf 57731139051561) (lf 1187946) (lf 103916265447573)) (node (lf 1597507) (lf 1007667) (lf 1597507) (lf 1597507)))) (node (node (node (lf 303109) (lf 56630151028807) (lf 16711876792) (lf 303109)) (node (lf 84628054252196339615170568) (lf 1777753) (lf 3195205) (lf 84628054252196339615170568)) (node (lf 26940786663433) (lf 1876069) (lf 11275378728) (lf 26940786663433)) (node (lf 66524279021593) (lf 128108474212521) (lf 125357748158536) (lf 66524279021593))) (node (node (lf 1417361) (lf 8560262142083443753096) (lf 70926889590897) (lf 1417361)) (node (lf 6241361941) (lf 123709622395033) (lf 3490135) (lf 6241361941)) (node (lf 12684992683) (lf 1892455) (lf 1187975) (lf 12684992683)) (node (lf 136901614182553) (lf 68727060930661) (lf 16644833400) (lf 136901614182553))) (node (node (lf 1450129) (lf 5436465223) (lf 3178761) (lf 1450129)) (node (lf 2886000675) (lf 51133398294557) (lf 3391851) (lf 2886000675)) (node (lf 62126769446957) (lf 57731273498697) (lf 10201735192) (lf 62126769446957)) (node (lf 12685058221) (lf 13577380161132188991536) (lf 12685058221) (lf 12685058221))) (node (node (lf 46732801187861) (lf 981902380672499858) (lf 3227943) (lf 46732801187861)) (node (lf 6641602578041397330052) (lf 15101305049) (lf 3506553) (lf 6641602578041397330052)) (node (lf 103366442524820) (lf 66527500509225) (lf 15033630744) (lf 103366442524820)) (node (lf 13624713411) (lf 13651140118577370775602) (lf 13624713411) (lf 13624713411))))) (node (node (node (node (lf 1335429) (lf 55530236715075) (lf 7986798679) (lf 1335429)) (node (lf 47830433718291) (lf 12544200348022960848916) (lf 3244331) (lf 47830433718291)) (node (lf 56628003282983) (lf 7181475939) (lf 3391869) (lf 56628003282983)) (node (lf 1360022) (lf 136905372803303) (lf 125355600674856) (lf 1360022))) (node (node (lf 1613957) (lf 1035945575395639430) (lf 8255266907) (lf 1613957)) (node (lf 7969714099905612644488) (lf 66526426882073) (lf 3178833) (lf 7969714099905612644488)) (node (lf 6789194545579406164104) (lf 13134550210374361710628) (lf 14362386518) (lf 6789194545579406164104)) (node (lf 12953526441) (lf 9150666052579047833768) (lf 15435874388) (lf 12953526441))) (node (node (lf 1417373) (lf 1679437) (lf 3187075) (lf 1417373)) (node (lf 4228128799) (lf 1117012018962432152) (lf 3375461) (lf 4228128799)) (node (lf 4228259887) (lf 13208400238713586106406) (lf 13422878792) (lf 4228259887)) (node (lf 12617859226) (lf 139104127590573) (lf 12617859226) (lf 12617859226))) (node (node (lf 14161191059) (lf 132506252353737) (lf 3244301) (lf 14161191059)) (node (lf 15235113123) (lf 139103053766861) (lf 3457393) (lf 15235113123)) (node (lf 3557187603) (lf 66527500755017) (lf 1187924) (lf 3557187603)) (node (lf 1581121) (lf 16174948529) (lf 1581121) (lf 1581121)))) (node (node (node (lf 1597575) (lf 97926090784102505085681668) (lf 13872528070710259286072) (lf 1597575)) (node (lf 14429659287) (lf 12618104419557713788998) (lf 3506485) (lf 14429659287)) (node (lf 127004935774371) (lf 7181459523) (lf 3383707) (lf 127004935774371)) (node (lf 66524816023605) (lf 136904835915945) (lf 12885590080) (lf 66524816023605))) (node (node (lf 1368199) (lf 99135754527527676485877828) (lf 14020102025499227553852) (lf 1368199)) (node (lf 1269787) (lf 123709622509769) (lf 3473749) (lf 1269787)) (node (lf 8560118009301034107016) (lf 130307497681093) (lf 15301910628) (lf 8560118009301034107016)) (node (lf 16711622825) (lf 1941613) (lf 126458199326806) (lf 16711622825))) (node (node (lf 1433745) (lf 5436448837) (lf 3326211) (lf 1433745)) (node (lf 35736342732825) (lf 14832853203) (lf 3506533) (lf 35736342732825)) (node (lf 11745452199) (lf 15504007367) (lf 1835015) (lf 11745452199)) (node (lf 35738221977629) (lf 1135037413527748780) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 29138736029715) (lf 6107603027) (lf 3211535) (lf 29138736029715)) (node (lf 55528894275619) (lf 1843419) (lf 3473779) (lf 55528894275619)) (node (lf 11363446580124630417428) (lf 62129454227497) (lf 1835153) (lf 11363446580124630417428)) (node (lf 106115489988768) (lf 974899) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 873787397950718084) (lf 1630279) (lf 136904835801273) (lf 873787397950718084)) (node (lf 18143619768341) (lf 14564384967) (lf 3408193) (lf 18143619768341)) (node (lf 15503515811) (lf 15504007363) (lf 1089553) (lf 15503515811)) (node (lf 35737953443865) (lf 132506789388457) (lf 12885770304) (lf 35737953443865))) (node (node (lf 79791760605864921497911300) (lf 8560226109437932765320) (lf 16980476092) (lf 79791760605864921497911300)) (node (lf 2214830101) (lf 119311441666201) (lf 3408215) (lf 2214830101)) (node (lf 7315267629) (lf 1044961022799544484) (lf 16644087928) (lf 7315267629)) (node (lf 136901614280873) (lf 62129722712109) (lf 15436873830) (lf 136901614280873))) (node (node (lf 139273) (lf 13758980293) (lf 3514795) (lf 139273)) (node (lf 8264866511433774596240) (lf 1810525) (lf 3424615) (lf 8264866511433774596240)) (node (lf 62125695688745) (lf 1908841) (lf 16107233392) (lf 62125695688745)) (node (lf 11658900736126696652828) (lf 16108011694) (lf 11658900736126696652828) (lf 11658900736126696652828))) (node (node (lf 29139004497941) (lf 6107586627) (lf 3490073) (lf 29139004497941)) (node (lf 55528894341157) (lf 1794207) (lf 3424633) (lf 55528894341157)) (node (lf 103915996881045) (lf 66528037642313) (lf 16107315312) (lf 103915996881045)) (node (lf 4765294659) (lf 811091) (lf 4765294659) (lf 4765294659)))) (node (node (node (lf 565253) (lf 56630687899719) (lf 136904768684216) (lf 565253)) (node (lf 84628054252200188107194376) (lf 48934106603593) (lf 3342661) (lf 84628054252200188107194376)) (node (lf 89464347826474012186542088) (lf 57731139018789) (lf 12080685108) (lf 89464347826474012186542088)) (node (lf 12953526453) (lf 136905372803273) (lf 131954818023496) (lf 12953526453))) (node (node (lf 1679505) (lf 1663051) (lf 70926889590849) (lf 1679505)) (node (lf 6241624093) (lf 136904298930329) (lf 3359067) (lf 6241624093)) (node (lf 15906218149) (lf 13208400238713586335814) (lf 10201653272) (lf 15906218149)) (node (lf 9150449853405299277976) (lf 62129722662989) (lf 16913268860) (lf 9150449853405299277976))) (node (node (lf 1712273) (lf 5302214727) (lf 3211529) (lf 1712273)) (node (lf 3422871587) (lf 68725718556749) (lf 3457387) (lf 3422871587)) (node (lf 62126769446953) (lf 57731273498665) (lf 11275477032) (lf 62126769446953)) (node (lf 16980091061) (lf 13577312604388730732592) (lf 16980091061) (lf 16980091061))) (node (node (lf 702645114753925252) (lf 48933972254741) (lf 3408169) (lf 702645114753925252)) (node (lf 8412490009117514285188) (lf 15101206689) (lf 3539321) (lf 8412490009117514285188)) (node (lf 101167217803412) (lf 132506789404901) (lf 105564391079976) (lf 101167217803412)) (node (lf 14161584323) (lf 1859795) (lf 14161584323) (lf 14161584323))))) (node (node (node (node (lf 1597573) (lf 55531042021443) (lf 2039929) (lf 1597573)) (node (lf 47830836387863) (lf 12544200349672429617172) (lf 3391797) (lf 47830836387863)) (node (lf 10846892702916925472774) (lf 6778806307) (lf 3416479) (lf 10846892702916925472774)) (node (lf 1515577) (lf 132506789404873) (lf 131952670539816) (lf 1515577))) (node (node (lf 73735) (lf 1646665) (lf 2072701) (lf 73735)) (node (lf 7969822186296669536392) (lf 66526426865737) (lf 3375445) (lf 7969822186296669536392)) (node (lf 8560081976655523119240) (lf 13134568224772871192612) (lf 14630821978) (lf 8560081976655523119240)) (node (lf 12953526425) (lf 13355992207901063921738) (lf 868436) (lf 12953526425))) (node (node (lf 918828892453732484) (lf 5436448843) (lf 3195139) (lf 918828892453732484)) (node (lf 10671579287) (lf 1117015867454455960) (lf 3391845) (lf 10671579287)) (node (lf 3154468903) (lf 15638257891) (lf 1106004) (lf 3154468903)) (node (lf 1392794) (lf 1135039063399366828) (lf 1392794) (lf 1392794))) (node (node (lf 10403111059) (lf 1080978823225868432) (lf 3260685) (lf 10403111059)) (node (lf 1017906985415508131) (lf 139103053766813) (lf 3482023) (lf 1017906985415508131)) (node (lf 1482805) (lf 66527500754985) (lf 14362484822) (lf 1482805)) (node (lf 96718788228421268288241712) (lf 132507057660081) (lf 96718788228421268288241712) (lf 96718788228421268288241712)))) (node (node (node (lf 1335443) (lf 97926681079912863791333380) (lf 13872496543862660726840) (lf 1335443)) (node (lf 14429708439) (lf 12618104419557713788950) (lf 3522869) (lf 14429708439)) (node (lf 11745435815) (lf 15504023779) (lf 1089543) (lf 11745435815)) (node (lf 31339638497305) (lf 128108608430249) (lf 117660629778496) (lf 31339638497305))) (node (node (lf 1630343) (lf 99135754527523827993837576) (lf 14020102025499227422780) (lf 1630343)) (node (lf 14698143899) (lf 136904298930391) (lf 3490133) (lf 14698143899)) (node (lf 1342097980676988962) (lf 130307497435301) (lf 15436128358) (lf 1342097980676988962)) (node (lf 16711622809) (lf 62129722712165) (lf 136353804124246) (lf 16711622809))) (node (node (lf 1433759) (lf 6241755205) (lf 3416479) (lf 1433759)) (node (lf 106113677910169) (lf 14832853147) (lf 3539301) (lf 106113677910169)) (node (lf 1433771) (lf 15504007335) (lf 1835143) (lf 1433771)) (node (lf 68723839311925) (lf 1974503) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 46730922074131) (lf 5704933443) (lf 3408153) (lf 46730922074131)) (node (lf 29140078370853) (lf 1843415) (lf 3252619) (lf 29140078370853)) (node (lf 11363464596172608667668) (lf 66527500738633) (lf 15302008932) (lf 11363464596172608667668)) (node (lf 106115221553312) (lf 1007715) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 1089541) (lf 47833655337027) (lf 16712007896) (lf 1089541)) (node (lf 48930482233353) (lf 14564384919) (lf 3522881) (lf 48930482233353)) (node (lf 8486285992611741450374) (lf 15504007331) (lf 1187973) (lf 8486285992611741450374)) (node (lf 66524816023593) (lf 136904835899593) (lf 131954281152576) (lf 66524816023593))) (node (node (lf 9887797121271134814212) (lf 8560262138234951729288) (lf 16980345020) (lf 9887797121271134814212)) (node (lf 6241394717) (lf 136903762043033) (lf 3424599) (lf 6241394717)) (node (lf 7315365933) (lf 1062975421309026468) (lf 16912523388) (lf 7315365933)) (node (lf 106115288604825) (lf 68726792478821) (lf 1835114) (lf 106115288604825))) (node (node (lf 1187977) (lf 15906480325) (lf 3547567) (lf 1187977)) (node (lf 1335331) (lf 51133398294605) (lf 3457383) (lf 1335331)) (node (lf 62126769446959) (lf 62129454243941) (lf 16644104312) (lf 62126769446959)) (node (lf 12953559221) (lf 1974385) (lf 12953559221) (lf 12953559221))) (node (node (lf 46731190542357) (lf 6107586579) (lf 3195173) (lf 46731190542357)) (node (lf 88255274378863047984037892) (lf 1761439) (lf 3449251) (lf 88255274378863047984037892)) (node (lf 846777897163456660) (lf 66528037642281) (lf 16644186232) (lf 846777897163456660)) (node (lf 6644342851) (lf 811059) (lf 6644342851) (lf 6644342851)))) (node (node (node (lf 1122437) (lf 56630687883331) (lf 136904768684216) (lf 1122437)) (node (lf 119307817394327) (lf 66526426882133) (lf 3408201) (lf 119307817394327)) (node (lf 89464347826477860678565896) (lf 59930162274341) (lf 12885991488) (lf 89464347826477860678565896)) (node (lf 12416622761) (lf 136905372803241) (lf 14362001492) (lf 12416622761))) (node (node (lf 1286277) (lf 12175256455500821782594) (lf 70926889525313) (lf 1286277)) (node (lf 12684861595) (lf 136903761928345) (lf 3391835) (lf 12684861595)) (node (lf 15906349229) (lf 13208400238713586335782) (lf 11275395112) (lf 15906349229)) (node (lf 12684976283) (lf 62129722662957) (lf 131956697071716) (lf 12684976283))) (node (node (lf 1204243) (lf 1712209) (lf 3227913) (lf 1204243)) (node (lf 11208532131) (lf 68725718556701) (lf 3285391) (lf 11208532131)) (node (lf 132504104607913) (lf 66528037642343) (lf 12080783412) (lf 132504104607913)) (node (lf 16980091053) (lf 13577380161131920359472) (lf 16980091053) (lf 16980091053))) (node (node (lf 810733704834072708) (lf 12544200349672429731908) (lf 3457321) (lf 810733704834072708)) (node (lf 8412526040113556504708) (lf 1013430876934635680) (lf 3187075) (lf 8412526040113556504708)) (node (lf 103366241058964) (lf 136904835916005) (lf 109962437656616) (lf 103366241058964)) (node (lf 15235326147) (lf 1851602) (lf 15235326147) (lf 15235326147))))))
set_option maxRecDepth 524288 in
private def p1850364 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xeb41db83b90af210cc16a828704fe126e137806e890f0a6c2b2846384d60a0c035817c8893017402d83ad075e18aa223c64d0683158c18fc2b90ad901de0d1817c80df14e4289805300de01dc2354099880a1882038c0e900b6015c0388571013215dc1c6863e863b0acc327409980e215c426380e90ae6016c02b80990c7e0c141aa838906420ebc2ba409980e215c426380e90ae60c1402d8057063e0444093838f0ac618d42b24075819a01d404c424d8a02111a091c05d00ae0e3c111823480e3131c0748573060a0c6c01e803b024615d41e483af06ae0c84038824d0aee10ec22085790ac204ce0ec843480e30d5c26380e90536016c02b8321049a15dc200840909e213d422c845109a2138c19f83db02020364099812500e21942126c64f00b6015c1d1864a80e3046425484870a72144c02d805700a6100420484f109ea116422884d109c60cfc19e83d907b604040fa824d045204940c3831d0892111c231849b000200dc106816500e209c40b580bd05010c760a1853908f2041a091c4a901d215cc182829b00ba016c02b831d06820eb41db831f07d215e41cf83a10aee10d4219840102460494080833f09a2116427886490ca6187c2af81e30ac206642ad856d0562159413585668c3f016c02c861e8ca70b54254827f0ac9048e2bb84010ac612a418e83050536061c091864909e21164268833d043a0a5c2b34651833e157a14bc29703090c76074829b00b6015c1aa835906b60c7409685770ac606d415982bf0abe15942b3855b0bd301e42f44341898e03a42b983050642080c1a0864f8ac6193610485648c9706b409643418536017402d80570742049c11a812d020208540c3834109a211642788649035a15da324c401081d191e1b48645879e15d2321c5670c830bbc2b6463f8222049a31ec461006d18ee02e805b06aa0da431545c78b8e13d231cc26b00f20a0231bc38f0336157231ac36f0c67082419046318bba0c82317c6250ac504fe222813e8c5b087414646278c4e13ea315c3e90ae918a61b485748c4f177c140462586ea0d94311c5750c430f3c2b8461f831a18760f785608c3701e40b54619846a158a30bc2090642176c13f459b87da01e4079818f02d9128627f84a08b0b06942bfc11102550de60d2818085cf0b9c1bc857f06da166a1bcc37906d616122dfc03b007a01741e683e885cf0b9c2df459d8a5e14b42c3c30f06690b9e2ce83730b0d0436173810c8c2b17bc0b7461388221022308c5d509e5183e0d7841a8c1b020c0c144b789ee12da305c50d096518260ae811e8c0f1294262460588060c241af8603843a0cf2300c1d702f117fe0ec84368bfb177416845fb815a17ba2fcc1a3083517de28384868beb141c2634475898611d22f9c39d082d17c622884f48bdf07240e145ed83b2070a2f5c403081917a613582828bcf068c0c1447f88a611fa2f2c38d037210622f1c4f30bc3141c282448f88ae123a2efc455095d177614185db8996139c25645d9895e175e261848c8bab141c25445d1848a122a2e2c4a509e1170e27a84f709c516c6181832488f713bc23d44d98202061226bc22105190f1e1e38486894b143426842d184120c9212bc3030645084619a833304ae0842167c4a9098e0a0c192806b01d205fa0f9c50d09b1035e18b8014815f16dc2a7856d084a16c40f9814f05e6054417a81c7016202bc2dd8185030206bc04840af8b6e10942d8854f0ada07cc0a781c705a20ffc21085bd059e07040f0852b03be011c21983c30b6607741e885b9015e035c07f42cf8b6e10842de84250b620b942b6852b05ce011c0ef82cf038511b618983fe8823131c1e3c50709e5098e27384d684b311b4000424588a6132a120c28f050206fe0df84b283e70bd402841bf88b2129a084c00101ea0422086c2e5008d039e01b844908c502be0df80bf016202bc1b483ef07d615b42a7852b01ce00542db8421075e16f40ec81df03ba1644023858908820b94120818d0b8a13cc27a844f08a2131c27183210406096412f83d881cf035c07385b7020207241b483f307de0fac21085bd03b207742c88589088206342e284f109e6116422784d1090e05a40798583021a0cfc2da40d781ae07241b483f307de0fac2b6852b0ad6153429483170b6a16dc21083af0b7a07640ef81dd0b22011c2c48441048a06342e284f109e613d422c844f08a2134424384c709c60cf40b5832107b207d4114825b04c612942d0844500e604fe2218000815f0c6c1eb813f05e616ac1e380bf0ada14ac09f8047048a02c40df81c906d2101c1f9854f0ad6153429481d903ba16442c48441031a1044279844f090e02bc0b4816b002a03b407a81f30b4201cc03d846b8002042601b844309fe1182057c0d706d2101c1f983f107de0fac1d6856b0a9a14a424384c706420c8c05780e7062e11ac2da81c903b2077417985910b1216ac220818d0b8a05ac27884f508b2114425984e30b42170c14683d9040e0824039822104c6000425284ff088502be2b680af0a9e11ac0ee858900a203cc084858288d702bc2b6854f0ba60142024c04904c6174423545d3829e07022e8c4ff0949173e1dd85cd839e10b22e5c405067911b602484470a0211b22e4c46d0091171e21584510a1117161b4840a8823100c20882890b8716ec2d0829f0b55) (ReplayFast.packedGroup 6 0x114227ac5670806017402b853b047608cc1aa82250c6e103a1bdc05d00ae061c0cf840f0aba0d541bd823b0ac5112602c8057009614ec224809089a3020c2b3806b0bf215dc14f824184d6100c120445186f6103a166c06b00f205ec2af4261859a1344130845089a3012c01c806901651146026803b0262071a224c1a101550986009800f059a00f401c82e905de09ea04cc573060a017c13084490646131422c84d10636017402b803d0a2e02641e78571067a085410e8563046a084c0fe8450868305741ed4261868215cc182805f04c215e41db83230996114c256829b0aca09ac104827f098f0b6424dc64d0ad9098602f8573060a098419183af0aea0e742b182d10ac9098614d84c508b2126c1ce83850ac615c4130826b0ac9126e2658453095a0c6c14d803d00760f2421982d50ada0ae42b185650412125e135827e840b0c7c102446380b6015c0d6857e88c310cc2bc4457842a08d2102c2050ac511460ff83fe840b15cc14d805f040a1592145c1a90461098610e809909660a32102c30504c1018e02f8573060a0a6c03580630ab6159410282b7057e159c2b1826184d6082414184ad08a6132c19382d106aa1122102c57300be018c2ad856500d60c1414d85770ada0ac415d85670ac609ac1b782090bf907160da8418832b09ac14041738c260c8a032c4110645018e0498065009a00ec01c851700fa003c03181310389020602e805706aa0dcc30c407186aa08d2032c57300ca0edc2bc81dd012600e428b808080cb01942bb81c900d6017c2b98305053601c42af819302de122c22984cb06460d641b4862280e307242b9830502ea05cc0ca8323098e1324227845109e6142403881e30ac20664230840e832b016c02b835506e204b42ae4065812601ac02f8573060a0a6c01e80390a2e06542b3831d0aca01f4007801100ca018c1218205064e132c22984ad05060a1c13682d50ca1081618d857300ba016c1d683af0aea0fa41c281b8832b024c18d857300ba016c01c8517032a0eb41d7857507d20e1403e800f002201940dcc31907fd0656035805f0ae60c140ca41b188ae125a0cac56d05360ae42b1856504d608242ee832680bf15cc18280e900be113c23784d3068615dc10281b10ac206e4130855d01e6157c0be806b088e156c0ca860d0515111e15e856c83730d0c2bb81b90873068c2af428b8536026c0188340837303cc0d6855c83630d0c2bb828b037206c42ae80f30abd0a2e10283430aee017c22784d301d215cc18282610aba03cc300855e84c3016c02b8125025a04041aa838d087108161a1857700b60164102856104c2157c079855d037207ba130c1b10463016c02c81ee840b111c1a1857700be113c24f846f01d2126c2ba823108c615741028340846308c42b182050aba0e342b88405090d081607880eb040908c6159838b0ace10142b84205853615b415782bd0ace15942ad8209006208bc11882050516098403781950135126e1a185770132121e2b382af0ad9118e02d80570c95111e1a1857701d2111c2ba80990ace0acc2b1835b0c41111e1aa805b00ae0db4325855c871310041ac840886870a6c02f844f09a613cc1c4856101d215cc182805b00ae1184223857106b2103c0c38199032e156c2ae856d024a0ac415d81010ace158c10e8342888f191c223840e88c310042b8844508c2191c2094461880215c4223c1870887065c221855c888b1104322444380b6015c08881248713016c02c8389088615740d281ee888703cc0f8c55f03c6016c02c819d03e10e260748573060a0c6c02d8059007a00ec2bc83cd07121574079855f033a07ba1c4c05b00ae0e2420085710222069409243898c76016c02b840f0812061c21d8125025a15d4080838908730cfc2b843b9830e07ba10bc421093508161028217045d0b3e0ee855e80e315cc02d80590af2108431f843d0c39017e2238577087201c42ae837101e6157c26384a901d215cc14d80390a2e159413583b90ada0b3c231817d041201ac2b18281057601f402f864e859f15cc25480710aba03c407580f30abe111c21c84c70aee0dc42b283b9060a09ac074829b0a72144c029803d0072145c0d0855b090e0b5427a817f059e01f4103801100be019403180010486110c2228461006e0b6c328c2d30ad1121e1dc84870502081c03744f58ae612a426380710aba03c407580f30abe111c2bb83710872061c27a81dd0af1193e07580f10a72144c02982070002110c2228461006e0b6c326c2ed0ad113d614d8403081e13c422c84b30ada15941dc826b060a14e42898053076e0c8431a82070ac60aec2ad806f05020b7c01b8461088a110c0008085051d126e21e863e887301c42ae80f30abe159c24d81a10ace111c2bb84c70ae60c142b284390af20edc27a4439898e01c42ae80f301e203ac2238567093615942ad857706e2157c2548573060a0a6c32681730ada0ab42b1863504120eb424382d508711936038855d01e6157c074862a8c7f0edc216462b83ba05fa24dc4470aee131c2b98305093615e41db856509eb18d42b182ad0ad9126e038855d01e6157c07481dd02f10ee618283b904160c82243c30506420a1c13f83b90935111e038855d01e6157c07580f1098e12a40748573060a0a6c22381a3090e159c15982b70ac6156c2b283730642)) (q (ReplayFast.packedGroup 6 0xc922a2c08d014d0f1621b8435078a043222fc2030669047603d80730c7a119409f845f0206006408e42b5811a0a6615a822305310cce135828e861b01ec0b54277801a0024016424b8752092c1d54275861e0df4199427186fe161a137c26f04e204fa09ec13d097e09dc225413d861a09d425f40fb866a0cc409e80fa8a8702340c14541843a184a24ec38b082d00762b4800d0012002c02a4001803a000424e44a38896128a29fc0c90165018e031856e8a7b008c010817c8a77032c04845378a6a15dc0234527872e1072078c0f104ad145e21d858486870da41a141bf853a06fa288c43f0b9d1436210863e802b14cc00a45078a4a14ea280c5230a1913fe28f850689ef14dc28044ef8a5613fa276c53509ed13ae29884ee89d3148427644e78a3a13aa26fc51909d1130e29784e68927146c26f40558a4e130a028c51700a100d628b84928033015400c402780aa00d200cc027003100d6013803480a31444028400d801a0142005c00b00a100260048050802b155400a453b8a920052286c5470029141e2a180148a03156400a44ff8a9e005227bc557002913be2a9801489db151400a44eb8a820052274c53d0029139e2a8801489bf14fc00a44c38a960052249c53b002900b60168014805700ac00a4037892600da000c4930001113626f844c889713bc225445f89de117a241c501090511de2808476890313fc24043fb89ee0fea25fc50709d112f628384be8977143425e4469898612ea1fdc4eb07f5119e27683fa806f11a401b446588ca00da226c467006d000622680008897112c000431986e60c6226bc3030c5d118e1ad8606862b101426b42e986c21872133c193062901d60c58074841f016c2df420d86ba0ba2083c1870c3d03de00d80f6805300a4083401d803a083a019c01d0419006600c8032806b006401a4225871a118a017c02f0449095602e826680fb008403e40d380b2034a06ac05901a90246015809082c3016c0b04117805a045a109c025042503fe01180fe81fb008c07e40fb804603ea0fdc25503f5137627384dc885b10b4206448989ee122226dc50709b510b621684f28c9f03240e1424d849a0002282c1c9038110b62838505085917162e284088c9b0e6420c464b8746107a323c3db085a1784270463b8842169a31bc1110301045608a81848c67053c098461787d60fcc20683c702d103060be8179018201f2108c211004a0cd2303c3030c2d07161cf81c489d313a41fd45f3835a10620eec1dd07a20bda18ec2b30be50a5e1c8833883bb01fc21b81c908660eb42eb856f0ae60c140ee855f07c6106420b8187056e0acc18e805f0aca156c2b1832700f20a5c267848f02d50a5e1f683f7079e0f4417b807f0866175c14b8571075a15bc080820906b6181c19f42f785ee00ac016818485ef0bdc02841fb83f6090a317c33d0c0f181c19045db84fe176c1924613880a184a313c0a30ab5188e1ab8320895713dc25544c989ee1322238c4f708e10396026803b01c9187618183bb0c65186626885728c270a3419e8263097118461db85728c1b073c21744e589ce1392304c04d061e0f52300c4090c2209fa2ebc3c100ba016c1c883e8895f12bc2eb816a8bfb0ebc2f145f9801e004c13d43438ae60ebc1a185e3860a0c8a2d8c37b06be15d22c2c37509a2178c20441f18332064c0f885608aff020c051445986be0ddc22c856089eb0d1c2b0437b80ba016c1aa837a89ab064c20644d188420ec421544cb875e0c8a259c131038112a6145857688b315742c2857088ab013401d81c7030a03840984453879e15c4184857288a30e1c1c98571060615ba072c0e502610ba6079825680ff00f401c807f05de0bcc174444f80ba015c111838b056608e2224c4f709a90c6607981690ba20b42054c08d034e02a218ac2ab00f2189c20742fb85560664206407f80fe15b2175c00f00220c620dfc40504d60874104828d037e09fa130c05d00ae14ec01e8517044a084c11a424186aa0d7420c855d037606d4102855b00f2157a06bc53b0a2e0c5406b407f84c215942b3826b05aa017402b82fb00fe090417585770ac2100c14f8449077213c42798459089e12cc254828d04fe085410182330ac6087410485710ade0c3c1ff43b98bd610f41dc85788893016402b8187033202a42ad43b98806017402d840f0bd60d54220857506f70fa41e783c10ae20d642b742eb8ada016c02c803d00720bb417581d903d90d1e02d80590771090620d85670aca0b5412085f90abe061c13582a100f2065425384a9095a12bc22c844f08a61154259847d099612340d481ad0ac2157420b8347051a10142cd857106fe15ba1a3c355068e15c41c5837f070a158c2b78575006203cc304434786aa085402e8057043a158c1cb82330ade080c07985b0848306bc2ad407f810615942b3826b05aa017402c805706f6157c03f857708060a7c1478241096601ac03c84590ab6129c27880ab04fe061c101840f06aa08ec317407f8aca0b541bd855f010609842b3826b00fe156c1508079032a129c22c84b3051e10142b88417068e0ffa03fc05900ae00e428b8089035e01fc055437b89a20dec2fc857686f7020c2b3826b08060a7c14784b308b2129c278827f0406159c14f840308920044044855b06f613d42b182090ade05f407c855d0336) (q (ReplayFast.packedGroup 6 0x10040038005000600a424980a70a9e13e4131803300da0fbc19f8101030206140d38531084a0154179853a80db04cc12f8007000a000c01484930066100405380db09ce153c27c8263061613ec23a84e509e6136c1eb833b080e0094011812107b605640aa806d066a0ffc1d280c302370c2427540c384d214542878025003e005c001833d067e12fc10a810102ca08cc0c08185034e0a4c292809101860962036c30b0a1e001c002801700060c0419e833f0a62040408d83a9074e06040c2812f03f2069c04184850896137c036809a8243001c0028003024104ce2008007000a000c0148493014e00cc0a38121875a19bc09984f681b70084011819d02f9029e0c38191017100a60028007000600a427f81a502b600542ce8663098610040a1840909f213940a9839b09e2182c2038523014e03442a18407000e000c00286630986100401484ff034a050c06d84e702b600542ce840909f213940a9839b0a46029c290826309e6175426f82c700f2064c09040d18a461484010801f0a4a0b14160826b043a03442bf8290814f001400180070cc6130c200802909fe050c0ad80150b3a1024278860b09f213940d28021003e055c28c861f014e1494041814904d6196c1484157800a001c001802909fe056c00a81570a55056e0d2839502bd055e0028007000600a427f814301b6139c33184c30802135427c826309ca13cc2ea819300f206942ce81490a42054c090c121075a19bc27b80b7086504860d28401003e008c090812502020cfc0a3834507ea08a4141412182420de20a9c025003e008c19c812d075a054c1ed4149804a007c011839b067204b411d83ad07c1050e0d28007000a000c14d80dd0c3e196206ec29b000e0014001852509de0a940db851880530014001800701b6139c33184c30802063401480dd035603de26f82ab0a0103760028003000e036c2738663098610040c680290536009400f802301ba07541ca812d07ce194a06ec0050006001c06d84e703ca198c2618401031a00a40f48129073613a206dc0210046067c0be4029800e000c002866309860084011840d09e613e42fb84db04c6036c0e4817f09ce073c0e581cd09ee14c418480d9002a1674014833e81b30f040ea40298202001c0018005098614c4184831b029200a406e80d902da001c0028003028500a608c80f708f200a20a4c041000a050425940f78202000c00380050232145400b84770906039c07b812f04960fcc0b681438302148c0d5807909bd036e20684fd036213e413184f30bee001c00180050cc6130c08c831b0a1e009400b802301b60eb419b833903aa0c041aa839b002a14c4290866f076a13dc19e833f043218ac2738157028600a423c8477049a03dc0b28168828705240a1413d89b61454287801708ca18f424084a1025e0eac11f844b02ca04f20abc0dd01b205a20a1c14303cd036e20684f904c6139427984db03ca001c00180050cc6130c08c8673002a167433a84f70a620f1c18483db07520cfc0ab815b01b600a423d8485025d198e01280230cc50f1e0038005000600541f9862b09ce148c1e385190356060c0948637011a0e6c26185250c0a148233ac007000a000c216842109d519ce0038005000607541e0853109ee1084216467186fa161a337c007000a000c337462b8042008c315466f876213aa336c007000a000c14f82ef0a0d10be16c8423085d19ae13682d9050119a60e580ef02d10c360e6830c8ca3009400f83a10ca1199e0a781c68ccb001c00280030392073c21b84f68cbf0e5c2a8c2b9082d126607983730aa100ce012802306aa0d9c32f40198932116c00c8079006512460018005000e13dc226c3ad086906de0db80aa83ab00940118395067102f603c82ab0a2a005c1338283017a093c0ea844d0921198e1c185868cc3001c00280030a01196632c85228157008400f80aa8b3b0d54012802306d20d7c2ce465f8b0e14ba32ec0270135196e10e852088cf0db423346598556137a32bc007000a000c136826b0cad0b8e0ec81c083d30a9c29140b98a7a147205bc007000a000c16a82e300aa09b414040b5817207a405b80b5032902e605e80b90329195e28382f300a90f860a9825f07c119561e980508b8f108c2e346538476148c153852082bf007c011815e8ca3099411d406586e203cc032840a8c7f0f44317c2f100a118b630f850682bf057c096416187a20142094c041003e008c094812d029605822a8c20905a205b41fa85508c3f008400f85448c3b087430dc3090b9511ae105820708d5033e010801f019e022c05145c3880a18b2257c19b0bd50e761ce823a84b3087c110825887b309ac1508079095e0a0a0e1c1c30276071a0a3c3d90b86102a097c14701b604ba303c1cf031203cc3034467860a119c2a946078992122419183f702d117f62b6800b001213ba084c0ed02110c1e1838163097d17660d181808b9f04440d681288b7f01b40b2816a8b0b0c2419f45698016003401540ab81a202aa165c26d05950f1e155807909aa0f1c0b54559853e0cca2abc18b0c3515561b6855381e617f22a8c5d90505119e12284668563016402e807f05fd02a606882b10151153e1bb840a86170c2c081833e845b08741164527857e149a2a5c27907fd08be018822e8a93157c004800d0016139a2a3c30306ba) (ReplayFast.packedGroup 6 0x69427684e70926100403280c5026a141a08dc005009e023c08d413585e600a42968007000a000c09a8121824213da09ac03f000614fc2f640c5805214b40038005000602840d484ed08020c0c0ce84e700860694249806501e60e2427984f10c16069c26f8289018a015409a86170846072424840c585ea000c04880c5030904d6014852d060609cc18384bf02ca0a3c043833b0a2a143c0028017051e0a340418259030a050408b4133810e021412c412f85b21802090c3b709d50476079849907ee0b4206dc303067d0366287801702ca058c09f40d5805214b412f82650a42082411640d3842e13aa068c5f70baa1454287801705060a1c1fc826f04a60c3431e4019805214b4103820b01e61454287801700f2006408e8135023d033e014852d01e61454287801702da19a403c811c814f154c27540a18a56027e0c081510c5d010e00380050006010c2804051856e187a021c043096a00140018007030e14f4273809f0a3e0624028409f808612d40c381830106027c067808d0142149204fc187000a000c003853d09ce137c0c78051814e146a021c0050006001c0c380430a6a14f42738183013e137c0c7851b0196014204fc187000a001c001809f09fe06040678051018b001432a807680a3061c0c0810f00a1027e0028003000e061c29e84e70312062c28d8519013e107c05bc2bd0a55029e0038003000a061c31b84c30306020c0538525080a0cca053c1870302043c0c1808f00a1028619984050caa14ba04fc0290a5a001c00180050136130c18185f506aa0e7c1d180150a42082419083af09d5026e00f8023071a173a021c043005214b41c4852f030e001c00280030c6e060c24983710336102428c8403011a141a021c52b09e2182c0c38021000e00140018023008614bc04f86370926064404d409f830e147c0cb86370a35010e0c380210046010c28f818d02fa1472021c401080e061c0108007000a000c011804309be064c04dc51d03ae05da021c01f015202ac15d80d080630bbc2954029804a001c0028003004600a401884ed008613dc21d85330ce2001c0028003006213b4014804309ee10ec299843d09fe056c0904043800e0014001803109da00a401180410a6603641e08275008204842994041800e0014001844109fe14ac31782f105de05440c08185034e0242018c007000a000c02184c30062005402081af035a124c1b1852b0cbe14840038003000a137c33082a9098614c4184865705de15042924041800e00140018043098614c4184841908360d541cb829b0a4214ac33082af0a4a00ce10e826b0c2500c6021839100821062014c025004600a429a8033006214cc1e08296806300a429a80310087009401182708063027c28f83d7005214d40128007000a000c01184c300860ce41d68031013606b4094409b800a01da018c0050006001c02484e7030206140c381af035a020c26f849302ba0d8c1ed84e308e2105c003800500060a6c04d803109d20ae4295409b813601e433040438066001c0018005013e147c01485350092139c1aa8399072e124c290815d0312010c08b8181030a10540d784df0062032c0038003000a137c041803f01a6148c1548079013611bc23985d509ca0f7c12f80a08087147c0028003000e012427381890a420f5c01f8043009e09540a88181030a10540d7808309be034c0188523055201e404d846f0baa028629580b705fd027e0148535007e001400181a90302060c326841b08320dfc08b804f029607bc04f8091055e0352019c0290a6a009401180330a660e4420c8587008306b40904033800e000c00280290a6a0f5c020837f06aa00cc24984f70cde01242738531084201b427f81a9030201de0a8811680db05740e7864680930084011807680830104012804300460f2c19c4033835a1932014c02500460124297830f066e0eb42c383810a42001c002800306fa0054014849300660d2c0c081850106029c0038005000607a420984f909f6139423a83db02ba13fc06d81a7025e139a024c007000a000c0148493014e00cc20380250042007c011833b080201b428f8133002a057420584f909fa139413181b1027a0eb419b833906020e94298822707660f7c19e833f04be096c10a8101020a08cc02481c902fe06040c280a10379012628a850f03d6079c0628048827b001c00280030052124c01980a70802102c27c84e500da147c0998341002904ce014833b024300140b083d10196046e08b8184818706040c2808d037901b62008007000a000c0148493014e00cc012802301b6139c036840b0a6613cc27c84fb04c611d4061830b02420c0419e833f0a62046c19c83930a4204040028003000e036c2738181030a069c041812f89be00c404d80790a01046e26d85e1000e001400183ad078213dc210842b085a0e9c0e881d304ba07e408d4121800e00140018029092600cc20080a701b6139c20584f904c60c2c0368533018613cc26d85e1004a008c19b8335075a0f041c9853109ee14841848421085610b419e833f074e07440e982190436046e124813c8187001c00280030186149414f850081870a6c29182ab0a32069c30f406d8802001c00280030052124c053854f09f2098c019806d02360cf2036c06d0266085414d8025003e001c002800304be08ac11984e880db)))) (q (q (ReplayFast.packedGroup 6 0x5e00b8519016e183a00bc0050006001c02484e7005214b4104801904d6005c03c82830042124c0c780cc8043129c25280290a5a006400380050006026c2618303043a10141ad833c803f18fc2954019800e00140018030802f001c0028003002e13b4295866d0cc1005e00b85190536183a00bc007000a000c29182a10061005600380050006006400a851d002e068c0d080f709d9005e05c801580320a6c0038005000600540c3801f0a6a008428c8523002e13a429580ab0a3e062428d8651074604a2010c0210a4a001c002800305421402010c01f0a6a061c14d8007000a000c028852309be005c0c784e90c96146a00fc1870536008400f8007000a000c0c68191032613fc28d85190a8a037200ac01905360094010801f000e00140018661002a13b415382ab053e13a428c852b0a0e023405280230a5e088c17e8232804700a42968007000a000c00a84ed00321984155851905360a7c283861f0356124c1b880f3003e14ac054851f0802102c27985f5023609f42a340158cc2006414d8007000a000c29580150a3606b400b864b09d1005600a809e802f0a6c003800500060aa414e862d0a310056014852d01e6198400c8007000a000c0d781a909be147c15482a100f213a428380b50986046c1ae847d092a005c10683ad00460c7400a815d023e025c0f54023800e001400181c9039e10d427b4017805214b428a850f002e133426785df091e05b40b7803f07f205940b181cd0cca0b5423582848033006429780650006001c00280290a5a028401185190342139c0d58493035e13b40218371082613cc2fa80a68047009c28e862b004e14740108023010e07240bf40878006001400384f700860284013851d034613b4014852d033e124c1b8841309e617840ce80d30a3d009e00380050006009c280407586d2104a013c0290a5a02840218007000a000c03c802709fe06a40d284ed09260dc4079841309e617d42ea85f70b3605b40b783f707f20c8c1408137085202f2013c079005214b40b38093003214bc0508043004a007c003800500060794013803f091617dc12284f300ea124c0de80c5019a14ac27482b9071608ec13280c30029009e03c80290a5a010c28a8007000a005c001802701e6027425684b1048a123c0b6816f07ee07240e681cf09ee021c014852d089a0c9a04ec043003214bc03c802703ca02840b38093023206f4062809d050503361b982090bba0472062c0290a5a03cc003800500060fe4135816d0a0e122c05a82450932148204ec0290a5a009c00c852f03ca02840b38093023206f40038003000a0824274838b0139030e014852d000e0014001836d014d02d61c58025003e088c1598236813b15442954087841604d2013c0190a5e02840218007000a000c28d81ad09da01d427984fb08ea009a03ac007000a000c05081ad09da00642978043005214b4209836900cb0f3c29940278a3601e4014852d004a007c0038005000617542fb802702da0c3407680650416082410384e901860e3c2838223046e0ab429540658baa17d408880290a5a009400f8007000a000c011828301a20fd413583210c6a141c1aa836909d2088c093823507ca14ca00cc003000e001400c80318062141a013c079005214b428a801707f20a0c1058209040e036422d863d004e033404e4019805214b402180c50a3e00140018007014200640cf84e7035a13b41c484f30bee06ac26f852300f200fc27e81b109f611d4278860b0baa17d41ac81190a2a143c00b826b062a0a0c1058209040e019407680c3039a02d403a80cd0b7e07ac043824d028a1722061c5150a1e005c31e80e7027e1174042865c80cb00a4296803f04ae05bc061816c807f072c07a816e803314ac01f8525080a00a42968007000a000c249835d018a147c18180a10086148c06781af034213b4273838900ca03cc27984f90bea17dc08d847f0a8e0b4400c40cf807e1494014852d080a001c002800309260d7418180a109be033c0d184ed071213e4131833f01aa00fc29280290a5a001c002800309260e24278860b080a041408183330a2a143c00b813281ab00fc29280290a5a001c002800309260d74181838909f2098c2e540cf800e000c00284df007e149424980c50a3e028402180290a5a139c0de80790236127c06a84e90572033a06ac35d043a082411740cf8086031428f8007000a000c24984e709be01e408d84e1093e02840de803f0a4a00a4296835d0676033c00a815d01aa097c1ef40d5804a007c003802f0465033e012801f01aa0e7200cc251040e006406c80ce823700a429680f30bea17dc106854702de05b409b80c3839a04f201fc2f3007d015631981c0807f000c003800500aa0cec0508043007e046c0598121018614740d1862b09da13dc20084230bde10b2061c007000a000c24980290a5a030c2e8820c8243000c01f833b023602cc003800500aa00a4296849306ba028402183ad0242139c061848d0bee177c27984130a6a06bc26f852300f209b4335828109ee0b5421941218006001c00280290a5a18ac09040c3800e001400184930142010c014852d02ce03cc06181af09be148c03c8614827b00a42968515002e094409ac20701b218f2061c0c5067600140618117029a071a062c0290a5a0c0c0508043000e001400181a9033a) (q (ReplayFast.packedGroup 6 0xf404b805d00ae08cc02380350ade00542bb83590802159414f840909e617d4018857900fe10cc1d6809a805f0804017409d89e617d404dc05f04ad02162048411064900d61888573061e15c40188579002a15dc023805d00ae027416a8085006a026c2ba86410ace00bc04f8563046a0cb4219409f88020a8c2e28604813b190c1878085006a00542bb8571080215cc188804700ba015c144802f0ada0ac414d840909e613e42ea82630c3a158c11a8203092e159204dc05d00b60f041f44085865200c40298578806b0c3c2b880310af200542d88576806301fc018403380b2015c0c38089014500c6213803b007a00c401a8571010a00cc2b183cd00ba015c1888393065a08d411d8295005d021601d803d079500d601d803d061e0f32019c0150aee0d94180804d009615b41768065003a09cc0404031810a00cc2ba80350ada00c41aa80150aee0c04026804b05de0bb42b3801d04e60f3c0408570806b00d42638564806b021401985750062158c1d0855d072615bc2b680150aee011c026804b05de0bb415882bb0ace0074308829b0ab6171c257403380ba015c0198565006a158c11d823304020d24320802e806b131c00a8577054e00542bb8375008e00d428485f10812100c3214035808e1862019c29b002a15dc023804d009600f432085670806026c2b7830f06220c4c2b88573048600d41af803308120bb4279801d0aca178416c84d0813700542bb86410ace100c14d804706d2102404cc4f30bea0d0a042c641007a025c00a85770ace100c0ff8203008e0c0402e8057009a012c1878313065615c401781fb006a00c42ba835f00660bb400e82730102158c11c8565053604ba040c2a30a8100ce1fe804b010e0be200ac015013a158a00ac56d002a15bc1878571010215d41b08041060200cc2b24081802a15bc2b9830f0ae2010414d8047009a012c2eb83910af2108401883ad0ada0abc2b2856704d6170c17684b5003a178416c842a8063017402d83e8802b00c400a857500820264243403385360abc019856680630d5418d804100ba015c01e8097006215c41ad85630566027a018c0150aea0c6c0208317069e0d3404080310ab9005618d804100ba016c02b803d002a0d541ab836b06da15c42b1855d089e0afc2b3855b0aca025c11a820506a201e409581b50abd00562b28015013615e41dd8571013a158c020829b008e0c04026804b010a15b416c80a185da007204fc261040208d204ec31f0081026e1eb831b00fe00ec01e809c802b026c2af83d70636010403f8047060200ec01e83170ae60f2403180150392027c122850b0a1a118204dc0410602026c04fc57300be132a04dc0410aca026c2b182b3057e159c2ad80790409026e020809b088e156a04ec3c90865026e0208565041213342ef829b00f20a0c1358486812f07fc109408781620b4a042c20908c60c841f882450a1610aa028c29b057201942b28563080a09ac10e8084808f014401d803d008e15e403f84330c120f22028c0470af201442bb807f08660f8c20b8565079e15c40ee85670bae15bc1208098810b0824146832100e317d425a40318076071407f803080a3011c2bc80510aea11042b0807f0bfd0146023857900a20f04029c07f0865014602885710802011c2bc837b00b2015c026804b0ade01fc21983ad00a61584020829b00c6017c2b6825705da01942628245003a182c27c8273051e192404181870332189a029c0470af203941714051808e15e4026803b062e04c422282e30ac1011e02880470aee10ec322404780a20c3c2b784270602013402580470aea10fc2b0856d0bca0ac415c806505da0a6c02f85650ac60b9c00e826b04120b642ed405180a215d421f843b09521582028c57100a215dc21e856d0ac20ac403280530ab60aec2b2856306ca019410e826b05620a6c180861280cb0bbc2b340538802016c02c804d0096159413581ef033a069417685490aba00741b382d904cd01462b8804d009615b415882ed055e0ae415e829b003a15942b385630ab60b6413980498b8606fc25a856f0baa0e4431c84390831011e1878385041d010e01d8317009a04c42824041856215b201fc2a10c7100e629d81848063016c02b8127082a0492016c37b0c51000e00185688057000c1e24029800609da013c0030055009600180c08047000c08640218006011a00fc5d5032a09ac141824f03ea080c2fb821d041215c42b7849b061e0b5429c80530a2619ac16d8579086e07240b5816f02ca058c074844b066a11941c180ef0ab9006601e803b007214dc00c804b009a0074139807f020e0a6c201828900ba015c162855b00f2007c146828f010a008411a820305061754279840f07720ddc2b0855d034a08c2010c079044e09cc083840306aa103c13384f305ae0b6c2ea85f7050607d401081c9086d008629c80530a2605ac0b78163000e000200fc05d00ae12d423485d509f60a0c207820300e10066025804d003a09cc083829b0806016c02b8215051a11a427d840f07720d5422c40178776095a00ac17b02fe06d407e40078416081c0844005800600b40158184800714ac0018017002a14d415c849c800700641448029000e0014001852b05da09ec0dc40178cc2005c2904015803e005200bc015000e0014001801709da007e020801f0a65) (ReplayFast.packedGroup 6 0xde01b84c105c1019e11e83a680bf01140e181db0162017a011c1df00450196181860280c70bb4030405380a616f2013c067004d01662d085ab0b1217a42bd403b8b6e16142da40258006043c0c0818503560162004c1830302009c089803a8007002400180250309018617a800c80bf05fc0bc81a100f9003600685fc80bb09e4043405b843a135a02cc0670121014e02985b880af002c2d7800b080a1702029c43f0b2101462d585a1054215ea021c0430b79012e2e68590805f031c0e3400b880600bc02583d30016032c08a804d8192071c327813b026100be02583d3005d012e20084030b5a0bbc2da400b801a002400585068067067c019402187a200ea00ac1e103be0082001c015000500ae00a802a801700540054009802a0022006c0150019008e00a8022804300540104049853e1022023c0310309010e2dd843b0b7101060d48180807b082410e835b09ad00ee00a8009000500ce087818080630544012c015004900be00a82f6802f0d5c00b401b887e01b2003c01b000d00b61b0861c8053100c2ac4025801600a200ac0150ad9007601281828033042c0c040158aca005400c85790562019414d82bd057615dc2b18403005a00742ba85170ae500b600c84c70af10076032801505620af42bb82bb0ac609ac14d83cf08a615c410e83650c25005600c8579002a00b42bb843b0aea18842ad8015003215e40168577087a15841a3843b0aea019420182b105120b14150804d009600741aa839308a20e84207856f0aba13cc30885f50baa095c19080f101d6081c105806f0cd6028200ec0190af200540168577087615d402d8065087a15842b9842100ba0fa41d6840304d6156c1508059009a012c17684c7003a07b40e484310a12140c25b84bb051e0b2c04180ad08a900b600a82b100ca156c00c85790572158c263826b05420a2c2b0843f0aea0f3c0248570802b01942ad80190af2013402582b1002a0fac20184050aee15c415c82ed0ac6131c00e802f094e12ac25d8509005900be13582a1006500562ad8065054200bc00a857705f613d42f5401585620194135855b054200642bc804d00960ae41768563098e00742118015096a170c1478571010600c428484ab006709fc31c82090abe15bc0d1837f083100c614585610c1a179c2af4015884609ac15080150baa1784140827f085e10ac101820903920eb42b78331082a0b32017c4f3097a178400c8579009a012c17684c7003a108c016c2cb0bf610ba00fc0e1038d006603f843700ca00bc2bb8053075a0ac40188019003e061c1a38561032e18dc2ae401f8ade00b4201829b081e13cc2fa857300be178a00cc053078215d4018802f0aee0194201804b009a0bb400e82ef075a0ac414d856500320aec2b18625003e11a427d840f08120d1c2208560803f09cc201805900ae15641468083003e061c1a38107014615842af81750885007e04186250806016402b804d0096103c27984f909ca00cc2a4801f00d6028c0d5855d03b2158422083408067016c02b81e30ac211041ed815d0aba0e0c07c81b3025900662bb85650392012c026801d04e6100c14d801500ba015c2ad82c5003207c41c0855f03c615841dc844109e613c427e85d50c1606c42ac828d042a08d41a9820302220a0c2ae809502ba07aa018c05300ca012c02682ed003a09cc0178577056215c42d880310ade0f042ba8573061202042b182bb0aca006416740318ae20c0c032804b009a0bb400e8273005e15dc02983ad05620a6c2b280310576158c2e180710c6900c62b8802f0aee16c402983ad05620a6c2ad81f1013a1922017c053075a01fc158829b055e0ae415e85670aca158c2ad826b05da10dc01780310ae2170c25c8263006615bc1ad8050806708742eb857506c2172a018c015079e15d4018803b0ade0dfc019841880770f3c01d803d06360f22018c5650ace09ac2b183ad009a012c2a48079006215bc104836b0c6100c600a837f00620dfc1978040805f07242ad85650ace0054026804b07ee00bc2b78573061215c41bf8419030e00cc2a483d904060106112801501f600d62fc846c806705c4018c335042207f41ff402f860a15ca00ac041006600bc2b880350ade017c14d803d012e159400a8577008e0c0402e80570086159c20180630ac600c40b98355069a08d2018c0310af201fc030406386de0824042404385120192019c035005e15c403185650ade00542bb83fd0602016402b804d0096024c2ad80330112028c03a83ed0806159c0d581a1056a15742a4856300860c6203ac29b0126156c01a802f0ae2018c01980890ade017c2b280150aee011c1fe8301081a13cc2fa80750532158c1b782d080eb00542bb8035005e15c403180930ab601d42ba8033008e0a6c20684f10c1600f404b856500ba015c2b382c104d60e1c22b828c811300bc2b8808901ad00ce01785710066035a03ac0350ade017c031829b0ae600542bb80470602016402b834306d20ebc122817309f2100c03a8567030e02340514093853600bc2b8803d006a025c2b780150aee011c02e805701260b0c1638223024608d42ae8387033615d404c807480c30eb4219402f8c8200ba012c17d00c20092017c0350ade00542bb8359080215940238567053e09ac20484f10c1600bc2e18562805f0cec01780350ace))) (q (ReplayFast.packedGroup 5 0x4001800b8382002c0e34003802a053c00140158002013c00a80c7011e00d400340198192071a00bc045017e12ca005c0bf0015004e0e08013038d0056064804d003e0612009c0bf001d004600281b8801f003c063800a801f009c063800c800b01a4002400d802202ca005c00f01650026065800280030bb4004801500010026004800b002e010a004c2f500120034000400985ea0084004801500360f52004c00b05ea004c004401585ea00361e9800c8017018c00583d30001002e2dd82f30b560f4417983d300ae16842dc8019002a002a00dc1d90ba500661af85b4802b13c430584f904c600a404184d90075004e1e8800c801301e42dd40078036071a000c2ed05e601bc000807300620102000c001000e003c0098008800f00040d1818100ee00040da8019000200cc00381310272017a003c5e7038e00bc01240018b5616d42c880010a12001c2c4801d002a005c029401d815e00542de85cd0046007200dc1c3026100062c88589000e00542de801d07ae001c00a8053095616840e780af0046173428584dd00020d541b183610b06166402d857b031600fc03282d506020c44189800500ba019c2db4001804602bc000801b0b05008e1d885b6800311241cc800100b600b42cc40018a9a14a40e78449091212ac18d857b00a2062c01f80650aae16fc01182dd0602058c02480008047101410f81f7067900762dc801787a2018200ac02b00ea0052003c5b30b12001c00b83ad00de0b242d0801d0b26163c2cb8595080a0d5c01b858b004615f42aa84c5094a036c080803d00720bac2a540238b2600dc02c858a803b168421385b50b5602bc294854d0b7216dc202835704d6007402c858302ba155423384c50bea058c0b284a503e6138430d807107ba088410f824700d5005e21980230869001e2c485bd0b6601bc03d85b500a616e41dd80070a1202bc02540078776132410683030c460ba400b84ab0b5602bc2a6856b0b32160c135840507f601b41d181ad02ca1074003829b05be065203dc5a50b1a168c2d4863b06ae0eec2cf84050a22142422486070b0206b40c081010b0a169a02cc3a30be501460288058809b013c0264049880a180a005c00b009101e603d859080cb01e415084ab091217a40b780e908bd016e0dd8526803b14a42b58599003a16aa01ec2bf0c1d00de202803c803b09ac2028209053a019402d84d3077e0ef401b40098346179c2ec800901be022c00e40378baa125c01b828280f711042dc407587860b942194037817600da036c07b00d901ce02783d4805b00b42db407186120e9a037c2f500430084023406d80e6001a035c4a3047d) (q (ReplayFast.packedGroup 2 0x4023814f0025000e00480030002061400281110216001c0648011002e0032002c185000a0ffc071834f022d00160c28001000a045c0708019001500160008115000e001400a8131038202fc0074015822a0004022800f809a0032001c0150006011c0078667000d003e000800f008a02fc02a4003802a) (ReplayFast.packedGroup 0 0x3009e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1850364 : (runProg 5 (evenMask 217) (s1850364,get4 s1850364 0) p1850364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  intro h48 h58 h91 h93 h106 h117 h122 h127 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u29 := (R u93 Z1428 93)
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u125 := (R u127 (R u121 (R u93 Z3144 93) 121) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u93 (R u91 Z1255 91) 93) 121)
  have u103 := (R u119 (R u111 (R u71 Z2004 71) 111) 119)
  have u47 := (R u111 Z2382 111)
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s1850364 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u65 Z1682 65),(R u57 Z3001 57),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z473 u106 106),(R Z2140 u58 58),Z3517,(R Z473 u106 106)⟩,⟨Z898,Z2488,Z3868,Z898⟩,⟨(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),Z2676,(R Z4037 u106 106),(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1763,(R u57 Z3110 57),(R u70 (R u65 Z66 65) 70)⟩,⟨Z563,Z2227,Z3661,Z563⟩,⟨Z984,(R Z2562 u58 58),Z3916,Z984⟩,⟨(R u91 Z1404 91),Z2692,(R (R Z4115 u48 48) u106 106),(R u91 Z1404 91)⟩⟩,⟨⟨(R u70 Z275 70),Z1883,Z3282,(R u70 Z275 70)⟩,⟨(R u70 Z676 70),(R Z2270 u106 106),Z3749,(R u70 Z676 70)⟩,⟨Z1110,(R Z2617 u55 55),Z3948,Z1110⟩,⟨(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),Z2790,Z4155,(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z396 65),Z2023,Z3372,(R u65 Z396 65)⟩,⟨(R u65 Z830 65),(R Z2353 u48 48),Z3827,(R u65 Z830 65)⟩,⟨Z1213,Z2653,Z3990,Z1213⟩,⟨(R u93 Z1517 93),Z2885,(R u93 Z1517 93),(R u93 Z1517 93)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1707,(R Z3073 u58 58),(R u65 Z25 65)⟩,⟨(R u91 Z503 91),Z2170,Z3566,(R u91 Z503 91)⟩,⟨Z925,(R u57 Z2499 57),Z3876,Z925⟩,⟨Z1386,Z2680,(R Z4055 u48 48),Z1386⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1800,Z3178,(R u7 (R u1 Z100 1) 7)⟩,⟨Z578,Z2238,Z3708,Z578⟩,⟨Z1001,Z2568,(R Z3923 u48 48),Z1001⟩,⟨(R u91 Z1408 91),(R Z2722 u55 55),(R Z4119 u106 106),(R u91 Z1408 91)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u6 Z1914 6),Z3320,(R u7 (R Z298 u5 5) 7)⟩,⟨(R u111 (R u71 Z727 71) 111),Z2276,Z3778,(R u111 (R u71 Z727 71) 111)⟩,⟨(R u7 Z1127 7),Z2623,Z3960,(R u7 Z1127 7)⟩,⟨Z1481,(R Z2802 u117 117),Z1481,Z1481⟩⟩,⟨⟨(R u65 Z412 65),Z2064,Z3380,(R u65 Z412 65)⟩,⟨Z845,(R Z2377 u106 106),Z3835,Z845⟩,⟨(R Z1291 u58 58),Z2658,Z3998,(R Z1291 u58 58)⟩,⟨Z1610,(R Z2911 u128 128),Z1610,Z1610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1741 u106 106),Z3077,(R u65 Z32 65)⟩,⟨Z522,Z2194,Z3602,Z522⟩,⟨(R u91 Z933 91),(R u121 Z2522 121),Z3898,(R u91 Z933 91)⟩,⟨Z1390,Z2684,(R Z4094 u48 48),Z1390⟩⟩,⟨⟨Z161,Z1825,(R Z3183 u58 58),Z161⟩,⟨(R u93 Z625 93),Z2256,Z3715,(R u93 Z625 93)⟩,⟨(R (R Z1053 u69 69) u117 117),(R Z2588 u122 122),(R Z3930 u117 117),(R (R Z1053 u69 69) u117 117)⟩,⟨Z1414,Z2755,(R Z4132 u48 48),Z1414⟩⟩,⟨⟨(R (R u71 (R Z314 u69 69) 71) u103 103),(R u6 Z1924 6),Z3333,(R (R u71 (R Z314 u69 69) 71) u103 103)⟩,⟨Z784,(R u111 Z2315 111),Z3784,Z784⟩,⟨(R u119 (R u71 Z1155 71) 119),Z2636,Z3968,(R u119 (R u71 Z1155 71) 119)⟩,⟨Z1499,(R u127 (R u119 Z2841 119) 127),Z1499,Z1499⟩⟩,⟨⟨Z428,(R u57 Z2074 57),Z3434,Z428⟩,⟨Z858,(R u127 (R u111 Z2418 111) 127),Z3858,Z858⟩,⟨Z1306,Z2662,Z4004,Z1306⟩,⟨(R Z1639 u128 128),(R u57 Z2924 57),(R Z1639 u128 128),(R Z1639 u128 128)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1749,(R (R (R Z3100 u122 122) u123 123) u128 128),(R u6 (R u1 Z36 1) 6)⟩,⟨Z550,(R Z2220 u123 123),Z3632,Z550⟩,⟨Z951,(R Z2537 u117 117),Z3904,Z951⟩,⟨Z1394,Z2688,(R Z4105 u48 48),Z1394⟩⟩,⟨⟨(R u70 Z271 70),Z1850,(R (R Z3210 u122 122) u128 128),(R u70 Z271 70)⟩,⟨(R u6 Z650 6),Z2266,Z3721,(R u6 Z650 6)⟩,⟨(R u70 Z1089 70),(R Z2593 u122 122),Z3940,(R u70 Z1089 70)⟩,⟨Z1419,Z2759,(R Z4143 u48 48),Z1419⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1952,Z3341,(R u71 (R u70 Z343 70) 71)⟩,⟨(R u1 Z795 1),Z2335,Z3801,(R u1 Z795 1)⟩,⟨Z1176,Z2649,Z3976,Z1176⟩,⟨(R u93 Z1511 93),(R Z2880 u55 55),(R u93 Z1511 93),(R u93 Z1511 93)⟩⟩,⟨⟨Z437,(R u121 Z2109 121),Z3500,Z437⟩,⟨Z886,(R u111 (R Z2430 u103 103) 111),Z3862,Z886⟩,⟨(R (R Z1317 u89 89) u122 122),Z2666,Z4012,(R (R Z1317 u89 89) u122 122)⟩,⟨(R u1 Z1653 1),(R u57 Z2928 57),(R u1 Z1653 1),(R u1 Z1653 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1693,(R u57 Z3002 57),(R u65 Z21 65)⟩,⟨Z474,(R Z2141 u58 58),Z3519,Z474⟩,⟨Z902,(R u57 Z2490 57),Z3873,Z902⟩,⟨(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),Z2677,(R Z4040 u48 48),(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1780,(R u57 Z3111 57),(R u70 (R u65 Z67 65) 70)⟩,⟨Z574,Z2231,Z3665,Z574⟩,⟨Z986,(R Z2563 u58 58),(R Z3918 u106 106),Z986⟩,⟨(R u91 Z1405 91),Z2693,(R Z4116 u106 106),(R u91 Z1405 91)⟩⟩,⟨⟨(R u70 Z276 70),(R (R (R Z1901 u69 69) u103 103) u117 117),Z3317,(R u70 Z276 70)⟩,⟨Z686,(R Z2272 u106 106),Z3763,Z686⟩,⟨(R u7 Z1116 7),Z2618,Z3954,(R u7 Z1116 7)⟩,⟨(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),Z2796,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z399 65),(R Z2033 u48 48),Z3373,(R u65 Z399 65)⟩,⟨(R u65 Z834 65),Z2358,Z3828,(R u65 Z834 65)⟩,⟨(R u57 Z1225 57),Z2654,Z3992,(R u57 Z1225 57)⟩,⟨Z1520,(R u119 Z2886 119),Z1520,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1710,(R Z3074 u58 58),(R u65 Z26 65)⟩,⟨(R u91 Z506 91),Z2190,Z3568,(R u91 Z506 91)⟩,⟨(R u91 Z926 91),(R u57 Z2503 57),Z3877,(R u91 Z926 91)⟩,⟨Z1387,Z2681,Z4090,Z1387⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1804,(R Z3179 u58 58),(R u71 (R u65 Z125 65) 71)⟩,⟨Z579,Z2239,Z3710,Z579⟩,⟨Z1002,Z2570,(R Z3924 u48 48),Z1002⟩,⟨(R u91 Z1409 91),(R Z2726 u55 55),(R Z4124 u48 48),(R u91 Z1409 91)⟩⟩,⟨⟨(R u71 Z301 71),(R u6 Z1915 6),Z3321,(R u71 Z301 71)⟩,⟨(R u111 (R u71 Z730 71) 111),(R Z2299 u47 47),Z3780,(R u111 (R u71 Z730 71) 111)⟩,⟨(R u71 Z1142 71),(R u119 Z2627 119),Z3962,(R u71 Z1142 71)⟩,⟨Z1492,(R Z2803 u117 117),Z1492,Z1492⟩⟩,⟨⟨Z421,(R u57 Z2067 57),Z3382,Z421⟩,⟨Z849,(R Z2380 u106 106),Z3837,Z849⟩,⟨(R Z1292 u58 58),Z2659,(R Z3999 u48 48),(R Z1292 u58 58)⟩,⟨Z1613,(R u57 Z2919 57),Z1613,Z1613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1744 u106 106),(R Z3078 u58 58),(R u65 Z33 65)⟩,⟨Z527,Z2200,Z3613,Z527⟩,⟨(R u91 Z935 91),(R u121 Z2523 121),Z3900,(R u91 Z935 91)⟩,⟨Z1391,Z2685,Z4096,Z1391⟩⟩,⟨⟨Z163,Z1847,(R (R (R Z3205 u122 122) u125 125) u128 128),Z163⟩,⟨(R Z628 u69 69),Z2257,Z3716,(R Z628 u69 69)⟩,⟨(R u6 Z1069 6),(R Z2589 u122 122),Z3932,(R u6 Z1069 6)⟩,⟨Z1415,Z2756,(R Z4140 u48 48),Z1415⟩⟩,⟨⟨Z315,(R u6 Z1925 6),Z3335,Z315⟩,⟨Z786,(R Z2327 u125 125),Z3786,Z786⟩,⟨Z1163,(R Z2644 u123 123),(R Z3970 u117 117),Z1163⟩,⟨Z1500,(R u127 (R u119 Z2850 119) 127),Z1500,Z1500⟩⟩,⟨⟨Z431,(R u57 Z2076 57),Z3436,Z431⟩,⟨Z860,(R u127 (R u111 Z2420 111) 127),Z3859,Z860⟩,⟨Z1307,Z2663,(R Z4006 u117 117),Z1307⟩,⟨Z1640,(R u57 Z2925 57),Z1640,Z1640⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1752,(R (R (R Z3101 u122 122) u123 123) u128 128),(R u6 (R u1 Z41 1) 6)⟩,⟨Z551,Z2223,Z3633,Z551⟩,⟨Z957,Z2541,Z3906,Z957⟩,⟨Z1395,Z2689,Z4106,Z1395⟩⟩,⟨⟨(R u70 Z272 70),Z1851,Z3275,(R u70 Z272 70)⟩,⟨(R u6 Z651 6),Z2267,Z3722,(R u6 Z651 6)⟩,⟨(R u70 Z1091 70),Z2594,Z3942,(R u70 Z1091 70)⟩,⟨Z1421,Z2764,(R Z4144 u48 48),Z1421⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u7 Z1965 7),Z3351,(R u71 (R u70 Z344 70) 71)⟩,⟨(R u1 Z804 1),Z2336,Z3803,(R u1 Z804 1)⟩,⟨Z1178,Z2650,Z3980,Z1178⟩,⟨(R u93 Z1512 93),(R Z2881 u55 55),(R u93 Z1512 93),(R u93 Z1512 93)⟩⟩,⟨⟨Z440,(R Z2112 u106 106),Z3501,Z440⟩,⟨Z892,(R u111 Z2462 111),Z3863,Z892⟩,⟨(R (R Z1318 u89 89) u122 122),Z2667,(R Z4024 u48 48),(R (R Z1318 u89 89) u122 122)⟩,⟨(R u65 Z1673 65),(R (R u57 Z2929 57) u58 58),(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1696,(R u57 Z3013 57),(R u65 Z22 65)⟩,⟨Z478,(R Z2142 u58 58),Z3521,Z478⟩,⟨Z905,(R u57 Z2493 57),Z3874,Z905⟩,⟨(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),Z2678,Z4041,(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1798 u103 103),(R u57 Z3122 57),(R u70 (R u65 Z68 65) 70)⟩,⟨Z575,Z2233,Z3689,Z575⟩,⟨Z998,(R Z2565 u58 58),Z3920,Z998⟩,⟨(R u91 Z1406 91),Z2698,(R Z4117 u106 106),(R u91 Z1406 91)⟩⟩,⟨⟨(R u70 Z277 70),Z1905,Z3318,(R u70 Z277 70)⟩,⟨(R u7 Z694 7),(R Z2273 u106 106),Z3775,(R u7 Z694 7)⟩,⟨(R u7 Z1118 7),(R Z2619 u55 55),Z3956,(R u7 Z1118 7)⟩,⟨(R (R u93 (R Z1479 u89 89) 93) u125 125),Z2797,(R (R u93 (R Z1479 u89 89) 93) u125 125),(R (R u93 (R Z1479 u89 89) 93) u125 125)⟩⟩,⟨⟨(R u65 Z403 65),Z2054,Z3375,(R u65 Z403 65)⟩,⟨(R u65 Z837 65),Z2363,Z3829,(R u65 Z837 65)⟩,⟨(R u57 Z1226 57),Z2655,(R Z3994 u106 106),(R u57 Z1226 57)⟩,⟨Z1587,(R u119 Z2895 119),Z1587,Z1587⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1715,(R Z3075 u58 58),(R u65 Z27 65)⟩,⟨(R u91 Z510 91),(R Z2191 u47 47),Z3569,(R u91 Z510 91)⟩,⟨Z928,(R u57 Z2505 57),Z3881,Z928⟩,⟨Z1388,Z2682,(R Z4091 u106 106),Z1388⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1820,(R Z3180 u58 58),(R u71 (R u65 Z126 65) 71)⟩,⟨Z580,Z2254,Z3712,Z580⟩,⟨Z1003,Z2573,Z3926,Z1003⟩,⟨(R u91 Z1410 91),Z2753,Z4126,(R u91 Z1410 91)⟩⟩,⟨⟨(R u71 Z302 71),(R u6 Z1918 6),Z3327,(R u71 Z302 71)⟩,⟨Z751,(R u111 Z2303 111),Z3782,Z751⟩,⟨(R u71 Z1148 71),(R u119 Z2632 119),(R Z3963 u48 48),(R u71 Z1148 71)⟩,⟨Z1493,(R Z2804 u117 117),Z1493,Z1493⟩⟩,⟨⟨Z424,(R u57 Z2070 57),Z3384,Z424⟩,⟨Z854,(R u127 (R u111 Z2411 111) 127),Z3839,Z854⟩,⟨(R Z1293 u58 58),Z2660,(R Z4000 u48 48),(R Z1293 u58 58)⟩,⟨(R (R Z1637 u95 95) u128 128),(R u57 Z2922 57),(R (R Z1637 u95 95) u128 128),(R (R Z1637 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1746,Z3098,(R (R u65 Z34 65) u69 69)⟩,⟨Z528,(R u111 Z2201 111),Z3615,Z528⟩,⟨(R u91 Z939 91),(R u121 Z2528 121),Z3901,(R u91 Z939 91)⟩,⟨Z1392,Z2686,(R Z4097 u117 117),Z1392⟩⟩,⟨⟨Z164,Z1848,(R (R (R Z3206 u122 122) u125 125) u128 128),Z164⟩,⟨(R u6 Z644 6),Z2258,Z3718,(R u6 Z644 6)⟩,⟨(R u6 Z1073 6),(R Z2591 u122 122),Z3934,(R u6 Z1073 6)⟩,⟨Z1416,Z2757,(R Z4141 u48 48),Z1416⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u70 Z1938 70),Z3337,(R u7 (R u6 Z316 6) 7)⟩,⟨Z787,Z2329,Z3787,Z787⟩,⟨Z1170,Z2647,Z3972,Z1170⟩,⟨(R Z1505 u29 29),(R u119 (R (R Z2855 u103 103) u117 117) 119),(R Z1505 u29 29),(R Z1505 u29 29)⟩⟩,⟨⟨Z433,(R u57 Z2081 57),Z3437,Z433⟩,⟨Z863,(R u127 (R u111 Z2424 111) 127),Z3860,Z863⟩,⟨Z1312,Z2664,Z4008,Z1312⟩,⟨(R u1 Z1644 1),(R u57 Z2926 57),(R u1 Z1644 1),(R u1 Z1644 1)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1754,(R (R Z3102 u122 122) u123 123),(R u6 (R u1 Z42 1) 6)⟩,⟨Z553,Z2225,Z3641,Z553⟩,⟨Z975,Z2557,Z3908,Z975⟩,⟨(R u91 Z1402 91),Z2690,Z4109,(R u91 Z1402 91)⟩⟩,⟨⟨(R u70 Z273 70),Z1852,Z3277,(R u70 Z273 70)⟩,⟨(R u6 Z653 6),Z2268,Z3733,(R u6 Z653 6)⟩,⟨(R u70 Z1102 70),(R Z2615 u55 55),Z3944,(R u70 Z1102 70)⟩,⟨Z1427,Z2765,(R Z4145 u48 48),Z1427⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u7 Z1971 7),Z3352,(R u71 (R u70 Z345 70) 71)⟩,⟨(R u1 Z806 1),Z2346,Z3806,(R u1 Z806 1)⟩,⟨Z1181,Z2651,Z3982,Z1181⟩,⟨(R u93 Z1514 93),(R Z2882 u55 55),(R u93 Z1514 93),(R u93 Z1514 93)⟩⟩,⟨⟨(R Z469 u106 106),Z2132,Z3509,(R Z469 u106 106)⟩,⟨Z894,(R u111 Z2470 111),Z3864,Z894⟩,⟨(R (R Z1319 u89 89) u122 122),Z2674,Z4035,(R (R Z1319 u89 89) u122 122)⟩,⟨(R u65 Z1675 65),(R u121 Z2942 121),(R u65 Z1675 65),(R u65 Z1675 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1701,Z3052,(R u65 Z23 65)⟩,⟨Z481,(R Z2143 u58 58),Z3564,Z481⟩,⟨(R Z919 u27 27),(R u57 Z2497 57),Z3875,(R Z919 u27 27)⟩,⟨Z1375,Z2679,Z4044,Z1375⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1799,Z3158,(R u7 (R u1 Z89 1) 7)⟩,⟨Z577,Z2237,Z3707,Z577⟩,⟨Z1000,(R Z2566 u58 58),Z3922,Z1000⟩,⟨(R u91 Z1407 91),(R Z2721 u55 55),(R (R Z4118 u106 106) u117 117),(R u91 Z1407 91)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u6 Z1909 6),Z3319,(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z723 71),(R Z2275 u106 106),Z3776,(R u71 Z723 71)⟩,⟨(R u7 Z1122 7),(R u119 Z2621 119),(R Z3958 u106 106),(R u7 Z1122 7)⟩,⟨(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),(R Z2801 u117 117),(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z405 65),(R Z2060 u103 103),Z3376,(R u65 Z405 65)⟩,⟨(R Z840 u89 89),Z2365,Z3830,(R Z840 u89 89)⟩,⟨Z1269,Z2656,Z3996,Z1269⟩,⟨Z1609,Z2901,Z1609,Z1609⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1716,(R Z3076 u58 58),(R u65 Z31 65)⟩,⟨(R u91 Z519 91),(R Z2193 u47 47),Z3570,(R u91 Z519 91)⟩,⟨(R u91 Z929 91),(R u121 Z2516 121),Z3897,(R u91 Z929 91)⟩,⟨Z1389,Z2683,Z4092,Z1389⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1823,(R Z3181 u58 58),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z622 93),Z2255,Z3713,(R u93 Z622 93)⟩,⟨(R (R Z1025 u5 5) u29 29),Z2586,Z3928,(R (R Z1025 u5 5) u29 29)⟩,⟨(R u91 Z1411 91),Z2754,Z4129,(R u91 Z1411 91)⟩⟩,⟨⟨(R u71 Z311 71),(R u6 Z1923 6),Z3331,(R u71 Z311 71)⟩,⟨Z771,(R u111 Z2306 111),Z3783,Z771⟩,⟨(R u119 (R u71 Z1152 71) 119),(R u119 Z2633 119),(R Z3964 u48 48),(R u119 (R u71 Z1152 71) 119)⟩,⟨Z1494,(R u127 (R u119 Z2837 119) 127),Z1494,Z1494⟩⟩,⟨⟨Z425,(R u57 Z2072 57),Z3433,Z425⟩,⟨Z856,(R u127 (R u111 Z2414 111) 127),Z3854,Z856⟩,⟨(R Z1295 u58 58),Z2661,Z4002,(R Z1295 u58 58)⟩,⟨(R (R Z1638 u95 95) u128 128),(R u57 Z2923 57),(R (R Z1638 u95 95) u128 128),(R (R Z1638 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z1748,(R (R (R Z3099 u122 122) u123 123) u128 128),Z35⟩,⟨Z545,(R u111 Z2203 111),Z3619,Z545⟩,⟨Z947,(R u121 Z2529 121),Z3902,Z947⟩,⟨Z1393,Z2687,Z4098,Z1393⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1849,(R (R (R Z3207 u122 122) u125 125) u128 128),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z648 6),Z2259,Z3719,(R u6 Z648 6)⟩,⟨(R u6 Z1077 6),(R Z2592 u122 122),Z3936,(R u6 Z1077 6)⟩,⟨Z1418,Z2758,(R (R Z4142 u48 48) u117 117),Z1418⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u70 Z1950 70),Z3339,(R u71 (R u70 Z342 70) 71)⟩,⟨Z792,Z2334,Z3789,Z792⟩,⟨Z1172,Z2648,Z3974,Z1172⟩,⟨(R u93 Z1508 93),Z2859,(R u93 Z1508 93),(R u93 Z1508 93)⟩⟩,⟨⟨Z434,(R u57 Z2083 57),Z3489,Z434⟩,⟨Z868,(R u127 (R u111 Z2427 111) 127),Z3861,Z868⟩,⟨(R Z1316 u89 89),Z2665,Z4010,(R Z1316 u89 89)⟩,⟨(R u1 Z1650 1),(R u57 Z2927 57),(R u1 Z1650 1),(R u1 Z1650 1)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1760,(R (R Z3103 u123 123) u128 128),(R u70 (R u65 Z62 65) 70)⟩,⟨Z560,Z2226,Z3653,Z560⟩,⟨Z977,Z2560,Z3914,Z977⟩,⟨(R u91 Z1403 91),Z2691,(R Z4113 u106 106),(R u91 Z1403 91)⟩⟩,⟨⟨(R u70 Z274 70),(R Z1874 u5 5),Z3279,(R u70 Z274 70)⟩,⟨(R u70 Z667 70),Z2269,Z3735,(R u70 Z667 70)⟩,⟨(R u70 Z1103 70),(R Z2616 u55 55),Z3946,(R u70 Z1103 70)⟩,⟨(R u93 Z1462 93),Z2766,Z4149,(R u93 Z1462 93)⟩⟩,⟨⟨Z368,Z2011,Z3353,Z368⟩,⟨(R u65 Z821 65),Z2348,Z3823,(R u65 Z821 65)⟩,⟨Z1207,Z2652,Z3984,Z1207⟩,⟨(R u93 Z1516 93),(R Z2884 u55 55),(R u93 Z1516 93),(R u93 Z1516 93)⟩⟩,⟨⟨(R Z472 u106 106),(R Z2138 u58 58),Z3512,(R Z472 u106 106)⟩,⟨Z896,(R Z2487 u128 128),Z3866,Z896⟩,⟨(R (R Z1320 u89 89) u122 122),Z2675,Z4036,(R (R Z1320 u89 89) u122 122)⟩,⟨(R u65 Z1676 65),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),(R u65 Z1676 65),(R u65 Z1676 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1850364 ok1850364)
