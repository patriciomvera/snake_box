import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2442044 : Store4 := (node (node (node (node (node (lf 155653) (lf 12013838499) (lf 6778626117) (lf 16980476124)) (node (lf 139271) (lf 26940786663461) (lf 5570600981) (lf 3195211)) (node (lf 810731505810817156) (lf 26941189365801) (lf 123710025212113) (lf 117657945423896)) (node (lf 88521223348365) (lf 104465887019174) (lf 68726792478765) (lf 105565599039546))) (node (node (lf 4630683653) (lf 55528894308389) (lf 40136939708425) (lf 3326211)) (node (lf 3288473609) (lf 10994736874783114616866) (lf 972895731106496662) (lf 3342691)) (node (lf 118207768879251) (lf 106114751783081) (lf 15504007331) (lf 125354795368476)) (node (lf 6375858207) (lf 104466155389082) (lf 7449960551) (lf 13422420040))) (node (node (lf 581639) (lf 125905692598437) (lf 8560262138234951729288) (lf 3277079)) (node (lf 10403094675) (lf 130304007577771) (lf 119311441666201) (lf 11543085063)) (node (lf 396330512580509704) (lf 3959840803) (lf 61029808365607) (lf 98967589650476)) (node (lf 18143888220177) (lf 106115691372719) (lf 974931) (lf 17047404630))) (node (node (lf 110511187370117) (lf 88858040197222780681601030) (lf 909391) (lf 3195179)) (node (lf 1677893637) (lf 3154468903) (lf 1567320846287601692) (lf 1835143)) (node (lf 87421711769747) (lf 12148162724) (lf 128108541542600) (lf 117659824472116)) (node (lf 123705863938193) (lf 4362584112) (lf 7986798679) (lf 123705863938193)))) (node (node (node (lf 1204357) (lf 8338730055520019054755) (lf 13423386756) (lf 17114579134)) (node (lf 647199) (lf 26391030824968) (lf 50583441129492) (lf 3342667)) (node (lf 30238247673875) (lf 4362477615) (lf 1013431976714698912) (lf 138548666662936)) (node (lf 990879889489084564) (lf 855784546461073558) (lf 8389501005) (lf 15033909306))) (node (node (lf 11074084997) (lf 55528357404677) (lf 48933703852041) (lf 3326217)) (node (lf 10805715085) (lf 102815948431523) (lf 5973401673) (lf 3285391)) (node (lf 100615985488019) (lf 106114751733905) (lf 59930162274341) (lf 94569274638376)) (node (lf 14966595743) (lf 35738356244527) (lf 140203773452463) (lf 138551887888456))) (node (node (lf 1630343) (lf 99517413499013) (lf 876621) (lf 3277083)) (node (lf 7748434236364146507923) (lf 97318390243469) (lf 1827037) (lf 12214255623)) (node (lf 84122774184073) (lf 12148170915) (lf 531481387455791142) (lf 109962706092076)) (node (lf 10625473221738958618640) (lf 140200686117023) (lf 1007667) (lf 2080992))) (node (node (lf 110512261177481) (lf 127004935774371) (lf 12396576851988690042896) (lf 3211583)) (node (lf 3557007381) (lf 7449600047) (lf 139103322218653) (lf 16912539772)) (node (lf 102815008776339) (lf 12148048020) (lf 7315742819) (lf 138550545711156)) (node (lf 123708011454617) (lf 106115624206496) (lf 8389615675) (lf 123708011454617)))) (node (node (node (lf 1335443) (lf 55528088969251) (lf 12027664488512367419398) (lf 3187075)) (node (lf 1302673) (lf 1044931881915957412) (lf 1761367) (lf 3342673)) (node (lf 30238650327059) (lf 35737416605713) (lf 6913040483) (lf 98966515908636)) (node (lf 1302559) (lf 549473243359494170) (lf 68726792429613) (lf 109964048269376))) (node (node (lf 11074183301) (lf 88255274414894044026257412) (lf 396360752573218824) (lf 3211535)) (node (lf 14027071633) (lf 1417261) (lf 48934106505241) (lf 3187075)) (node (lf 7895918115861830975622) (lf 1466419) (lf 59380406452260) (lf 105564391079976)) (node (lf 12819095703) (lf 34638576148527) (lf 7382859856) (lf 15301640271))) (node (node (lf 22541666230281) (lf 1368103) (lf 6241787981) (lf 3244321)) (node (lf 1677893651) (lf 8707655931444491223180) (lf 1826971) (lf 12885426183)) (node (lf 7969714099905612644488) (lf 12282388627) (lf 1071984270166999206) (lf 125355869110316)) (node (lf 123705863954589) (lf 140200551866543) (lf 549504032302579762) (lf 17047535718))) (node (node (lf 24740957888517) (lf 100617059360931) (lf 712787) (lf 3350935)) (node (lf 99516071190675) (lf 16040468655) (lf 1576312102153994270) (lf 92369177608216)) (node (lf 18143888236565) (lf 34638307581975) (lf 7181459499) (lf 109963377180726)) (node (lf 1335331) (lf 106115624206496) (lf 68727664902236) (lf 1335331)))) (node (node (node (lf 2483101701) (lf 29140078370853) (lf 117661167575174) (lf 3252619)) (node (lf 1433759) (lf 1044931881915941000) (lf 4353827965996922093590) (lf 3211615)) (node (lf 84023517438318590189256710) (lf 3288670225) (lf 6913024035) (lf 109961632350236)) (node (lf 6375612447) (lf 105015911211163) (lf 16913375460) (lf 125357211287616))) (node (node (lf 1105927) (lf 99517413499043) (lf 128107668971721) (lf 3326223)) (node (lf 1543675923) (lf 486415151055323148) (lf 729113) (lf 10469212167)) (node (lf 18143619768341) (lf 3557187603) (lf 1062975421309026468) (lf 15033761832)) (node (lf 1318945) (lf 106115691405495) (lf 7382630448) (lf 15034138710))) (node (node (lf 79791760533807327459983364) (lf 30239724216359) (lf 7315628109) (lf 3309861)) (node (lf 15944596496389) (lf 1433647) (lf 8389369933) (lf 1105999)) (node (lf 972865490711117960) (lf 3557179428) (lf 128108608659657) (lf 102266661453876)) (node (lf 88521223381137) (lf 7084410014100092207262) (lf 15168323762) (lf 88521223381137))) (node (node (lf 95117487743109) (lf 6715398561535624495238) (lf 14430134419) (lf 3211591)) (node (lf 99516071190661) (lf 12819226791) (lf 140202833862871) (lf 102264782405656)) (node (lf 51129505521677) (lf 531454995955236886) (lf 8389501035) (lf 125356540198966)) (node (lf 6644080675) (lf 55530505183301) (lf 8389492828) (lf 6644080675))))) (node (node (node (node (lf 286727) (lf 11476983971) (lf 6778560517) (lf 140203773386943)) (node (lf 253969) (lf 26391030841380) (lf 6241853461) (lf 3244363)) (node (lf 810733704834072708) (lf 35737416622125) (lf 123710025179345) (lf 15033630744)) (node (lf 121506572181645) (lf 104465887019158) (lf 8389501029) (lf 109963645616186))) (node (node (lf 4630814725) (lf 55528088969221) (lf 44535120453641) (lf 3350935)) (node (lf 5435957257) (lf 10994736881380318601250) (lf 999917878962077846) (lf 3178861)) (node (lf 100615985504407) (lf 106114751766697) (lf 126459139874978) (lf 126454307012636)) (node (lf 10805829787) (lf 102816283967642) (lf 7449960495) (lf 117661166649416))) (node (node (lf 1122439) (lf 99517145063557) (lf 8560262142083443769480) (lf 3326231)) (node (lf 12013707411) (lf 95119232770189) (lf 123709622395033) (lf 11543830572)) (node (lf 396334361072549896) (lf 3959840787) (lf 61029808136231) (lf 100067101294636)) (node (lf 35736342732825) (lf 106115691372703) (lf 974899) (lf 15302656100))) (node (node (lf 110512261111941) (lf 88859811120685952352403462) (lf 1712209) (lf 3260715)) (node (lf 3556974613) (lf 4228243499) (lf 16980386013) (lf 15301640199)) (node (lf 102815008792731) (lf 12148162708) (lf 128108541542568) (lf 15033860148)) (node (lf 123708011454621) (lf 4362584096) (lf 7986798647) (lf 123708011454621)))) (node (node (node (lf 1335429) (lf 1351717) (lf 15302434948) (lf 140203706269886)) (node (lf 647215) (lf 97318121824393) (lf 48384015106068) (lf 3178833)) (node (lf 47830433718291) (lf 35737416605737) (lf 1013431976446263456) (lf 17046896664)) (node (lf 990879889489084556) (lf 1531963) (lf 8389500973) (lf 125356808634426))) (node (node (lf 13221568645) (lf 55528894275589) (lf 396360752573235268) (lf 3178765)) (node (lf 10805715081) (lf 95669055742114) (lf 729175) (lf 3309935)) (node (lf 118209782145171) (lf 797232803100295312) (lf 59380406698052) (lf 98967321215016)) (node (lf 10671579287) (lf 35738356244511) (lf 16040902830) (lf 17047289928))) (node (node (lf 1122313) (lf 125906229502117) (lf 876623) (lf 3326235)) (node (lf 1220629) (lf 130304007577741) (lf 1810643) (lf 12214919222)) (node (lf 119307280507029) (lf 12148170899) (lf 531485236082032678) (lf 11543371820)) (node (lf 10625612834976808796176) (lf 105015911309487) (lf 811091) (lf 138553766936676))) (node (node (lf 110512261243017) (lf 100617059377319) (lf 123709085524113) (lf 3244351)) (node (lf 3556941829) (lf 11879702699) (lf 138553499295900) (lf 2080775)) (node (lf 12550627475) (lf 1499191) (lf 7315742763) (lf 17047126068)) (node (lf 123708011454609) (lf 12953567408) (lf 8255266875) (lf 123708011454609)))) (node (node (node (lf 89070240841860) (lf 29140078338083) (lf 12027736546106405347334) (lf 3195139)) (node (lf 1433745) (lf 8560081976655523119240) (lf 48934106488855) (lf 3178845)) (node (lf 47832446984211) (lf 4362477613) (lf 7181475939) (lf 100066027552796)) (node (lf 2214846491) (lf 549473243359428634) (lf 68726792233005) (lf 12885549120))) (node (node (lf 13221666949) (lf 95119098552483) (lf 119311039013061) (lf 3244303)) (node (lf 14027202705) (lf 59926672416811) (lf 5973401625) (lf 3219847)) (node (lf 7896026202252887867526) (lf 3691421747) (lf 1062977070778040484) (lf 109962437656616)) (node (lf 14966579351) (lf 34638576148511) (lf 7382859824) (lf 15435874383))) (node (node (lf 40134926016521) (lf 25841275035683) (lf 7315529805) (lf 3277089)) (node (lf 29139004465171) (lf 1062946280693907596) (lf 1728667) (lf 12886007872)) (node (lf 972865490711134356) (lf 12550824099) (lf 1044962122311188646) (lf 138550008840236)) (node (lf 106113677910169) (lf 140200551866527) (lf 1859795) (lf 17047715964))) (node (node (lf 42334217805837) (lf 127005338427555) (lf 679955) (lf 3178821)) (node (lf 99516339626131) (lf 11745452199) (lf 15101321431) (lf 94568200896536)) (node (lf 51129505521691) (lf 279253416822489110) (lf 4501501009324950700074) (lf 12214460470)) (node (lf 2617548835) (lf 12953452704) (lf 8389607532) (lf 2617548835)))) (node (node (node (lf 4630585349) (lf 24741763391493) (lf 126457260597382) (lf 3260675)) (node (lf 95668115996806) (lf 1400875) (lf 4353854988144777674774) (lf 3277151)) (node (lf 84023517546408279781031942) (lf 4362477585) (lf 13060772241828668530722) (lf 10469629980)) (node (lf 2080595991) (lf 855786745484361882) (lf 15906668716) (lf 126456722931776))) (node (node (lf 73735) (lf 125906229436579) (lf 8560262142083443769540) (lf 3277077)) (node (lf 1812127763) (lf 486415151055273996) (lf 5973286937) (lf 10470088732)) (node (lf 13745439023113) (lf 3959873587) (lf 1062977070777794724) (lf 125355600674856)) (node (lf 18144022470681) (lf 106115691405487) (lf 7248412720) (lf 125358687682646))) (node (node (lf 92918464454789) (lf 56628540153895) (lf 663631) (lf 3211559)) (node (lf 29139004497941) (lf 3288719399) (lf 6241755165) (lf 14362001415)) (node (lf 1269787) (lf 3557179412) (lf 128108608659625) (lf 105565196386356)) (node (lf 106113677893785) (lf 9371810785588751483038) (lf 974951) (lf 106113677893785))) (node (node (lf 95118293082253) (lf 8486285992611741450374) (lf 1728659) (lf 3227975)) (node (lf 99516339626117) (lf 16040452263) (lf 123710025162911) (lf 105563317338136)) (node (lf 88521223397517) (lf 531458844581478422) (lf 7315742765) (lf 126456051843126)) (node (lf 2886000675) (lf 6778593349) (lf 16980476124) (lf 2886000675))))) (node (node (node (node (lf 1161947396767268868) (lf 12013887651) (lf 11953940561512800755716) (lf 17114710238)) (node (lf 385041) (lf 22542538801160) (lf 6241689621) (lf 3260747)) (node (lf 810733705035423876) (lf 35737416622121) (lf 8302034753247350751392) (lf 125354526933016)) (node (lf 720662262378037388) (lf 100617260679318) (lf 7315693645) (lf 12482895930))) (node (node (lf 2508919334607006007301) (lf 29140078338053) (lf 48933166964745) (lf 3211529)) (node (lf 3288604689) (lf 96218878664867) (lf 999917328870719638) (lf 3211631)) (node (lf 118208171548823) (lf 97318390276241) (lf 1876069) (lf 138548935098396)) (node (lf 10805829783) (lf 1564735) (lf 7449927727) (lf 15034024008))) (node (node (lf 1237127) (lf 125906229469349) (lf 8560262142083443753096) (lf 3195163)) (node (lf 10403111059) (lf 130303739125925) (lf 119311374549144) (lf 12080021511)) (node (lf 396334361072533512) (lf 12282405043) (lf 531485236082262086) (lf 102266124582956)) (node (lf 35736342732817) (lf 140200686117047) (lf 1007715) (lf 15436873830))) (node (node (lf 92919001391241) (lf 96218610196643) (lf 5436448841) (lf 3309867)) (node (lf 29139004465157) (lf 4228243495) (lf 15101304989) (lf 15301927012)) (node (lf 102814874558611) (lf 99517749035156) (lf 128108407095464) (lf 125356405981236)) (node (lf 106113677861009) (lf 35738289045536) (lf 7986667575) (lf 106113677861009)))) (node (node (node (lf 1204359) (lf 24741763391523) (lf 1630279) (lf 140203706269886)) (node (lf 9961593105864873607174) (lf 128104984289447) (lf 50583038361620) (lf 3211601)) (node (lf 30238650343447) (lf 26941055115281) (lf 1013430876934635680) (lf 92369446043676)) (node (lf 990878240020267148) (lf 279255615845777434) (lf 7315497005) (lf 138550948364346))) (node (node (lf 10000375941) (lf 88253503491431971867082756) (lf 396356904081195016) (lf 3326221)) (node (lf 11879456905) (lf 102266259734699) (lf 5973401625) (lf 3342703)) (node (lf 118209782210711) (lf 864788446912544912) (lf 59380406698020) (lf 100066832859176)) (node (lf 12819095707) (lf 35738356211759) (lf 7449976913) (lf 14362001487))) (node (node (lf 22541666164741) (lf 125906229436549) (lf 181426532761676) (lf 3178785)) (node (lf 15944596496403) (lf 792728653582860428) (lf 1810587) (lf 12482723847)) (node (lf 119307280507017) (lf 12550856883) (lf 131407143297191) (lf 117659287601196)) (node (lf 88521357631641) (lf 105015911309471) (lf 811059) (lf 17047519332))) (node (node (lf 7379382255801213173892) (lf 127005338443943) (lf 14027391120) (lf 3277119)) (node (lf 83417800140907063963435012) (lf 11879702695) (lf 1826911) (lf 2080903)) (node (lf 837756402579759250) (lf 34638307680295) (lf 7449960547) (lf 102266795671606)) (node (lf 8264866511433774596240) (lf 12953567392) (lf 2072701) (lf 8264866511433774596240)))) (node (node (node (lf 1089541) (lf 55528357404707) (lf 12027736550504854511622) (lf 3219847)) (node (lf 1302663) (lf 1044928033423917192) (lf 4353854988144777773126) (lf 3244381)) (node (lf 47832447049751) (lf 35737416572945) (lf 6778806307) (lf 102265050841116)) (node (lf 2214846487) (lf 549471593488007194) (lf 110016824868412175078228012) (lf 117660629778496))) (node (node (lf 13221798021) (lf 99517145063587) (lf 128107132035269) (lf 3260687)) (node (lf 7674638256168252833928) (lf 216197523944275980) (lf 729161) (lf 10200743943)) (node (lf 7896026205551422750854) (lf 3959857203) (lf 8707908163813707907236) (lf 11274936360)) (node (lf 14966841503) (lf 11732417495893935505438) (lf 60480387940400) (lf 16912449615))) (node (node (lf 40134926082057) (lf 30239321546787) (lf 6241755205) (lf 3178789)) (node (lf 1946329107) (lf 1062944631225090188) (lf 122060556353690) (lf 13422362631)) (node (lf 972861642219094152) (lf 12550824083) (lf 1071984270166769830) (lf 17047060524)) (node (lf 123705863954585) (lf 140200551833775) (lf 1859763) (lf 123705863954585))) (node (node (lf 9887797112474236461060) (lf 127005875298467) (lf 5839151123) (lf 3227973)) (node (lf 86321931657349) (lf 12819226795) (lf 17114603743) (lf 98966247473176)) (node (lf 51129237069845) (lf 531458844581576742) (lf 1941613) (lf 117659958689846)) (node (lf 2885984291) (lf 1613893) (lf 8389607516) (lf 2885984291)))) (node (node (node (lf 2483134469) (lf 55528357437477) (lf 126458200121478) (lf 3285391)) (node (lf 1187857) (lf 58827831877675) (lf 999917878962176198) (lf 3318163)) (node (lf 87421443301523) (lf 97318524526761) (lf 15504023779) (lf 117658213859356)) (node (lf 4228112407) (lf 104466155454634) (lf 16913375404) (lf 138551351017536))) (node (node (lf 188423) (lf 99517413531813) (lf 7969930299079227113608) (lf 3211543)) (node (lf 3025491222364862709779) (lf 97318390292645) (lf 123709622509769) (lf 11274616839)) (node (lf 18143619751945) (lf 3691405347) (lf 1892455) (lf 138549740404776)) (node (lf 35736342749213) (lf 106115691405471) (lf 1007735) (lf 126458199326806))) (node (node (lf 110510650499205) (lf 56628540137507) (lf 647239) (lf 3309863)) (node (lf 1946361877) (lf 4228259887) (lf 8389369885) (lf 14362402902)) (node (lf 32437539397651) (lf 29140413874196) (lf 128108608430249) (lf 109963242962996)) (node (lf 123705863938201) (lf 1581121) (lf 974935) (lf 123705863938201))) (node (node (lf 95118293049477) (lf 8486322024707295297670) (lf 6241804357) (lf 3342663)) (node (lf 702645114753925252) (lf 16040583343) (lf 140202833862815) (lf 109961363914776)) (node (lf 121506840682651) (lf 105015642742935) (lf 68726792478821) (lf 138550679928886)) (node (lf 11208532131) (lf 4899512325) (lf 2072812) (lf 11208532131))))) (node (node (node (node (lf 1106053) (lf 15235113123) (lf 125907571875973) (lf 17114710206)) (node (lf 647185) (lf 26391030841352) (lf 50583441129540) (lf 3293515)) (node (lf 1237015) (lf 3288719401) (lf 1013431976714764448) (lf 126454038577176)) (node (lf 8117288054694580748428) (lf 104465886920854) (lf 7315693613) (lf 117660227125306))) (node (node (lf 10000343173) (lf 55528894341157) (lf 44535120437257) (lf 3227913)) (node (lf 5436088337) (lf 102816082665643) (lf 1777753) (lf 3244399)) (node (lf 118209782161559) (lf 106114751766673) (lf 55531981545509) (lf 17046929436)) (node (lf 12819112095) (lf 35738356244535) (lf 13503516619794991923246) (lf 125357748158536))) (node (node (lf 1368199) (lf 125905424130181) (lf 647245) (lf 3244315)) (node (lf 12013756563) (lf 130303739125901) (lf 123159866572952) (lf 12080701492)) (node (lf 88520954929301) (lf 12550840499) (lf 531485236082262054) (lf 105564659515436)) (node (lf 35736342700049) (lf 140200686117039) (lf 1007699) (lf 16913268860))) (node (node (lf 110511187435657) (lf 100616656707747) (lf 5436416017) (lf 3326251)) (node (lf 1946329093) (lf 7449468967) (lf 16980353181) (lf 16912449543)) (node (lf 12550643867) (lf 99517749035156) (lf 7449976939) (lf 126455917625396)) (node (lf 123705863905425) (lf 4362469408) (lf 8389615723) (lf 123705863905425)))) (node (node (node (lf 1335431) (lf 29139809902627) (lf 56630687899719) (lf 3162371)) (node (lf 1187975) (lf 792726454291169416) (lf 50583441014804) (lf 3244369)) (node (lf 47832447000599) (lf 3288703017) (lf 1859683) (lf 94568469331996)) (node (lf 990879889489035404) (lf 549473243359494186) (lf 68726792429645) (lf 17047175226))) (node (node (lf 13221601413) (lf 88255274378863047984037892) (lf 396360752573235208) (lf 3162383)) (node (lf 11879587985) (lf 102266259726498) (lf 5973401673) (lf 3252619)) (node (lf 6715326495144419672198) (lf 864788446912512144) (lf 55531914428452) (lf 102265856147496)) (node (lf 14966579355) (lf 35738356211743) (lf 7315529777) (lf 1835087))) (node (node (lf 40134925950981) (lf 8412490009117514285188) (lf 5436448837) (lf 3211553)) (node (lf 29138736029715) (lf 1062946280693907620) (lf 1827027) (lf 12483354682)) (node (lf 720660063086346376) (lf 12282388643) (lf 1071984270166999238) (lf 15033794604)) (node (lf 106113677910173) (lf 140200551866551) (lf 679987) (lf 138553901154406))) (node (node (lf 7379454313395251101828) (lf 127005875314855) (lf 1728595) (lf 3326271)) (node (lf 86321931657363) (lf 12819243183) (lf 192420910841886) (lf 85772107743256)) (node (lf 1286173) (lf 30239992635415) (lf 8255299691) (lf 105565330604086)) (node (lf 8265006124671624773776) (lf 106115624206496) (lf 68727732019293) (lf 8265006124671624773776)))) (node (node (node (lf 1409359877) (lf 55528894275619) (lf 127008023060679) (lf 3227907)) (node (lf 1433735) (lf 1044931881915957384) (lf 4353854988144777773078) (lf 3277149)) (node (lf 84022336846697872777953286) (lf 4362477609) (lf 7181492323) (lf 105563585773596)) (node (lf 4228128799) (lf 4501284809600976371738) (lf 139104127590573) (lf 15033958464))) (node (node (lf 7231862348606289805445) (lf 125905424130211) (lf 128107668906181) (lf 3293455)) (node (lf 1204243) (lf 486415151055323172) (lf 5973286937) (lf 10201653272)) (node (lf 1253401) (lf 3557187619) (lf 1044961022799544484) (lf 117659019165736)) (node (lf 8191210140627843104918) (lf 11732412989545260630046) (lf 60480387940400) (lf 2080847))) (node (node (lf 79790579942186610048679940) (lf 56627600613411) (lf 7315497029) (lf 3227941)) (node (lf 3556941843) (lf 1062946280693858444) (lf 1810525) (lf 13422878792)) (node (lf 972865490711134344) (lf 1482805) (lf 1071983720075411622) (lf 100067638165556)) (node (lf 123708011454623) (lf 140200551833759) (lf 1728691) (lf 123708011454623))) (node (node (lf 86321394720901) (lf 127005875364007) (lf 1761491) (lf 3342661)) (node (lf 99516339658901) (lf 16040452267) (lf 15101321375) (lf 100065759117336)) (node (lf 51129505521685) (lf 531458844581576726) (lf 7315742821) (lf 15033876534)) (node (lf 3422855203) (lf 5167980613) (lf 68727664902236) (lf 3422855203)))) (node (node (node (lf 2483200005) (lf 29139809902597) (lf 1646665) (lf 3293443)) (node (lf 2214731785) (lf 32438747488291) (lf 999917878962176150) (lf 3342687)) (node (lf 100615582834835) (lf 106114751783085) (lf 15369789603) (lf 15033663516)) (node (lf 6375596055) (lf 104466155454618) (lf 1957999) (lf 17047224384))) (node (node (lf 319495) (lf 95119098552453) (lf 8560226109437932765320) (lf 3227927)) (node (lf 10134659219) (lf 97318390292621) (lf 123709622509721) (lf 11275395112)) (node (lf 396334361072549908) (lf 3691405331) (lf 61029808365639) (lf 17047027752)) (node (lf 35736342749209) (lf 140200686117051) (lf 974947) (lf 138552827412566))) (node (node (lf 92919001325701) (lf 56628540203047) (lf 778319) (lf 3326247)) (node (lf 29138736029701) (lf 7449485359) (lf 68725718491165) (lf 1835015)) (node (lf 1270031589472165906) (lf 3557064724) (lf 128108474212521) (lf 12080242740)) (node (lf 106113677893777) (lf 35738356162593) (lf 974903) (lf 106113677893777))) (node (node (lf 94568470126724) (lf 1384489) (lf 6241804309) (lf 3162443)) (node (lf 810733705035423890) (lf 1450033) (lf 17114587351) (lf 10201194520)) (node (lf 86322065875085) (lf 855784546461073558) (lf 59930565189677) (lf 17047142454)) (node (lf 11476967587) (lf 55530236715013) (lf 2072796) (lf 11476967587))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdda3eac31307c1 0x151a3ebc4970b9e 0x26a12fc25f0b4a 0xb4a3ecc1e103a2) (w 0x17a42f947db8732 0x185c35786828fbb 0xd6a3efc005089a 0x11dc25247e18666)) (q (w 0x186630c86168fc7 0x1acc31847e5800a 0x1f9e002808d0c26 0x1fa60048011049d) (w 0xd623f5c33506b5 0xfd424547ed8442 0x1fc6101827c8fdf 0xd623f9c22706b1))) (q (q (w 0x79404d47f58432 0x188c31c41d383a6 0x1fde33e8639811a 0x17c23fcc07b05ad) (w 0x17341bc47fb89ae 0x26a3fec5e30a8e 0x102429b47ff83ce 0x200e12d85469003)) (q (w 0x4a402c5750bf9 0x934009480786a2 0x70c1f348098476 0x14742ad85509017) (w 0x203e1a28382901b 0xe0a408c0310025 0x1acc3404813823e 0x2056046844d0c62)))) (q (q (q (w 0x205e2af82450529 0x206626181e902ad 0x198e32486a90cc5 0x1d4240dc6cf0025) (w 0x165c300481d847a 0x19863598660903f 0xa3a410c5970bf9 0xd8a411c323047a)) (q (w 0x1912412c34b01e2 0x13742fc46458d66 0x12ac238848a904f 0x20ae20584409053) (w 0xe7a416c34906c1 0x8d41b0482f877e 0x20ce190809a9063 0x20d6133834f0709))) (q (q (w 0xbbc41bc1a70135 0xef61de809a9073 0x14ba41dc3c50c0d 0xccc1ae483d8a22) (w 0x21062a6860c907f 0x1e22421c5e90be9 0x105c2504845874e 0x21260d48608908f)) (q (w 0xe0a425c26f0529 0x135c2fd484d87ae 0x8e41b045fb8aea 0x214611c8366909f) (w 0x26a429c2370529 0xd4c009485585ea 0xe941cf485786aa 0x216e135809a90b3))))) (q (q (q (q (w 0x217614b81fd0531 0x217e1e383c90135 0xa9c1d0486187da 0x7743cb48638136) (w 0x219e2ee87b890cb 0xa8a434c4e90bfd 0xad615a82bb0ad6 0xdfe13583cb06fd)) (q (w 0x2152435c3cf0705 0x21561cf83a3034e 0xeec1de486d8346 0x188e3118688877b) (w 0xf341c1486f889a 0x21ce15483a290e3 0xa3a43ac4f90a0d 0x139c30048778466))) (q (q (w 0x21ee0b1809a90f3 0x1822403c34f100d 0xf4c04d487d89f2 0x18243e4487f87a2) (w 0x22060ea81a9034e 0x2192441c24506c9 0x13f4304486583b6 0x221e1e5839c910b)) (q (w 0x222619d83a70721 0x26a445c6810899 0x105c252488d854e 0x223e2ba8600894b) (w 0x221a43dc2a710f5 0xf341cf4887854e 0x2246443809b02c6 0xe72449c5c90be9)))) (q (q (q (w 0xc8c43b48958552 0xd6c2e7848a90ef 0x7360e6809a912f 0x28c215489983b2) (w 0x11c424b489b885a 0x10742ae8418913b 0x22863598612913f 0xd62451c5110a59)) (q (w 0x49c42348a5866a 0x184433f844c914f 0x2bc178809a8c23 0x22a61e286088cff) (w 0x26a455c1b907c5 0x11dc24e48ad8246 0x26a458c4f3115f 0x6a60d488b3815e))) (q (q (w 0x17ca45ac2470529 0x1aa433648b78b06 0x2341db866d8c6a 0x22ee1a383609173) (w 0x22f60f2832907e1 0x22fe1a683b9073d 0xa12460c0e306bd 0x96c14148c384b6)) (q (w 0x14b42e285f2918b 0xf401f8378918f 0x232e2c587dc9193 0x23362f1825b06e9) (w 0x147420b85590aa5 0x23460938384919f 0x10220eac1d50ffd 0x91c14a85370056)))))) (q (q (q (q (q (w 0x1ffe19a87f48057 0x10ac2cf840d0aad 0x171429648d38b72 0x14da46bc5f711ab) (w 0x12ec0a048d9880e 0x80c15748db80aa 0xec41ba48dd85e6 0x18c404688df84b2)) (q (w 0x177c00286130c2a 0x185619d8109021a 0x1876226861d0d09 0xe02342c21b0511) (w 0xa6c1ca48e184ce 0x14ca471c2d502b6 0x49c1c148e58ab6 0x23a62ed87d091cf))) (q (q (w 0x12dc475c0550289 0x23be1d2838091db 0x122a478c31307cd 0x14b2479c52f0b96) (w 0x14c247ac5110b0e 0x49c25048f787f6 0x23ee288852a91f3 0x1dfa47ec6830899)) (q (w 0x4ac1c248ff8bbe 0xcec1d388cc9203 0x241612583669207 0x1222483c24506c1) (w 0x14430a490988e2 0xe02485c145027e 0xbac156490d84de 0x1a2c358862e85d7)))) (q (q (q (w 0x18c4046490f811a 0x24462c1852a8c63 0x244e193831f0135 0xdda48ac40f0a91) (w 0xa1a48bc10f0bca 0x173c244491984a2 0x14e248ec35d1237 0x23ea48fc3f50aea)) (q (w 0x88441f48fb87f6 0x43408487e69243 0x249619983589247 0x22c2493c5c70911) (w 0x14643ef4929882e 0x16843ef492b8a2e 0x24ac2a4854504ba 0x1ac220492d87fa))) (q (q (w 0x3d40778012925f 0x24ce07181449263 0xe141c182f9106d 0x24d61998378906f) (w 0xd9a49bc2210511 0x1a242264939868e 0x246e48d835a9277 0xc8c1f5493d81d2)) (q (w 0x250623b84a0927f 0x189a4a1c4cb0bfd 0x4240a046278d5e 0x251e0878140928b) (w 0x19d24a4c2db06e9 0x183c00246758d5e 0x7640c7494b8d62 0x224c1ad494d80f6))))) (q (q (q (q (w 0x25460348296929f 0xb324a9c2a90411 0x1b3c04d49558552 0x25662e1835a92af) (w 0x182245ac0631169 0x16a42a8495b8992 0x11c424c495d84da 0x121a4b0c40d12bf)) (q (w 0x2d24b1c5f50b8e 0x162c2fc496580ca 0x13f436e809a92cf 0x129c255850b09f2) (w 0x25ae06587e092d3 0x259a4b6c85f0c11 0x11ac4b6496f89ae 0x25c6093815692db))) (q (q (w 0x25ce1ea83d70135 0xe124bac37d051d 0x9bc4bbc49f0bae 0x25e625f84f9024e) (w 0xfb2419c3291065 0x24924bdc3c503d2 0x1394386497d8432 0x26061d288cc92ff)) (q (w 0x142a4c1c5010c11 0x26a4b6c4f912da 0x12724c2c3c30782 0x26a265c4cb0992) (w 0x7a427549878362 0x47c0a7498983b6 0xe04091885a9317 0x147429a498d8706)))) (q (q (q (w 0x48424f45358482 0x172c240852e931f 0x264e27287169323 0x1dbc3cb87e101d2) (w 0x11c42558486932b 0x26c18f83ee932f 0x12f44b6499990be 0x266e272871492db)) (q (w 0xfba4cec3bf07dd 0x177c3ba499f874a 0x13341cf49a18bba 0x61403e88569347) (w 0xb4a4d2c4cd1346 0x12ac3dc49a790f6 0x26ae19988cc9353 0x1c0a4d6c9a509d5))) (q (q (w 0x15d42f849af8972 0x122410585c705ae 0x135c0658183123a 0x5f40e788628307) (w 0x1e240bec4eb135a 0x26bc26b88430306 0x1fc2431c5ed09d6 0x217443b82cd0aba)) (q (w 0x233c3e247f18466 0xb343e188cd0406 0xccc41f820b0442 0x60c4d487770e72) (w 0x1fc406585ed09d6 0x61407780f50026 0xc9c033807b099a 0x13ac4c4808f0126))))))) (q (q (q (q (q (q (w 0x210c3c447f18bda 0x1b8426b83bd10bb 0xfba3f8c3a50fe2 0x1fc42f68989064e) (w 0x18d6354863490ef 0x19b61da866d0119 0xfba4d6c3070632 0x17b43f889b19312)) (q (w 0x24c40c249b3932a 0x58c1d082a9057e 0x1b8404d885d1263 0x26d62f684eb09ae) (w 0x26d2498c9310135 0x1fc443b89b3063e 0x1d3c2f689951312 0x13340c247f192de))) (q (q (w 0x77c193807b0306 0x26ce2f684eb10ef 0x26cc42e86e10779 0x21da42ec9af09ae) (w 0x21de2f684eb135e 0x217443b86e110c5 0x26d642e83ec90c7 0x218c18f86e10135)) (q (w 0x13ac43b89b5039e 0x26543f8874f0bda 0x132428547f192de 0x218e261898908d6) (w 0x128a43bc10702a5 0x210c3c749b5882e 0x217c1de89b789ae 0x10c08181509373)))) (q (q (q (w 0x26e40068045000e 0x26241ab886309ca 0xd6a081c4c30bda 0x26ee393886381d2) (w 0x1faa4d8c5ed1361 0x40c4d849bd81d2 0x11402188188207 0x135c421899a9033)) (q (w 0x16e24d8c819077a 0x270623189bf8b3e 0x26c19988851375 0x24f435d87131362) (w 0x135c0818327063e 0x20644dc49b189ca 0x26e619989ba9033 0x1dfa4b4c98312d1))) (q (q (w 0xc7c4d889691372 0x139440c85ed1312 0x1d52081c103064e 0x24f4255874d12da) (w 0x40c36184e50e1e 0x40e26b85ed1312 0x160c390855f0a75 0x171c1fa85f10aea)) (q (w 0x2474244848f0416 0x206649e86ef01c6 0x253a4b4c3bf10f9 0x12e4377896d81d2) (w 0x15e42c4886e9307 0x11cc00285f10c42 0x122410f820f0b8e 0x1c6c38680e3123a))))) (q (q (q (q (w 0x24f440c86ef0d72 0x40c26b84e51306 0x40e4b789950fe2 0x1fc631786b10c99) (w 0x1e9240cc9b30779 0x77c4d2486f896a 0x13ac0c1881902fa 0x21bc3cb86e10bda)) (q (w 0x2064498417d8206 0x2624193831f09d6 0x60e43786e10bda 0x26c40cc1cf07d9) (w 0x21743708327063e 0x17b4275817d0306 0x2320bec1030f2e 0x5f43c441838fe2))) (q (q (w 0x25bc3a784d71086 0x12d449e899282fb 0x5f408184d70f22 0xefc442899889d7) (w 0x83c23987de8fe3 0x217648e8489043e 0xefc1f783270fe1 0x17b44c484e50e4e)) (q (w 0x1aea3f8c4d7127a 0x135c49e87f109ca 0x24f4275817d1336 0x1eaa3f8c4d71086) (w 0x12d425587a312d2 0x22144218782910b 0x40c26b87f1096a 0xed2275c4eb02fa)))) (q (q (q (w 0x24cc0a08375032a 0x24b4002842104ba 0x1c8c30b866904be 0x1a042ad86af0d66) (w 0x2174226897f0d06 0x1ae419985df0af2 0x11cc2e580230e36 0x15d429d83f70912)) (q (w 0x123c1fa83fb0e42 0x135c071891d0416 0x38c24485c70be2 0x260c49e86ef0e32) (w 0x40c0be84e51086 0x253a081c4d709d6 0x40c37b825d81c6 0x5f2081c4d709d6))) (q (q (w 0x3a43f0417d89ca 0x1d0c0be870f04bf 0x4a081c96f0206 0xd34448417d8552) (w 0x13ae1a689a287ef 0xd6a340c3c50f91 0x1a041f5468381c6 0x1c12340c7970206)) (q (w 0x2062391c6f10442 0xc9c18f809b130a 0x40c3cb86810dc2 0x1fc603581588d03) (w 0x1a0240cc9730f3d 0x1bb44c2468189ca 0x49c251485d878a 0x22461e7879e910b)))))) (q (q (q (q (q (w 0x135c340896d0e2d 0x24b627c860c923b 0x13ac1dc83c5136d 0x210c4b6871489d7) (w 0x24f609683829263 0x25fe25584b90e01 0x1a0448e84eb1261 0x1d52275c10309ae)) (q (w 0x1bca340c74f12f6 0x1d1c26b868104ba 0x40e4b7810309d6 0x62212ec87f0f3d) (w 0x188c33344eb82ce 0xb842b582a1089a 0xe3c1ac85f303ea 0xe6416642e18bd2))) (q (q (w 0x82c41f43998316 0x1ec4a683990196 0x2194369810304ba 0x1e0417083748c47) (w 0x1e4c15884d90c46 0xb861d283330bbe 0xb8431188430f01 0x186432342e18ede)) (q (w 0x66c075815f000a 0x1fac1ac81f50176 0xccc1bb838f0722 0x215c1d146198bd2) (w 0x62c15f807d0c47 0x62a340c1a7035a 0x1ec057891d82ce 0x1b4c340c6810136)))) (q (q (q (w 0x177c30c493185de 0x1b4408189310f02 0xb841d2816f0ede 0x47423d80c885c3) (w 0x26c009816301de 0x1f415382a910ae 0x13aa08ec2d7059e 0x1ec08e49318196)) (q (w 0x82c4aa411d85ae 0x3bc07a883f0026 0x255603d894d0196 0x21ee0c5887b0599) (w 0xb1c4b7c8570739 0x47443d897b80fa 0x1b4c081895490f7 0x82c498835c92ab))) (q (q (w 0x1b4c081895510f6 0x3d40be487b8666 0x1ec4a682d301de 0x24c64d3818a82fb) (w 0x24c403e82c312dd 0x225208ec11d02fa 0x3bc07a801310ae 0x21ee432887a82fb)) (q (w 0x146c31086710d41 0x7e44958579000a 0x11fc2e885f306b2 0x22dc26c80eb01ae) (w 0xccc2ef884306b6 0x120c3f5451b8bd2 0x1b443c9851a8d43 0x21ee43d851b8f02))))) (q (q (q (q (w 0x15c4498c15f0729 0x136430c844d0766 0x188433886890bd2 0x1430b86af0c8e) (w 0x3ac199835903f2 0x63a2b8c7eb01ae 0x5f6369810302fa 0x185e15f807d12dd)) (q (w 0x21ec30b886502f9 0x15c42e8417d8da6 0x177c1ad884308fe 0x146a2b8c5e90666) (w 0x5f63b782e102fa 0x82c1cc807b04b9 0x38c3698103107e 0xf443cf425d8df6))) (q (q (w 0x1b4c12e87970fb2 0x974177868084bb 0xe7a12ec6d30206 0x4c42b82e182ca) (w 0xb3c16b82a900fa 0xa9c3ec8796859f 0x25ec166891d0a37 0x40c41f820b059e)) (q (w 0x186637d80e30da6 0xb04323c1670741 0x1a0428d82d48d03 0x185c071883f0416) (w 0x186430b891d0da6 0x1bec369810304ba 0x9742b8878084bb 0x1e4c368816f02fa)))) (q (q (q (w 0x97c38b417d8ede 0xd720bec76f02fa 0x5f212ec52d0b9a 0x25ec48e451b9122) (w 0x40c28d811d0ae3 0x13744b6411d8da6 0x474340c7170c33 0x4744328680823b)) (q (w 0x61c0ad8390823b 0x1ec19a835b0196 0x40c40c83a50f02 0x1e042f4817d0da6) (w 0x1f7a344c11d030f 0x17cc1ac81f90ad2 0x21ee2f483350ba2 0x175c420c8410711))) (q (q (w 0x12fc27c849f0946 0x1e7c3ca879b024e 0x21ea3cdc5dd0bb6 0xd6c07580d708fe) (w 0x1e4c36884d9066a 0x1a243cdc79b1086 0x4743c0879702fa 0x21ee26e88428d13)) (q (w 0x1e0434488918e2e 0x1ac432a4689823a 0x183e002822f0c1e 0x1a24432c8651121) (w 0x40208ec11d0f02 0x63c0c5803102ca 0x26c03d83990d13 0x1e021ccc3cb079a)))))))) (q (q (q (q (q (q (q (w 0xd5c1cc83cd8fd6 0x38c0be86d30206 0x253a1ccc11d0df6 0x2556071889189ba) (w 0xe6a167c571059d 0xb3c34482c302ce 0x4ac1c142cf869a 0xe6416783cc8737)) (q (w 0x40c1ab89550e2e 0x1bec071817d0da6 0x78440c42cf823a 0xb3c0be86d30f2e) (w 0x47437d89550e2e 0xe660b3839e859f 0x1c5c1678571869a 0x5f408e86fb12aa))) (q (q (w 0x1a262e6852c859f 0x1bec07182cf0799 0x1a0c37d411d823a 0x61e28d8186859f) (w 0x1a0228dc51f0411 0x185c48e4187830e 0x61c08186d3023a 0x1e5c3cd82ce8c2f)) (q (w 0x1e0419a818702fa 0x238c0c541878c2e 0xa2e145814e859f 0x1e020c3c1870d01) (w 0x5f4369886507ee 0x185e08e8187015e 0xfda3cdc0af1071 0x1bec07183cd015e)))) (q (q (q (w 0x4740be86d30c2e 0x4761f98681030e 0xa3a0bec4ed0c19 0x184c002418780b6) (w 0x185e08783788c27 0xce419b821f0fc9 0x14450863c8d03 0x18d631a808c9033)) (q (w 0x125a41cc417125d 0x210a432c471021e 0x249c2fa46a18d42 0x238e28885469143) (w 0x247630589c10a11 0xaaa497c85f09fa 0x114099496d85ee 0x9f6023827c8267))) (q (q (w 0x9ea13cc04704f1 0x114097427b808e 0x4d60228134825f 0x1b2098c0450261) (w 0x10c037406d8086 0x213e1a4884e80df 0x4624b7c3cf0c19 0xf408d4119807a)) (q (w 0x13c622f84f08237 0x1042234c45b08d1 0x10420944118082 0x105602084148827) (w 0x16202bc03b00ad 0x117c27740598076 0x169e23085a689df 0x98208bc03d022d))))) (q (q (q (q (w 0xfc1314261807e 0x205e035881684c7 0xdfa428c34910a1 0xd34443437f869a) (w 0x14d62ad8534910f 0x2192499c4b91265 0x12ac4844865895a 0x248e01e892292f7)) (q (w 0x124c1c3171359 0x186c00246218c42 0x1630f80048c37 0x23230fc6330119) (w 0x18dc046462f8c5e 0x1136343844c811b 0x184a317c6b10c5d 0x1acc44546138d66))) (q (q (w 0x18de357867a8c67 0x195a31fc6af0c7d 0x1aa430d46578d5e 0x1634e80048c37) (w 0x1132046c69d0119 0x19c4314444d8d3a 0x18b6338862c8c53 0x192a321c6710c85)) (q (w 0x19c432f464b8ce2 0x199e33886668cbf 0x1882337c6710cdd 0x117420846218ce2) (w 0x104e22e84128823 0x4a20ac45d0829 0x1b5c00946718092 0x1a1e36180128cf7)))) (q (q (q (w 0x4a34ec6bf0025 0x1b9400946a98dda 0x1ac635d80128d5f 0x4a359c6dd0025) (w 0x1b4c00946c38d8e 0x262636580129117 0x4a4c9c6b70025 0x1b8400949958dd2)) (q (w 0x21962f288649337 0x1852436c09510d9 0x5ac0094615807a 0x2696199837482d7) (w 0x188a4d3c33306ed 0x179c47e4623899a 0x26b62fc85f309be 0xef404d81630741))) (q (q (w 0x26ce2c1873a9363 0x26de18f83271361 0x1aa24dcc05b0169 0x1f924ddc8e904ea) (w 0x22fa4e0c3370672 0x12ec3d549c382ce 0x19404d49c58e16 0x94443b8378938f)) (q (w 0xc242bc881490ef 0x1ebc36f87e69393 0x6ac06281349397 0x273e10e8288939b) (w 0x10524e8c0910655 0xa123fbc45d0fee 0xa1a4e9c255041a 0x275649182590602)))))) (q (q (q (q (q (w 0x228a4ebc30f0b75 0x95449149d9843a 0x2776276860893b7 0x924edc25913b5) (w 0x1c41fe804f0436 0xc2c1f0402581ce 0x174e2e9849c80e3 0x16ea4efc4170a9e)) (q (w 0x103425149e188c6 0xd2c079836293c7 0x279e1a4899493cb 0xa824f4c31707c1) (w 0xd6a331c15f0cc6 0x21943c349eb81b6 0x27be239848893db 0x21943a6887d0e9d))) (q (q (w 0x2f24f8c60909da 0xa124f9c4730212 0x15414449f5809a 0xa840af839693ef) (w 0xfcc193886093f3 0x27ee1fd88f290c3 0x178c12d85110a91 0x187c31b841293fb)) (q (w 0x28061a2836093ff 0x4c2501c1c30e3d 0xe041c281b1017e 0x281e10e852c940b) (w 0x502504c4f50c11 0xe22505c03d0076 0xf0c4894a0d820e 0x181a507c3f307da)))) (q (q (q (w 0xf842d983a50b3e 0x264048832e9423 0x15dc289852c9427 0x4060608100942b) (w 0x203a50bc3350d05 0xfca50cc107074a 0xc4c5084a1b85fe 0x28762c288fc9423)) (q (w 0xda250fc24b0a75 0xfd401b4a218492 0x289620086329447 0x122a513ca150a62) (w 0x184c23985d10a4e 0x23ca293c2110446 0x149e2938a15144a 0xd0c24584030c25))) (q (q (w 0x149e29385cf0682 0x84428a89910ba1 0x60c0e54a258682 0x11cc40c811a9453) (w 0xea41f04a2b88e2 0xbfc1414305860a 0x122422a84e0945b 0x1a6c27884711052)) (q (w 0x13c631786350d26 0x1a4e24484550915 0x94e12981f90505 0x28be02680230511) (w 0xf92518c2e70b71 0xc5c1f34a33862e 0x18d42d1861c946b 0x123a34bc4e10d2e))))) (q (q (q (q (w 0x16ec51bc451089e 0xeac0df8a329473 0x116c23085b89477 0x28fe1a28362947b) (w 0x1f0a520c5190a91 0x23f2521c74f0496 0x184c3f286310b46 0x3cc07d89928b47)) (q (w 0xa0c00c8286948b 0x1440e381448033 0x3cc07d881a948f 0x292e108852c9493) (w 0x972526c9c111f9 0x4ec143425d8442 0x4ee12a833d06f2 0x293e18783170e8d))) (q (q (w 0x1d5a528c3a50c0d 0xbfc1f74a538bbe 0x22762ee889c94ab 0x51252bc4bd10e9) (w 0xa2252cc0510382 0xfd429c4a5b861a 0x26bc43a897e94bb 0x113c2344a5f894e)) (q (w 0x298611088a4889f 0x168a531c07b10bd 0x16ec51b869713de 0xb9c31846978b66) (w 0x28c251bc5b3144e 0x18cc346863108d2 0x11a2518ca370b0a 0x16cc2dd82e7121e)))) (q (q (q (w 0x17441a187e4921f 0x169c2ed854104ae 0xb9c046861f0d56 0x11cc068848a84af) (w 0x15dc294893b0c42 0x15d434b45418b0a 0x122c1fa8a2f0a72 0xd2428f85d908de)) (q (w 0xe0a51bc99503e2 0x299e1a28a65878a 0x29a61a283c50701 0x285451385850c65) (w 0x434533877c944f 0xecc1bb4a67820e 0x38451287e494d7 0x187c318852701a2))) (q (q (w 0x29b62ed85448a4f 0xadc15c821b00e9 0xc3c224857b053a 0x28e62c68a3894df) (w 0x18ac53786391276 0x71c1828a3b0c5e 0x12e4187880b07ce 0xda410582888c57)) (q (w 0x29c6065813d14df 0x14c40288401121d 0x8744fb82830512 0xde2487c30f0b0e) (w 0x177c30f861504b2 0x98c14346158676 0x17ac200893a94e7 0x14541088a250a5e))))))) (q (q (q (q (q (q (w 0x289631c861f0fca 0x29d614481f3050d 0x95c1434a778fca 0x16ec3d4856700aa) (w 0x141c23184bd0b72 0x28bc3e384f90a12 0x17042ee848b0f7e 0x28ec3da86e70b7a)) (q (w 0x1f4c25c8a47062e 0x17ac349893a84af 0x18e42938a798b8e 0x149e25c8a471476) (w 0xc5c10885410d2d 0x285451882828d2f 0xc5c4058a3b0d2e 0x28aa34bc4b9148e))) (q (q (w 0xa1c108848b04b2 0x15446d89f707f6 0xc5c25c8a3b0d2e 0x13411182888d2f) (w 0xc5c293869713ef 0x1ed4373862a8a4f 0x3ec0798a368c57 0x18ac3a9824b06d2)) (q (w 0x1b9c12b85270f96 0x28ec50b87690f6a 0x1e3418b880b0e4a 0x95e38484b9148e) (w 0x142428384bd08d9 0x1d4c03d87c709f2 0x28ec3da86e7121e 0x1f4c18b880b0e4a)))) (q (q (q (w 0x23c2236c5dd0f7e 0x92c1448753027a 0xc5c38483690416 0x6b448e45278196) (w 0x82c1b441ad89fa 0x28940288a6e8c57 0x1b9c0d6809b05b2 0x32c18b86e90f6a)) (q (w 0x1f4c38480e101a2 0x11b43a9807b0f8e 0x63c29387cb121e 0x1b9c12b80cb0312) (w 0x28ec50b87690f6a 0x1e3418b880b0e4a 0x147c29c41ad8e12 0x11b60e3861e84af))) (q (q (w 0x24720d6c5ff0359 0x17743df87c709f2 0xbfc2ef877d078a 0x177c3be83c507e2) (w 0x1a5e49789988a4f 0xddc1ba89f713b5 0xe941e2877d0676 0x1a5c04e832707de)) (q (w 0x1ed4373890f0ea6 0x10b43d4490f8dd2 0x233c3fb804d145e 0x1f3c128825913b6) (w 0x23341bb83750f7e 0xf143be833b122e 0x27419383ef074a 0x1ba43da86e70d2e))))) (q (q (q (q (w 0x107c27c84c48f9f 0x118c23485090a1a 0x1a2c319857b0b76 0x247651c86310c5e) (w 0xfb24fbc3a507d9 0x24b43df4a25878a 0x26c1f7810f05e2 0x144497885f0282)) (q (w 0xdd2496c6e9013a 0x24b448e89f704b2 0x1d4c512877d0676 0x1c243da86e70f9e) (w 0x243c3e587c70f3a 0x12e43e3879d0e12 0x1c243ce87d30a4e 0x1f3c50d879c8f9f))) (q (q (w 0x65c19d83768f9f 0x299c512813f0efa 0x1d4c48983f2921f 0x64448787690ffe) (w 0x149c25c86e90f9e 0x1f3e384879d0fa6 0xcac487c2f10c0d 0x217c3e383ef0d2e)) (q (w 0x4ec3f28615013a 0x149c37487b50dce 0x28943be80e101a2 0xfbc53187528c2b) (w 0x247637482ff061e 0x247430a8a6714d5 0x63c512877d0676 0x38c06e87690e4a)))) (q (q (q (w 0x1f4c29387cf0196 0x8c2293c79d0e12 0x276c1bb46158caa 0x95414147cf86ea) (w 0x134342491d841a 0x24b648e87e50d0b 0x17fc3c681ad0a4d 0x149e2d08544835b)) (q (w 0x1762497c5ff0e79 0x6b449749f788ee 0x1ec43718814835b 0x286e06587ee925f) (w 0x2052515c3690a72 0x2052518c74b0d82 0x195c1184a379416 0xa2401f81f30c3e))) (q (q (w 0x28dc070813d050e 0x162c2c48579147a 0xf9c0e383050be6 0x17a425c88b71476) (w 0x15642994a39862e 0x14545254a3b8a3a 0x116c23085b0948f 0x232646486c89497)) (q (w 0x1dc2531ca2f0809 0x268447f877714ae 0x92c3a14a578bbe 0x299e198833b06ce) (w 0xd9c03e834b1311 0x1d0c389824b031e 0xc640ce881494df 0x4ec1ba8379060e)))))) (q (q (q (q (q (w 0x7c453785df04aa 0x4ee065893b0c42 0x8ec34380f30e1d 0x28fc1b0824d0496) (w 0x16242f84a6f868a 0xb241f44a7b89b2 0x4f453a42c986d2 0x28ac23785d894fb)) (q (w 0x266a53fc3490a3e 0x2a0638f80f301f6 0x1f3c1d983b11029 0xe42541c051009a) (w 0x46c0ce819b8336 0x173c2e084731506 0x19cc202848b1052 0x12e449d86110c86))) (q (q (w 0x1542164a83809a 0x1ec4c282c8950b 0x2a1e0e383e68593 0x1b7c40a4315862a) (w 0x2a2e37588149513 0x1aa2546c24b06d1 0x1f41b3834b0692 0x1f343aa818f0496)) (q (w 0xb240c74a8f8e4e 0x23fc37687270eaa 0x285c51c875a8593 0x2a4e10786129523) (w 0x175428f8a4506cd 0xd2c1a48992952b 0x2a5e0c7836700fa 0x2a660f882a1071d)))) (q (q (q (w 0x2a6e201822311e5 0x205254ec24b06c1 0x179c26c81bf05d2 0x17cc2fc83e707c2) (w 0x1f40c74a9f862a 0xd24550ca491036 0x3741b387150696 0x56c0c44aa38196)) (q (w 0x2a8e1258aa2954b 0x17cc553c57911f9 0x87c2e489c109b2 0x2aa61af8683129e) (w 0x222a555c7dd0359 0xda407980fb14fe 0x15d425c84dd0e2e 0x1d1c2c187990496))) (q (q (w 0x17d41ab8a390b16 0x11cc4984a398bd2 0x1ae440a49318b9e 0x23f428a87e494ff) (w 0x147453687b2955b 0x1ece230845d0a1e 0x51409f88ed1505 0x28e45554a6d8972)) (q (w 0x26643e64a39835a 0x2a0e0c7807b0dca 0x177c555c3b30f9d 0xd9c1a583491312) (w 0x2a0c1258a6f14ce 0x2a0e0c8818f00fa 0x1c4c1d285df0f9d 0x244c53783ef14ce))))) (q (q (q (q (w 0x64454186bb0e42 0xa244a586148d77 0x14418c8a750c2b 0x2a0e2e5854894cf) (w 0xd043a88a6f0275 0x32c49d86210d76 0x236c0ca88ec8d77 0xcec0868a6a955f)) (q (w 0x2ac61d887ce94d7 0x14aa46fc33b11bd 0x22c5584ab38a26 0x2aac40a4ab18676) (w 0x1012555cab10676 0x193c33981cb155e 0x282c319861114da 0x29bc3b94ab18972))) (q (q (w 0x6540a04a6f8f62 0x29b4558804d0396 0x12e4319864f1416 0x2ad62d385b89563) (w 0x65c0c9c1930721 0x193c24581cb0b9e 0x282c3198a6d1562 0x10dc43a4a6d8972)) (q (w 0x1eb4167802f0812 0x92c29c85330676 0x1ecc3db8a6f10ca 0x1ebc38d874b0f62) (w 0x28bc24542cf88be 0xa2415082311262 0x20c028831914ea 0x199432c8649010a)))) (q (q (q (w 0xb3c226861d14da 0xf741ab85e909ba 0x162c2c185790aea 0x14e2517c4b90b12) (w 0x28bc2fa4a6d8496 0x2a1452b4a2f8bd2 0x176c1648415144a 0xc1c1294a578bba)) (q (w 0x1aec1a088150ba2 0xa12129c8fd0fca 0xe01f80030462 0x295c1298a6f8076) (w 0x18cc22686790cb2 0x29da52bc0cb06ae 0x295c04080510632 0x121423f82cf11fa))) (q (q (w 0x16242c185790aea 0x162c06e80e101a2 0xb3e2f484b9145e 0x2894364813b0ef1) (w 0x32c2e185df0592 0x15400182528277 0x19641ab8481080a 0x4ec3088673089a)) (q (w 0xe06e80d101c2 0x15417484690b71 0xc1c14f8143072e 0x20540e5815f0236) (w 0xf7435d87e51556 0x1a34327863d11fa 0x4ec30e86490c66 0x265c24385cf14de))))))))) (q (q (q (q (q (q (q (q (w 0xd5c22686590006 0x12e406e80e101a2 0x2060408a668007 0x1ec1f7885f151d) (w 0x28f43a5818f05fe 0x20400186d90e36 0x37406880e1059e 0x162c2c48a2f0196)) (q (w 0xd5c2f485790b06 0xb9c16f82828007 0xd0c23985d08103 0x4ee33b84048237) (w 0x6b451c80030fb9 0x94e1d2887c8007 0x28ac53a82a11261 0x199c31c8a95013e))) (q (q (w 0x1bcc1d5824b0c96 0xf9c1f087051276 0xc5c45b85790b16 0xc1437f86b50bd2) (w 0xa7e2ba86ef0df6 0x64e1d5819307c5 0x136443d829f0be5 0x1c2a14fc5e90bea)) (q (w 0x1a5a14fc29f14be 0xfbc38582ff064e 0x2a62150c6b7074a 0x113452282a10cca) (w 0x21ec3778a970e06 0x1bdc2ef833b11be 0x1c14379824b141e 0x16242bc85830b16)))) (q (q (q (w 0x1bfc35b85e90be6 0xe0d68003053e 0x1daa14fc2310505 0x17cc2c5874110c2) (w 0x2a4450b85e90d8e 0x2a9a150c1ad0006 0x3ac10784d90fca 0xd6442185f301ae)) (q (w 0x1bfc37a83350fd6 0x17a400182a10d6a 0x2a8c2474003835a 0xa862c784570f16) (w 0x289427c89ed0ed9 0x144c50342c989da 0x7c400c829e859f 0x2a3440a8a4905ca))) (q (q (w 0xf9c1f0878b037e 0x184432a8317116e 0x1e1436682b10af2 0x17cc3c0831506ae) (w 0x17d426e871509b2 0xa7e00181ad0df2 0x18841a1c4730915 0xa0c02a820d14c6)) (q (w 0x205453882e5050e 0x184449d81bf0ce6 0x16441f383e10d0a 0xa7c3a2830b0b02) (w 0x1e0418a87850d9a 0x12e42fa84d90be6 0xa7e00181ad0df2 0x1b3418b8a9f0b65))))) (q (q (q (q (w 0x6b437c87810f0a 0x160c3c543978006 0x17bc24480cb151a 0x12e414f85c7072e) (w 0x120600181ad0df2 0x1d141858a7d07cd 0x34449d86210902 0x258c24484570042)) (q (w 0x1e1436683970bde 0xc3c086f90972 0x6b414f85e70b8e 0x182c4c085a6853f) (w 0x16c42dd859f060e 0xb24355850908c6 0x28943c4844d0eda 0x17242f3878f09b2))) (q (q (w 0xb263c285f30bf2 0x1a5a1cbc3270ff1 0xe5c3c7885f14aa 0x15d445b878b0496) (w 0x137438a86cf0592 0x2662240c5f50f12 0x7c403d8aa102c2 0x1c54310818f0312)) (q (w 0x32c06e80d11276 0x258c24482a10042 0x171c2f385ef0f1e 0x1e1436686cf0902) (w 0x1d12150c4b90592 0xa8616482a10b16 0x374164c4dd1141 0x6b4150829e8903)))) (q (q (q (w 0x2aa214fc0030df2 0x1d6407187850d9a 0x6b400186f9053e 0x6b63d78a888007) (w 0xa7e23d834b0bb1 0xa861d983b10c3d 0x24221d8c56d0ba1 0xc5c405447b895a)) (q (w 0x199e1a283648adb 0x262234bc0f306cd 0x1a1a35dc71301f6 0x1a1a367c70f13ca) (w 0xd24125880b849a 0x24c61b183690696 0x15ac0af864b1275 0x2ec325c38f0722))) (q (q (w 0x172c24349818722 0x26661fd89898a56 0x184a13cc2fb04f1 0xe124f6c33d067e) (w 0x15fc1674a25868a 0xe0c13b88ac859f 0x22b64c2857f8702 0x28ae02680d90289)) (q (w 0x3f2477c25111dd 0x8f445d4a2f8062 0x29262d6842a9473 0xb8252bc2030555) (w 0xd4c44a42e186aa 0x297e115835c912b 0x104252bc2f314ad 0x181a531c6130cf2)))))) (q (q (q (q (q (w 0x462533c2f905f6 0xdd430d819d0c82 0x17a43be4a6f86f2 0x9141b44a718eda) (w 0x29f628e855294ef 0x1e1a542c4e30bfd 0xbf42d54a8990fa 0x13d4546c6090c0a)) (q (w 0x2a4627385fe951f 0x77c54ac32907e5 0x3fc0048104952f 0x4162c385b281ff) (w 0x2a662e785c10f9d 0xd8a54fc1070945 0x15dc50e4aa181ee 0x2a8e2388494943b))) (q (q (w 0xfaa553c23d06c1 0xfd42954aa99226 0x17142f84aab887a 0x45e05c81169563) (w 0x2ade01380310529 0x1a061af868106b5 0x205455cc5e70be5 0x2ae255dc3091392)) (q (w 0x8841414ab98af2 0x23f255fc317157b 0x2ac42954ac18afa 0x73c4c28aa89587) (w 0xd62554ca0f03be 0x33c1ad4ac58d12 0x18c430f86131382 0xd6406f89c0958f)))) (q (q (q (w 0x171429540df86be 0x2b2e0dc814e9593 0xa0a566c5830a61 0x2b4612d8acf862e) (w 0x2b4e28e851f04f9 0xf8256ac5c90be5 0x3843094ad7874a 0x103c4af4ad981a2)) (q (w 0x2b762f1810f15b7 0x2b7e2be82110fbd 0x206a570c5cf0931 0x4ba571c3490696) (w 0x9543f3412f8366 0x1a642774ae584b2 0xc6c2c489c895cf 0x179c2c085f29393))) (q (q (w 0x2ba6207854a8b03 0x233412d85cd0a8d 0x2b2656485f295d7 0xfb41f588490cfd) (w 0x28c2dd4aed878a 0x73c04d4aef8142 0xfec4144af183be 0x184a57ac0e915e7)) (q (w 0x1f9257bc35b01a6 0x17342974af9842e 0x34c1ad4afb86b2 0x8ac4e08af695fb) (w 0x17343f64af7842e 0x1db44bc878e95ff 0x25e62ee85df0f0e 0xb7e16f82db0a8d))))) (q (q (q (q (w 0x2c061fd84b5112d 0x2c0e0ac81a502a9 0x22e2582c12302ad 0xc6c1f34b078142) (w 0xd7a585c1c51613 0x2c3e1108b0d81d2 0x2c462d483c70c0d 0x1644589cad506b1)) (q (w 0x137c5604b15844e 0x224c3f28b178be6 0x34c07285c9066e 0x2c5a58cc35f06b2) (w 0x2c5e2e488931382 0x1f944d6858f1581 0x8ac58b835b01a6 0x2a143c68b19042e))) (q (q (w 0xe1a560c6cd0f0a 0x144c5564b178246 0x2c6e128828e9633 0x14aa560cac10f11) (w 0x2c7e2458b1d8b96 0x2c862f3857d0be5 0x25ea591c9270be1 0x1143f14b2581d2)) (q (w 0x1f8e00986b30ce2 0x822416c23b1059 0x22ca17ac2f505f2 0xd1c1cf41a38346) (w 0x8dc33885529167 0x2402593c51d048e 0x2b414a490186a2 0xd3c3384b298522)))) (q (q (q (w 0x2cae26e847a8ce3 0x2cb60a9802702ad 0xe12597c06f02ad 0x4c2598c34f04ea) (w 0x1a414c41318356 0x2cce1dc83ea8357 0x1d3259acaf107d1 0x17fa59bc7950626)) (q (w 0x90c1b44b3989ae 0x1abc07987209677 0x37426e8488967b 0x2cee07d8b3a967f) (w 0x1aa2418c3491061 0xa625a0c2350486 0x26c25a1c063048e 0x2cd419183290556))) (q (q (w 0xee41c0826b04ce 0x31409849b1869a 0x18c203843e8263 0x10fe541849880c7) (w 0xa62470c34f11c1 0xc9402d8a83847e 0xa440148296966b 0x9ac1ea8380968b)) (q (w 0x1a5e1a58696968f 0x2d2602280470709 0x2d2e0228047070d 0x228a5a6c5ab0c0d) (w 0x2bc25a7c587044e 0x2d461f983eb078e 0x2d4e2d0829d0ae5 0x2cf25aac3cf0c0d))))))) (q (q (q (q (q (q (w 0xe0259ec72101f6 0x1f7a5abc3850362 0x24521fcc3f907fe 0x5940c643ff8a22) (w 0xbb428e827c96b3 0x2adc01982990a6e 0x2bc25adc00b004e 0x2d761f583ed0642)) (q (w 0xd3413583cb0701 0x2ca403682948797 0x1066024841880db 0x143c2e587ef0a6d) (w 0x2d862c185f096bf 0x22d253ec55b14f9 0x8fc0c348b58abe 0xee41a68380830f))) (q (q (w 0x2d961fd848a96c7 0x29f20d5c3290355 0x2942db4b6784de 0x2cec35445b7814e) (w 0x13ba5b4c9e51062 0x2dae31c869f8d3e 0x2db607c824306c9 0x2dbe28883fb0a5d)) (q (w 0x149a5b8c4d7090d 0x149e33e893b0822 0x149a5b9c20304f5 0x1aa2293c4730c42) (w 0x63c0c4807d02ca 0x106e024841a96eb 0x227a20ec0490839 0xd1c571489f8092)))) (q (q (q (w 0x291607b8a4495c7 0x23fa436c09110d9 0x1043fb49bb9376 0x2276255889c8fef) (w 0x18a5a1c55f1685 0xc940c340638abe 0x27ce19f89f2830f 0x2b724f5c33513d5)) (q (w 0x156c5934add8952 0x229e26088a6964f 0x20da015c8b50055 0x1c6c53f48379692) (w 0x29fe3db8a8a916b 0x2b92545c5e315d5 0x17943eb4ae5807e 0x168e23085a28faf))) (q (q (w 0x2aea278c45f09e1 0x1242aa4abb8636 0x3444f94555808e 0x2bae04985aa93e7) (w 0x254a5bbc16709a9 0x254e1a985210466 0x2de611c82491329 0x7225bdc4ed12dd)) (q (w 0x12fc28341838306 0x83c3f24b7d89f2 0x11e44c74b7f843e 0xbbc0568986931f) (w 0xbbe02183f307da 0x50a4c3c2a70599 0x8ec1b34b8180a2 0xfec25a8b1e9707))))) (q (q (q (q (w 0xeee1dd83a0970b 0x98a5c3c3bf0739 0x3444f74b898cb6 0x3860708a9a93df) (w 0x21ce0b3885710e5 0xd8a072c0e51381 0x2c4394a9b868e 0xc5c39c4873801e)) (q (w 0x2e3618b872a9717 0x11a24a9c26912a5 0x45a5c7c6130d1a 0x45e07580d71032) (w 0x20662e685bf06e9 0x2e46238810f0931 0xcba5c9c2750701 0xcbe166820905da))) (q (q (w 0xdce1bd85c306e5 0xdee11184031599 0x26a5cac19d027d 0x2d725cbcb570796) (w 0x17f254bca97077a 0x4241bc459b8b36 0xc4440a4b5d867e 0x2e6605c83788623)) (q (w 0x28fa5cdc0f7147d 0xb5a517ca01145e 0x18aa5cec23f005a 0x96c1b94b9f8196) (w 0x2e8e10582829743 0xe725d2c24b1271 0x135c0c44ba78556 0x2eae08f83849753)))) (q (q (q (w 0xda25d6c0f706d1 0x32c3334baf81f2 0x2ece31380589763 0xdd25dacb7f11f9) (w 0x2b642784bb78676 0x396072835e89e3 0xde21f4c1db07d1 0x8c3f24ad995ca)) (q (w 0x162426f85f89773 0x2eee10787de89bf 0x17e2168c02f05a1 0x7cc3f34bbd8b12) (w 0x2efe20784948fcf 0x2f061f081931575 0x8b20bfc17f05a9 0x472002c0050cb2))) (q (q (w 0x188433e46598646 0x2f1605185b89787 0xc4c5e3c3a707c1 0x2f2e1a289069793) (w 0x1d325e6c34d0709 0x22da5e7c7bb0b2e 0xbc2044bd18b7a 0x139423b8b76805f)) (q (w 0x170c110835c97a7 0x864187828886bb 0x12de25b87a497ab 0x1474593802b00d9) (w 0x139c38f406d8ab6 0x13fc3044bd789c6 0x614266818e97b3 0x1dbc2f28794899b)))))) (q (q (q (q (q (w 0x2f762ba853297b7 0x266a097c12f0939 0xe945044bdf86aa 0x1814575897297c3) (w 0x2bae02484f910fa 0x10c25f1c5e10f81 0x82c5ee4be587ea 0x2f9e0ce814297bb)) (q (w 0x2fa63e484e90e4d 0x256241dcaed1075 0x22dc3e1495981c6 0x2afe1288abe95db) (w 0x21aa270c69509c1 0xf145044695869a 0x31c0b6486b9342 0x138c23b89f709aa))) (q (q (w 0xf241df877b0a3a 0x21ac27c887d078a 0x31e2ef85db10d2 0x233c23582770135) (w 0x19c61a8867082db 0x29f2435c4790bb1 0xe225f5c26f0ce2 0x15c25f6c3cf069a)) (q (w 0x167c5aa4571879e 0x154c5a2867096ab 0x17ca5a2c5d504de 0x16f42e1835917ba) (w 0x176c2ee87bc97bb 0x26c40238b628f7b 0x105c2e985529363 0x21aa2e9c4bd0aba)))) (q (q (q (w 0x14dc1238b2717d6 0x21ae137855b0a3a 0x2fbe2ab889f0aa1 0x1c0a1fbc94d07ed) (w 0xc41474bf192b2 0x17c59681550f36 0xae2ad802a97e7 0x2d1455b879b029d)) (q (w 0x17c1378387070a 0x1de45e8877c97eb 0x2fe6033809a97ef 0x15fe5a489730afd) (w 0xfec5fdc5bf0a5d 0x2a4a5fec7a50442 0xd6c1ac801f01ae 0x1dc01b4a938b86))) (q (q (w 0x99c4294bff848e 0x2d244b9898c90a7 0x29ec55c88fc931b 0x300e2e183589803) (w 0xa1a600c5bd1801 0x11dc24f4c05813e 0x302627c84bf180f 0x12fc27c8aeb0945)) (q (w 0x16a45f74aeb824e 0x263404d85d51817 0xc241f04c0d84de 0x4944e34c0f875a) (w 0x2df24e3c15302b2 0x304e0ea8c1189c6 0xaee2c680730575 0x213260ac4ff093d))))) (q (q (q (q (w 0x20843aa484d8246 0x300260bc5c30fea 0x300c1ad80d716fe 0x170c60b87d31803) (w 0x24da60bc7b70dd6 0xd7406581510096 0x17743e088ff024e 0x1f341aec9590e16)) (q (w 0x305e3cf8317182e 0x1f2260cc26f070d 0x1cfc60b8c1b897e 0x1f0447f81271832) (w 0x305e4ac870b0bba 0x250460ec6710709 0x250639f826f165a 0x29f260fc9e90f3d))) (q (q (w 0x9bc5968c1d983a 0x23fc0938c1f0e7e 0x256438585dd0f82 0xd7260bcc17074a) (w 0x305c4a087cd062e 0x17743e088ff024e 0x306c3cf89590e16 0x17743e089590e16)) (q (w 0x9bc5fa8c1c86bb 0x2f5450787549283 0x49c0ab804b0dda 0x1c2c47f85dd0f82) (w 0x26125eac35d12b2 0x2f5439f8c1900ca 0x1f0409386ed02ae 0x2564385835d0bba)))) (q (q (q (w 0x17743e08c1b11fe 0x218a1aec9590e16 0x1f240ee87270b86 0xd764ac870b06ba) (w 0x175c1c2854d0c09 0x177c37b849f0946 0x1c041ae8bf109f2 0x264a2a6c9590bba)) (q (w 0x9d4221809b00ba 0x1564467816d04ee 0x4b40958045082e 0x29c029842e80bb) (w 0x19e432784150392 0x27a454980e9032e 0x12d4096c35b146a 0x170c2a6805d0dfa))) (q (q (w 0x177438086b50bb6 0x2fc44ac85df0dee 0xe0202ec9590df6 0x1be41e7834d157e) (w 0x1bdc37d835d114a 0x9fc39189590bbe 0x1764ac805d0e0a 0x2e220b6c477114d)) (q (w 0x2a4c53a828705ca 0x32c0a8804b13d2 0xc5c51a835b0372 0x1b7c2ef85db0b86) (w 0x1ddc433805d024e 0x300a2a6c7970bbe 0x6e41f347238442 0x1fb63f687ba930b)))))))) (q (q (q (q (q (q (q (w 0x300c10c88210e99 0x1c8c3dd4abf8bba 0x301a391c5dd157e 0x1146094abf89f2) (w 0x13e430285a9157e 0x153402e835d0e46 0x1eb436d8c008e47 0x17743df85dd0b86)) (q (w 0x2e261d289e8957f 0x127c25185d71082 0xd7455f84f9024e 0x121420a842c9083) (w 0x18842fa804b0cfa 0x77406580d702b2 0x218c25a871306b6 0x87c10789290ee2))) (q (q (w 0x2104364877d1806 0x17742ed85bd0b86 0x174391854d157e 0x49c603467d8bbe) (w 0x19f43ca876f09f2 0x177c2ee805d0a9a 0x4b43d1405d86ba 0x1c0436d88670986)) (q (w 0x176c4ac85c30f2a 0x4b602e84a70bba 0x10540e483f51135 0x165c33c864f0a72) (w 0x1b7c3a787a51526 0x28d44f4819701d2 0xd6c2ee85db12b2 0x170c1ac820b0fea)))) (q (q (q (w 0x1742538bf10982 0x2ff22a6c51d025a 0x256438187c30982 0x1536096805d0a9a) (w 0x1ebc36f8c010f8d 0x15363cb854d0b86 0x12fc37d8b8910f9 0x256402e812d0a9a)) (q (w 0x2d2c41d405d86ba 0xcc29b412d878a 0xd74096805c8a6f 0x193e2ef87770a9b) (w 0x170c1e2887d0fd9 0x193c1ae80c70bba 0x138c28340c780ba 0x1bdc27c84bf03d2))) (q (q (w 0x177c4ac80c71342 0x31e02e835d0c9e 0x12fc0f4810310e9 0x25644d086f70efa) (w 0xd7432783dd0bbe 0x1762a680c700ba 0x1d342c382270a59 0x303401581870f76)) (q (w 0x47c09185d50d66 0x30645a5838111c2 0x1cdc137835d0b7e 0x2292063c5dd00ba) (w 0x1ac2ae884b0416 0x17460c87388a9b 0x16fe5f88867024e 0x2faa327c05d0e71))))) (q (q (q (q (w 0x19f62ea826f0056 0x2fec0c382270e9d 0x1f0c00383fb12e6 0x9bc1ae87a51336) (w 0x175c1a788a70cfa 0x193c1378901070a 0x2fc443381270b7e 0x193e27f88ae8b7f)) (q (w 0x16fe2ef85bf0eed 0x25642ee80c70e01 0x10b444d8056818f 0x1cdc0938c0880af) (w 0xd742ee89590de2 0xe42391c5bf00ba 0x1c740ee84e9154a 0x170c1ad80cb01d2))) (q (q (w 0xd741e789790b7a 0x1c0406383a50b7e 0x1fb62ee872312b2 0x1eec3f68bd10f7d) (w 0x25e42a6841914fa 0x1c8c13780c7079e 0x16fc2ee89590e02 0xac20440c786ba)) (q (w 0x147427c85d310d6 0x16fc063835d04de 0x6e45d444098e46 0xf8c24386ef02b6) (w 0xd6c06580e90722 0xf3c25a83fb0df2 0x16f42e1887d074a 0x13e42e986fd0b82)))) (q (q (q (w 0x9bc2df80c706ba 0x102438289590e46 0x13e445489590df6 0x10261ae85bf018e) (w 0x102409384bf12ed 0x1c8c13780c709f2 0x1df2063c5bf06ba 0x25740ea8c1117ba)) (q (w 0x16fc365851d0ab6 0x256437b805d0e5a 0x177c063835d1342 0x1c4c2748b7c80bb) (w 0xd6c2d480e903aa 0x170c02e8bf70c0a 0x1bdc2df84f90d96 0x31c1ae89a112b2))) (q (q (w 0x2bac3e2405d8bbe 0x1ef447487070ef6 0x25642ed85df00ba 0x31e0cd898080bb) (w 0x1d5411c82490d51 0x66e10582890616 0x75607780f50d65 0x53c014c02900dd)) (q (w 0xa0a1aec091034e 0x3941ac44098616 0x1044af86da81cb 0x11744ff454d807a) (w 0x16fe19c8afc8b7b 0x187a2e1cb7f01c9 0x1b0a2e9c1bd038a 0x2b043c5470781ea)))))) (q (q (q (q (q (w 0x1dee083889c8e47 0xf9a3dec35d06c9 0x71431c47ed8616 0x16043f6893b037a) (w 0x2106124899a9077 0xe241ce82f304f5 0xe24101839c90cf 0x21ae0218bf88407)) (q (w 0x21d601e80410935 0x219a44dc40f0e31 0x27c0c142038406 0xbce1798b7290cf) (w 0x229e126823b1335 0x216e5a5885b070d 0x53a454c0cb1595 0x1f920ecc06503b2))) (q (q (w 0x7340a748af844a 0x73602f80f503b2 0x1aca474c0f906c9 0x1aca494c0f101f2) (w 0x266a4acc2350486 0x266a4bbc0f501de 0xa3a4bcc2350486 0xc9404d498184d6)) (q (w 0x27fe119828f063a 0x23e2549c5830bf1 0x80a47cc5d70ce2 0x2ac41b4203869a) (w 0x49c552c15502a6 0x170e2df85c2957f 0x25c5a58bcd07b5 0x2b2e0228047012a)))) (q (q (q (w 0x47c0ab80b1106d 0x11042038013100e 0x1ac2af88530886 0x156c593884a8163) (w 0x47c0aa4aeb84de 0x89c1af415581e2 0x102612d840895fb 0x2dce3a883fb0e91)) (q (w 0x14ba266c07d0999 0xd1c2ec4b7d8806 0x2f3605381829753 0x154c2a781fd04f1) (w 0x153e26b899884f3 0xdca5e1cbc30825 0xdd25e8c03d007e 0x9241b34bd585ce))) (q (q (w 0x2fae00c805897bb 0x11025bec22316f9 0x238a415c82b006a 0x103454f4bf184b6) (w 0x2a7e12d854b0ffa 0x128a550c3471541 0x3e45104bf5824a 0x2fde03080369443)) (q (w 0x2fe623884730231 0x6140c482c30c45 0x188e42083688587 0x210638f8a8113ca) (w 0xd0a5fdc31d130d 0x3ac52f434381ae 0x2ff606b835a94bf 0x18c430f8af701c9))))) (q (q (q (q (w 0x3006412899a95ef 0x300e1a580f106c9 0x25e41b44c079336 0x304e0de8af6981b) (w 0x269405282db0fcd 0x1aa23f3c3e107c6 0x1aa260bc0f101f2 0x20c44128b41175e)) (q (w 0x306e1268368975f 0x307641686a901f2 0x7c4d380b90fcd 0x307e4e083588fcf) (w 0xd6a5fec33917f9 0x16041884a4d949a 0x308631486908623 0x2a9a611c2e50a8d))) (q (q (w 0xd2c3434c25868a 0xda41b18243047a 0x7fc0094c279062 0x2804565803103ff) (w 0x1aee44a86ba9597 0x2b2e51f80c11595 0x1742420c84f1081 0x7f44cd4c2983f2)) (q (w 0x28fc1c08031017e 0x18c2615ca01101e 0xd144094c2d838e 0x92411c869c9027) (w 0x90c343469d8e52 0x1a7634e823d046a 0x11c4254c4a9177d 0x30c626c8632985f)))) (q (q (q (w 0x121a619c23d1759 0x265261ac4db0802 0xfec5664c37846a 0x14845b680129873) (w 0x30f626983a29877 0x412383c0ef0e0d 0x209434e4c3f8626 0x123658e848c9883)) (q (w 0x32609481610191 0x2152094cab91499 0x2d640b0c18900f6 0x2156006816509ca) (w 0xa1a526c0231381 0x21543574b1d80aa 0x21cc59e89390492 0x21561a387210ea2))) (q (q (w 0x11b2539ca7514e5 0x30f42ec446d837e 0x2d660cc8182967b 0x30f602c8c2108d1) (w 0xf8c18d83091825 0x11b45844c1387c2 0x1a0a236c9c1158e 0x6fc6164c438666)) (q (w 0x13642c785f0985b 0x219e01d8866988b 0x1c94623c3470731 0x2a8451c870e9893) (w 0x312e083895e9543 0x2652236c33708d9 0x174a626c0f901e2 0x27b41bb4c4f8c6e))))))) (q (q (q (q (q (q (w 0x11b4011848a98a3 0x12e41ad88c10b9e 0x7141f3446d81c6 0x22ec07c81fe98a7) (w 0x28fc1ce88131696 0x114c23441ff869a 0xa1a409c5b30b72 0xfc35e8c55862e)) (q (w 0xce41ad403b8076 0x3166032828e98af 0x2692383c0f70e0d 0x1744d349a580ba) (w 0x2e4e1a78b92934f 0x16f21ffc5e107fd 0x178461745bd8082 0x3261a880c8985f))) (q (q (w 0x20e2015c51d0055 0x16c5ff48398982 0x27fe00789fe80b7 0x30aa0e6c0070399) (w 0x9fc0014bff868a 0x2d6e1238b5a8007 0x2dd25a9c5eb16a5 0x2d245cb4b7590e6)) (q (w 0x25062ad89409693 0xd725cbc00717e5 0x116c5e6435d8362 0x6c60d887bc979b) (w 0x2a72293c5c10a4d 0x157441c47bd868e 0x2fc62f18bf09073 0x2d225a9c57b16a5)))) (q (q (q (w 0x178c54f4b49869a 0xc461818310953f 0x2d62293c4710a4d 0x2d661f183e1014a) (w 0x26d25f9cc4106c1 0x1d843b3875d024e 0x209441886868ecf 0x26d61a38b6d1472)) (q (w 0x123620085850919 0x163403982a30571 0x2f342dd40738892 0x112629b88008547) (w 0x148a29bc2a50411 0x4ac4084207840e 0xd841b188311696 0x163c29545238706))) (q (q (w 0x204632f86ac8b1b 0x30ae020803f0a91 0xa0a61bc243186d 0x9341b248ef91de) (w 0x11643254c4181f2 0xd601a801298b7 0x1d4a570cae1122d 0x43c5704b7996f2)) (q (w 0x317628b854495c3 0x239a2a1c54306e5 0x16442f94c5f868a 0x34003899298c3) (w 0x2bcc0bb899698c7 0x1164243417787f6 0x84c1ac4c658a56 0x31a63f289c118cf))))) (q (q (q (q (w 0x31a4075822506bd 0x5cc0b8848898d7 0x5860b0818c82e3 0x2c642978adf0a55) (w 0x2b7e58c852e831b 0x2302636c3990e19 0x13645de4a4d949a 0x13642008962977b)) (q (w 0x31b61a38c6c98df 0x1bac36f887d0db5 0x31ce5de8aba98e3 0x20c43678b3b0e1d) (w 0x28d463646cf9472 0x17e2367c3a50d9e 0x2c8440a84d90b1e 0x215642a87c28b1f))) (q (q (w 0xc4c36784b90901 0x134c2ec448187ce 0x164e2c985f88d9f 0x1dfa51ccbff0eed) (w 0x20c1db4acb9596 0x18b43378075010a 0x13bc319869880eb 0x1d2041c3af10ca)) (q (w 0xae415b893b003a 0xe2c1d2839d0536 0x1344304401d868e 0x160461885f880eb) (w 0xae66388c2d0b16 0xae42c08bbd0105 0x20e24083a5075a 0x16042fc84d90039)))) (q (q (q (w 0xf7c0e180830b16 0x2f74009401d8902 0x1c7c3708a8105c2 0x21f4098880e8107) (w 0xe7c1b58a391596 0x1c3a15cc347073a 0x20a1efc3470732 0x741ef889517c2)) (q (w 0xd1c1d284810386 0x1aa407d89048107 0x163c44a82e110aa 0x20c37587550e4e) (w 0x71c0df8347075a 0xe9424081c3003a 0x1d0c06086ba8107 0xe7c15c80831536))) (q (q (w 0xe941ee8137003a 0x7624081c3068e 0x2052041c4d90b25 0x21f435942b98db6) (w 0x25ba1efc7d9000e 0x3ec5ee44818b3e 0x164e26785d88b1f 0x2422316c5dd1545)) (q (w 0x311c38d80dd09ba 0x1edc43e87ad095a 0x761d2801d0f5e 0x2052337c2430ccd) (w 0x2ef455c8abb150e 0x1db41d683af0d77 0x1f6600e86cd0f0a 0xeac1d387730d75)))))) (q (q (q (q (q (w 0x26842a687d90752 0x1e22129c4b904a6 0x1dda3ecc253003a 0x94e12987d9074e) (w 0x743c286cd0d75 0x68444e8a888fb3 0x203e00e83a5033a 0x11a42918b1d0e5d)) (q (w 0x2ef42dc86330d1a 0x148e3c283451572 0x227442ac1070705 0x2ef4319869909de) (w 0xd1429187871572 0xba417282dd0f0a 0x7440787d9010a 0x743c48253074a))) (q (q (w 0x117455187ac8a47 0x203e54e8a308fb3 0xc4c45b8579125e 0x17d42f984d90636) (w 0x24261f385e9068a 0x2ef4497858b101d 0x71c45b85f31572 0xeac2f483451212)) (q (w 0x94e12985230752 0xeac3db86eb0d75 0x74129878f0752 0xec39a86ba803b) (w 0xae63d682b884a7 0x230444b80230251 0x2272094c94f09b2 0x2e52291c19d0342)))) (q (q (q (w 0x12442a646bb832e 0x117c3ec480f895a 0x24be5f087629213 0x12e4094496f803a) (w 0x1b7c3d780e30253 0x4a24b7cbe112de 0x1dac07187b70dd6 0x764b7801d0253)) (q (w 0x1efa4b7c25107fd 0x70c6244a39950a 0x16ac486873d146a 0x2a1e1a3839d05ee) (w 0x741d2887d1471 0x1ee41d28bd89473 0x28d439c4a399472 0x2b2e10e82829513))) (q (q (w 0x1df408789dd1139 0x21524eec01d074a 0x2a1c3c64855868a 0x2c260e38b08950f) (w 0x183259dc3a916d5 0x1b9c1d28b3b150e 0x2c24276801d0f6a 0x27742918855113a)) (q (w 0x28e400e83a50ed2 0x277626888b290ab 0x1dda543c2f70b55 0x18244ee8845908a) (w 0x1e224eecbe1074a 0x2274623845f1676 0x148c2a68b091432 0x1774256849110d2))))) (q (q (q (q (w 0x17fa291c9dd074a 0x3094544495b92b6 0x280c1f383130e9e 0xe944ee85231412) (w 0x148e51c8855125e 0x24ca42ac3a512b5 0xcd416e86bb160e 0x1a4c52684e0925f)) (q (w 0x24bc1f344e1912e 0x18b2497c0e306b6 0x12b4497845d08be 0x148c621805d101e) (w 0x138448d492f9472 0x203c49781c306b6 0x7451c8471095a 0x138629180e300ba))) (q (q (w 0x138400e8a850fa5 0x1d5200ec4e10f92 0x21a439344e191e2 0x3cc5a083608a47) (w 0xc42407c345147e 0x21f450143118106 0x311c00e871d07c6 0x24ce27c8bd2925f)) (q (w 0x1ec3ed84e50315 0x1b7443f83110e9a 0x6e45e889330f5a 0xf8417f83e3037e) (w 0x1f6c16149dd803a 0x163c03d87f91502 0xc4443f874f10e6 0xd1c4ee87af0dc2)))) (q (q (q (w 0xf8c0df81b917a2 0xb0e00e83e105fe 0x1f6e3df89330f8d 0x1c6c63942c38586) (w 0xf840df82c30e4a 0xb0e00e8bd107c6 0x1c6e3ba89330e25 0xb0e49782c30eee)) (q (w 0xf8c1f081bf18e5 0x1e3436687850ff3 0x24cc15c49dd803a 0x179c1ba82db116a) (w 0x6fc0e384d90b92 0xf8c1f085f90be6 0x1c6c2ba801d0bbe 0x179c4a488148e37))) (q (q (w 0x2740df84d90b92 0xf8c1f085f90be6 0x1ebc2ef86e110fe 0x1c6c3bb86df003a) (w 0x1f6c392471b8aea 0x277449782c30e36 0x17d422c80c68587 0xcec063c3770be6)) (q (w 0x21f43d687751342 0x198a38dc5e9003a 0xb6c0fd856b0566 0xe3c1f085f30212) (w 0x29ac1bb83750722 0xcec2f4801d0bbe 0x64463983e083f7 0x13e430282fd07b2)))))))))) (q (q (q (q (w 0x7ec3ba86c90ee6 0xe2c00e83dd0e36 0x177c06342b38586 0xacc3bb87af0676) (w 0x31e161801d0bd2 0x191453c815f0721 0xb6c0e38c2d0c72 0xf8c1f081090272)) (q (w 0x741bb837514d6 0x1df419d85df0972 0xb0c06386e70f6a 0x117416d8b6a818f) (w 0x43c570886506e6 0x4e624884ad0a9a 0x71c09c877318e5 0x15341f183e1037e))) (q (q (w 0x12b4248801d0bba 0x13c46164139818e 0xcf416d81bf038e 0x245c1b983e307c2) (w 0x43c256801d113a 0x4e437387b50efa 0x147c52e40c7818e 0x28c461282528273)) (q (w 0xc4c55c8bbd0612 0xf8c0e381bf07c2 0x31c00e89e9003a 0x279461b8360838f) (w 0x741a289e90e7a 0x31e06381c70e4a 0x13ba0e3c3cf0701 0x743fc4253833e)))) (q (q (w 0x8ba159c75f0d8a 0x14a44a58655062e 0x225c2f983130046 0xcdc19c88c11416) (w 0x12e434183e10b92 0x31c00e82b301c6 0xf8c0df846c8567 0x1b9c00e83e10612)) (w 0x31c15987690f6a 0x18f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,990894183341555753),(2,128759063745601487286313205764),(12,26391030841349),(14,4362592281),(18,328787514561372165),(20,900812295524974729),(21,1040457419346722949),(23,13423386765),(26,887299847174111366),(29,11274821639),(43,653658939804252231110171492356),(44,9740205143287027277828),(45,69218235057809073017856133),(46,974901),(49,8449545644995675234437),(54,69823915592343439161884818),(55,900812294115631236),(56,35738289020969),(57,737835537376152736075700518941),(58,17114316955),(64,61026049794084),(65,8389238829),(70,14942214005766452543494),(88,567041827403446286853348728966),(99,1148556447806881817),(100,7748456757111532191891),(111,1787958191540346886),(112,454911943627710469),(114,1787958191540379654),(127,98966516727957),(128,810733155279609988),(129,121504424001589),(130,60479917916205),(139,133713543764444681722424107014),(140,10256777031044749778962),(141,549504032302391315),(142,6494033124650616619061),(148,139650057347097),(150,17114341559),(151,534855084482612888824553070738),(152,117658147291287),(153,963870386017198226),(154,963870386419851410),(156,1062975417148006469),(157,15052993565896005427204),(170,7969817698090406273160),(176,544750141135454404167666401414),(181,842262201163104388),(182,1040449724912951449),(184,396361849400172571),(187,454911396019445789),(190,140203706007647),(191,71333006696414731956347029),(193,193132549993065123368197554182),(195,779215655408902277),(198,2535551287921252143660724650033156),(201,549474892626935839),(205,76773468010057842678898696),(209,797232802361991302),(212,1004400035360940166),(213,8560194579840548241553),(214,8264618768366909505552),(216,495233748600561796288919838868),(227,1148520721599053990),(230,6420228132309881241733),(233,869290396399902854),(234,7895936133009253769302),(236,6235706646178032681105),(253,4611978784842451222553),(255,855786745819996313),(257,8486358060652213633174),(259,126459139874987),(297,23488880663),(299,1062975419295498403),(302,486444288650321940),(303,3691421725),(304,10846928735012546469922),(305,10847144912193109418018),(316,70126220951332925597876389),(317,1035923583082487970),(318,1035927981531652258),(325,53501203269633363779174548),(335,15168086163),(336,119686534117683002794442758),(337,267409557292726604991842942982),(346,737829794609565677363315097612),(348,64681442446477639754694672),(349,346803562606788637),(356,68725382553620),(359,58830650449961),(360,71333892167156816453861509),(367,531481387455619119),(368,104466155282579),(373,102266461061291),(375,106113610735753),(377,126455314186407),(378,8338788606713825362083),(386,35738087710761),(392,37781809847793577233727494),(394,35736879570961),(407,37554585544326720830197337870600110220),(417,48383075459091),(430,60453338393663073563123860),(441,34088551759894),(445,68726255067141),(447,842273747377660054),(459,8707732492637753811089),(460,104466155454621),(461,968378385771675795),(472,4501537039771236974642),(477,869297544165146778),(478,869299743993495686),(485,102816619552937),(486,864793387331919892),(495,5172571579379251007534451263684694),(500,869299193499590809),(507,544750141319921844904694808710),(508,262473816583466763872196771846),(511,463926292795432998),(516,3800322043399536713764),(520,179226167279687),(521,179227241021511),(522,179227241136199),(524,14362935495),(525,15436677319),(526,15436792007),(543,35667112104275345483808790),(548,8560320698774136848533),(550,222658218803276),(551,1513254009849815056),(564,1513254010118275088),(573,50583373553684),(576,1148539963321016431),(582,55531511848980),(594,8523395679382683590806),(596,4353895523839958990921),(603,123158724812825),(613,121510532145350),(614,779210707002622085),(623,8389238813),(624,139649519984672),(629,990894733097410708),(631,23488880670),(653,8449410519962276364451),(657,139654957113372),(659,2089330850511910779592657556520964),(666,8707903660212067082409),(667,68310876637341842658328739),(672,2211032737285213613275000135008260),(673,4095641094161963606038),(678,117655663738887),(679,995354898055495753),(682,130857454854279),(694,35736879603737),(696,140200283398301),(703,9408879909723054481552),(704,8389484589),(710,563005485335814212),(711,815249400700051589),(713,15168430258),(717,16980410540),(721,274845659566440813879674060804),(723,1648378493627318318),(731,60480387555345),(734,3763460089245669244944),(735,3557007379),(737,1787958191875923974),(745,119686534126683053747314694),(765,16979435613),(775,247601307516997993676629131268),(776,213862125781068),(777,1769933346462285828),(778,16616404751466381766358047149464272900),(779,4353823444802960932889),(780,8389042205),(781,1805962143481249796),(782,220459195547724),(783,14610172612439680614406),(784,1841990940500213764),(785,8264956591673061834898),(787,3252489),(788,3350793),(789,12147916837),(790,51682952798278),(791,14351918195407746891782),(792,14462598659850004201478),(793,216061149036620),(794,14794640053176776130566),(795,3252551),(796,15089787958356128956422),(799,3252503),(801,3350807),(803,104466155389085),(805,20272937911508383100613273766051676178),(807,140202229817542),(811,3252517),(812,58337054131051667529400373),(815,3350823),(816,3219755),(819,100617461989524),(822,193137991266184144307630505990),(823,824258248953725061),(824,109413689352324),(826,3252549),(829,900808995714924616),(830,1040457420286353577),(831,1076457628526428294),(832,1787958191875850246),(833,3557179417),(834,216197523877076997),(835,774708206148550700),(836,59380406312996),(841,48384015179796),(842,140200283398294),(843,99516809453715),(846,815242252061605928),(847,27381194782),(848,68725449908277),(852,139648849559684),(855,1026909785281298532),(856,729668911339962396),(857,963859390498111574),(861,396351403905458196),(865,810737003167514676),(871,15168061595),(899,729669461565677620),(913,1026922973514604573),(947,4503229777422639882737690241204276),(957,10134208599),(973,105015240040582),(985,15369789519),(990,125906632220845),(999,2393517470617405200426043208499204),(1002,4362584109),(1003,3468384250457521315862),(1004,963835197752279119),(1006,8389492795),(1007,32039412254155436405604356),(1008,3691421716),(1009,999888187517075542),(1010,1787947744971767812),(1011,19607695126727539442308243745109352454),(1012,1026915284316102803),(1013,3959857172),(1014,35737148137504),(1015,108307801587732),(1016,7969898756287098986644),(1017,55528894382125),(1018,29140413947945),(1019,3763523139640452431888),(1021,121504424476780),(1022,495452587550883862),(1023,32439150157865),(1024,8560320698774136848516),(1025,4353927053985890885673),(1026,2072685),(1027,100617327526020),(1028,1031423831544316038),(1029,69217681669002059599462444),(1030,1071983720276500646),(1031,1144014922814136477),(1032,3006759),(1033,1513269952768245776),(1034,32039412254162034280759302),(1035,8449514108801221181593),(1036,54429986775078),(1037,837758600931737658),(1038,8412530542063915925548),(1039,139103590645933),(1040,16980418733),(1041,7121258459103539544200),(1042,12147957907),(1043,8389492765),(1044,5839028244),(1045,70126110225834137408020616),(1046,15369412771),(1047,1148524020402372762),(1048,12148088995),(1049,869292046204256390),(1050,100616656674966),(1051,824256599149428880),(1052,8523364146487770816665),(1053,2535494342074576178914151857627142),(1054,56631627382820),(1055,30240126828564),(1056,123157450432540),(1057,8389361723),(1058,1008908583326720063),(1059,8523368657784919367830),(1060,140200484544671),(1061,8560329682331811217544),(1062,1148518522240098457),(1063,12148121763),(1064,99517413482644),(1065,8560320675132556468360),(1066,17114832959),(1067,102816350781572),(1068,102816283836479),(1069,7010586999660775391376),(1070,106115691372688),(1071,1148524020670529670),(1072,1148524019462701190),(1073,3557179421),(1074,51682885427225),(1075,23575750731575332442406921),(1076,16980385949),(1077,905319193217540233),(1078,102816283893919),(1079,15034024025),(1080,842273747578904726),(1081,102815948365981),(1082,531476438982516743),(1083,534840575527900425226289602610),(1084,16980476061),(1085,8389091357),(1086,140202833797310),(1087,1148522920890466438),(1088,10805829785),(1089,1031423832416919700),(1090,8191327264457341984921),(1091,102816619552941),(1092,549474892626976794),(1093,864780198695960640),(1094,6899861500321755955334),(1095,16980344941),(1096,68723033743380),(1097,8389361715),(1098,104466155413667),(1099,48383075459092),(1100,783714856385847430),(1101,7379400247656378327068),(1102,6308945942),(1103,128107467563177),(1104,68725651472404),(1105,59380540940324),(1106,3959857188),(1107,1031447472118210706),(1108,689133215486844949),(1109,10805059646),(1110,69822587350213885338714246),(1111,119987843154306085280694278),(1112,123709555400902),(1113,104466155479194),(1115,8389607525),(1116,193137688850243785514731831302),(1117,12550840484),(1118,869299193029795985),(1119,106115422937242),(1120,3557064729),(1121,463901000940683272),(1122,463901001410486308),(1123,68726725320740),(1124,100063477383175),(1125,8389091373),(1126,463904850171019305),(1127,1040457422434017446),(1128,968374537145335961),(1129,571996608583369306775910645808),(1130,67627213692964),(1131,563009333827960868),(1132,8560320698774203957381),(1133,328785314464317460),(1134,12483649703),(1135,531457195314110505),(1136,104465886945443),(1137,531485236082286630),(1138,8707903660214080315556),(1139,968378385771675801),(1140,815249400096039045),(1141,3246955742287815188500),(1142,328785314934104084),(1143,6752310006349205676068),(1144,4362444832),(1145,454911945439739924),(1146,56631627194404),(1147,59380406493220),(1148,7969961814379738636420),(1149,59380540940361),(1150,217710416478284),(1151,17047142519),(1152,118209782268051),(1153,463906499706937385),(1154,1031423832416952468),(1155,125906229543081),(1156,117655663738959),(1157,119792354325927594481382794553841477009412),(1158,1040435979809603753),(1159,140200484675759),(1160,68726255534148),(1161,869292046472691846),(1162,4353895526038982172710),(1163,391847256133091353),(1164,91812442480648),(1165,50583440891924),(1166,247724370804678691),(1167,1031448570488528965),(1168,454893802491289620),(1169,193135270555792614949463916548),(1170,3691421732),(1171,67626139844628),(1172,7896021704150952878166),(1173,31133492661725849324666884),(1174,982941015693701755022071709702),(1176,125906229297196),(1178,531454996156563478),(1179,454892702644117512),(1180,102816485245076),(1181,224307486244940),(1182,968378385771675807),(1183,106115624181929),(1184,69823915515782244624154758),(1185,2072787),(1186,3246874668697624141832),(1187,3247018800378709966856),(1189,1751918947952803844),(1190,8117346601489669456017),(1191,68725651185684),(1192,8560194570494699421841),(1193,1040434329870999715),(1194,68723033743385),(1195,837765198806908986),(1196,7896021708000048857174),(1197,17114833086),(1198,9408884439714182324393),(1199,531473140380385302),(1200,896281202939060246),(1201,68725651472452),(1202,62870636635070971071570060),(1203,8389361709),(1204,1148541614467588283),(1205,9999671349),(1206,131403183644834),(1207,752157769398411337),(1208,7969961814378463568008),(1209,1148522920622030982),(1210,57732960187655974944956552),(1211,1008895387510186133),(1212,1008905833676054674),(1213,6174728212),(1214,30240126902313),(1215,14362542169),(1216,6752301060730723270792),(1217,23576378033474275484352518),(1218,10805059632),(1219,6899875013320668119180),(1220,486444291267952708),(1221,6752228991040648011912),(1222,9408663734191557648528),(1223,999917878961709203),(1224,55530907533333),(1225,729666712316706840),(1226,1134996176338190460),(1227,6174728260),(1228,486444291267952713),(1229,123156175143044),(1230,1148524020402356384),(1231,106114684551231),(1232,14362787959),(1233,121508787085490),(1234,34088551882790),(1235,34088551882774),(1236,15034138713),(1237,463904850171043881),(1238,1783494179163848733),(1239,15033630809),(1240,869297544702009501),(1241,1026913082406707240),(1242,842272647463247916),(1243,58337570675921678262050950),(1244,62870636635070970534658181),(1245,1144006124372000887),(1246,3959857181),(1247,16039673904),(1248,1787958192546824196),(1249,106115422937245),(1250,139651399745625),(1251,534855083154316699033710788742),(1252,37782953604481738743201798),(1253,67701543152012896275398660),(1254,117659959255191),(1255,454889953663721480),(1256,797232803100295327),(1257,247722721268752392),(1258,12961088602858126882511910274907308036),(1259,59378996977705),(1260,486445391383207977),(1261,193135270371347692210505252868),(1263,71939646596774211337511113),(1264,14026637360),(1265,999917878961684551),(1266,12147990675),(1267,9297974263098257735804),(1268,4362584105),(1269,32439150026777),(1270,1769944893548969988),(1271,50583440662547),(1272,9408695256082763055129),(1273,30238314799123),(1274,184668477859241989),(1275,15168364722),(1276,27223612566436468255424194315369283502206643044370),(1277,454911945775284244),(1278,463926291654434857),(1279,6383334649110935617672),(1280,12282405028),(1282,7896030720147173081237),(1283,486444291670253609),(1285,48380189507591),(1286,855784546461073431),(1287,869295345007591558),(1288,140194980831277),(1289,105564995911839),(1290,7181475876),(1291,3959857177),(1293,108311895277650),(1294,217710617993294),(1295,8707908163811694518445),(1296,99517413400709),(1297,6051198665896525602885),(1298,100617462005910),(1299,216060813492260),(1300,193137990638882247014594248710),(1301,3246811622151735681029),(1302,97309530832932),(1303,824258248081342610),(1305,35738288988192),(1306,4362412064),(1307,2150153319010848886633340852142096),(1309,1062976521022021796),(1310,647216),(1311,12282405012),(1312,531481385576480803),(1313,1008905833407086636),(1314,815240603533221912),(1315,59380406231075),(1316,4095668125106314985540),(1317,884815),(1319,105564659392553),(1320,17114710079),(1321,100067638698036),(1322,106115624075313),(1323,11544125607),(1324,3246811620502199762961),(1325,202684525636100104),(1327,55528894382085),(1328,55529297059881),(1329,25994561772635407880601604),(1330,1148524020133937302),(1331,17114194087),(1332,1148524020133961894),(1333,531457195313979417),(1334,8707894651363544965293),(1335,19607857361241940465230311890937233412),(1336,1135009372893569078),(1337,88859811120687052333850632),(1338,26391030816776),(1339,125906229469332),(1340,15053097155284907286548),(1341,8389607501),(1342,1040457421292904614),(1343,9371423412789482602512),(1344,1008905833206161436),(1345,8560081978854747472005),(1346,2072801),(1347,16040902827),(1349,495452588020785193),(1350,17114644702),(1351,17114644705),(1352,2072733),(1353,8389435484),(1354,106114214789265),(1355,869297543762387078),(1356,205521622862499596563317391364),(1357,12550840468),(1358,125906229543085),(1359,67103352950386161659338793),(1360,6899897528018926927900),(1361,531476438982516806),(1362,7969817696441138856084),(1363,99517749108905),(1364,869295345007566982),(1365,534852968530387144605004767330),(1366,262473817358252536813351649284),(1367,328785314866995220),(1368,68726725304412),(1369,59380809375812),(1370,13503494099596355174446),(1371,1044928033423794309),(1372,1024107),(1373,37781809897341969496260614),(1374,454892702644117542),(1375,7969961814379671527572),(1376,837725059920863261),(1377,563009333827960900),(1378,59380406329380),(1379,1582159184632895982664006456360964),(1380,68726725320772),(1381,454889953663721510),(1382,68726255288356),(1383,35736879677476),(1384,463906499438387236),(1385,1031449121452834983),(1386,8389492787),(1387,12818325552),(1388,19607695101965111362529369257163227140),(1389,4353895520541424033814),(1390,463918595274367001),(1391,250087464793340664569460211716),(1393,99517815881786),(1394,193135270371347694958948777988),(1395,26307452958),(1396,4353927053985152835622),(1397,8523427186985137225864),(1398,125359358976122),(1399,7247896585),(1400,869290396399935622),(1401,55531176271892),(1402,454911396019609629),(1403,250087463944691354689222082566),(1404,119989614077765957342773252),(1405,55529901039652),(1406,55528894341140),(1407,55531981414441),(1408,55530236583956),(1409,972864940955304072),(1410,7969817686545936883848),(1413,4362313745),(1414,3557064733),(1415,55528894308381),(1416,140203236270255),(1417,68726724927524),(1418,68726255165485),(1419,855784545655709849),(1420,30529029751918534737313796),(1421,792726454156722215),(1422,328789163828887577),(1423,486444290999353364),(1424,8389484645),(1425,563009333223948308),(1426,50583373783069),(1427,8523427179288354660498),(1428,1044928033423917201),(1429,562997784123482132),(1430,972865490711134341),(1431,534850549461091679044652630148),(1432,127005875265686),(1433,106115422937264),(1434,1044930232648343685),(1435,963875884916981809),(1436,2072669),(1438,124257364754602),(1439,562998337436098585),(1441,1031434827398979717),(1442,8560329682332482404521),(1443,1148518522240229545),(1444,842273746974982288),(1445,12752183431),(1446,140203169136814),(1447,56631627259949),(1448,1148524019664003206),(1449,481941791554625581),(1450,140200283398255),(1451,100617260679327),(1452,235232183916060715549525737478),(1453,8560320674582800539781),(1454,531454995149824019),(1455,8560320664682497769492),(1456,68727664844892),(1457,106115422937254),(1458,454911946379567124),(1459,1040457421293019305),(1460,139650124816541),(1462,815249400431583365),(1463,56631627423780),(1464,121501941121092),(1465,1026930677746540588),(1466,76774906955189633609343124),(1467,999920077649698973),(1468,9297974255401676275756),(1469,1148548759414038623),(1470,55531914207237),(1471,14646953507848106164230),(1472,3246811622151467221009),(1473,1031423832416870548),(1474,59380406493204),(1475,1148524020402372778),(1476,12818325545),(1477,123156577132593),(1478,810740296265924657),(1479,200569258611288561386162012164),(1480,4353827965996116664345),(1481,127006345191587),(1483,65289041676625739242455173),(1484,4353679326865300561939),(1485,100617461932185),(1486,8707655931444423991429),(1487,12147007509),(1488,463904850170945558),(1489,90712930852902),(1490,1031427131153162388),(1491,7010605019008161120418),(1492,124258908332213),(1493,824256599484997779),(1494,99516809453721),(1495,139650124816537),(1496,100617461989397),(1497,14647039066893768007684),(1498,262466865186126916074095132678),(1499,531458844850053158),(1500,14647025563242919510022),(1501,2150128559604751696478987326898180),(1502,1024077),(1503,35667112131297494145056841),(1504,2535603281402902116133019155054598),(1505,30830265051093924579426308),(1506,60476360892425),(1507,35738087776304),(1508,35738087776301),(1509,125906363785385),(1510,24482445096286304323436550),(1511,9335119972063175688236),(1512,4161200135),(1514,4353931535042644164655),(1515,16980353052),(1516,17114521790),(1517,963875885588340800),(1519,1008909132882002052),(1521,139652338999399),(1522,887257510472917000),(1523,3246910701343672049672),(1524,139654957080604),(1525,653654103178505948025053118473),(1526,1148520721598955670),(1527,8781690634858845773990),(1528,495452590638030889),(1529,815249399356948520),(1530,8191327264457341788313),(1531,60755754297986471634763909),(1532,1252046328155013143),(1533,6899870508621260685452),(1534,434195),(1536,1008905833206194308),(1537,99516809420947),(1538,216195324652560401),(1539,8264956586725259550852),(1540,1148541614467260566),(1541,77077544414125838975705254),(1542,1008905833675915410),(1543,4362526767),(1544,9408979012007083901081),(1545,30528254930112949547933702),(1546,1148536666665402518),(1547,1144013822027309205),(1548,1040435979809530006),(1549,125906229297285),(1550,1144040211581444242),(1551,1787958191540191236),(1552,2760969),(1553,4353927053985890951215),(1554,100617462063273),(1555,99517144924204),(1556,4501537023824492797987),(1557,64878099054599),(1559,56631157776457),(1561,815246651652546713),(1562,454911946379599901),(1563,9297974257601974780028),(1564,68726255329316),(1565,571996911368631905544590999686),(1566,24483552076567813023670276),(1567,60479918055469),(1568,1031423832416788613),(1569,3691421721),(1570,68727664844877),(1573,680108420825276486),(1574,9297974253752878801020),(1575,98832563738330700483633158),(1576,118781315487992126812241924),(1577,35737349365777),(1578,35736879677448),(1579,3556933651),(1580,6494015113553259995281),(1581,20272937948647188742084489327612755986),(1582,531485236350738502),(1583,968378385771700377),(1584,68727664844845),(1585,89070643503128),(1586,3726683704036826914884),(1587,29140413947939),(1588,14646953510045854253060),(1589,1787958192144269318),(1591,68726255452237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfec5c285fb091d 0xb0e54280c68567 0xb0c38f8a91018d 0xccc19a876c818f) (w 0x1c00787e28587 0x1f843bb42db801a 0xce600e83e28613 0x16a430343d98386)) (q (w 0x31a236c09b12e6 0x227c21e40c787b2 0x3745954445888a 0x15ae29e85aa89e3) (w 0x1aa22d5cb5f0a91 0x8f4439858f0d2e 0xd1c1f083110eaa 0x7ec19c878f037e))) (q (q (w 0x1edc375801d0efe 0x203c06383d90e4e 0x4a406383d90e4e 0x27a439f4129818e) (w 0x76063801d0252 0xce43e481c30a45 0x76063801d0fa6 0x2c8a063c4d71645)) (q (w 0x11dc60a41298aea 0xe7417b860c837f 0x59c0c241fb87a2 0x3ec07986a8830b) (w 0xc461158af885ef 0x183a19cc4ef0935 0x33c63443d983e6 0xe6a24dc9c106b6)))) (q (q (q (w 0x24345a6439b86a2 0x154a291c3cf0796 0x163e137890d0baa 0x17ee1d6830307c1) (w 0x37e24d822501bd 0xe0224dc19717cd 0x177448a4645868a 0x1c6e0f387c88cc7)) (q (w 0x8060fe82010701 0x1d423b6c5e91781 0x31823d6cb210b02 0x9b460547db8bd2) (w 0x1d1c10e87308fc7 0x164446347f98f32 0x1d1c3ed8780916b 0x1be248ac7990f3a))) (q (q (w 0x99c4ff47db8fb6 0x24ce1878aca925f 0x125c24a81150b79 0x12540898bc29293) (w 0x27762558471113a 0x220a501c5831625 0xa9c1dd4883868a 0xcd43f943bb95e2)) (q (w 0xf8c0de8aba9413 0x168462e4a1987c2 0x16ec2d28bcc9463 0x65c4334a398b66) (w 0xe745438606949b 0x179c2be85f094bb 0xc6418388149513 0x2b8614083789597))))) (q (q (q (q (w 0x2b6257cc0c1073d 0x1d1a56cc33b14d6 0x17a42e84b079042 0x2cae089895e9613) (w 0xa0a59dc25b06f1 0x49c34a4b418432 0x2d7e18c8286969b 0x1d825b5c3130b75)) (q (w 0xd625cac05d0bba 0x2aec6294bc18586 0x2f4e55c84df102a 0x137c5e983af1431) (w 0x67408c4a19981e 0x2cba08cc37906ea 0x4842504b2f965a 0xc6431a412188f2))) (q (q (w 0x13fc3e44bd3860e 0x13fe23b849d1162 0x20e2c0808311f9 0xa52458c51d11c9) (w 0x2c4a472c06b0aba 0x12ac3164bdd8b16 0x2f865fe87de8c5b 0x2f72067c0cf18ad)) (q (w 0x15a42e84bdd8432 0x1a9e5d986a697cf 0x125c24a810b1785 0x17cc2c4876c8217) (w 0x22d224ac3350bd2 0xb944334bb3843a 0xf841418289032e 0x27564e989d49787)))) (q (q (q (w 0x1745f0847f17cd 0x1fac19a85f508b2 0x2ffe1dd818a97cf 0x17d405d817318b5) (w 0xe440c983e30be6 0xe9c19d85df06ee 0x7644c641738bd2 0x26321c8c11f06a2)) (q (w 0x302e1a7826718b2 0x1f163e88a8f0f89 0x10f23e8c0f11315 0x2b224c5c0f90816) (w 0x13744bd4c158b22 0xfb41e18832985b 0x100c3f24c3187e6 0x31261a38906988f))) (q (q (w 0xda41b085d50891 0x4340dd813e8893 0x2e060e08b8098af 0x18d42de869b0671) (w 0x5760ae89f28673 0x16f646f861f0fca 0x1a124f9c347170d 0x162c4eb4b87861e)) (q (w 0xe5619a839498b3 0xeec153817b05a5 0xc9c1de417b95e2 0x25c2169c3f307da) (w 0x1ac14c43bb8982 0x316e634808292e3 0x3ac44b802306bd 0xee41a6839c98bb)))))) (q (q (q (q (q (w 0x89c2c3868898c3 0x170c47e47f38fe6 0x246e26e891a98d3 0x16fc2e988af01c9) (w 0xe7c102896c81cb 0x181c30484d10742 0x2ae426f8c68840b 0x16fe26e8b2489bf)) (q (w 0xf9a457c3af1799 0x35c62d496d9786 0x2f9a592c35b01d6 0x17cc0758359042e) (w 0x2f0e2f483351602 0x2f9a408c8110b4d 0x17a445285f3041e 0x316e5fe8c5a98d3))) (q (q (w 0x31a6634821f06b1 0x1144ab8bed0dd9 0x25c04a808f008e 0x7740a7408f8d96) (w 0xf8c45487ea812b 0x2d2a454c043008a 0x22a435b4957878a 0x11c1c383a5003a)) (q (w 0xd14363808f008a 0x11c02283850d96 0x34003888b0d96 0x255c354408f801e) (w 0x3c003800d011e 0x1c4cd408f8d96 0x1bb2365c00f001a 0x1b7437084a309f2)))) (q (q (q (w 0x129c02480450956 0x1b6401c8a188093 0x1b8602a88c28947 0x28614180a10509) (w 0x3c0228707029d 0x1ba2376c1db0086 0x13c424487079672 0x13c6238804901ba)) (q (w 0x1242448c2d0e0d 0x1140a780cb08e2 0x1adc36581e90086 0x139436544f189e2) (w 0x1c00684f10d62 0x287c3724707801e 0x15d42c585830d0e 0x1b960078007001a))) (q (q (w 0x182c3e283a50a85 0x1b942d8859f0aaa 0x141c28484630866 0x3c003800d0d52) (w 0x219427686d7021e 0x131421c841f011e 0x21a437485070a12 0x219424c84ed0e0e)) (q (w 0x78c3768c63021e 0x1c00684f10d62 0x12404785df001e 0x11c424883570d96) (w 0x10ce251808e8093 0x10c02280950d95 0x1adc21986b1148a 0x34024888b003a))))) (q (q (q (q (w 0x1b2a024c00f000e 0x12602486e9150a 0x3435484f905b5 0x1b2c36e800f000e) (w 0x25ac36340498092 0x1ada04ac08f0092 0x11416dcc43029e 0x23c02486c70086)) (q (w 0x25604a86cb03c6 0x269c0cac19507c5 0xe9c45287eb0fce 0x12436386d90072) (w 0x3440d808f0bbe 0x1ac201cc00f000e 0x1b4c04a843384be 0x3c003800d0072))) (q (q (w 0xe604780490d8e 0x3a435881e305b5 0x114006835b0196 0x1b2c021800f000e) (w 0x23c02486c70666 0x119c2dc40458da6 0x340078432812b 0x23c02486c7000e)) (q (w 0x43c57086be85b7 0xe9417f83df051e 0x7741f183e718c6 0x25c02380430372) (w 0x1aa419983590416 0x177c02286cb05b6 0x3404780490d8e 0x32c275800f000e)))) (q (q (q (w 0xe416d84e506b6 0x1b2c02486c70666 0xd1c4174007811e 0x3e1df8606801b) (w 0x158201cc53d0835 0x14f42b140438a7a 0x11e29e841c808b 0x1f12024c51d0f89)) (q (w 0x15443e2408f8aa6 0xb6e2ab87c4812f 0x9ea13ec53d04f9 0x15643e2427b8a7a) (w 0x106e2ae87c487bf 0x1f1220ec55b0f89 0x14843e2426f84de 0x10e62d487c48867))) (q (q (w 0x1f1220bc4170f89 0x9a43e2427584ea 0x9b613687c484d3 0x1f1213bc2770f89) (w 0x211c3e2427384e6 0x128e46787c48933 0x1f12275c8d30f89 0x25743e244f18a6a)) (q (w 0x148651d87c48a3b 0x1f1229ac8ad0f89 0x14f454645439096 0x154e58887c48aa3) (w 0x1f122aacb270f89 0x254c3e2455794fa 0x129625287c48ab3 0xbca036c06d0f89))))))) (q (q (q (q (q (q (w 0x2e4c3e242f38a7a 0x15765f787c48ab7 0x1f12015c02b0f89 0x20e43e245619282) (w 0x16a660c87c48ac7 0x1f1235bcb450f89 0x20343e2467d8cfa 0x5b60b687c48d7f)) (q (w 0x1f122bfc57f0f89 0x9e43e246c79662 0x80e29e820284f3 0x1f12365caeb0f89) (w 0x24343e246d396ce 0x1b6661d87c48daf 0x1f1236ec9df0f89 0x11b43e2458f8b1e))) (q (q (w 0x1b9647287c488db 0x1f12374c53d14b9 0x1f8c3e246ed9162 0x1f1629e8a868e0f) (w 0x2a3a103c53d040d 0x1c009453d8a7a 0x4be09784a08027 0x502250c26f011d)) (q (w 0x1f8e52c805513aa 0x23da406c4111481 0x1d41d0482f843a 0x26e003809a8743) (w 0x6a21dec0070779 0x1c33f41a9800e 0x20e6003885e8cff 0x25ca423c00710fd)))) (q (q (q (w 0x1c3cd484b800e 0x217e00389b68f37 0x223242bc00710ad 0x1c4894869800e) (w 0x5ae003816a90ff 0x14d2446c007141d 0x1c4304535800e 0x201e003880690c3)) (q (w 0x68a454c00715e1 0x1c5a841a3800e 0x20ce0038832915b 0x1582458c007152d) (w 0x1c4e34561800e 0x74e00381d2919f 0x2c21fbc00707ed 0x1c36c40b1800e))) (q (q (w 0x58600381608db3 0xd2236c00708d9 0x1c44c4035800e 0x202600388089133) (w 0x5ea469c00717fd 0x1c554417b800e 0xb4e00382d291cb 0x2592003c0071861)) (q (w 0x2bc04d43298652 0x6961f682ed034a 0x24361a180eb1631 0x1f9a101c3cf0405) (w 0x16946114195832a 0x1fac1ad88b90b9a 0x65c074825f038a 0x17418983e70faa))))) (q (q (q (q (w 0x244e091809a8fcf 0x21a41ce4941839a 0x25340b0884702c6 0x1b920b0c87312ee) (w 0x27404d486984de 0x255e1a98bde92a7 0x204a4aec30f1681 0x20843a7468d8d1a)) (q (w 0x25ae11082190f86 0xe7a4b9c85d07e1 0x25ac1af49b7877a 0x2a4438f496b8f8e) (w 0x25ae3e3896b01d2 0x1c7c4e3ca910f8d 0x148c3c449d581d2 0xd6c1848331066a))) (q (q (w 0x1f244b5873913aa 0xeac0de83e28613 0x255c0b5839e8a47 0xea416f83e092d7) (w 0x144402e852315ee 0x5040e0892285bf 0xc840d141c1828a 0x2ccc1dc88bf07da)) (q (w 0x148e09687c88347 0xd8c1b4834b12f1 0x2ab245fc3090ec6 0x25e450a852d016e) (w 0x100436f87af0416 0x1f224eacb1f0806 0xa741c7885590aa 0x18843ef800514f2)))) (q (q (q (w 0x1f1c18486df0f5e 0x16381815d135e 0x208c19188dd0599 0x14b400282150e9e) (w 0x9c016815d1632 0x1e24198834b01fa 0x100c4ea88bb06c2 0x1b7c3d78b1f0802)) (q (w 0x2a040b780cb04fe 0x1ddc38189af117e 0xc243b188310a46 0x2e741a580fc800b) (w 0x161c3a78323154e 0x2a040b780050aea 0xc243b18831117e 0x4bc56e87b8800b))) (q (q (w 0x157c3d284c70072 0xd2c07e8b5b083a 0x143e189070bae 0x22fc540816f0e06) (w 0x1ddc18487631062 0x3e460040058a46 0x14016c3090ec6 0xc243b18831117e)) (q (w 0x4be00e8702800b 0x3032002c0050f2e 0x1d8c4188825005a 0x1f1a002c0050612) (w 0x149414ec2b10b36 0xc2c4778070871f 0x133e2678550898f 0x156a2a8c3451881)))))) (q (q (q (q (q (w 0x176403884cf074a 0x1439c899b0a3e 0x743818551068a 0xc243b1838f0f86) (w 0x300c10584c6899f 0xc243b18345099e 0x7438180050e72 0x133e5e48788898f)) (q (w 0x2ea22adc34713ed 0x1245e487891286 0xe3c3e183090ec6 0x22fe26387770f8e) (w 0xd9c0658b3912f5 0x1ddc3dc84090416 0x1439c88bf098e 0xc243b187c7068e))) (q (q (w 0xc242ad876291df 0xd9c10584088ab7 0x147c620899b01e2 0x1d8c1a388ef0ab6) (w 0x1c0c1c787c30612 0x1439c88bf003a 0x1ddc26784c70eee 0x21144f4438f898e)) (q (w 0x1f22204c0050e72 0x213c016438f871e 0x131e1848763147e 0x3e4078884f1335) (w 0x7438183090ec6 0xce2267c38f0e9e 0x28cc04e83af06e2 0x1ebc0dc886d03de)))) (q (q (q (w 0x9642ef83dd0dbe 0x104c62783e483df 0x41c4e6895f10b2 0x1ebc3dc81ef02a2) (w 0xd1c2ef841f0dbe 0x1ddc141825915a2 0xa240258703098e 0x2e2c26789390416)) (q (w 0x1d8c1c7874f003a 0x1c7c00287390612 0x48620b812083df 0x26a40f784e702c1) (w 0x924568899b0242 0x1ce41a389390416 0x131c3bb87c9000a 0x133c428801d0e06))) (q (q (w 0x1d8c3e3838f0e9e 0x2f1c3c441618612 0x1ddc0028b8b02c2 0x1d3c00e8703098e) (w 0x131c2044161871e 0xe3c3a7801d0e06 0xce40b4895283df 0xa0c568825906e2)) (q (w 0x1ebc07889390416 0x1ddc42c83af0dbe 0xc243b18347098e 0xce612488e882d3) (w 0x5a419c88951335 0xf841d2839d054e 0x13043dc81ef068e 0x1ddc2ef8161094e))))) (q (q (q (q (w 0x743818b8b098e 0xe3c3a780050e72 0x58620f83090ec6 0x131c3bb8b8b178d) (w 0x5a6002838f0e9e 0x15d44c88b710c01 0x82c1fd88f713f6 0x1d8c5d289390f86)) (q (w 0xe3c3a787c70612 0x133c0b0886f0f4a 0x4be09781690f12 0x188a0b0c5ff0f8d) (w 0xb460d4169805a 0x1d8c412882d1336 0xac42cd402d8612 0xb6016829c83df))) (q (q (w 0xb43a7884f02d1 0xb61848763104a 0x177c52c88550f9d 0x28bc1b087770662) (w 0x5bc06e80150492 0x1ebc42788411336 0x26bc3e383090ec6 0x1439c802d0e06)) (q (w 0x1f1c4ad87c882d3 0x9262448a99074a 0xa0a0b4c1690e9d 0x315c50a8ae51596) (w 0x23cc200840314b2 0x1324252429d81ba 0xe6c48083c104f6 0x1e9414e87770256)))) (q (q (q (w 0x23cc3dc83fb08f2 0x271c38f80dd12f6 0x1b7c3d7820b1486 0xc243b1812f0f2e) (w 0x1c0c4d7816109ae 0x440028739005a 0x15ca095c169016e 0x272c2d187df05c6)) (q (w 0x123410885410f9e 0x1b7c3d7829d01c2 0x173c4938c5714b2 0xa762ef84890b96) (w 0x32c14e88210f85 0x1a5c1b387770e3e 0x2dc1a5812b1402 0xc243b1874f02d2))) (q (q (w 0x26bc0b084d70f8e 0x1439c802d0e06 0xb641d28ba68257 0x16f44e58a990f12) (w 0x315c48e86850912 0x1b7c3d785df14b2 0x1dda0b4c0dd0562 0x1e5c38f81690a46)) (q (w 0x26bc0b084d7025e 0x4ac187802d0e06 0x2dc00880050e72 0x139c18487630696) (w 0x922097c1610f8e 0x3743bb8a590d0a 0x4bc4e3871f145e 0x1c0c4d7812b061e)))))))) (q (q (q (q (q (q (q (w 0x1ebc0b084d7005a 0x1439c83090ec6 0xb60d48608800b 0x2cba095c2f10655) (w 0x58c469412f8246 0x58642f887f057e 0x1b7c492822518b5 0x5a6002874f0f5e)) (q (w 0x1e5a0d4c51f0025 0x23f44d8845116d6 0x17e43ee871f0f12 0x1ce406f89ad0b02) (w 0x1ebc36f858b17ba 0x5a43bb80050e9e 0xd340e340df8e06 0x263445e8796844b))) (q (q (w 0x1e241a683cf1422 0x1ce42c585f30bd2 0x37c3a7800517ba 0x37e3e481690eee) (w 0x1f0a0b4c5e9116d 0x25e439c88a71766 0xa762f980048493 0xafe2a88245180d)) (q (w 0x17cc2f48a9b0f11 0x143a7858b000a 0x2c22171c0df0ec6 0x157c46c43098676) (w 0xe6e3e2860c871f 0x1d3a1f2c2690dc9 0x3dc38f84dd12ce 0x37c3b182e3000a)))) (q (q (q (w 0x22ec3ee878885c7 0x1d8c002874f0b16 0x1374591440981be 0x340b28248891b) (w 0x2cfc3c487c90e3e 0x162c14e85c70bd2 0x12e420480050e9e 0x743cb80df0ec6)) (q (w 0x187a06fc2e30e06 0x926496828700a2 0x2eaa14ec8b70009 0x22943b142e386a2) (w 0x1e2406f820b047a 0x2634533827c8813 0x14cc2ea851f0f92 0xa6403284a58dda))) (q (q (w 0x21145db44c78522 0xb42264c7890eee 0x181c29c899b0f8a 0x263442585d506a2) (w 0xb463e48c0b01be 0x12540c983a90359 0xafc04e8763066a 0x9442648c0b05a2)) (q (w 0x15d420487af0dbe 0x2ae42fa85f308b2 0x1e242f4829d0f86 0x1400e87030f92) (w 0xcec3b641ad8bb6 0x1941688777108a 0x131c20e81ad051e 0x15d420487af0dbe))))) (q (q (q (q (w 0x1f0c2fa85f308b2 0x1c0c3c485e9053a 0x12920d6c005003a 0xe940918387051a) (w 0x1e245e383e10eee 0xbfc204801d0e06 0x37c192831d0136 0x15d414e87c3035a)) (q (w 0x143c485e90be6 0xa3608f8694835b 0x24941ad819506ed 0x1f0a0cac33300ba) (w 0x1c7c3de84dd1526 0x7438180df1866 0x2c4a14ec005035a 0x226215fc5830622))) (q (q (w 0x266c03e84cd17f6 0x25dc4a6884705c2 0x209c26b871f10e6 0xb4606f80050bf2) (w 0x3ac23f8c29045d 0x1ddc19987e1124a 0xac426b85ef07ee 0x21cc4bb805d000a)) (q (w 0x198c27843f781be 0x10264cb83f5080a 0x1ee408c8b4d0eed 0xd643ef81f30812) (w 0x17d444980eb0b8a 0x1f240d680df129e 0x19d402e801d0e06 0x23f415f87c30c7e)))) (q (q (q (w 0x2ff43d78ab9177a 0x1b7c002829d0ec6 0x13741fb871e8813 0x90416885750812) (w 0x23f432b82bf0f86 0x1b7c5fe8ab9177a 0x6b413f80df0f5e 0x7438187c9000a)) (q (w 0x1ba20d6c29d0ec6 0x1f2214ec34d079e 0x1e5c06f8323115a 0xefc3e442d1835a) (w 0x1e5c06f832307d6 0x21ec3c441ad835a 0x14168871f035a 0xc9418e809a835b))) (q (q (w 0x3a4448800485a3 0x1ec1de839887ef 0xcd4634440981be 0xd1454e8aec892b) (w 0x129606f80050bd2 0x242c06884850319 0x17c426b80030372 0xe2c2c1837b148e)) (q (w 0x2a021c5c5e914f6 0x37c1588931105a 0xe2c3e1800510f6 0x1ebc36f8703135e) (w 0x6b439c84a50eee 0x291c3ef438b800a 0x266c2c1837b016e 0x82c11c8a43142a)))))) (q (q (q (q (q (w 0x1c7c1c58a21175a 0x1ebc36f8a7b10f6 0x142f480df0562 0x12521c5c1ad0e72) (w 0x6b439c87af0dbe 0xe2e1c58763000a 0xb5c03e89570811 0xb14323440981be)) (q (w 0xb1606f838b0f12 0x61215ec2bd10bd 0xc415e807d02f6 0xb844cd82c501be) (w 0x1f2406f83bf112a 0x261a018c38b0f12 0x5ee0e788a910fe 0x26720c2c85f0599))) (q (q (w 0xc40c2817b0582 0x2254170899b00fa 0x1e2406f87c9077e 0x40c3b1417b8716) (w 0x26c0b08163001a 0xa9c0bd83970812 0x266c03e8031030a 0x22541ee800505c2)) (q (w 0x1e243e480df077e 0xb4c06f40318716 0xefc016838b0f12 0x1e2406f82a70f92) (w 0x12dc475402d8716 0xb5c2cc84070f4a 0x6b439c85ed006e 0x3a4002802d01be)))) (q (q (q (w 0x23020b0c0310e3e 0x2ac05481610416 0x1c0c07f884903da 0xefc4ce81b903a6) (w 0x1e2406f82a70f92 0xc43b1802d0716 0xb403a800c805b 0xe2c3c487c9077e)) (q (w 0x1e243e483bf0742 0x2a243ef400d8716 0xb62c18a4706f6 0xefc44a800d12d5) (w 0xe2c3c487c901be 0xfdc3de8762801b 0x37c2fc85830f86 0xc6002838b0f12))) (q (q (w 0x2ae44b680eb1775 0x1d8c4a78bfd177a 0x143d786df174a 0x25dc0d687391716) (w 0x1e24018871f10e6 0x7438180df0716 0x2fda03ac00d0f2e 0xb405b899b00fa)) (q (w 0xfd41fd84010f4a 0x1714296852b0416 0x1ce43d786df0be2 0x1e244398977035a) (w 0x7438180df0716 0x142c1800d0f2e 0xc438f80750f86 0x1f44c2818e805b))))) (q (q (q (q (w 0x253442382e11336 0x137438f887312ee 0x1f2406f802d09ae 0x2e2c002838b0f12) (w 0x1e5c00e8703035a 0x3ac60f4005801a 0x2ed2006c68116fe 0x2ff44928bbd1572)) (q (w 0xc6206808e805b 0x1d62c182211625 0x8ba06fc58311ad 0x3fe3f08359003e) (w 0x586002853d0f6d 0x10ba0bdc3a5127d 0x1dca0c2c4bb00aa 0x30240838127134e))) (q (q (w 0x143db887d074a 0x61437f84b51212 0x6b622e845b00ba 0xfd41fd84f10f61) (w 0x117422d84b50856 0x28f42ba83130e96 0x6b439a81611496 0x1edc4b4878483db)) (q (w 0x17407187d90fd6 0x7b43c9800508be 0x162c3a542bd896a 0x6b439a8a4b0cb2) (w 0x1415e86ff03d2 0x24220d6c1ed0f26 0x7a425a805d1822 0x1ed43db82bd0dfe)))) (q (q (q (w 0x7b43c98005035a 0x7b620b808e835b 0x1215ec4e30009 0x13a400241e383c6) (w 0x7860f080048583 0x120eec1dd0009 0x13d400242c589f2 0xe5e27b80048717)) (q (w 0x121d0c4fd0009 0x140400243f789f6 0x10be23580048813 0x12235c5030009) (w 0x12f400244a58986 0x12f625f8004896f 0x120f4c1e90009 0x13cc00244bf89ca))) (q (q (w 0x75e0eb80048987 0x120e8c1d10009 0x79c00241eb83d6 0x131e286800483cf) (w 0x12264c5070009 0x141400244cd8a12 0x162858004899f 0x4820f2c1e50651)) (q (w 0x17845df41218982 0x12a62f084a88653 0x2cea260c3dd0cb1 0x17944a444e38bc6) (w 0x13a62c1882689cb 0x17fa279c5e513b9 0x117431642bd857a 0xb14442445f88be))))))) (q (q (q (q (q (q (w 0x13de17e856a89eb 0x16c227cc5831495 0x116c3d9842b123e 0x1ec2230c46108ba) (w 0x91460144f989f2 0x105c25b864e89f7 0x224223845f0572 0x1edc22580870116)) (q (w 0x12d41228460810f 0x21c3d081ad0ebe 0x1d2c2ba8a6c8113 0x10ac62c8a4b07ea) (w 0xaf43da845d08b6 0x1cd40d6875f096a 0x12404387a10112 0x105c25b843a810f))) (q (q (w 0x22e25b849c8113 0xaf43da808709f1 0x7ac002408782c2 0x4944194161885e) (w 0x1ac0f4815707e2 0x129405841ad896e 0xae6122881c8163 0x10ae379801d0e8d)) (q (w 0x3ec079884f1325 0x26a21dc0f7003a 0x10ec2154447854a 0x20c4445443b81ee) (w 0x112e21d80f301f6 0x2be50980af088d 0x95a223c34913ed 0xb5222dc88b0fde)))) (q (q (q (w 0x2be0c082d7015e 0x1dbc19d83a5122d 0x9cc29b42d58f02 0xb542c981b70136) (w 0x2bc367818b00f6 0x166427184bf0866 0x1dbc099833b021e 0x8e407b86fb1402)) (q (w 0x2a4424887310692 0x3ec44588730f02 0xa9419740af81e6 0x6040e881e10136) (w 0x2f6c19d86168267 0x8241288a010ede 0x4cc367818b058e 0x2bc28f845b097e))) (q (q (w 0x32c2488471095a 0xd2411c80f70df6 0x3ec44588730f02 0x111c44540af81e6) (w 0x4ce3ca80f301f6 0x81c26a859902fd 0x8e4099851f0866 0x11dc07980fb1116)) (q (w 0x17fc3ca84c3097e 0xa057c0af097e 0xe12063c4b9018e 0x51408380a51232) (w 0x2ba052c0510282 0x3dc215843b0896 0x4ce217843c815f 0x51641483f5094a))))) (q (q (q (q (w 0x5fe2e6836f0a91 0x1bba0c0c09913a1 0x3a438a41b78d06 0x9bc4808418840f) (w 0xcd410342098da6 0x22e2103c35906be 0x21c4914239810e 0xa96043892a84e7)) (q (w 0x26b2163c0871305 0x21c4e442d5810e 0xdbe043861e865f 0x276a21dc08711f9) (w 0x21c3174447810e 0x236043808c8897 0x18d222dc0870c61 0x21c31c445d810e))) (q (q (w 0x1186043893a88bf 0x1872256c0870c65 0x21c30844d5810e 0x1136043844c89c7) (w 0x289a27cc087146d 0x21c40a44fd810e 0x140e04387ce8a03 0xa82282c0871451)) (q (w 0x21c33642a1810e 0x1426043864a8a0f 0x2b92285c087158d 0x21c55d450d810e) (w 0xfe604383f88a47 0x60a293c0870a4d 0x21c2e94183810e 0x14f60438b188a6f)))) (q (q (q (w 0x2bda2a0c0871075 0x21c433455b810e 0x166e0438b588ae7 0x2b7a2d1c0871825) (w 0x21c3ef45bd810e 0x636043818c8ba7 0x2932308c0870ed9 0x21c56c4617810e)) (q (w 0x187e0438aca8c3b 0x20a311c0871439 0x21c5e94083810e 0x18c60438be08c5f) (w 0x2f9a319c08712d9 0x21c0b94635810e 0x18e604387e282e7 0x2862072c08701c9))) (q (q (w 0x21c4864647810e 0x193e04387e68c97 0x70216fc08705bd 0x21c59241c1810e) (w 0x92604382488cb3 0x652336c0871785 0x21c24a4195810e 0xb6043802c892b)) (q (w 0x2892043c08709bd 0x27c28244df823e 0x1b7e3f2836e8d0b 0x2b6a374c6750875) (w 0x239c08387c117c6 0x1ef43aa46ff8706 0x137443d89670f1e 0x2cb407889ba8e07)))))) (q (q (q (q (q (w 0xd144688127157e 0x1dac3e084bd11fe 0x4ba38fc05d0bba 0x49c41b412f8122) (w 0x1dac3e081e7068a 0x1c7e02e85dd0e3e 0xb4c1f581eb0779 0x18340d7839e877b)) (q (w 0xa4a0d7c2d107a6 0x78c1f7429380d2 0xc0418682728e6b 0x1b8458e89d30436) (w 0x26a39cc25b00aa 0x132a3a5c1d703d6 0x154c04d474f882e 0xfaa3afc1eb03ae))) (q (q (w 0x75c0f5887f1072 0x13340dc8a348ec7 0x1dce12585208edb 0x75c51788330fd1) (w 0x28041f583ed03c6 0xfb40eb88328eef 0x7ac003478587d6 0x7ac1f9478990ba)) (q (w 0x1e4e1e488391066 0x21323cbc98b02b1 0x7740ac47a1868a 0x1ebe26b84cc8f4b) (w 0x26a3d8c3bf0409 0xea436f47b383c2 0x652109c7d50426 0x103c2a243a9874e)))) (q (q (q (w 0x158408f86ca8dbf 0xdbc2e181828ac3 0xd3c1a886a88307 0x3d407786a88d97) (w 0x1ede5fe8c6a8f6b 0xd7a3dcc5831585 0x26a3e1c0230042 0x47c07781d90192)) (q (w 0x1f160f481588193 0x1f1e39386470f3d 0x121c31084db08c1 0x172c28a801f01aa) (w 0x14ac5c285311566 0x20da26dc4b507f6 0x12943d547c98e36 0xeec09387c88f9f))) (q (q (w 0x1e9607b87a48777 0x16b623185ad1555 0xfec2a28a4911f5 0x1f4a3e4c40f0a22) (w 0x123c26b84dd0bfe 0x160c58f47d981ba 0x2da43ec87268fbf 0x2c8a3eccbaf0e16)) (q (w 0x37426e87e38b06 0x12723f3cbaf0e16 0x105c25b80890812 0xa64176827c8113) (w 0x30c3548027156e 0x228c105836906c2 0x15d441883f50112 0x1f04244846f0bfa))))) (q (q (q (q (w 0x2da439380dd08f6 0xfec3d585ff09ae 0x9e5d7870b0fb2 0x7cc3aa817b06e9) (w 0x106c2968527042a 0x14f42e785c1004e 0x1dfc37589ef0912 0xfec3d584030802)) (q (w 0x135c2fe85750fb2 0x2da439380dd0bfe 0x2ebc385801d0f3e 0x22c43ee878e804f) (w 0x743cf87e70e4e 0x1f4c2c18baf0e16 0xaf43e94027804e 0xaf438187d28113))) (q (q (w 0x9c5b487270f9a 0x9e5d7870b0972 0x1dda0bdc6eb0c8d 0x2ebc5e58c250f12) (w 0x138210ac79f004e 0x203c39381c3184a 0x9c10a8baf0e16 0x15a42b386de804f)) (q (w 0x2d7a0e1c5e70be6 0x17449a421580a2 0x288442786a884fb 0x88c4fa4361904a) (w 0x96418382828447 0x11ee17086a88813 0x1ec03e8857136d 0x127625f816711a6)))) (q (q (q (w 0xfd402481290a71 0x10042e94129891e 0x17c42e2852b16fa 0x1432247ca89148e) (w 0x111c06681430376 0x1aa2066c2550382 0x20b44f282f71836 0x9cc31b880c8383)) (q (w 0xbde087810d06de 0x2d8a270c5a70b69 0x1a140a0452784de 0x20cc1f54569827e) (w 0x1706003878903ae 0xe3a342c0490a65 0x30c57c438f848e 0x11d408984968187))) (q (q (w 0x1b7e25287f088eb 0x162c3908ba50e1d 0x9a40f647038b06 0x10bc00247778866) (w 0x26a3c4c1e7000b 0x1edc04147d983ce 0x79c440809a8107 0x1f9e0f483f08f6f)) (q (w 0x10fa3f7cac10e29 0x1fc6257840f0bb6 0x203603584a502ad 0x1a7a407c5c50a8d) (w 0x152c0cf85a508be 0x103c2f0843f0652 0x10fe1e18b168653 0x26a003c1e9000d))))))))) (q (q (q (q (q (q (q (q (w 0x79c0a7469f84d6 0x1e0c34a87aa902b 0x17c541481d9412 0x99c11a82949077) (w 0x1c644de87829083 0x49c422c1cd0d2a 0x1e9c47a87489093 0x8ce11b8233109b)) (q (w 0x19ec42ac34f1319 0x8ca42bc05f00ca 0x8fc42642338416 0x82c119867b048e) (w 0xdf41cd82cc8467 0xb44276818700f2 0x48c3d1889d0136 0x1eac4228849020e))) (q (q (w 0xc744c0439b8466 0x19be07c866e908b 0x65c160888f1471 0x20c38c83e70f52) (w 0x4dc189864f0faa 0x21141cd42c18daa 0x1d7411987ab10ae 0xb043a4439b8cde)) (q (w 0x1e44337875d0736 0xbac28d42c1800e 0xa540e383250086 0xd3c1338c0b131a) (w 0x215c11982c10cf6 0xe4438c42338f56 0x1e0c3f580cb01d2 0xb063ae87ab051a)))) (q (q (q (w 0x3c440a42eb89f6 0x1e9c08f881d0eba 0xd4417587ab131a 0x26343d542eb8466) (w 0x8cc1a882eb00ca 0xe4611e8c0285d7 0xe6e1d288ab029d 0xbac3a483910581)) (q (w 0x1fbc3c542338466 0xb0606580ef0fd6 0x47c1a8839b0705 0xcdc62e860e85d7) (w 0xd7c1ad84b50723 0xb043f585250d9a 0x9fc14682eb0196 0xb061588065016e))) (q (q (w 0x317458083370c1d 0x129c3938b0d06b6 0x53c0ab80cb01de 0xac416086eb0e36) (w 0x19408f80b704fe 0x3bc32787268583 0x1d54375871b029e 0xf8418180e485d7)) (q (w 0x30ac3a2871507c6 0xd6c2e68337066a 0xe9406580ef0bb6 0xbac1468383102a) (w 0xd4411980650582 0xe9437f40e5823e 0x263411984b50faa 0x26a160c35101ca))))) (q (q (q (q (w 0xbae1a8837f10e2 0x198c1ff85190c1d 0x11e413580c88607 0x183a064c35111a2) (w 0x12bc18181f30f92 0x7c39380c90f82 0x1e3c3f588a501d2 0x263437582c105d6)) (q (w 0x2dc1a8811f01ca 0x32611985db04fe 0xf9c04d8845166d 0x1c0ac81b903ce) (w 0x19442a86b281cb 0x2d542a342c180be 0xcd43c381c704a2 0x218c2ed83310b9a))) (q (q (w 0xdfe25e84f485d7 0x1f02175c03905d6 0xbac3e0439b8ae2 0x18a1ffc66f0ec2) (w 0xffc031cb430166 0x11c359839b0e3a 0xa344c686d711c2 0xe6e3e0834d079e)) (q (w 0x1f5227ac2eb0e39 0x1d3410988f1032e 0x84e04e86db064a 0x26e423589750c11) (w 0x1e541a183590426 0x17c00a87c1000e 0xe6c3c38335048e 0x24c44c866f0ec2)))) (q (q (q (w 0x1b4c1ff871d00ee 0x5641fa84a70832 0x22640ea805b03b2 0x1b4c04983ff0e3a) (w 0xa3a02dc05f0832 0x1c744a0826b121e 0x17c20c86d305d6 0x212c3378761048e)) (q (w 0x1d8202dc05b0f82 0x1acc27d80778192 0x1b4c003879500b6 0x27fc156405b8832) (w 0xb045a38b570a36 0x441a78267046e 0x16e1cd87c100b6 0x1ac2b080470161))) (q (q (w 0x110202dc05b0163 0x1ac064c047094a 0x1d843f9874c83ab 0xb8c14b8959064a) (w 0x75413786e50427 0x756035805b0f76 0x1b9435b823f0659 0x1754003826f0a3a)) (q (w 0xd3c35980c9131a 0x1ac0ea898d06a2 0x2d3c3dd40c98f82 0x7561a2876100b6) (w 0x20ec18e894109e9 0x212c2c781d50e9a 0x1d8406484190f82 0xd441a786b3068a)))))) (q (q (q (q (q (w 0x1d340ea84a0852f 0xd3c3598297166a 0x32420c85d506a2 0x9bc109854283ab) (w 0x2634032805b0f76 0x161c47d42138f82 0xbae5a78760852f 0x1eec3a682970f45)) (q (w 0x1da14bc21300b6 0x2cd414c86b3047a 0x84c14b892f064a 0x7544c6809100ca) (w 0x1f0400387950192 0x3260f3815680ef 0x32c1058b0301c9 0x2634198835b06b2))) (q (q (w 0x1f04252843d085e 0x1dc021806b113e 0x39602d80070f2a 0x1f044c681e70dbd) (w 0x1e844978929068a 0x10c03580e50ec2 0x39603b805b0f82 0x2d5c0c3892f0d65)) (q (w 0x1f0417182c1131a 0x26c09185a883ab 0x1c1c35981871096 0xb8c0ea85d5069e) (w 0x3963e080e504de 0xd343b08a090f0d 0x167c61f4213868a 0x1d8218ec55d052f)))) (q (q (q (w 0x1e1c18e86d91412 0xb8c109c213038e 0x16c3dd87c104de 0x1c072874d0f2a) (w 0x2cc252843c865b 0x2d3c3b08959051e 0x1d3444f87bb131a 0xcb4021806b01ca)) (q (w 0x1f04171807700b6 0xbae1a282ea8167 0x238c2dd84a50b59 0xbac05982510a22) (w 0xcb42ed804300d6 0x3943a68b370b0e 0x1eec03b889f000e 0x314c16f407780b6))) (q (q (w 0x30943b082df0636 0x1eec00387950db6 0xa74137878700b6 0x2ce3a687c104de) (w 0x56459a84370085 0x2cc38e88991282 0xcc422805b04de 0x1d343e082c100ee)) (q (w 0xb444258b168167 0x4c059828f030e 0x1dc3e082c1006a 0x2420540b38e9a) (w 0x2ce03b805b0166 0xfd4072c5870a55 0x1eec13785110166 0xe0214ec07700b6))))) (q (q (q (q (w 0x10dc0ac879b05d6 0xa3c059805b0f76 0xcc1608035052a 0x1f0414e82e30026) (w 0xa5402d804300ee 0xb8c1608077006a 0xb8c10987c1053a 0x1c3ca80b3053a)) (q (w 0xce02d87bb0f82 0x1c3ca84330639 0x7543a6805b0f76 0xd6019834f04ce) (w 0x51c0a584350f2d 0x210411a86670086 0x1d3441a8b4f0ec2 0xb041a7804703aa))) (q (q (w 0x1dc01982670022 0x16c3dd80350f82 0x69c13587d88067 0x79c42d4035972e) (w 0x23e424f8b2d07ee 0x49c47385d7097a 0xd4596405b8066 0xcc25e805b024e)) (q (w 0x1de03280c8806b 0x20340da80391109 0x9bc03b88370136 0xd447c88d104d6) (w 0x16c0198127097a 0xe342e483928067 0x1d7456d86d2806b 0x16e2ee84910832)))) (q (q (q (w 0x91c031869f0529 0x158442980470d86 0x124402d806b0abe 0x48c08f81070066) (w 0x61c49786c28167 0x51e091811f00ca 0xab20c3c84b0c19 0x26340e3851b028e)) (q (w 0xd3c41a8237168e 0x6d63b582e30d86 0x129c3ae84710651 0x2740f38077101a) (w 0x1b0c1a8811f131a 0x6d4128826704de 0x6d636280330ed6 0x15ac3b583a1030d))) (q (q (w 0xa5413585610122 0x61e0da805f048e 0x1d74065840f0b55 0x1dc031814f094e) (w 0x9ac0c3809b03ce 0x11c123829504a2 0x17c2b085e10922 0x2b9a0c3c033036a)) (q (w 0x84e34981d5895a 0x53c0f3884b10b5 0x28c40cf82130196 0x11c402d876b185e) (w 0x17c2b0840f0bc2 0x1d7401984af036a 0x84a02dc1870abe 0x53c0658c2f1462))))))) (q (q (q (q (q (q (w 0x16c23881911102 0x157c3ae840f095e 0x17c2b085e1030e 0x2ca02dc033036a) (w 0x16e02d80330956 0x10a059c65f08c1 0x10bc2224187885e 0xfd41fd875d094a)) (q (w 0x23d43a041b580ca 0xbc4147820b047e 0x17c04d846d04d6 0x181c30486c30742) (w 0x26344258351069e 0x91e02d876b0eca 0x14442cf826f0ab9 0x12442958c3f0a1e))) (q (q (w 0x1d9412381b50b0e 0x1d04019849100b6 0x1e40c380b4836b 0x51c361826f166a) (w 0x24bc16881e7023e 0x2d9203cc0650122 0x1d7403c814f0196 0x11c43b284a7094a)) (q (w 0x79c032805b0066 0x1da0a3c247036a 0x91c0da814700f2 0x1fc4119405b80b6) (w 0x1c1c48940798066 0x263442585d5070e 0x51e13780330922 0x19402f88071319)))) (q (q (q (w 0x6d60488836830f 0x53c0a984a500dd 0xd1400480f1036a 0x3152004c1230122) (w 0x6d625281570096 0x11c455185170425 0x1f040658663081e 0x1bc25a84bd029e)) (q (w 0x2c0da87ab025e 0x644048809904f6 0x1c7c0d3873f0246 0x12940d8406f84a2) (w 0x1b1c3548c17165a 0x24091834500de 0x48c51287a1034e 0x2609183450706))) (q (q (w 0x1b1a037c3451549 0x1aa40a5838512de 0xd1460188e906ca 0x26c02588148133) (w 0xe141288277050a 0x6640d083e2825f 0x2274256869909de 0x1164289812f020e)) (q (w 0x1f0423884870a5e 0x2dbc1a284bd11ee 0x82c25a88f30196 0x1e94393412f87f6) (w 0x145428985d301aa 0x14bc025804f08b2 0x11c447b819b090e 0x2afc03787c1023e))))) (q (q (q (q (w 0xfec47980cb025e 0x82c3758345096a 0x104c27e8678825f 0x305c0fe8a248297) (w 0x1494022406f80de 0x1034025882b0296 0x1f04255895f0336 0x1bc083811f024e)) (q (w 0x1eac10585250e3e 0x1294004873f025e 0x1cfc004812f0f56 0x12f404c87c080df) (w 0x32c1b240998f9e 0xf6a097c3451052 0x317c46882f91176 0xf741fd812f0f82))) (q (q (w 0xbe4435414b868a 0xd1462f88d10776 0x26c43580c88323 0x312a064c37d05f2) (w 0x79c0998157081a 0x1102099c09b10d6 0x9c43548061008a 0x257c206838104ee)) (q (w 0x1c7c1a28107023e 0x4cc5c483830956 0x1f04255812f07ea 0x1c7c0a587ab0322) (w 0x1bc04c8525068a 0x137a022c0090e7e 0x1aa4185828304a2 0x82c125823b0eaa)))) (q (q (q (w 0x1143e68a010aa2 0x8ec34340458e7e 0x2b3a037c5510496 0xe0204cc20b04a2) (w 0x2661a280991712 0x2542097c38b0c19 0x52e1e1885d1066 0x9f20c8c55f0531)) (q (w 0x24064419b84b6 0xcc3a488e711a2 0x129c25584b50e9a 0x69e1a2842b0e8e) (w 0x2fca0d8c5831591 0x6d6215834504fe 0xc5c2c989e10ed9 0x2dcc12b851f0aea))) (q (q (w 0x25ec24584d707ea 0x32c3a484b508e2 0x23a4601868706ca 0x1b1c01c837e83cf) (w 0x1a1c0f3874d024e 0x10ac1a288e91806 0x1d1c3aa81b50e52 0x1d1c0da87290132)) (q (w 0x12940aa40998e82 0x2804394869d00d6 0x24c43f441278856 0x17744b0415581e2) (w 0x1d340838149028a 0x8044688a251096 0x32c07c824f03fa 0x5540378345147e)))))) (q (q (q (q (q (w 0x2804093827f0eaa 0x322037c42b034e 0x1bc04c40c9894a 0x71c3aa406f8e82) (w 0x49e20d87768133 0x18220a2c23b1015 0xf6418141558716 0xd643f58bfd01d6)) (q (w 0x1b043a484190da6 0x12440378745066a 0x1d44394842b0066 0xcc24887510162) (w 0x31920d3c7290856 0x17442f584610802 0x21a45fe85110c42 0x1b041ac820b042e))) (q (q (w 0xcd42388a5f00ba 0x10ac01984ab00de 0x22740cc81c8836b 0x76417f810707ce) (w 0x51c0c3828f013a 0x82c387865104de 0x32c07483110f92 0x2dcc245834306b2)) (q (w 0x69c29281b50e92 0x1d5401984ab08e2 0x1d1419a842b003a 0x1d1c037805d0d82) (w 0x9bc04c41478e52 0x13b42408546830f 0x1a541288107113a 0xd34037805d038e)))) (q (q (q (w 0x1ca40198511028e 0x51c1a681870eaa 0x155459441878e52 0x107413782e31692) (w 0x51c1a680988333 0x41c03180788133 0xa344c686950d0e 0x1d440cc8047069a)) (q (w 0xcc2488147030e 0x1ca404c826704a2 0x982031c42b0eaa 0x1e62a2854905ce) (w 0x26612888e304dd 0x171410b83f90a55 0x51e45b8a030b06 0x65c04f82e50471))) (q (q (w 0x24dc55e8a3513d2 0xdac3608a61149e 0x61e031874700de 0x252c31480cf00b1) (w 0x109c20286730cee 0x16cc2dc820f08ae 0x1f0c17282e90506 0x193409e81c8834f)) (q (w 0xdbc22585c30d02 0x27c4f48197034e 0x34c30b41a7946a 0x1fac1b78b7f027a) (w 0x27a40cb8305114a 0x1bc0318a35013e 0x2dfa069c6c10e8e 0x225a09ec6c117fa))))) (q (q (q (q (w 0x4f432881c901d2 0x16e40c381a70852 0x8e4172828305d2 0x65c1b586c101a6) (w 0x293c4f48a35013e 0x4f603780630e8e 0x1643128bfd0c25 0xa0c1078019027a)) (q (w 0x1b04069823905ca 0x28d404f819706d6 0x1d1c0318a4f13d2 0x184c346413d80de) (w 0x83c09e80cf00aa 0xb9417482830032 0xdac36080d30472 0x27c4f48197149e))) (q (q (w 0x18c0378747146a 0x1d4c24a83b681a7 0x2ff430988790cd2 0x7142dd870f0aea) (w 0x28d40cb86c1014e 0xdac360818313d2 0xb9453a8a35032e 0xa2410f89e9050e)) (q (w 0x18c3a38a4f01a6 0xc54285413d80de 0x29d4172821f027a 0x65c06982870512) (w 0x293c3608a3513d2 0x18e037874700c6 0x18a037c4ab0e99 0x114c2184063825a)))) (q (q (q (w 0x106c0a540d388ae 0x18c3aa413d84de 0x52e0d283ea80c7 0x19c0998a1b02b1) (w 0x24e23884a50126 0x1d02099c2b90dd9 0x1f843a141838fc2 0x3ec343418780c6)) (q (w 0x1c3c34b83691062 0xae445d874510f6 0x1ca42c181870e82 0x4241b889f8830f) (w 0x14410a856914ea 0x21ec46f861f0a02 0x1b0419d85e914d6 0x19242268665003a))) (q (q (w 0x18c3a185df09aa 0x4dc3d8842a834b 0x1d542c481a50e8a 0x1c3a0c3c579030e) (w 0x311c24541a5975a 0x69e2e7833d067e 0x1c3a0dac5df1005 0x22ec5d6874510f6)) (q (w 0x1f843a08825028a 0x1bcc2c18751028b 0x61e0318743030e 0x116c08c811506f1) (w 0x76631e83190502 0x51603181450e85 0x16cc4fe82d90b4d 0x54430f841110d6)))))))) (q (q (q (q (q (q (w 0x2f408381110226 0x1b040c4815b02c6 0x3dc3a480630e86 0x10ec31b870f0e82) (w 0x1d12088c44d0d56 0x174c0d381110fba 0x11f42528b210876 0x1f7c12e8a470e92)) (q (w 0x5143a88b8506f6 0x136426b86c103ba 0x1ca459184dd0e1e 0x4460c380630e86) (w 0x1d0c3aa83bf13e1 0x10ac0f180c700c6 0x137438781110de6 0x31e39481871646))) (q (q (w 0x44610588c70571 0x235420186570459 0x2ef42f987df0876 0x7c441687510f5a) (w 0xda407980fb0d0e 0x4441ab827f0e1e 0x60c1648187018e 0x29da063c0630e86)) (q (w 0x2b32088c0c70196 0x160c2fc84850c56 0x31c06581110ea2 0x64c19785f28223) (w 0x51619d85e9178e 0x1d4406380cb1261 0x60e19f8b9882b7 0x5e00b801f0509)))) (q (q (q (w 0x37a0c3c58d0319 0x69e56680c7090a 0x61e2e58473030d 0x1c3c0688bad0de5) (w 0x121c26c84dd031a 0x44439486c1030e 0x31c0d3801f0416 0x3540d286f2830f)) (q (w 0x179c21d418d81a2 0x6343f285f7034b 0x61c24284010a52 0x69c105801f0422) (w 0x44439480c70d82 0x1b04016411182b6 0xf9a016c0630e86 0x18fc08c415b8546))) (q (q (w 0x17d40f981a50606 0xccc360860f177a 0x31c06b80eb01c6 0x1d0c08887410bbe) (w 0x12940a8418780c6 0x198c02f81070e92 0x7cc08c868704fa 0xd6431f816503e2)) (q (w 0x179c0d287450ba6 0xa940c485d10bd2 0x135c23f84d903ba 0xccc06585df0d82) (w 0x35c07580630e86 0x3a438780e30de6 0x69e3748404831b 0x61c4b18bbd1572))))) (q (q (q (q (w 0x4443a080c701d6 0x6341ac85f90b06 0x4443a080c70666 0x61e13f80630e86) (w 0x1d1417081cd0d0d 0x2fe428e85d10bd2 0x1241d2819d020e 0x1d444d2827d083a)) (q (w 0x85c0f981f90c7e 0x2ae42e9843b03e2 0xccc2ef86c1177a 0x35c07580630e86) (w 0x3a438780e30de6 0x31c199818706b2 0x18c3a181110e82 0x31c0168728818f))) (q (q (w 0xb63aa81110e82 0xb2063c47f0ba1 0x20241b34111896a 0x141406c80cc830f) (w 0xcec53588df06f2 0x642066c1430282 0x5cc3a9418d80d6 0x6460318743057a)) (q (w 0x2c2c60783af0ab5 0x2fac14341cd8b46 0x7f61d7837683cf 0xec2100c3ad17a9) (w 0x1bc01642118ade 0x12fc1c58b7708ee 0x1b04323870f0eaa 0x6443a280630e86)))) (q (q (q (w 0x211a031c2bd0ea6 0x19fc1f5406f8f12 0x12943e2419183ae 0xfc4095860a83af) (w 0xb140b08839035a 0x1bcc3a681e90eaa 0x1d2425384b90956 0xaf43a98111005a)) (q (w 0x1eca016c0630e8e 0x2f1c3c6406383a2 0x4ae162870a8223 0x1c8a072c51101c9) (w 0xf24419416193d6 0xfaa0d6c3ed07e6 0x6b40e983c70642 0x91e17d856a835b))) (q (q (w 0x1822127c63706dd 0x118c263406f80de 0x98600e86f484bb 0x200c3fe851904e5) (w 0x14f2138c25b0bc6 0x2062140c0d109b2 0x152c2a4859f14a2 0x9bc036428d8bc6)) (q (w 0x2234016406d8412 0xa56423860c8413 0x15a214ec1690eb1 0x13742e980d10d76) (w 0x16da156c0e1188a 0xebc30685010b3e 0xf9c2c08bbd074a 0xc4c2c585fb07c2)))))) (q (q (q (q (q (w 0xc4c323815a8573 0x1f541d785fb0b16 0x98409b875b0d8a 0x1294130415b8eb6) (w 0xb2600e8bcc8583 0x23c41f085bb075e 0x17ec2c583130c8e 0xb8633e86d685bf)) (q (w 0x2d4a175c5db101d 0x162c2d942f18a2e 0xc56120802c85f3 0x1a2c58e844f0b69) (w 0x9cc4a583070b4a 0xf42c18a470a56 0x88c10a85110212 0x74380410984b6))) (q (q (w 0xc7621980128447 0xb2190c01d0e09 0xac42ce43298ee6 0x157c1208970865b) (w 0x115c01081a68483 0x17e44b188a10bce 0x207c01641a78bea 0xcf6427802c865f)) (q (w 0xcfe12683df11b1 0x14e4125c24b0059 0x7521a1c5750b16 0x4f41704351833e) (w 0xb863c98784827b 0x4121b2c58713ad 0xc3c0164105861e 0x1c040958a9e86fb)))) (q (q (q (w 0x177c3fe854b0926 0x2e0a095c4a704b6 0x115c55843858692 0x60c3108677080a) (w 0x1ad42448487002e 0xe1e20f85df0b96 0x44c2e98a550031 0x1bbc33c81e30822)) (q (w 0xe1c26e84d9095a 0x17341bc86b5083e 0xc3428043878bbe 0x230c143823105ba) (w 0x405c848b0842 0x138c31e86550232 0xde40ce84d9095a 0x103c2ef88cd04b6))) (q (q (w 0x60e0c18a6e8003 0x103c0008489002e 0x1bf2000c5df04b6 0xd5c35a8001070e) (w 0xe9428b85190b96 0x62e688cd04b6 0x8c6234845f0d21 0x4ac0da80010a95)) (q (w 0x177c15e870917e2 0x15cc143400184b6 0xc2c2a087ed0257 0x17d42f9802d08b2) (w 0x1c141d783ad0f7a 0x6d45f88a8b0b8a 0x1ad412d81450df2 0x1c22000c0010df6))))) (q (q (q (q (w 0x600082dd857a 0x14642fa84d90c61 0x6d400b8ab90b8a 0x1ad4199825b06b6) (w 0x415e87090dea 0x2c7400c8a628003 0x434183824e870f 0x146402083870822)) (q (w 0x2d740da854b0ffa 0x93e12d82150bbe 0x8c21884650a01 0x2c74370830704e2) (w 0x43428b84bb00aa 0x6d410a824f007a 0x93e000825b0ffa 0x93c12d810f0ff9))) (q (q (w 0x82c51640018002 0x16ca127cbad07d2 0x9c62ba859706fa 0xdba1bec21f107d) (w 0x87c0c143878c4e 0x60e19983590fc2 0x28c211838703cd 0xeb418b85b9050e)) (q (w 0x6c41443878082 0xb1c15087e5002e 0x28c5c7438d8632 0x16cc2dc80190b12) (w 0x8c4144019871a 0xa843f28017802e 0xa141438319058e 0x1e5457481130032)))) (q (q (q (w 0xe1c02081b50a32 0x177c2a587fd033a 0x96c00081371516 0xe943f380008033) (w 0xa1c54582ff0032 0x1084245401984b6 0xc645e24023884a 0x11a461081e68543)) (q (w 0x16cc2dc85890846 0x114455842c78542 0x187a1c6c5af08d2 0x145c1c685b10b12) (w 0xc1c22f8691036a 0x1040008137058e 0x1ff40ce82a10a96 0xe36545825b0bbe))) (q (q (w 0x103c08c80b90045 0xb1c3178641071a 0x172c020819d0032 0x6d42a587fd0b9a) (w 0x4dc12d85df1516 0x2f3c2fe40198002 0x267c54540238f7e 0x2e600081e905fe)) (w 0x2e43ce88210f31 0x6418b830f005a 0xb997e2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,684607623412506665),(1,990894183341555753),(2,999917878022242449),(3,106115154387097),(4,6752323574879898247233),(6,1787958191875833862),(7,140203706032315),(9,10872832132),(11,391835710120042501),(12,7895769473981161594921),(14,532505),(17,963838496689799212),(18,328787514561372165),(19,17047134377),(20,900812295524974729),(21,1031417234541551718),(22,1409068),(23,13423386765),(24,1044959369504800839),(25,100616656592982),(26,34088820228122),(28,13423403111),(29,11274821639),(33,128108407095399),(34,9371770247693338878017),(35,14362927207),(36,15369789542),(43,653658939804252231110171492356),(44,9740205143287027277828),(45,6752319071829623316532),(46,974901),(49,11678261405),(54,8449509606301105324134),(55,9408839395469893787801),(56,35738289020969),(57,737835537376152736075700518941),(58,68726255165481),(59,972870438513459345),(60,727944410211952903635519995938),(64,61026049794084),(65,68723033874438),(67,562979093231149062),(68,2080892),(69,999917328870744262),(70,1823983139865886726),(71,1044959371652808806),(73,497700258655367713434154762327),(74,60478038867985),(75,1071984269830963302),(76,6752269531131862171749),(77,11678236816),(80,22542538801169),(82,55314923684598834218041361),(87,864790644794761260),(88,8449572666592432824473),(89,19797983308),(92,7895701916135239065641),(97,104466155217043),(99,4501537032623471607829),(100,7416451405776589930649),(102,160627899992856897011900103907801579978758),(103,3556974611),(105,490940743062986760),(111,68726255484964),(112,454911943627710469),(114,56631627382829),(127,722987208117533012649501327394),(128,810733155279609988),(129,121504424001589),(130,60479917891625),(132,37782732347130147563053079),(133,160630226750393618919425751951376499392516),(136,9297996750854388375600),(139,133713543764444681722424107014),(140,688330328327437770552456183826),(141,549504032302391315),(142,6494033124650616619061),(144,968384431072108646),(147,968384432145981542),(148,69217054267999731673923604),(149,118856147931126243599803711512),(150,17114341559),(151,17114710206),(152,117658147291287),(153,71335072781293328414834732),(154,963870386419851410),(156,1062975417148006469),(157,15052993565896005427204),(158,8449514115399230496870),(162,562985691509088262),(163,37782843027604486230261766),(165,106115624132759),(170,2089150),(173,7084360440960562659373),(174,265742616530984979),(176,1026922973178863641),(180,8389435451),(181,102815210102916),(182,968384433085423718),(184,396361849400172571),(185,68723839295543),(187,454911396019445789),(189,1143983029191368733),(190,140203706007647),(191,4353895510643671719959),(192,97318323159199),(193,2393537275542339754674500390813702),(194,360328107062009881),(195,1031423832416747666),(198,8449514106052442095769),(200,131404593086625),(201,549474892626935839),(202,292768064330964998),(204,8449451059505949515878),(205,463901001746030614),(209,106115422937257),(210,217711691915340),(211,563004935177437256),(212,125909316288644),(213,8560194579840548241553),(214,140200685936793),(215,77077802492882694366929065),(216,8389435460),(218,495452590436704297),(219,702645108310687772),(223,140202229817494),(224,139653346140317),(225,4612217502014202634313),(227,1148520721599053990),(230,3726535067105235279878),(232,10805829789),(233,106114550341785),(234,58280492236830),(235,905329638242418824),(236,533582358560625675235505702353656390762502),(238,10805813401),(240,10805813393),(241,12953329821),(242,7674714822310257369228),(243,79791760641907464358526992),(244,12953329817),(245,12953329809),(246,8560307181928007909478),(247,16980410413),(253,1148539963320975535),(254,4353724365611158724630),(255,855786745819996313),(256,4353931536691911606319),(257,9408681751338779066471),(258,140200484757676),(259,102265050800164),(260,106115154313260),(264,531485786106380338),(265,3911137633975039934484),(266,22542538711057),(273,117657945423937),(274,140200283398310),(280,24483552076579908591157254),(281,7379521881134630494280),(284,19042721724462630468452358),(288,8449514106052710572185),(291,16040386663),(292,9139416140586357448923840200799567878),(293,125906229436460),(295,58337681374391721794019366),(297,23488880663),(299,1062975419295498403),(302,120960775880785),(303,3691421725),(304,98966247579700),(305,10847144912193109418018),(308,92919941062758),(310,96218610196582),(311,100616656707686),(312,1139541013221457961),(313,16624427273292065200537604),(314,100616522457190),(315,100617059360870),(316,70126036357782601903415398),(317,783718705347706983),(318,30240126844950),(320,309515538851164513216583745540),(325,53501203269633363779174548),(326,1148474534526378022),(329,70125113921492577663877265),(330,1148548761762881680),(331,131398418047021),(334,837768495126847540),(335,15168086163),(336,60475891130377),(337,267409557292726604991842942982),(338,3800475177329927176196),(342,93547249921239419952206679551459523684561243248705542),(345,1139466236968116244),(346,737829794609565677363315097612),(348,77077211917787028169007110),(349,346803562606788637),(350,253),(351,14647277800007699415046),(352,977391632138117172),(353,102266795630643),(354,17114587351),(356,24483146131109549843906566),(359,58830650449961),(360,97318390276254),(361,106115422855328),(362,217711691792413),(365,1071980969417031782),(366,10201563160),(367,562985691240570886),(368,17114341545),(369,100616455266451),(373,67627347927078),(375,106113610735753),(376,58830784782381),(377,94019519832167),(378,8338788606713825362083),(379,160630392457598364317867104298610278318084),(380,68726859104301),(385,17115575196118854954555363392942555140),(386,35738087710761),(388,4612217497064990793783),(392,14647169687227289714694),(394,125905424130092),(398,124804368728166),(400,125354526933057),(404,8707894637618642337836),(406,16913375277),(407,139103590645804),(412,815249400700018821),(414,12148039724),(415,8449626709787826757734),(417,8449626707039047622765),(424,58280492236823),(430,60453338393663073563123860),(432,139650124849305),(434,55530706280489),(439,1783450743219552262),(441,34088551759894),(445,68726255067141),(446,247727119315140613),(447,1148536115768516761),(450,125906229420180),(451,2231240863534631376844766853709848),(453,2089183),(455,1031448572972048517),(456,2028458853832230145292838633619462),(458,549471593689333786),(459,1826975),(460,104466155454621),(464,17114587295),(468,292766415063523334),(478,106115422879917),(485,102816619552937),(486,864793387331919892),(492,247601307517007002525151313924),(495,128108474212454),(498,7416352316139158839398),(516,30239724216356),(520,179226167279687),(521,179227241021511),(522,179227241136199),(523,118210990497894),(524,14362935495),(525,128106594902118),(526,128108473950310),(535,14027399313),(540,140203772993638),(541,26575978572),(543,869295344537821337),(547,16624242828369326241873924),(548,1044961021054591140),(550,27179958348),(557,1765436344710070278),(558,1805968741356404742),(559,1841997538375368710),(560,27381284940),(570,4353854988144777551891),(573,9371801776188862734468),(582,563009332955029524),(583,37782916814591225623625734),(586,562982392571437062),(588,7969961829224621981798),(589,396351403905458184),(590,106115422855325),(593,1031442525658071142),(594,14564270233),(596,463922444504809545),(598,26374651980),(603,14564384969),(606,14564384921),(607,1810589),(608,7121222428106893008949),(609,1827031),(611,120960776274080),(612,122060556402848),(613,121510532145350),(614,122060556337312),(615,999920078052524192),(618,26911522892),(621,486444289992400902),(624,110620697468896131712155694),(625,26106216524),(626,2069038538899434169059723526389776),(628,8389435421),(629,559599071942038043154476204080),(631,23488880670),(632,8707894634869326946406),(633,252568180981036278102511108100),(635,16040583271),(636,262469887500644421401521061904),(637,1031423831812808851),(638,26374610980),(639,14497276102),(640,3911052042488885936134),(641,292172589650920822259486687236),(643,19345137664821423367127046),(644,2474723865545946239304454788841490),(646,16624242828372074685399044),(656,1062975419631042662),(657,4612028327736484544518),(659,869297544702009446),(666,7121267469050499432550),(667,14610114065644726231046),(670,3726688201035088969732),(678,117655663738887),(679,995354898055495753),(680,1031424932129742981),(681,140200685985894),(682,8449369985366539518054),(683,1031433177661751398),(684,842268249416818790),(688,8449433037409784758374),(689,7933005282983690838118),(694,35736879603737),(703,9408663734190483832934),(717,28714386571825492684636166),(721,3726535070953525977094),(723,1648378493627318318),(724,855784545856962662),(731,60480387555345),(734,30528181156633157591678980),(735,68725315641373),(736,12953510057),(737,1787958191875923974),(745,3911052035891010781188),(765,35737819275309),(775,247601307516997993676629131268),(776,37781736060824430160789510),(777,1769933346462285828),(778,16616404751466381766358047149464272900),(779,2324496937014083649545),(780,8389042205),(781,1805962143481249796),(782,2393470426779775550215495604109316),(784,1841990940500213764),(785,26576003173),(787,3252489),(789,12147916837),(790,6308945990),(792,3911052046337444986884),(793,2398292924906760011800),(794,309521886080499264500646592516),(795,3252551),(796,1785032800991473074158807715840004),(799,3252503),(801,3350807),(802,104465887043750),(803,562985691240439814),(805,250093812096651545533210599430),(811,3252517),(812,562979093835259910),(816,3219755),(817,463924643527991334),(819,100617461989524),(822,4612140922125886595078),(824,109413689352324),(826,3252549),(831,131403519107230),(832,1787958191875850246),(833,3557179417),(834,1062977070777532518),(836,59380406312996),(841,48384015179796),(842,140200283398294),(846,815242252061605928),(848,68725449908277),(851,13540234422471194910724),(852,139648849559684),(855,1026909785281298532),(856,729668911339962396),(863,1071982616738316390),(865,810737003167514676),(869,139650259116164),(871,15168061595),(873,1031433178601300070),(875,855784546461098086),(876,68613218786218541195608166),(878,71939646556238516089069670),(879,905316444572688532),(880,3800358072196287201305),(882,7416352317238737576038),(897,56523960490981510894952476),(922,106115624206493),(924,31132533327434184111890455),(933,12953436321),(935,995414279334731878),(943,140200685871206),(945,140200685969569),(947,4503229777422639882737690241204276),(957,10134208599),(962,12953567401),(964,999917878022185105),(983,122059750637661),(986,1144003376331301013),(987,11678261401),(988,68726255484996),(990,125906632220845),(993,4630945797),(995,9371810766343203381254),(996,4353895527688316837961),(1000,6752323570481449033864),(1002,4362584109),(1003,3468384250457521315862),(1005,6862873411289568616472),(1006,8389492795),(1007,563005484664651796),(1008,3691421716),(1009,563005484933251092),(1010,1787947744971767812),(1012,1026915284316102803),(1013,3959857172),(1014,35737148137504),(1017,6778429485),(1018,29140413947945),(1019,3763523139640452431888),(1020,8412580083309285474341),(1021,121504424476780),(1022,495452587550883862),(1023,32439150157865),(1024,8560320698774136848516),(1026,2072685),(1030,905316444572688534),(1032,1328622920084013102),(1033,1513269952768245776),(1035,8449514108801221181593),(1036,54429986775078),(1037,837758600931737658),(1040,16980418733),(1041,7121258459103539544200),(1042,12147957907),(1043,8389492765),(1044,5839028244),(1046,15369412771),(1047,486444289992532009),(1049,106114751733918),(1050,100616656674966),(1054,56631627382820),(1057,8389361723),(1064,99517413482644),(1069,7010586999660775391376),(1072,140200685969568),(1073,3557179421),(1074,51682885427225),(1077,905319193217540233),(1081,102815948365981),(1082,531476438982516743),(1083,534840575527900425226289602610),(1085,8389091357),(1087,106114751766686),(1089,1031424932129874068),(1091,102816619552941),(1092,549474892626976794),(1093,864780198695960640),(1098,104466155413667),(1101,7379400247656378327068),(1102,6308945942),(1104,68725651472404),(1105,59380540940324),(1106,3959857188),(1111,1643036129143503411737708472762374),(1112,106115422822557),(1113,104466155479194),(1114,68726255099940),(1115,8389607525),(1117,12550840484),(1120,3557064729),(1122,463901001410486308),(1123,68726725320740),(1124,100063477383175),(1125,8389091373),(1126,463904850171019305),(1127,65289927142860925175013524),(1128,968374537145335961),(1130,67627213692964),(1131,563009333827960868),(1133,328785314464317460),(1134,12483649703),(1135,531457195314110505),(1136,104465886945443),(1138,106115154419869),(1139,968378385771675801),(1142,328785314934104084),(1144,4362444832),(1145,454911945439739924),(1147,59380406493220),(1149,59380540940361),(1151,17047142519),(1153,463906499706937385),(1154,1031423832416952468),(1160,68726255534148),(1161,824254399589310608),(1162,9298185939430254411840),(1163,391847256133091353),(1165,562998335489941524),(1166,247724370804678691),(1168,454893802491289620),(1170,3691421732),(1171,67626139844628),(1174,982941015693701755022071709702),(1175,6752287546632903573640),(1176,125906229297196),(1177,55528357437478),(1180,102816485245076),(1182,968378385771675807),(1183,106115624181929),(1186,3246874668697624141832),(1187,3247018800378709966856),(1189,1751918947952803844),(1191,68725651185684),(1194,68723033743385),(1198,29140078370854),(1199,531473140380385302),(1201,68725651472452),(1202,62870636635070971071570060),(1203,8389361709),(1209,869295345208918160),(1213,6174728212),(1214,30240126902313),(1215,14362542169),(1220,486444291267952708),(1222,9408663734191557648528),(1223,999917878961709203),(1224,55530907533333),(1226,1134996176338190460),(1227,6174728260),(1228,486444291267952713),(1230,1148524020402356384),(1232,14362787959),(1233,121508787085490),(1234,34088551882790),(1237,463904850171043881),(1241,1026913082406707240),(1242,842272647463247916),(1247,16039673904),(1248,1787958192546824196),(1249,106115422937245),(1250,139651399745625),(1255,454889953663721480),(1257,247722721268752392),(1260,486445391383207977),(1265,999917878961684551),(1267,9297974263098257735804),(1268,4362584105),(1270,1769944893548969988),(1273,1148524020402397354),(1281,68726255165476),(1282,7896030720147173081237),(1283,486444291670253609),(1285,48380189507591),(1286,855784546461073431),(1291,3959857177),(1296,99517413400709),(1297,6051198665896525602885),(1301,3246811622151735681029),(1304,64878367531078),(1306,4362412064),(1311,12282405012),(1315,59380406231075),(1319,105564659392553),(1321,100067638698036),(1322,106115624075313),(1323,11544125607),(1324,3246811620502199762961),(1325,202684525636100104),(1330,1148524020133937302),(1332,1148524020133961894),(1333,531457195313979417),(1336,1135009372893569078),(1337,88859811120687052333850632),(1341,8389607501),(1343,9371423412789482602512),(1349,495452588020785193),(1352,2072733),(1353,8389435484),(1354,106114214789265),(1358,125906229543085),(1360,6899897528018926927900),(1361,531476438982516806),(1367,328785314866995220),(1369,59380809375812),(1370,13503494099596355174446),(1372,1024107),(1378,59380406329380),(1385,1031449121452834983),(1386,8389492787),(1387,12818325552),(1393,99517815881786),(1399,7247896585),(1401,55531176271892),(1402,454911396019609629),(1405,55529901039652),(1406,55528894341140),(1407,55531981414441),(1408,55530236583956),(1410,7969817686545936883848),(1411,1139536612691542060),(1413,4362313745),(1415,55528894308381),(1418,68726255165485),(1421,792726454156722215),(1422,328789163828887577),(1424,8389484645),(1425,563009333223948308),(1429,4353827965996116664339),(1438,124257364754602),(1451,100617260679327),(1454,531454995149824019),(1456,68727664844892),(1461,59378997141549),(1462,815249400431583365),(1463,56631627423780),(1466,76774906955189633609343124),(1468,9297974255401676275756),(1469,1148548759414038623),(1471,14646953507848106164230),(1472,3246811620502199779345),(1474,59380406493204),(1475,24741763293189),(1478,810740296265924657),(1480,4353827965996116664345),(1482,14362771575),(1485,100617461932185),(1487,12147007509),(1488,463904850170945558),(1489,90712930852902),(1494,99516809453721),(1496,100617461989397),(1497,68726255099945),(1500,14647025563242919510022),(1502,1024077),(1504,102266795630628),(1507,35738087776304),(1508,35738087776301),(1510,24482445096286304323436550),(1512,4161200135),(1515,16980353052),(1516,17114521790),(1518,68723033874473),(1522,887257510472917000),(1524,139654957080604),(1528,495452590638030889),(1530,8191327264457341788313),(1532,1252046328155013143),(1534,434195),(1537,99516809420947),(1538,216195324652560401),(1543,4362526767),(1546,68726255288365),(1547,1144013822027309205),(1550,1144040211581444242),(1552,2760969),(1555,99517144924204),(1559,56631157776457),(1562,454911946379599901),(1563,9297974257601974780028),(1564,68726255329316),(1566,24483552076567813023670276),(1567,60479918055469),(1569,3691421721),(1572,125906632220841),(1573,680108420825276486),(1574,9297974253752878801020),(1576,118781315487992126812241924),(1579,3246874671996763054100),(1580,68724845813801),(1582,5906014213),(1583,968378385771700377),(1584,106115422937258),(1587,29140413947939),(1591,68726255452237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108c0f38c211025 0x2e42a582a10b72 0x409b825b0bbe 0x76400b86128173) (w 0x173428c80410226 0x177c0da854b0ffa 0xc1c1428001026e 0x2e4143830f0046)) (q (w 0x5e00c8bf104b6 0x660ab80bf02b1 0x2a2c1d783870a95 0x60c10783588047) (w 0x41c3fe40418666 0xbfc143804b02ae 0x96c54583a507e2 0x40f48017097a))) (q (q (w 0x44e1d3879e8173 0x4dc12d85df0045 0x8e05c879f0002 0xe945d08107037d) (w 0x5c25e802317b2 0x12543b540178002 0x96c0898727049e 0xcec46683a51192)) (q (w 0x8e43d85df06d6 0x118205cc53f0519 0x1742089cbf90c86 0x168453d81130172) (w 0x8c09b825b06f2 0xcec46683b30bd2 0x1c72011c5df002e 0x1cd405cc6ef021e)))) (q (q (q (w 0x182c16283a110fe 0x1c2c10a8a7e8227 0x60e00b85a104b6 0x42405789310f31) (w 0x44c37d87170eb6 0x29ec465802d0306 0x167c43d8023092a 0xde446f8903002e)) (q (w 0xecc1d288c904b6 0xdac2f4833b119a 0x2fa42ff40238bbe 0x8c09780888213) (w 0x23341d280170b3e 0x20944ca40238676 0x115410b86308227 0x231c375876b0f86))) (q (q (w 0x160c59081b10bf2 0x60e166802c825f 0x67617382e91349 0xa3c148806b0085) (w 0x6d6153802c8087 0xb20dfc2451271 0x93e32c81d98982 0xa362cd81a103a9)) (q (w 0x2512148c5d50db1 0x126c1b740d181a2 0x2e8418683010fca 0x1ce458e89d30436) (w 0xa8612d80550dc2 0x104443281a10769 0x742e6833b0a92 0x68617486690cf2))))) (q (q (q (q (w 0x434139830d0491 0x184c17481a106f2 0x83412d8b5d0436 0x15240878410821b) (w 0x19e4086881906e6 0x2d7410d820d0c26 0x27b40d0410d84b6 0x13417b8ba106f2)) (q (w 0x43414280a10102 0x2d7400b84b90542 0xb2026c5df04b6 0x14452d40a191ca) (w 0x436410802c80a3 0x2e8408389e302fd 0xc9c016417f919a 0x83611e802c8343))) (q (q (w 0xb210dc3250059 0xb5c016423d847e 0x92615882aa847f 0xb2142c2b10655) (w 0xaa401642a18646 0x1f603e802c854f 0xb203fc2b100fd 0xb2c01642a9863e)) (q (w 0x1ee03d802c8557 0xb2163c8230059 0x221c01642cb90a2 0x47608e802c859b) (w 0x293a16bc87f0059 0x2a7401642e78562 0xc06430802c85ef 0xb2183c2b114ad)))) (q (q (q (w 0x2dd4016430d912a 0xc8e482802c863f 0xb2192c8730059 0xac43fc43278f7a) (w 0xdce15889148657 0x1fa21c3c92f0059 0xac4102438d8562 0xb4e169802c840b)) (q (w 0xb21c9c5590059 0x24fc016439b89e2 0xb46168802c8763 0xb21d9ca210059) (w 0xac40c043398672 0xac61b0802c8303 0xb21b0c3bd0059 0x1d8c01643b7893a))) (q (q (w 0x6be0d7802c8777 0x1c5a016c2410059 0x1e62057c87b015e 0xecc35742418642) (w 0x1bda190c2cb104a 0x12221dec76f003a 0x80a1e1c47301aa 0x4c61a6839f0262)) (q (w 0x1c22101c01d0df9 0x4540fe43e9803a 0xfde1db878e83fb 0x7e60fc853d0c1d) (w 0x74c1e082a907d5 0x26ac38941d38412 0x1c9a1dcc3a50772 0x6dc3ff870d035a)))))) (q (q (q (q (q (w 0x83c38641ad866a 0x1ae43ee81d90c6a 0x1fac07588a50bd2 0xcd40db81e9035a) (w 0xed20d6c2bd0e4a 0x26ac0ce8041022a 0x176c00b825b0336 0x318417982248083)) (q (w 0xd645bf866a8337 0x66c38983330082 0x1c3438a83dd0d72 0x2f6409840418e4e) (w 0x10409b8c430e26 0x1c9c38683b917fa 0x1c4a020c1ad0e2a 0x1d2c5ec82cd0172))) (q (q (w 0x6b438a8727077e 0x38c0dc84b9027e 0x1c940ec81e90dde 0x1ae40418041057a) (w 0xfb2020c2bd0e4a 0x162c3ee8715077e 0xaf439281e90602 0x1c541dd82d28173)) (q (w 0x1bbc35c8023009a 0xb8438640238172 0x52c53240238046 0x1c4c1a283c514d2) (w 0x1c9c02087110046 0xc5c1d7812a8047 0x96c4f48c0f146a 0xa940634041803a)))) (q (q (q (w 0xccc5fe87e1009b 0x1c4205cc5db18ba 0x10438680b91542 0x1c5c00e86ef0d72) (w 0x1062f784d90046 0x22cc18683b302d5 0x183205cc3cf0e22 0x1c7444e84ed048e)) (q (w 0x89434a88e7020e 0x1c9c1e7801d0dde 0x1c4c0118717069a 0x3ac02640418082) (w 0x176c19a835b01ae 0x317c389404d89b2 0x11c41d283a70e3a 0x176c0c985d10a12))) (q (q (w 0x8c38b801d0dde 0x300c09c86b08257 0x3b412585510916 0x186c2be863b0e42) (w 0x13642ba86b90ba6 0x4a076c7110dde 0x1c841258c0304ae 0x4c600a83f50806)) (q (w 0x7c41e83230e41 0x3b4098848b0196 0x173c1a0833b0e26 0x1bbc08d812b0662) (w 0x1c4426c8575003a 0x17bc0208715009a 0x8c38b85db0d72 0x1c4c5d8848a81db))))) (q (q (q (q (w 0x92c1a1814507ea 0x143c2e585110e42 0x1c54026871101da 0x8c38b85ef0082) (w 0x1c0a020c58b0d72 0x17a445087150196 0x1c4a076c0410bea 0x1c3433181190066)) (q (w 0x174c5bf863f03e6 0x17141ac81a7034a 0x16242bc80eb0b92 0x253c5fe85f50b06) (w 0x1ae402080ed0e22 0x1c5c00e86ef0bb6 0x2dfc31940418046 0x1bc38c40ed862e))) (q (q (w 0x1c9c25382c5096a 0x1bbc02084ab0e3a 0x1be0118717003a 0x2462f80c911a1) (w 0x1c4a064c3450066 0x1a8438880c9028a 0x1c7438c806f0e2a 0x1ae402084ab096a)) (q (w 0x8c38b801d0dde 0x6bc40b80428083 0x96c2cf870d0d3a 0xae42a4854504a2) (w 0xb1431b898f0822 0x1c9c26c85c5034a 0x176c35c85f90be6 0x1c541a3841f097a)))) (q (q (q (w 0x124406487130fba 0x1c5c020801d0dde 0x1834393406f8046 0x167c2ed817f074a) (w 0xb1439340c9802e 0x1be03787108237 0x32438682df1541 0x1bbc25e86b90236)) (q (w 0x1043ee8715003a 0x1c9a064c0230e2e 0xe4064871306fe 0x1c5c00e86ef00de) (w 0x752037c7110046 0x17cc0cf84d90bce 0x226c617895f0bf2 0x12ac02085db0e32))) (q (q (w 0x22742cf8b7a8193 0x1a54128810705d6 0x1f742f98715038e 0x1c441a287270082) (w 0x28d2095c06f0e3a 0x80422d8317180a 0x5e2ed801704b6 0x20340dc852307cd)) (q (w 0x227408380170e1a 0x179c0fe84ad03aa 0x17e42f984d90b92 0x1c7409587130192) (w 0x1bbc2ed86b900de 0x1040118717003a 0x118c29185ba802f 0x1294035855f0886))))))) (q (q (q (q (q (q (w 0x45424880c9008e 0x74377827d0232 0x1c34390863f0bb6 0xd6c075822f03e6) (w 0x694188865716fe 0x20c5fe85f909b2 0x17cc2e483590d72 0x5c01187170082)) (q (w 0x3240488092808f 0xf2c019898d0f6e 0x1c340238713069a 0xd6c1ac848316fe) (w 0x1c5426c85c9034a 0x2ff43ee85f90be6 0x1ae402080170e4e 0x1c5c00e86ef0bb6))) (q (q (w 0x24c04d40178046 0x1dea020cb050047 0xcdc1ac404789da 0xaf4392406f841e) (w 0xebc2804017802e 0x24e1df82048123 0x32607c805f02b1 0x31a08acc030d61)) (q (w 0xcd4421801f03f2 0x1c5410385e90fd6 0x2ff435c808300ba 0x31e15e8725177a) (w 0x14041f380a70b71 0x7cc4d283af0a46 0x249460780ff0b4e 0x31c0cc87130666)))) (q (q (q (w 0x195c04180170e1a 0xafc390844d0d56 0x1ae455c8bbd0876 0x3b415e872517fa) (w 0x2ff45de8ab90876 0x4dc15e87250d72 0x2ae4006843a818f 0xb5a006cbfd177a)) (q (w 0x47430480ed8742 0x125438a83bf03d2 0xaf439286b917ba 0x76207fc0c70e2e) (w 0x3fc38681e90106 0x1c9435c80c70e2e 0xb5c08e40c7857a 0x1c4c293870d17ba))) (q (q (w 0xe843a5871d10ca 0x18242a98bd909da 0x7438b83bf002e 0x1c9407187eb0e2a) (w 0x1c9c06386ef057a 0x49c0908012818f 0x23dc5cf8b8481ff 0x232c04987148243)) (q (w 0x16da095c2bd0e4a 0x1aac0e480850b4e 0x135422681970ca6 0x2ef455c83e107ce) (w 0x1c5a098c58b0626 0x5c39381310256 0x1c9a095c2bd0e4a 0x4ac00e87170126))))) (q (q (q (q (w 0xaf439288cb0e2a 0x1824076899c8127 0x27cc0da83bf0e96 0x5c3af830081db) (w 0x7a4180412b8126 0xc141d5845e8273 0x15fc386809d13d2 0x11843908133068a)) (q (w 0x2ae445b85750e26 0x17a43ee817314f6 0xaf439280170d72 0x1bbc04980c70e22) (w 0x4ce0958717003a 0x13b408d84f30e39 0x4d208dc0170d72 0x131c0ab80190e9e))) (q (q (w 0xa543db83d300ce 0x118c08d81fb0c1a 0xdec2d985bb0b3e 0xd1c00b8317148e) (w 0x48438c84a50e26 0x1c4415e87250b06 0x19e00e86ef018e 0x1c3410683930229)) (q (w 0xc9c1d9872100ce 0x1c5405c8711002e 0x1c5c00e86ef0266 0x1c9c06380930256) (w 0x19e1538b3c802f 0x1a12016c2a10059 0x14c5394093865a 0x13742474053810a)))) (q (q (q (w 0x204413140b98b06 0x24cc04082cf148e 0x5a063c587043a 0x2862c180a1104e) (w 0x28fa08ac7d31766 0x5a08dc82d182e 0x28fc0e080cb091a 0x46c38584b90b16)) (q (w 0xd1408a87cd05ee 0x100c35341158fa6 0x30fc2988aef0b4e 0xb3c10e801d0b0e) (w 0xa0c462828904b2 0x1c2c022877f083e 0x1cfc185821d003a 0x1c2a08dc7cd004e))) (q (q (w 0x46e08d801d0562 0xedc3c785e916c1 0x4ac27480168257 0x1cfa095c4d70fa6) (w 0x5a099c027022a 0xc43d813f83c6 0x55e013873f0f1e 0x5c26e83c30171)) (q (w 0x1c2c25c8157076e 0x55e013873f0dd6 0xaf43e9812b0562 0x2a4400b412b8f3e) (w 0x75c177815282d7 0x78c07b817f894a 0x140c13982ac8337 0x14425c840916c2)))))) (q (q (q (q (q (w 0x1bac201819b0e16 0xb3c3bf88ff0f3e 0x173410e8531148e 0x1f4c2c88a070b8a) (w 0x9c39f812b1522 0x4520cdc11b0f9a 0x9c39f819b1522 0x235a08ac11b0f3e)) (q (w 0x66e10e859109ba 0x5c04480270e7e 0x1f3408d812b022a 0x4562c8882e8113) (w 0x135c1058bad02ad 0x136c4cc8531002e 0x12d43e683fb0dd6 0x4542c180890f56))) (q (q (w 0x1f4c04487ab0f9a 0x1ee208ac0270e7e 0x1f4c04487ab07f6 0x77418f411b8f9a) (w 0x135c26e801701ee 0x2ecc00e870b0236 0x1e7c37581450f1e 0x1cfc3e687d3022a)) (q (w 0x743cf411b804e 0x1dfa0abc1150257 0x55c38580450236 0x45601381150f3e) (w 0x46e402854f0bfd 0x2243d587cd096a 0x209460e4089822a 0x2e6c00b41158112)))) (q (q (q (w 0x2240e0801682af 0x4ce15e8132833b 0x1aa416a80b71259 0x8ec126858b061e) (w 0x67404486eb0496 0x45438582bd0fa6 0x4cc3bf80270e7e 0x42d284f8816f)) (q (w 0x29640948a7b0af2 0x37462b89271646 0x1dfc05b84b909ba 0x22408a870b0266) (w 0x9c39f82bd0fa6 0x5ec3cf4001833a 0x67415e87d30002 0x1142b6870a8113))) (q (q (w 0x43cf80890efe 0x6013873f033a 0x43b586eb010d 0xc3c10c82ba804f) (w 0x22608687d2808b 0x43b58045004e 0x2bfc311852c808b 0x1143e640b78442)) (q (w 0x1dac37585c3016e 0x268c19740458002 0xb943c7895d069a 0x28d41d28537060a) (w 0x1dac37585c313d2 0x2de01387d30002 0x1e3c15b829b18c1 0x1ffc18782190af6))))) (q (q (q (q (w 0x1e7c08680010ed6 0x10ec01387d3016e 0x43b586eb0b86 0x20145624045808a) (w 0x1f4c02287cd0442 0x43b5877f004e 0x116375800c804f 0x1e3a05bc0010ed6)) (q (w 0x1e7a08ac7ff1386 0x1daa094c027027e 0x1e7c00b8001022a 0xa099c77f004e) (w 0x4a409983b709ce 0x5c3cf80b70fa6 0x74c3cf40b7804e 0x1dac3cf80b7022a))) (q (q (w 0x9c00b877f0002 0x4560138108816f 0x43b58bdd0fa5 0xc5c3194115822a) (w 0x4ce09b82210253 0x9c000876b016e 0x43400687d2804f 0x1f34000876b0dd6)) (q (w 0x1c2013c115004e 0x743854115874a 0x244a013c0b7004e 0x1edc0ac815300ca) (w 0x77436f87aa80cb 0x1bac27480170cda 0x2c205bc0010ed6 0x17d2058c0330922)))) (q (q (q (w 0x1bac20c86d3009a 0x43b580330922 0x1dfc05b87cd0bd2 0x136013873f0fa6) (w 0x1b7c0ee8863002d 0x9c39f8335009a 0x192026c0010ed6 0x9c39f84a50796)) (q (w 0x32c026878f0efe 0x257c5de8350816f 0x66420781c3185e 0x12bc065804d0f1e) (w 0x1f4c01980b70f56 0x1743bf80270e7e 0x6c2026c0010ed6 0x1343e6815387f6))) (q (q (w 0x1363e980b70f56 0x2de0008b010ed5 0x103c0e180b300f1 0x116405b87cd0332) (w 0xcdc19a85f30f1e 0xd6c4a785c90b9a 0xcc3e9805d0f56 0x1dac3bf80270e7e)) (q (w 0x1dfa026c04d0002 0x9c39f804d0162 0x1ed4041838680f3 0x5c0ee86df160a) (w 0x1ac03c87cd09d2 0x1dfc375804d094a 0x1dac3e980270e7e 0x89c1fb404d8002)))))))) (q (q (q (q (q (q (q (w 0x280c3cf8017142e 0x43b5801d09d2 0xa840d5897280f3 0x1e3a059c55f062a) (w 0x78c05988cb1162 0x1e43e6873f0efe 0x1f4c026870b004e 0x1e6026870b0256)) (q (w 0x1f4c03c8955002d 0x13438580010ed6 0x1a0c1c888c080f3 0x9c37585250106) (w 0x1c2c03c89c5019e 0x43b587d3009a 0x2cc0a387cc8167 0x1e43d580cf1572))) (q (q (w 0x1bac3e9804d0e16 0x4aa026c0010ed6 0x1e639f877f0b82 0x3a408440b3804e) (w 0x2bf4000876b009a 0xc7a05bc0010ed6 0x32c074801717d2 0x102084c0010ed6)) (q (w 0x1eac020c4a500d6 0x1edc255810915e6 0x17400e870b0066 0x68c3cf80010ed6) (w 0x1dfc16680270e7e 0xbd2084c0b7009a 0x2d5c1ed86a9063a 0x1f2413786d705c6)))) (q (q (q (w 0x1b7c03e87ab0d96 0x5c5f481dd031e 0x32c10584ab01d2 0x4243c787eb114a) (w 0x2cc38580070066 0x1cfc3bf805d016e 0x1dac3e6804d004e 0x319c08640b38002)) (q (w 0x67c1098117066e 0x103c254895f1462 0x4dc026805d0dd6 0x12ac23880010ed6) (w 0x9c39f80330166 0x2c43d5404d8efe 0x9c39f80b3009a 0x1554400404d8efe))) (q (q (w 0x107401580b105c6 0x2cc026804904de 0xae3bf80270e7e 0x9c01580790e15) (w 0xae1928016804f 0x1bac0ee81e90f8d 0x13615e87d3004e 0x1e607f84070ac5)) (q (w 0xccc1ad80cb02b1 0x134000876b004e 0xf9c0538ab48163 0x148c28083030d56) (w 0x2ef460781f3089a 0x1e7c30781fd1572 0x20c07580d7124a 0xd6c3d587c1049e))))) (q (q (q (q (w 0x17437584a5097a 0x43b580270666 0x13429282bd0fa6 0xe9423d40a784fe) (w 0xea40ca81f10f1e 0x35c3cf80170c1e 0x1bac127808301d2 0xd6c1ac801f04fe)) (q (w 0x43b580270666 0x13405380b100be 0x13615e87d30a4a 0x1f4c026812f0f99) (w 0x1cfa026c001057a 0x43b5804d008a 0x8644928026808b 0x43b5804d0e7e))) (q (q (w 0x11454887d2814f 0x1cfc49080268163 0x2c400b80e9009a 0x222026c0010ed6) (w 0x1f32022c0a7008a 0x1daa022c045009a 0x1c2c01380011886 0x77400b4001808a)) (q (w 0x11634a8000804f 0x2026c4dd12cd 0x174529408981da 0x1d5c0ad8768814f) (w 0xb4411e81828163 0x2de0aa80008167 0x133a076c38b0001 0x18240004109897a)))) (q (q (q (w 0x1d6c081879c822f 0x1d6c36880828207 0x1c2435a80828257 0x51e1118794825f) (w 0x1cc20aac2030f21 0x12f4467415b803a 0xfa43ce417b8f6e 0x25e13b80968333)) (q (w 0xb1c15088dd0305 0x67625f80168307 0x5a08fc11f0d5d 0xf3c000418f831e) (w 0x4e609c8000833f 0xb220d1c399002d 0x17ec1d78c590c8e 0xc2c37187ed07c2))) (q (q (w 0x20d3c2bd0f96 0x15d4342400f801e 0x6b61d383748357 0xf401f827d0d91) (w 0xfe0968000807b 0xd14322814b0705 0x52e0be8000825b 0x6aa031c063002d)) (q (w 0x5f61ac85f90416 0x6ae0d688cb07b1 0xcc36984910831 0xddc05d8888835f) (w 0xe9c199805d0356 0x100411840bb8bd2 0x23ec29585bb037a 0x14442c3831311e2)))))) (q (q (q (q (q (w 0x1af40a2872e8357 0xd1436b41b78e7a 0x70e25287888383 0x6320e3c5e508e9) (w 0x12419f418d848a 0x75e074891a83a7 0x7f20c3c5d7030d 0xcec0d641dd8bca)) (q (w 0x1b60d7806c835b 0x1f220f1cbd118a1 0x12d415941fb8bc2 0x42e43a810a83fb) (w 0x2011c7b70045 0xf1400042018c06 0x81e1df8000840b 0x2109c4390001))) (q (q (w 0xf54000422587ae 0x8c61e38000844f 0x211dc3c90001 0xf44000424787a6) (w 0x95e3058000849f 0x212cc6070001 0x59400b40018c0a 0x58e0b1801682cb)) (q (w 0x5a0b3c167002d 0x3cc00b40f781ee 0x3be077801681e7 0x5a0edc1db002d) (w 0x3ec00b41df83be 0x3d607a801681f7 0x5a03ec07d002d 0x73c00b407b80f6)))) (q (q (q (w 0x7860f08016839f 0x5a0e8c1d1002d 0x62c00b41898312 0x1fe0b7807e802f) (w 0x222a07ec16f01f9 0x45a0b7c0f501de 0x222a0c5c00109ee 0xa4a139c0fb01e6)) (q (w 0x2d2149c09b05a2 0x1a6034842f00f6 0x2d616d84c30831 0x18603080f502b1) (w 0xd6407583370ba5 0x134c1cf429586be 0xa960cf829b8bb2 0x251a12bc19f04ad))) (q (q (w 0xbfc58d42b18962 0xa9c0b383a28567 0xade0cf8258854f 0x2c1a0c5c0ed0315) (w 0xae611087990432 0x1b4415c800d0f39 0xcbc3cc42b986be 0x98a15dc2210432)) (q (w 0xcbc138895d0102 0x1f444542638c02 0x5943cc87f3054e 0x196c0c4818f04c6) (w 0xcdc19987810c26 0x1b441ac8331066a 0x343ce8bd70576 0x3a407580d7004e))))) (q (q (q (q (w 0x98e36882b90196 0x4ea138c4b90df5 0x173c310848b0d26 0x38c4608683043e) (w 0x75c3ce40cf819e 0x2abc052810d0396 0xcc43b7865111da 0x310c34080cf0432)) (q (w 0x38c03788c10d06 0x9c429286fb0da2 0x884460406f84c6 0x98c37d806f0f32) (w 0x9cc03d818e80df 0x33e03d8016814b 0x1e02086c1530f31 0x76c1f9413b854e))) (q (q (w 0x75e10281168397 0x4d203bc07710b5 0x53e0ac814f097a 0x56611d82310135) (w 0x4a10cc13f07e5 0x1ea2110c0fd070a 0x98e39e87cb105e 0x9c625c84b50df9)) (q (w 0x1e62000c4c30001 0x1cc20d3c779034e 0x74c4ca406f80de 0x32c43b42a789f6) (w 0xae619985df06b6 0xaee23c838f0025 0xcec3b48c490f19 0x41c13ec37904fa)))) (q (q (q (w 0xaec2ef82510932 0x9bc3be804904d2 0x9f215fc7cb096e 0x9f6384810f0bbe) (w 0x1294137877d04a2 0x1da43db82b8858b 0x1df4134826d054e 0x1efc13e82c504de)) (q (w 0x944137877d057e 0x9f63e5873d0f52 0x1df4087803112bd 0x1c242598199027a) (w 0x157c0f687bf0bba 0xc6024873d0f52 0x32c2068c4b02a1 0x1f840138557027b))) (q (q (w 0x1da425584a504be 0x1ac2b088170efa 0x7b43df85dd0062 0x1f2c2af804904fa) (w 0x2652018c73d0f52 0x12943db80c9105a 0x7b60c682ed09f6 0xbb4569832d0a65)) (q (w 0x157c0c68245102e 0xe72016c007005a 0x3d40c7418d836a 0x76c10441b580fa) (w 0x3a4198835a83b7 0x82629a83450ed2 0x1c39e83310fe9 0x76c29a83450ed2))))))) (q (q (q (q (q (q (w 0x1544e741db8412 0xd541a986c28413 0xa9e362814484fb 0x20ca15fc3a5016d) (w 0xd2c4f342c5872e 0xb2607b8368858f 0xe9414782ff07c1 0x20d413388e10292)) (q (w 0xad40e38bb88293 0xdbc34d866509de 0x5e41d6845d011a 0xf9c1f081bd038a) (w 0x2364bd8829178e 0x5e625e839717e9 0x2343df84bd09fd 0x200425a841d0072))) (q (q (w 0x26540f886e70f52 0x205a046c1a90626 0x1df4065808d03da 0x30dc07c89950292) (w 0x1ea2046c0f701e2 0x161c1348b850dca 0x303c04687cb0356 0x1df418983e7038a)) (q (w 0x265406586e70292 0x3dc0788c3701f2 0x177c019877c811b 0x161c5c241498bba) (w 0xe426584c883db 0x6a4400841d0986 0x3e406581ed0f96 0x1e740f480f1186e)))) (q (q (q (w 0xe63d484bd011a 0x26c217807f03c9 0xb4419804304ca 0x7a44068127024a) (w 0x3e44ca80f70072 0x2343ce80f1186e 0x4d40d984c8805b 0x7a400384a5101a)) (q (w 0x103c59585d28073 0x1e34400841d05e2 0xff43e58c490352 0x115401c87a915e6) (w 0x11c44bd848b09ae 0x1b9c01687bf0956 0x3e44ca81f10196 0x1c3be80f1186e))) (q (q (w 0xb60a4808d0f3a 0xe7a01cc07b0135 0xc84120404382c6 0xcf4357407f87ba) (w 0x1fc12080f901e2 0x93c0c6407f87ba 0x10e1238042811b 0x21aa07cc8cb0f15)) (q (w 0x49617187d104ee 0x67c1ce83070701 0x6361138380826b 0x6a612182350d5d) (w 0x7020d9c3a5022d 0x238408f41e5833e 0x2db43ea83a50706 0xf74120834500fe))))) (q (q (q (q (w 0xe0c0238116823f 0x47c39d8071074a 0x1cea023c34500fe 0x1eec0198c5f022a) (w 0xf74120807f008e 0x11c5e48778808f 0x20940d4404780fe 0x67c0ff41159176)) (q (w 0x1e2c08a873b034e 0xf74120807f008e 0x1fe0f58a94808f 0x11c3cc820701f1) (w 0x60433f825881f3 0x3e43c283eb07da 0x1d2a07cc0470f32 0x4561f583ed0552))) (q (q (w 0x11c3cc82310e95 0xfcc0d08158823f 0x3e408a811f0303 0x26a023c0470f32) (w 0x81409640f983be 0x4b603e86ae823f 0x85418c82550c29 0x6a61a3808c834f)) (q (w 0x5fa0efc21304b1 0x2b4014417f83d2 0x11c15e87ca8053 0x11c1ad8764808f) (w 0x7b61038116815b 0x2ca0f8c159022d 0xa8a005c00b055e 0xf9c1d680b3875e)))) (q (q (q (w 0xb4a0ffc01d032a 0x60210ac799027e 0x1faa08ac115027e 0x27a449280bb01d6) (w 0x125439d40bb874e 0x11c3b286e303b2 0x1e2c3cc82bd0f96 0x6063cc813f042a)) (q (w 0x1b8c0cf81950ef1 0x7661d280470eca 0xaf43e586e30175 0x184210ac0470eca) (w 0xcd437185f509b2 0x1f2c2f480470eca 0xe940ec878b057a 0x63c0b2812c83b3))) (q (q (w 0x3d4357412d8312 0x67409640c38186 0x30e013830d0186 0x35c26c81f906b1) (w 0x17441ad85f501d6 0x1b8c39d803308e2 0x1c1415e87cb00ba 0x12540238765003a)) (q (w 0xcd42f482150ef2 0x1b8c0ec80c30f16 0x7438282bd0f96 0x30e02387650302) (w 0x1f2c06186e30105 0x30e0238765057a 0x21a096c20707d9 0x11c3b280c30dc6)))))) (q (q (q (q (q (w 0x60639d82bd0f96 0x30c02380e90ec9 0x1de402387650fc2 0x1c142df803283b3) (w 0x11c3b280c3003a 0x7640c082bd0f96 0xa841b08160842b 0x1c1406180470eca)) (q (w 0x60410a8799000e 0x2b54056423183b2 0x8c415e87cb0b16 0x1e64003870501b6) (w 0x30c0238765042a 0x1322003c1d90302 0x104c5514047833a 0x30e123809a815b))) (q (q (w 0x1d400340db85fa 0xe20ecc7310303 0x63c1a381a90086 0x17e42f484d70f02) (w 0x3dc00385830be6 0xe60ec80270eb6 0x135c252825d06c9 0x9c08680df0f22)) (q (w 0x1cc401c832b000e 0x1d40a9875c8073 0x10c04d4153800e 0x30e43c181d98352) (w 0x1f7403d807d15c6 0x160c06f84d7031e 0x1c0a980f70c56 0x2e54261876682a7)))) (q (q (q (w 0x59436142158bba 0x1f743ac42318056 0x62403e8231046b 0x1d4013819d031e) (w 0xa72120c0070b06 0x3d407786c30056 0x90600380750482 0x37c26b825d0b75)) (q (w 0x3dc3158583062e 0x9c0a984a50482 0x8b20a9c0070072 0x145432584e30caa) (w 0x1f7c116cab3003e 0x1af44d988f71222 0x90625a800707f6 0x2e14298822d0a55))) (q (q (w 0x902116c4b507f6 0x1c39984b518de 0x179c318424182a6 0x8ac2fc85f309b2) (w 0x1cac121ca03042e 0x1fec0c742558d7a 0x764296807b0b8a 0x6de2f681b7068e)) (q (w 0x241b481250d39 0x3dc45181b70e5a 0x9c12a80f70c56 0x1c0a982411366) (w 0xc2c31941258072 0x22d40034153843a 0x2c5439580f70c56 0x4dc01c812502a6))))) (q (q (q (q (w 0xfec60a4039800e 0x54e0b5873c824b 0x4cc0dbc16b0f39 0x422099c0070072) (w 0x135c20c84630986 0x143c243808f09d6 0xa0c297899104a2 0x12d41fd8b6f11e6)) (q (w 0x1f41638366811f 0x426105819d031e 0x9c2b287a9011e 0x23e07b8317000e) (w 0xa242dd8aef1879 0xc5c29884010806 0xb1c5bc83668483 0x6240a8807d018a))) (q (q (w 0xa240ce804b031e 0x42407b8317004e 0x1da407b808f094a 0xe40db816b004e) (w 0x12e01c81530266 0x23e003858704c5 0x4dc047841f0481 0x1e740038587043a)) (q (w 0x1a025c04b0072 0x5ac025408f8fe6 0x231a01cc03902a6 0x2940ec404b8b06) (w 0x29600183470056 0x6a43c080af06d1 0x2940e881e10136 0x17e426b804b0416)))) (q (q (q (w 0x1c0c0875b0b06 0x291c085404b8072 0x1e72052c5dd1146 0x4a025c16b0096) (w 0x63c06080c581f6 0x7840ce802b019e 0x1be41a381d900f6 0x160c03a86f50fba)) (q (w 0x12c00e82bd0332 0xab2025c0070072 0x2041678503088e 0x177c028891d0506) (w 0x235434480c701c2 0x164445180df0972 0xb9c028c21d05f2 0x1bec003804b0da2))) (q (q (w 0xb7203ac1b70072 0x1c0258bb3003a 0x1bc2025c0750072 0x12c01c807582b6) (w 0x1d6c36880868073 0x20615e879c8097 0x30c08b404b8096 0x1e443c081c30352)) (q (w 0x37c086887b0656 0xe426e80070096 0x35405c404b8986 0x1b44025879512f6) (w 0x12e01c84dd000e 0x137406e84b90fc5 0x12c05cc6fb010f 0x1382025c0070072))))))))) (q (q (q (q (q (q (q (q (w 0x1a9402c80850146 0x6c27e80598c4a 0x276414482cf0a62 0x6e2c3821d11ee) (w 0xf82025c04b0101 0xe45878b8d057e 0x29a051c04b000e 0xe2060c5db042a)) (q (w 0x1efa061c00709d2 0x31e25a81770236 0x28d206fc2bd0f51 0x31e00380df018e) (w 0x13b40f3825b09c9 0x303c29b81170c4e 0xe9437383170efa 0x52c44e40fb838a))) (q (q (w 0xe04011810705f6 0x3ec1a280090706 0x12ac1f083e7074a 0x743df85dd08e2) (w 0x31c15e8317083e 0x130c56b81168013 0xe406183170012 0xb72004c0a30096)) (q (w 0x24051c01d09d2 0x260258039000e 0x1cf201cc4e9000d 0x2600480c3057a) (w 0x12e013816f0311 0x85c1158b210c61 0x1bec25c88c118de 0x1e0401581670096)))) (q (q (q (w 0x1b443ad81030fba 0x1b7a025c5830bda 0x1e02061c02701ee 0x309c13980af0056) (w 0x12e00480070096 0xfec4c484d90459 0x3ee1a381d8818f 0x632025c0390095)) (q (w 0x12c040410984d6 0x30c58a875a8097 0x13a4003810d0f22 0x206004804b000e) (w 0x204085c1ef0f39 0x5e433f40818096 0x105c36e82990192 0x1ac252841b01fe))) (q (q (w 0x36c08b40c98986 0x1eda000c4c30002 0x41c4068077044e 0x12942768397092e) (w 0x8a414040778066 0x23dc5c289890a56 0x36e1fd84b90b22 0x1e740fe80dd02d5)) (q (w 0x1206dc6d101b6 0x1f743c0400583c2 0x130c25b80050002 0x10bc3d785f0800b) (w 0x245c04d85c903c2 0x45c1d2824f048e 0x1f74432878109da 0x164400287950b22))))) (q (q (q (q (w 0x1dbc06d87910f3a 0x1c02580810df6 0x1c3ce84e902d6 0x4d41b94005857a) (w 0x12c58a875b068a 0x163ce8007000a 0x1206dc2251279 0x2e4085400582d6)) (q (w 0x1c0258081000a 0x160c01e8242800b 0x1ec21789648097 0x10c04682d10136) (w 0x288c0d84081804e 0x9f407a807d047a 0x31c3ae806b0102 0x1b143b087590956))) (q (q (w 0x160c13f87dd0096 0x3fe10682c88173 0x236021808d0135 0x2e627480ff0171) (w 0xf9c5e689bf04b1 0xeb41d7836f0636 0x65406b8311074a 0x1b9c00e835b124a)) (q (w 0x42e07f87690666 0x5dc2bb809107c5 0x12ac2388c3509b6 0x45a048cc0f1616) (w 0x6a40118397048e 0x2f1c15981ac8047 0x1ac011810d8f1a 0x1da4106809101be)))) (q (q (q (w 0x42c25586e7039a 0x268405c87bf0efa 0x2462c182428047 0x177407f805b0a9a) (w 0x2e627480330956 0x13340a682010b51 0x19417f8463051e 0x167c10985b30b62)) (q (w 0x9bc295850f05b6 0x135c10583110c46 0x2bcc4cb8afb0196 0x10643d483fb03f6) (w 0xcc2558bfd0dce 0x641c3899480cb 0x12940358061160a 0x3fc02d8065004e))) (q (q (w 0x1dc08b4065804e 0x2bd42d187a9074a 0x1b9c2ee847100b6 0xca03bc0330956) (w 0xd2020c7b70082 0x1e341d285bd03ea 0x35407381750ba6 0x121c2bb89b50382)) (q (w 0xfec26d81fb15e6 0xd14084804101be 0x17742388c3500ee 0x19437380330956) (w 0x1a2011c0230172 0xd607d81e10436 0x31c37a86f90406 0x9fc2c1804b02d2)))))) (q (q (q (q (q (w 0x191c00e82dd0d6a 0xb7437b84ab00cb 0x1de111801d0d6a 0x13b404c8a0d1139) (w 0xd3415b81170b3e 0x160c3ee86f9033e 0x88c03b85dd003a 0x8e00e802305ba)) (q (w 0x1ad416e80650ded 0x135c5494065803a 0x12f441380270992 0x1de01185830986) (w 0x116a023c027008d 0x2c2c60783e3037a 0x136c2bb8585095a 0x1b9c24880330efa))) (q (q (w 0x70c000810c8133 0x6cc04c87a900d6 0x11c0e68769041a 0x1b9c0a484c3097a) (w 0x1dc24880330efa 0x1c00480050046 0x9c401a86f88003 0x19432381450dea)) (q (w 0x1bdc35a82dd0096 0x24437a4035803a 0x8fa023c01d0d6a 0x26c051807b0b32) (w 0xd1406d810905a2 0xd416e8047041a 0x7400380090046 0x22ba000c001000a)))) (q (q (q (w 0xf9c011cb6b075a 0x4943b886d50faa 0x13a401380f70dbe 0x7418987f30162) (w 0x7943c140358b22 0x22dc02085e90466 0x42401985dd0956 0x494047805b068a)) (q (w 0x140048007006a 0x11e3f980b0806b 0x23c2025c5870241 0x12c3d486df0372) (w 0x16a025c047005a 0xa5c16d405b8fe6 0x39413782e30522 0x19620f83fb0832))) (q (q (w 0x42403280410f51 0x12ac025805b068a 0x2401a81490f7e 0x2ca020c007000a) (w 0xc4c47887d509b6 0x5ec16c801d0b0e 0x1df43738047005a 0x6aa023c4910066)) (q (w 0x30c0648c0f1616 0x1ea43f980b1186e 0xd4373877d008e 0x130c25e8033131e) (w 0x2400380410922 0x23c2004c001000a 0x743ea86470046 0xb7435a86f70b22))))) (q (q (q (q (w 0x4d43ed4023803a 0x8c1a2801d05ba 0x4004812f0dea 0xaf4002801d000e) (w 0x53a002c1150003 0xfb41c6835d0052 0x3dc1b4821902fe 0xfc3be4009827e)) (q (w 0xa63a583ee8047 0xb72019c0390009 0xce00080330272 0x16441b580090469) (w 0x1c0008207162a 0x243ee86f88013 0x40038591040e 0xb3c1bd80588013))) (q (q (w 0x8742c884fd0512 0x20bc1f782ff118a 0x2409f821d0b22 0x66c00380330002) (w 0x1caa004c0070066 0x5a43974035962a 0x2437881e9025a 0x6a004c001000e)) (q (w 0x1cf40038033061e 0x4e400040098012 0xce09f83ee8037 0x1c00d80a10ded) (w 0xe0a00dc0090002 0x48c21f827b069e 0x68416b82a903b6 0x1df40f4820507e2)))) (q (q (q (w 0x24000801b05ba 0x6c5d980068037 0x6c01f872c8037 0x2401180090002) (w 0x21c00240098002 0xa2002c009000e 0x1b34028401b859a 0x1f7418783dd040e)) (q (w 0x4142cf82590b22 0x2400280070002 0x125c2e388b68047 0x1cdc08784b30bbe) (w 0x1cba014c4ed0986 0xa42c887dd03da 0xd2014c0070002 0x8c014872d023e))) (q (q (w 0x240008007000a 0x1e34515861c800b 0xfc41b08b810372 0x1f5c0e383a50066) (w 0xb5c3df84b3021e 0x1cf427683970986 0x140a011c77d0bbe 0x27425c833b01c2)) (q (w 0xe9410381590f1a 0x8c014c1170bbe 0x1cf400380010efa 0x58201ac009000a) (w 0xe5c16b80330036 0x47c3b482050012 0x75c0028001006a 0x29200dc001006a))))))) (q (q (q (q (q (q (w 0x2e1c104852d0b96 0x12cc10e830f0b0e 0x1c27684c30f7e 0x6c00480050e7a) (w 0x1cf4014877c8037 0x24002801b03ae 0xfb2002c001000e 0x134406740078322)) (q (w 0x56403f80048013 0xca002c0b70002 0x4040c7401b8542 0xb140194029819e) (w 0x7bc0024035822e 0x5640f583f30342 0x1c12c40058002 0x68a000c001000a))) (q (q (w 0x3cc0624005833e 0xe60158939000f 0x10628381e308b5 0xbfc1f781cf01f1) (w 0x3c0ef859f05f2 0xa840e5400f840e 0x2a40558182808f 0xec41f9820702b2)) (q (w 0x44a025c20d0542 0x8c2028c3b3067a 0x1660c7818900fa 0x63c0b2807d0025) (w 0x15d411f405b8312 0x13e027842c80cb 0xd203bc5250001 0x1cac3ac8035840e)))) (q (q (q (w 0x3640dd804080ff 0xac45c080cd0286 0x2020c055021e 0x91400040878126) (w 0x24629d8000811f 0x1652049c0770809 0x1dc117409980ee 0x28612680008137)) (q (w 0x2051c2370001 0x200400040a5905a 0x2ae44180008153 0x205bc4a30001) (w 0x155c00040b987be 0x31629080008187 0x2063c4490001 0x1b4c00040498092))) (q (q (w 0x33635f80008193 0x206cc41d0001 0xe3c00040db8aa2 0x3862b0800081bf) (w 0x2072c3290001 0x74c00040e7830e 0x1b6036800081e7 0x207cc2f70001)) (q (w 0x6fc00040fb8686 0x4061cd800081ff 0x2082c24b0001 0xe140004109862a) (w 0x4360be80008217 0x2ea087c1af0001 0x88400040bb80ee 0xc603b80308227))))) (q (q (q (q (w 0x203cc0790001 0x1dc0d340018576 0x45e4be873c80ef 0x312066c26d0199) (w 0x12405c841704f2 0x33610980cc8237 0x21a090c27f0061 0x2844ca41238172)) (q (w 0x93c124412586d2 0x39c0b2829b0746 0x81c14d40e78216 0x46e196811a8217) (w 0x1242ec80f701cd 0x4c05183e481cf 0x1294035801900c2 0x1a40ac4019827e))) (q (q (w 0x196200dc2a10036 0xb0c030c6830d6a 0xd400d858b046a 0x18c20f80190242) (w 0x37c13e4019819a 0x1bd40b987590102 0x2c43ab8769003a 0x22a00dc0490eb6)) (q (w 0x12426184170002 0x265c33980928003 0x2ef455c84d709c6 0xd6c62e80cb00b6) (w 0x18c20f8c430e02 0xef41998199019a 0xac000897f0036 0x22e341812e80d3)))) (q (q (q (w 0x6c1de833300d2 0xd5406f801280d3 0x4c2040c02b0102 0x1b2404140a3826e) (w 0x28e051812a8243 0x12403480810062 0x1be2034c41f04fe 0x1a0c37d86b50176)) (q (w 0xb0c1de81990103 0xc240fc88a48257 0xd6c26c80eb01ae 0x1e542f484710bea) (w 0x1e1a099c6d10f02 0x30a05dc6db0176 0x12ac15c835b027a 0x2ee13f81330176))) (q (q (w 0x13642e881f91781 0xd6c2fa80eb01ae 0x1b24538877508e2 0x28c161827f0176) (w 0x129403580790062 0x6400d80690256 0x29c20f80cd00c6 0xaac080401984fe)) (q (w 0xb440b18017005e 0x6740144017823a 0x8ec0ac807b0016 0xd4066806307da) (w 0x1da4465807e8017 0xb7450b878c8037 0x2c00d82c300c2 0x20a005c03504fe)))))) (q (q (q (q (q (w 0xfaa014c8cb0d9a 0xde41d281070516 0x1064061825106ea 0x1df41ad80cb02f6) (w 0x11c00d82c30052 0x9fc05380350016 0x2e06680630032 0x43200dc2610eb5)) (q (w 0xd6c065805b09ae 0x40c00b40298666 0x3641c98028802f 0x6c0cc80cd00c6) (w 0xccc0cc8081077a 0xccc04583bd0036 0xa600583bd0036 0x17cc168807b00c9))) (q (q (w 0xcc42e48043011a 0xfd402b402f8212 0x1f407a805f006e 0x10544c786c3002a) (w 0x9fc24884bd0986 0x189c31b8109026e 0x148c04a8500802b 0xbc00a876103ba)) (q (w 0x10ec25686a50b4e 0x1b145de8c0f1572 0x12d415387590726 0x2c43ab87690eba) (w 0x18b408c40158eb6 0x18dc31f81f30826 0xa3400f843b0c62 0x2ff43f08bbd1572)))) (q (q (q (w 0x7e1998c0f124a 0x148c28085a70129 0x65425683af0d4a 0x6d4054402f9572) (w 0x18c06c819d0092 0x196201ac109019a 0x1dbc36880378666 0x17ec05987d48087)) (q (w 0x162c19988f11192 0x10e02181210626 0x15d45e68be50121 0x82c1d683af0c2e) (w 0x23c4492819503fe 0x1e743d484b50626 0xd402186e70efa 0x2c0148137002a))) (q (q (w 0x2e05380d90032 0xdf200ac3fd009d 0x564019401981d6 0x4fc1cb800905ae) (w 0x1f7400787588013 0x1b0a007c1150b16 0xac02c81b501de 0x9c0a28759033a)) (q (w 0x3c3ad80b10036 0x3e3ab86c50ed2 0x2609f80090991 0x2f7435e80370e59) (w 0x9c08b877c804f 0x3c0058115004f 0x1af400f872c8053 0x107c053815b0e62))))) (q (q (q (q (w 0x7c01e800c803f 0x82c2ba80c4803f 0x1cf418b892503fe 0x7c373877d0f3a) (w 0x303c5de802e803f 0x34398872d0e66 0x159c04c402b807a 0x252c2dc80d30d46)) (q (w 0xebc06b8617179a 0xf9c0ff820f075a 0x65425a835b0032 0xccc00e8317124a) (w 0x1df43ce87a90e7a 0x9c00f802b0dce 0x2e005800f0052 0x259c0ef874b05a5))) (q (q (w 0x137443d8759040e 0x3c323875a801f 0x2c3ab86c50ed2 0x662ba8100801f) (w 0x2c30c825f0ef9 0x21c025400b801e 0x4a007c0d9011e 0x7e02480f3053e)) (q (w 0x3b40ce80cf03e1 0x12400f83490d9e 0x3f41654027827e 0xa6079801f0022) (w 0x41419e800706d1 0xd8c0508ae28057 0x232c052800706d2 0x44a015c00b0056)))) (q (q (q (w 0x46079801f0022 0x17e44b183f501f5 0x1374024801104e2 0x7e005802b0023) (w 0xda43ee80a11035 0x162c07b8825014a 0x7a409c812d009a 0xce1a380e6805f)) (q (w 0xce407880670025 0x4e08283471272 0x21ec3c086cd0c8d 0xd453885f4806b) (w 0xac024801309ba 0x259c005801f005e 0x31a00fc02b09ba 0x9fc06c8031083e))) (q (q (w 0xff403b402b820a 0x124406884310fee 0x118c2628055030a 0x9c26680090f52) (w 0x1b9c1ab813f033a 0x237c53580230972 0x2243c6805105ba 0x2c015873d0bbe)) (q (w 0xa1a004c01f0efa 0x140c28683a514aa 0x1040dc87f7002a 0x29643d488ed00aa) (w 0x2401480dd02ba 0x12e419d8a6b11be 0x14404482dd0f1a 0x1cf42ef86e707ba)))))))) (q (q (q (q (q (q (w 0x7c3be800b0056 0x2f1c009878c8013 0x243ce8199062e 0x1df4024802b0e7a) (w 0x442004c01f0016 0x664189802d01fe 0x3e3be800f0f3a 0x9e43df840d1721)) (q (w 0x12405c81230236 0x4e3be85df0972 0x5602483470215 0x1034142821305b5) (w 0x119c0ac818507de 0x1e34535850d013a 0x3441438251002a 0x4fc00987a900aa))) (q (q (w 0x2e1c25c830f0092 0x3c39e877d0bbe 0x18e400987a8802b 0x12e45c3801501ba) (w 0x4e3be800f0e7a 0x20940528c4d0249 0x169a009c0130e12 0x79c409836d0422)) (q (w 0x109c5b540158bbe 0xdc423082870af6 0x27b406a80bd0916 0x12d401281710fca) (w 0x1a443568073002a 0x116c22f86270cc2 0x2c2c60781bd0a6e 0x11bc01987ed00e2)))) (q (q (q (w 0x24743c683470bb2 0x1e740cc801d1792 0x3c39e830f0026 0x7c373877d0012) (w 0x2004c0490016 0xaf40044001824e 0x15d42c580e48013 0x3e01f80088017)) (q (w 0x4e0248213012d 0xa4a00ac0df0ce1 0x42400a8389044a 0x15344af8083020e) (w 0x4206814712fe 0x174024826f0192 0x6a000c0b90026 0xec006401380de))) (q (q (w 0x403a8013002b 0x3c00d81990012 0x20c00b83cc8003 0x4e00e80e31416) (w 0x12141fa80190bf1 0x7dc313835b00ae 0x317414a843b0ba6 0x1ad45de8ab917fa)) (q (w 0x10340318013025e 0x55413f80c9019a 0x4e138801b0332 0x6e400181070089) (w 0x38c476810311b6 0x32001c01b003a 0x4c03a80030d6a 0x664004800102aa))))) (q (q (q (q (w 0x6c30c800f0036 0x382000c00f0332 0x2b2001c10f00d6 0x65c21d81d50c6e) (w 0xf9c1f08ab9177a 0x5b406087610956 0xc5c6841f0582 0x197402981c88027)) (q (w 0x65c271844d0c9a 0xf8451a8ab9177a 0xdac009875d002f 0xc5c6872b026e) (w 0x257a009c7690eb6 0x18dc209862d04a6 0x2ef426a843b0d36 0x5439b84ab1572))) (q (q (w 0x174001841f02da 0x161a68004802b 0x17a40c9815f0729 0x27040fa80050e5e) (w 0x19543248c5d0136 0x135421d8295096a 0x345fe873309c6 0xec55c8bbd0106)) (q (w 0x29ca002c003002a 0x196c0e48085013e 0x65c5bf86130ca2 0x87c10789e917fa) (w 0x1cf418b812907ce 0x4c03780050dce 0xc007813706d6 0x692002c0090002)))) (q (q (q (w 0x17d401080930cea 0x17e44cb897b0b12 0x3620f816d0ec2 0xb942dc8427050d) (w 0x6f42f4823905d2 0x27a44b185f5038a 0x343ae84b507ce 0x1d6c39584dd171a)) (q (w 0xc1b586c50ed2 0x12d4213848a801b 0xb942dc8813050e 0x170c11c868f05d2) (w 0x173c0e281bd13d2 0xc5c3f5835b07ce 0x1bc30c86e70e7a 0xc002800d01d2))) (q (q (w 0x241b58001001e 0x2ac05b8a048003 0xe1a2826f00da 0xda400380af0275) (w 0x160048345020a 0x1446582a50f01 0x1e00483450092 0x17a437c81310071)) (q (w 0x7409485f30416 0x1d40cc800b000e 0x240008003023e 0x94405a8256800f) (w 0x232c143859f0f02 0x1402a82e705f2 0x1d40aa80490df6 0x5a002c0090006)))))) (q (q (q (w 0x554002801d062e 0x47c0cc8075000e 0x4004836b0006 0x16004800102ae) (w 0x199a003c0010022 0x265405f830f1746 0x9441c180f901e6 0xd14102838104ea)) (q (w 0x1ea402a81408017 0x3741c181070016 0x1c2439e82050972 0xd1400180070332) (w 0xe00280090002 0x13744b3834501f1 0x20940528994800f 0x14001800701b6))) (q (w 0x62c15e80090002 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h33 h42 h48 h52 h56 h58 h60 h63 h64 h92 h94 h109 h120 h122 h123 h125 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u106 := (R u42 Z2117 42)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u65 Z845 65),(R u42 Z1729 42),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z303 7),Z971,(R u42 Z2126 42),Z3663⟩,⟨(R Z490 u106 106),Z1183,Z2463,Z3952⟩,⟨Z689,(R (R Z1389 u92 92) u123 123),Z2762,Z4050⟩⟩,⟨⟨(R u1 Z44 1),Z879,Z1822,Z3327⟩,⟨(R u7 Z340 7),(R Z1046 u5 5),(R Z2220 u123 123),Z3774⟩,⟨Z523,Z1213,(R u121 Z2529 121),Z3974⟩,⟨(R u7 Z725 7),(R (R Z1497 u94 94) u125 125),(R u56 Z2807 56),Z4103⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z903,Z1868,Z3427⟩,⟨(R u65 Z418 65),Z1106,Z2258,Z3901⟩,⟨(R (R Z570 u28 28) u140 140),(R u57 Z1253 57),Z2607,Z3999⟩,⟨Z769,Z1584,(R u57 Z2921 57),(R Z4146 u63 63)⟩⟩,⟨⟨Z182,Z938,(R u37 (R u7 Z1974 7) 37),Z3519⟩,⟨(R u42 Z455 42),(R u7 Z1141 7),(R (R Z2353 u45 45) u48 48),(R Z3926 u48 48)⟩,⟨Z626,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z2694 u120 120) u124 124),Z4026⟩,⟨Z799,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z3013 57),Z799⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z859,(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u7 Z315 7),(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R u42 Z2140 42) u58 58) u170 170),Z3670⟩,⟨Z496,(R u56 Z1191 56),(R Z2485 u128 128),Z3958⟩,⟨(R Z701 u94 94),(R Z1393 u123 123),(R u56 Z2767 56),(R Z4058 u48 48)⟩⟩,⟨⟨(R u65 Z64 65),Z883,Z1836,Z3359⟩,⟨(R u71 Z362 71),Z1054,(R u42 Z2225 42),Z3823⟩,⟨Z531,Z1225,Z2560,Z3980⟩,⟨(R u71 Z740 71),Z1555,Z2850,Z4112⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z907,(R u37 Z1876 37),Z3446⟩,⟨Z436,Z1114,(R u109 (R u101 Z2304 101) 109),Z3905⟩,⟨Z574,(R u121 Z1270 121),(R (R Z2618 u52 52) u179 179),Z4005⟩,⟨(R Z780 u48 48),Z1589,(R u57 Z2925 57),(R (R Z4152 u48 48) u63 63)⟩⟩,⟨⟨Z186,Z947,(R Z2033 u48 48),Z3608⟩,⟨(R u42 Z459 42),(R u7 Z1149 7),Z2371,Z3936⟩,⟨Z637,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u37 Z2706 37),Z4032⟩,⟨Z803,(R (R Z1653 u92 92) u94 94),(R u57 Z3112 57),Z803⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z868,(R Z1787 u33 33),Z3318⟩,⟨(R u71 Z320 71),(R Z1018 u92 92),Z2170,Z3696⟩,⟨Z505,Z1196,(R u57 Z2490 57),Z3962⟩,⟨Z705,(R (R Z1470 u30 30) u157 157),Z2771,Z4067⟩⟩,⟨⟨(R u65 Z69 65),Z889,(R (R Z1844 u52 52) u164 164),Z3384⟩,⟨(R u71 Z369 71),Z1076,Z2232,Z3866⟩,⟨Z541,Z1235,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3984⟩,⟨(R u71 Z748 71),Z1564,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4120⟩⟩,⟨⟨Z158,Z917,(R u37 Z1907 37),Z3471⟩,⟨(R u42 Z444 42),Z1125,(R u109 (R u101 Z2317 101) 109),Z3909⟩,⟨Z594,(R u121 Z1277 121),(R Z2642 u123 123),Z4011⟩,⟨Z788,Z1594,(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4161 u63 63)⟩⟩,⟨⟨Z264,Z954,(R u57 (R u42 Z2067 42) 57),Z3613⟩,⟨Z469,(R u71 Z1165 71),(R (R Z2407 u48 48) u63 63),Z3940⟩,⟨Z653,Z1358,(R u37 Z2719 37),Z4038⟩,⟨Z811,(R (R Z1657 u92 92) u128 128),(R (R (R Z3179 u58 58) u64 64) u190 190),Z811⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z875,(R (R Z1813 u97 97) u103 103),Z3322⟩,⟨(R u71 Z330 71),(R Z1022 u92 92),(R Z2194 u171 171),Z3752⟩,⟨Z515,(R u56 Z1201 56),(R u57 Z2503 57),Z3968⟩,⟨(R u7 Z714 7),Z1487,(R (R (R Z2800 u102 102) u117 117) u120 120),Z4073⟩⟩,⟨⟨Z88,Z895,Z1861,Z3390⟩,⟨(R u1 Z389 1),(R (R Z1100 u30 30) u150 150),(R u60 (R u42 Z2239 42) 60),Z3897⟩,⟨Z547,(R u57 Z1245 57),(R Z2592 u122 122),(R Z3992 u48 48)⟩,⟨Z758,Z1580,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z4140 u48 48)⟩⟩,⟨⟨Z163,Z922,(R u37 Z1913 37),Z3495⟩,⟨Z451,Z1129,(R u42 Z2346 42),Z3919⟩,⟨(R Z598 u92 92),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2676,Z4018⟩,⟨Z795,Z1600,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z795⟩⟩,⟨⟨Z285,Z964,(R u121 Z2106 121),Z3644⟩,⟨Z480,(R u71 Z1172 71),Z2414,Z3944⟩,⟨Z667,(R (R Z1365 u28 28) u155 155),(R u56 Z2755 56),Z4044⟩,⟨(R u1 Z821 1),Z1724,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u1 Z821 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u65 Z849 65),(R u42 Z1732 42),Z3257⟩,⟨(R u7 Z304 7),(R (R (R Z992 u28 28) u52 52) u148 148),(R u42 Z2130 42),Z3665⟩,⟨(R Z491 u106 106),Z1184,Z2466,(R Z3953 u48 48)⟩,⟨Z696,(R (R Z1390 u92 92) u123 123),(R u56 Z2764 56),Z4053⟩⟩,⟨⟨(R u1 Z45 1),Z880,Z1825,Z3328⟩,⟨(R u7 Z341 7),(R Z1049 u5 5),(R Z2221 u123 123),Z3810⟩,⟨Z525,Z1219,(R (R Z2537 u97 97) u117 117),Z3975⟩,⟨(R u71 Z733 71),(R (R Z1498 u94 94) u125 125),(R u56 Z2810 56),Z4106⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z904,Z1869,Z3430⟩,⟨(R u65 Z421 65),Z1108,Z2267,Z3902⟩,⟨(R (R Z571 u28 28) u140 140),(R u57 Z1254 57),Z2613,Z4000⟩,⟨Z770,Z1585,(R u57 Z2922 57),(R Z4147 u48 48)⟩⟩,⟨⟨Z183,Z943,Z2011,Z3522⟩,⟨(R u42 Z456 42),(R u7 Z1143 7),(R u109 Z2358 109),Z3927⟩,⟨Z628,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2695 u120 120) u124 124),(R Z4027 u48 48)⟩,⟨Z800,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z3014 57),Z800⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z864,(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u7 Z316 7),Z1002,(R (R (R u42 Z2141 42) u58 58) u170 170),Z3689⟩,⟨Z497,Z1193,(R Z2486 u128 128),(R Z3959 u63 63)⟩,⟨(R Z702 u94 94),Z1447,(R u56 Z2768 56),Z4059⟩⟩,⟨⟨(R u65 Z65 65),Z884,(R (R Z1839 u52 52) u164 164),Z3372⟩,⟨(R u71 Z365 71),(R (R Z1072 u69 69) u117 117),(R u60 (R u42 Z2226 42) 60),Z3824⟩,⟨Z535,(R Z1231 u120 120),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3981⟩,⟨(R u71 Z742 71),Z1556,(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z4113 u63 63)⟩⟩,⟨⟨Z141,Z908,(R u37 Z1880 37),Z3449⟩,⟨Z440,Z1118,(R u109 (R u101 Z2307 101) 109),Z3906⟩,⟨Z576,(R u121 Z1271 121),(R (R Z2619 u52 52) u179 179),Z4006⟩,⟨(R Z782 u48 48),Z1590,(R u57 Z2926 57),Z4156⟩⟩,⟨⟨Z187,Z948,Z2055,Z3609⟩,⟨(R u42 Z460 42),(R u71 Z1158 71),(R (R Z2381 u102 102) u106 106),(R Z3937 u63 63)⟩,⟨(R u109 Z644 109),Z1341,(R u37 Z2710 37),(R Z4033 u63 63)⟩,⟨Z804,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u57 Z3123 57),Z804⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z869,(R Z1788 u33 33),Z3319⟩,⟨(R u71 Z321 71),Z1019,Z2179,Z3742⟩,⟨Z509,(R u56 Z1197 56),(R u57 Z2493 57),Z3963⟩,⟨(R u7 Z707 7),(R (R Z1471 u30 30) u157 157),Z2773,Z4068⟩⟩,⟨⟨(R u65 Z70 65),Z891,Z1855,Z3385⟩,⟨(R u71 Z370 71),Z1080,(R u60 Z2233 60),Z3868⟩,⟨Z543,(R u57 Z1239 57),(R Z2589 u122 122),Z3987⟩,⟨(R u71 Z749 71),Z1565,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4122⟩⟩,⟨⟨Z160,Z918,(R u37 Z1908 37),Z3472⟩,⟨Z446,(R Z1126 u94 94),(R u109 (R u101 Z2320 101) 109),Z3910⟩,⟨(R Z595 u92 92),(R u121 Z1279 121),(R Z2644 u123 123),Z4015⟩,⟨Z790,Z1595,(R u121 Z2942 121),(R Z4167 u63 63)⟩⟩,⟨⟨Z267,Z956,(R u57 (R u42 Z2074 42) 57),Z3632⟩,⟨Z472,(R u71 Z1167 71),(R u109 Z2409 109),Z3941⟩,⟨Z656,(R (R Z1362 u28 28) u155 155),(R Z2722 u181 181),Z4039⟩,⟨(R u1 Z814 1),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u1 Z814 1)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z876,(R (R Z1814 u97 97) u103 103),Z3323⟩,⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z1023,(R Z2195 u171 171),Z3754⟩,⟨Z519,(R u56 Z1202 56),(R Z2511 u33 33),Z3969⟩,⟨(R u7 Z716 7),(R Z1494 u94 94),(R (R (R Z2802 u102 102) u117 117) u120 120),Z4074⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z899,Z1865,Z3417⟩,⟨(R u1 Z398 1),(R (R Z1102 u30 30) u150 150),(R u60 Z2243 60),Z3898⟩,⟨Z548,(R u57 Z1248 57),(R Z2593 u122 122),Z3993⟩,⟨Z759,Z1581,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4141⟩⟩,⟨⟨Z179,Z926,(R u37 (R u7 Z1962 7) 37),Z3500⟩,⟨Z452,(R u7 Z1135 7),(R u42 Z2347 42),Z3923⟩,⟨Z599,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2677,Z4019⟩,⟨Z796,Z1603,(R u60 (R u57 Z3001 57) 60),Z796⟩⟩,⟨⟨Z287,Z966,(R u121 (R u109 Z2109 109) 121),Z3645⟩,⟨Z483,(R u71 Z1174 71),Z2415,Z3945⟩,⟨Z680,(R (R Z1366 u28 28) u155 155),(R u56 Z2757 56),Z4045⟩,⟨(R u1 Z823 1),(R u42 Z1726 42),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u1 Z823 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u65 Z854 65),(R Z1735 u33 33),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u7 Z305 7),(R (R (R Z994 u28 28) u52 52) u148 148),(R u42 Z2135 42),Z3666⟩,⟨(R Z492 u106 106),Z1187,Z2483,Z3954⟩,⟨(R Z699 u94 94),(R (R Z1391 u92 92) u123 123),(R u56 Z2765 56),Z4054⟩⟩,⟨⟨(R Z61 u130 130),Z881,Z1827,Z3352⟩,⟨(R u7 Z342 7),Z1050,(R Z2222 u123 123),Z3820⟩,⟨Z526,Z1220,Z2541,Z3978⟩,⟨(R u71 Z736 71),Z1553,(R u56 Z2813 56),(R Z4107 u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z905,Z1870,Z3443⟩,⟨(R u65 Z424 65),Z1109,(R (R Z2273 u106 106) u124 124),Z3903⟩,⟨(R (R Z572 u28 28) u140 140),(R u121 Z1265 121),(R (R Z2615 u52 52) u179 179),Z4001⟩,⟨Z772,Z1586,(R u57 Z2923 57),(R Z4148 u48 48)⟩⟩,⟨⟨Z184,Z944,(R u56 Z2023 56),Z3524⟩,⟨Z457,(R u7 Z1146 7),(R u109 Z2359 109),Z3928⟩,⟨Z631,(R (R Z1338 u92 92) u122 122),(R (R Z2699 u120 120) u124 124),Z4028⟩,⟨Z801,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z3015 57),Z801⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z865,Z1765,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 (R Z317 u5 5) 7),Z1003,(R (R (R u42 Z2142 42) u58 58) u170 170),Z3690⟩,⟨Z499,Z1194,(R Z2487 u128 128),Z3960⟩,⟨(R Z703 u94 94),(R (R Z1468 u30 30) u157 157),(R u56 Z2769 56),Z4063⟩⟩,⟨⟨(R u65 Z66 65),Z885,(R (R Z1842 u52 52) u164 164),Z3380⟩,⟨(R u71 Z366 71),(R (R Z1073 u69 69) u117 117),(R u42 Z2227 42),Z3825⟩,⟨Z538,(R Z1232 u120 120),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3982⟩,⟨(R u71 Z745 71),Z1558,(R u56 Z2862 56),Z4116⟩⟩,⟨⟨Z155,Z910,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u45 45),Z3469⟩,⟨Z441,(R Z1123 u94 94),(R u109 (R u101 Z2311 101) 109),Z3907⟩,⟨Z581,(R u121 Z1274 121),Z2639,Z4009⟩,⟨Z785,Z1591,(R u57 Z2927 57),(R Z4157 u63 63)⟩⟩,⟨⟨Z189,Z950,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3610⟩,⟨Z461,(R u71 Z1161 71),Z2382,(R Z3938 u63 63)⟩,⟨(R Z646 u69 69),Z1352,(R u37 Z2712 37),Z4034⟩,⟨Z806,(R (R (R Z1655 u92 92) u94 94) u128 128),Z3158,Z806⟩⟩⟩,⟨⟨⟨Z35,Z871,(R Z1791 u33 33),Z3320⟩,⟨(R u71 Z327 71),(R Z1020 u92 92),(R Z2191 u171 171),Z3745⟩,⟨Z512,Z1199,(R u57 Z2497 57),Z3964⟩,⟨(R u7 Z710 7),(R (R Z1472 u30 30) u157 157),Z2778,Z4071⟩⟩,⟨⟨(R u65 Z71 65),Z892,Z1856,Z3386⟩,⟨Z386,(R (R Z1097 u30 30) u150 150),(R u60 (R u42 Z2237 42) 60),Z3895⟩,⟨Z545,(R u57 Z1242 57),Z2590,Z3988⟩,⟨(R u71 Z751 71),(R Z1577 u63 63),(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4128⟩⟩,⟨⟨Z161,Z919,(R u37 Z1910 37),Z3488⟩,⟨(R u42 Z447 42),(R Z1127 u94 94),(R (R u109 Z2325 109) u125 125),Z3915⟩,⟨(R Z596 u92 92),(R u121 Z1280 121),(R Z2645 u123 123),(R Z4016 u63 63)⟩,⟨Z791,Z1597,(R u121 Z2943 121),Z791⟩⟩,⟨⟨(R Z269 u5 5),Z958,(R u57 Z2080 57),Z3635⟩,⟨Z477,(R u71 Z1169 71),(R u109 Z2411 109),Z3942⟩,⟨Z659,(R (R Z1363 u28 28) u155 155),Z2753,Z4042⟩,⟨(R u1 Z817 1),Z1712,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u1 Z817 1)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z877,(R (R Z1817 u97 97) u103 103),Z3324⟩,⟨Z334,Z1032,(R Z2217 u123 123),Z3756⟩,⟨Z520,Z1209,(R u121 Z2516 121),Z3972⟩,⟨(R u7 Z722 7),(R (R Z1495 u94 94) u125 125),(R (R (R Z2803 u102 102) u117 117) u120 120),Z4077⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z901,Z1866,Z3424⟩,⟨(R Z410 u137 137),Z1103,Z2254,Z3899⟩,⟨Z557,(R u57 Z1250 57),Z2594,Z3997⟩,⟨Z761,Z1582,(R u57 Z2919 57),Z4142⟩⟩,⟨⟨Z180,Z932,(R u37 (R u7 Z1971 7) 37),Z3505⟩,⟨(R u42 Z453 42),(R u7 Z1137 7),(R u42 Z2348 42),Z3924⟩,⟨Z605,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2683,Z4022⟩,⟨Z797,Z1606,(R u60 (R u57 Z3002 57) 60),Z797⟩⟩,⟨⟨Z290,Z969,(R u42 Z2122 42),Z3651⟩,⟨(R Z488 u106 106),(R u71 Z1175 71),Z2418,Z3948⟩,⟨Z682,Z1384,Z2758,Z4048⟩,⟨(R u65 Z840 65),(R u42 Z1727 42),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R u65 Z840 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u65 Z856 65),Z1754,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u7 Z306 7),(R (R (R Z995 u28 28) u52 52) u148 148),(R (R (R u42 Z2138 42) u58 58) u170 170),Z3668⟩,⟨Z493,(R u56 Z1189 56),(R Z2484 u128 128),Z3955⟩,⟨Z700,(R (R Z1392 u92 92) u123 123),(R u56 Z2766 56),Z4057⟩⟩,⟨⟨(R u65 Z63 65),Z882,Z1831,Z3353⟩,⟨(R u7 Z343 7),Z1051,Z2223,Z3821⟩,⟨Z529,Z1222,Z2551,(R Z3979 u63 63)⟩,⟨(R u71 Z739 71),Z1554,(R Z2832 u63 63),Z4108⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z906,(R u37 Z1873 37),Z3445⟩,⟨(R u65 Z430 65),Z1112,(R (R Z2275 u106 106) u124 124),Z3904⟩,⟨Z573,(R u121 Z1268 121),(R (R Z2616 u52 52) u179 179),Z4002⟩,⟨Z775,Z1588,(R u57 Z2924 57),(R Z4151 u48 48)⟩⟩,⟨⟨Z185,Z945,(R u56 Z2030 56),Z3525⟩,⟨(R u42 Z458 42),(R u7 Z1148 7),(R u109 Z2365 109),Z3935⟩,⟨(R u109 Z635 109),(R (R Z1339 u94 94) u122 122),(R u37 Z2703 37),Z4029⟩,⟨Z802,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z3110 57),Z802⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z866,Z1773,Z3317⟩,⟨(R u71 Z319 71),(R Z1017 u92 92),(R (R (R u42 Z2143 42) u58 58) u170 170),Z3691⟩,⟨Z503,(R u56 Z1195 56),Z2488,Z3961⟩,⟨(R Z704 u94 94),(R (R Z1469 u30 30) u157 157),Z2770,(R Z4064 u63 63)⟩⟩,⟨⟨(R u65 Z68 65),Z887,(R (R Z1843 u52 52) u164 164),Z3382⟩,⟨(R u71 Z368 71),(R (R Z1075 u69 69) u117 117),(R u60 Z2231 60),Z3854⟩,⟨Z540,(R Z1233 u120 120),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3983⟩,⟨(R u71 Z746 71),Z1559,(R u56 Z2875 56),(R Z4118 u48 48)⟩⟩,⟨⟨Z157,Z913,(R u37 Z1906 37),Z3470⟩,⟨Z443,(R Z1124 u94 94),(R u109 (R u101 Z2313 101) 109),Z3908⟩,⟨(R Z593 u92 92),(R u121 Z1276 121),(R Z2641 u123 123),(R Z4010 u48 48)⟩,⟨Z787,Z1592,(R u57 Z2928 57),Z4160⟩⟩,⟨⟨Z190,Z952,Z2064,Z3612⟩,⟨Z467,(R u71 Z1163 71),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3939⟩,⟨Z652,Z1355,(R u37 Z2714 37),Z4035⟩,⟨Z808,(R (R Z1656 u94 94) u128 128),Z3166,Z808⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z873,Z1799,Z3321⟩,⟨(R u71 Z328 71),(R Z1021 u92 92),(R Z2193 u171 171),Z3746⟩,⟨Z514,(R u56 Z1200 56),(R u57 Z2499 57),Z3965⟩,⟨(R u7 Z713 7),(R Z1473 u157 157),Z2797,(R Z4072 u48 48)⟩⟩,⟨⟨Z87,Z894,Z1858,Z3388⟩,⟨Z387,(R (R Z1098 u30 30) u150 150),(R u42 Z2238 42),Z3896⟩,⟨Z546,(R u57 Z1244 57),(R Z2591 u122 122),Z3991⟩,⟨Z754,(R Z1579 u63 63),(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z4130 u63 63)⟩⟩,⟨⟨Z162,Z921,(R u37 Z1911 37),Z3491⟩,⟨(R u42 Z450 42),(R Z1128 u94 94),Z2329,Z3916⟩,⟨(R Z597 u92 92),Z1288,(R Z2646 u123 123),Z4017⟩,⟨Z794,Z1598,(R u121 Z2944 121),Z794⟩⟩,⟨⟨Z284,Z961,(R u121 (R u109 Z2102 109) 121),Z3641⟩,⟨Z478,(R u71 Z1171 71),(R u109 Z2412 109),Z3943⟩,⟨Z665,(R (R Z1364 u28 28) u155 155),(R u56 Z2754 56),(R Z4043 u48 48)⟩,⟨(R u1 Z819 1),(R u42 Z1723 42),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u1 Z819 1)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z878,Z1818,Z3325⟩,⟨(R u7 Z339 7),Z1034,(R Z2219 u123 123),Z3757⟩,⟨Z522,Z1210,(R u121 Z2523 121),(R Z3973 u48 48)⟩,⟨(R u7 Z723 7),(R (R Z1496 u94 94) u125 125),Z2806,(R Z4078 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z902,Z1867,Z3425⟩,⟨(R u65 Z415 65),Z1105,Z2256,Z3900⟩,⟨(R (R Z569 u28 28) u140 140),(R u57 Z1251 57),Z2606,(R Z3998 u63 63)⟩,⟨Z764,Z1583,(R u57 Z2920 57),Z4145⟩⟩,⟨⟨Z181,Z935,(R u37 (R u7 Z1973 7) 37),Z3506⟩,⟨Z454,(R u7 Z1139 7),Z2349,(R Z3925 u48 48)⟩,⟨(R (R Z621 u5 5) u45 45),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2689,Z4023⟩,⟨Z798,Z1614,(R u60 (R u57 Z3003 57) 60),Z798⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z970,(R u42 Z2124 42),Z3661⟩,⟨(R Z489 u106 106),Z1182,(R u109 Z2420 109),Z3949⟩,⟨Z683,(R Z1388 u92 92),Z2760,(R Z4049 u63 63)⟩,⟨(R u65 Z843 65),Z1728,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R u65 Z843 65)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
