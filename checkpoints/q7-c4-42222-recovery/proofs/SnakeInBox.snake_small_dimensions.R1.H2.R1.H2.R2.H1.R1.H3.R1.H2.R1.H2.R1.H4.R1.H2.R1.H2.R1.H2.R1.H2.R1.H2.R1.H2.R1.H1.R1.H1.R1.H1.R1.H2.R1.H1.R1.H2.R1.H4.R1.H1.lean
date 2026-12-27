import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105564659515436) (lf 155653) (lf 155653)) (lf 88859811084653856798556166) (lf 123709085556881) (lf 3350935)) (node (node (lf 9887797121270329483268) (lf 2080835) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941055115281) (lf 53332555702301) (lf 3359035)) (node (lf 5838659603) (lf 12550840477) (lf 128108608643271) (lf 3457381)) (node (lf 53330676293661) (lf 56630687899719) (lf 1657385143260282928) (lf 14362001415))) (node (node (node (lf 2483101701) (lf 1597620) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123400) (lf 186923151409220) (lf 3211535)) (node (node (lf 5435957261) (lf 16913129596) (lf 5435957261) (lf 5435957261)) (lf 1466419) (lf 53332690001951) (lf 3342663)) (node (lf 6789122479188201341064) (lf 4362592315) (lf 128108474212521) (lf 3408241)) (node (lf 123705863905425) (lf 110514274869385) (lf 1728691) (lf 12080840728))) (node (node (node (lf 188423) (lf 13893058618) (lf 188423) (lf 188423)) (lf 11068262641749675245580) (lf 136904298930391) (lf 3244315)) (node (node (lf 1543675923) (lf 17047519332) (lf 1543675923) (lf 1543675923)) (lf 4228276263) (lf 1013430876934635680) (lf 3375445)) (node (lf 15944730714125) (lf 175926223028272) (lf 59930565189677) (lf 3506553)) (node (lf 55528088969251) (lf 119860593524930) (lf 16712007864) (lf 12080873500))) (node (node (node (lf 79791760533807327459983364) (lf 126456722931776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449600047) (lf 6107586587) (lf 3424553)) (node (lf 10182728842672787832836) (lf 136902151184553) (lf 1603340847750594596) (lf 3244383)) (node (lf 10805829783) (lf 1728707) (lf 130307430383788) (lf 11274616839)) (node (lf 99517145063557) (lf 663631) (lf 16980484317) (lf 12080971816)))) (node (node (node (node (lf 1204357) (lf 11543371820) (lf 1204357) (lf 1204357)) (lf 783718705347707014) (lf 1728595) (lf 3482023)) (node (node (lf 647199) (lf 123158724870216) (lf 647199) (lf 647199)) (lf 3288702993) (lf 8389369885) (lf 3375425)) (node (lf 118208171548823) (lf 16980074653) (lf 1071984270166999206) (lf 3408231)) (node (lf 53330676293649) (lf 127008023060679) (lf 974947) (lf 15301640199))) (node (node (node (lf 4630814725) (lf 14362771542) (lf 4630814725) (lf 4630814725)) (lf 58827026571307) (lf 186923151294484) (lf 3326223)) (node (node (lf 3288604689) (lf 125358687682646) (lf 3288604689) (lf 3288604689)) (lf 3959840803) (lf 53332689952801) (lf 3457353)) (node (lf 7969822190145161560200) (lf 4362592287) (lf 7315742819) (lf 3506545)) (node (lf 8265006124671624773776) (lf 7969930299079227113608) (lf 991351) (lf 13087473688))) (node (node (node (lf 1237127) (lf 126456320278586) (lf 1237127) (lf 1237127)) (lf 11068532859376786243596) (lf 136903762043033) (lf 3522845)) (node (node (lf 10134659219) (lf 138555109113976) (lf 10134659219) (lf 10134659219)) (lf 1396180759832051750) (lf 6778806307) (lf 3490133)) (node (lf 51129237020685) (lf 175926222913568) (lf 7315693613) (lf 3375485)) (node (lf 55528088969221) (lf 5436448781) (lf 136904768684216) (lf 13087506460))) (node (node (node (lf 92919001325701) (lf 13422362691) (lf 92919001325701) (lf 92919001325701)) (lf 12819226795) (lf 120960977617050) (lf 3195179)) (node (lf 86321931657349) (lf 1116998273120764072) (lf 130307497681093) (lf 3375457)) (node (lf 1318945) (lf 6778593349) (lf 7449960495) (lf 1474567)) (node (lf 125906229502117) (lf 1712335) (lf 2089150) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 125355869110316) (lf 1335431) (lf 1335431)) (lf 1333091880732508196) (lf 6107619411) (lf 3178761)) (node (node (lf 1302673) (lf 17047289928) (lf 1302673) (lf 1302673)) (lf 4362477585) (lf 139103053766813) (lf 3506497)) (node (lf 18143619768341) (lf 12953428125) (lf 136904835916005) (lf 3441003)) (node (lf 123705863954589) (lf 1646665) (lf 1007699) (lf 16644104312))) (node (node (node (lf 10000375941) (lf 16644472952) (lf 10000375941) (lf 10000375941)) (lf 58827026554915) (lf 12618104419007622332438) (lf 3277077)) (node (node (lf 10805715081) (lf 17047404630) (lf 10805715081) (lf 10805715081)) (lf 12148170899) (lf 1585320401457348640) (lf 3195211)) (node (lf 50031738724379) (lf 140200686117039) (lf 7449960491) (lf 3424627)) (node (lf 6644080675) (lf 8560262142083443753096) (lf 2039929) (lf 123155503644696))) (node (node (node (lf 22541666164741) (lf 12885450816) (lf 22541666164741) (lf 22541666164741)) (lf 1433647) (lf 136903761928345) (lf 3391779)) (node (lf 1220629) (lf 11437512784544167936022) (lf 15504023779) (lf 3424599)) (node (lf 2214846491) (lf 12953460897) (lf 68726792429645) (lf 3473789)) (node (lf 99517145063587) (lf 7315628109) (lf 8255266875) (lf 117658213859356))) (node (node (node (lf 110512261243017) (lf 15033172035) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 53332555816989) (lf 3457325)) (node (lf 702645114753925252) (lf 11585104751532957909018) (lf 1044961022799544484) (lf 3490145)) (node (lf 35736342749209) (lf 6778560517) (lf 131407076245678) (lf 12885426183)) (node (lf 25841275035683) (lf 5436448841) (lf 3187075) (lf 123156577386536)))) (node (node (node (node (lf 873787397950718084) (lf 17047060524) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333091880732491784) (lf 14698569875) (lf 3178765)) (node (node (lf 1433759) (lf 15435874383) (lf 1433759) (lf 1433759)) (lf 97318390276241) (lf 139103053652125) (lf 3195205)) (node (lf 1261025489527685140) (lf 16980025517) (lf 136904835915945) (lf 3285391)) (node (lf 106113677893785) (lf 1477220814650114056) (lf 679987) (lf 2080903))) (node (node (node (lf 13221798021) (lf 12482797626) (lf 13221798021) (lf 13221798021)) (lf 102266259734699) (lf 972895731106496662) (lf 3473689)) (node (node (lf 14027071633) (lf 138553498501216) (lf 14027071633) (lf 14027071633)) (lf 12416622757) (lf 123709823844560) (lf 3342667)) (node (lf 981871590655615122) (lf 864796144299262110) (lf 7315742821) (lf 3408249)) (node (lf 11208532131) (lf 876623) (lf 25233924214) (lf 138548666662936))) (node (node (node (lf 40133852274697) (lf 13893107776) (lf 40133852274697) (lf 40133852274697)) (lf 3154468903) (lf 6376104027) (lf 3326245)) (node (lf 15944596496389) (lf 101716973658265) (lf 59930162520133) (lf 3359067)) (node (lf 6375596059) (lf 680003) (lf 139104127590605) (lf 10200743943)) (node (lf 125906229436579) (lf 14832738501) (lf 208915598884972) (lf 136349911810076))) (node (node (node (lf 24740957921293) (lf 16643981379) (lf 24740957921293) (lf 24740957921293)) (lf 3288719405) (lf 6510321741) (lf 3424567)) (node (lf 47830433718291) (lf 12953542829) (lf 13208400242012121219142) (lf 3342691)) (node (lf 35736342732825) (lf 125907840311429) (lf 7315529777) (lf 13422362631)) (node (lf 6912548903) (lf 5436416017) (lf 3260675) (lf 138549740404776))))) (node (node (node (node (node (lf 286739) (lf 11543273516) (lf 286739) (lf 286739)) (lf 96218610196643) (lf 123709085524113) (lf 3391749)) (node (node (lf 918828892453707908) (lf 2080963) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288703017) (lf 68725987057693) (lf 3391803)) (node (lf 5838725143) (lf 16980074677) (lf 131407277777095) (lf 3506533)) (node (lf 35736342700049) (lf 98530627489893313900199942) (lf 202317522141232) (lf 14362402902))) (node (node (node (lf 4630585349) (lf 13423247432) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034107016) (lf 186923151409172) (lf 3244303)) (node (node (lf 2214731785) (lf 2080847) (lf 2214731785) (lf 2214731785)) (lf 483379) (lf 12913153249393756454942) (lf 3375433)) (node (lf 7969822190145161576596) (lf 35738356244527) (lf 136904835670185) (lf 3441009)) (node (lf 123708011454617) (lf 128107132035271) (lf 15168323762) (lf 102264782405656))) (node (node (node (lf 319495) (lf 117660227125306) (lf 319495) (lf 319495)) (lf 11068532859376786292772) (lf 123709622509721) (lf 3277083)) (node (node (lf 1812111379) (lf 136354877866086) (lf 1812111379) (lf 1812111379)) (lf 4228177943) (lf 1859683) (lf 3391829)) (node (lf 18143888187405) (lf 175926223028256) (lf 68726792478765) (lf 3539321)) (node (lf 55528357404707) (lf 5436448837) (lf 16711876792) (lf 102265050841116))) (node (node (node (lf 79791760605864921497911300) (lf 136352327729216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702699) (lf 8255135771) (lf 3457321)) (node (lf 86321931657363) (lf 136902151184537) (lf 1603336999258325028) (lf 3277151)) (node (lf 12819112095) (lf 1859779) (lf 138554371571884) (lf 11275395112)) (node (lf 125906229469349) (lf 647239) (lf 16980476124) (lf 102265856147496)))) (node (node (node (node (lf 1335429) (lf 13892943916) (lf 1335429) (lf 1335429)) (lf 1035923583015338118) (lf 712787) (lf 3514795)) (node (node (lf 647215) (lf 125357748158536) (lf 647215) (lf 647215)) (lf 35737416572945) (lf 68725718491165) (lf 3408193)) (node (lf 711652314142883974) (lf 12953493677) (lf 1044962122311188646) (lf 3457383)) (node (lf 87046200935750735069642768) (lf 7896134315035445444742) (lf 974931) (lf 15301927012))) (node (node (node (lf 78582687194285503361908741) (lf 15033860192) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 32438613270563) (lf 1761367) (lf 3490065)) (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (lf 3959840787) (lf 53332555735073) (lf 3490121)) (node (lf 1269787) (lf 4228341807) (lf 7315742763) (lf 3539313)) (node (lf 1335331) (lf 8560226109437932765320) (lf 7986798679) (lf 109961363914776))) (node (node (node (lf 1368199) (lf 136351925076026) (lf 1368199) (lf 1368199)) (lf 15906250925) (lf 136904298930377) (lf 3178785)) (node (node (lf 12013723795) (lf 17047683192) (lf 12013723795) (lf 12013723795)) (lf 1396180759832051734) (lf 7181492323) (lf 3539285)) (node (lf 10478164982626875818004) (lf 12953575609) (lf 8389501005) (lf 3391869)) (node (lf 55528357404677) (lf 6241755205) (lf 8389615723) (lf 109961632350236))) (node (node (node (lf 110512261111941) (lf 13423370312) (lf 110512261111941) (lf 110512261111941)) (lf 16040452267) (lf 1810525) (lf 3260715)) (node (lf 99516339658901) (lf 1531963) (lf 130307766132933) (lf 3408225)) (node (lf 18144022470681) (lf 4899512325) (lf 7449927727) (lf 1474695)) (node (lf 125906229436549) (lf 1695943) (lf 17114710206) (lf 109962437656616)))) (node (node (node (node (lf 1335443) (lf 126455380754476) (lf 1335443) (lf 1335443)) (lf 10920688686960707141640) (lf 5839151123) (lf 3211529)) (node (node (lf 1433745) (lf 14362001487) (lf 1433745) (lf 1433745)) (lf 97318524526761) (lf 139103322218701) (lf 3522881)) (node (lf 13745439023113) (lf 16980123821) (lf 128108608659657) (lf 3162479)) (node (lf 106113677910169) (lf 44535120453641) (lf 1007667) (lf 16912449543))) (node (node (node (lf 13221601413) (lf 16912908412) (lf 13221601413) (lf 13221601413)) (lf 58827831861283) (lf 119311441748167) (lf 3375385)) (node (node (lf 11879456905) (lf 125359358771296) (lf 11879456905) (lf 11879456905)) (lf 837768498751226002) (lf 1585320401457250336) (lf 3244363)) (node (lf 10404368998033204142098) (lf 140200686117023) (lf 7181459499) (lf 3539315)) (node (lf 2886000675) (lf 647245) (lf 25233924214) (lf 125354526933016))) (node (node (node (lf 40133852209157) (lf 13087801408) (lf 40133852209157) (lf 40133852209157)) (lf 3288719403) (lf 1117015867454570696) (lf 3424547)) (node (lf 15944596496403) (lf 106115288703145) (lf 15369789603) (lf 3473751)) (node (lf 2214846487) (lf 869299194036617376) (lf 68726792429613) (lf 3506557)) (node (lf 125905424130211) (lf 14027432133) (lf 8255135803) (lf 123155772080156))) (node (node (node (lf 7379382255801213173892) (lf 15033983072) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1450033) (lf 8389369947) (lf 3522861)) (node (lf 810733704834072708) (lf 11585104749883086422042) (lf 1062975421309026468) (lf 3514795)) (node (lf 53328528793625) (lf 97926681079912863791333380) (lf 139654017433774) (lf 12886007872)) (node (lf 2751782947) (lf 6510223437) (lf 3195139) (lf 125355600674856)))) (node (node (node (node (lf 1089541) (lf 12483723322) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 6241804357) (lf 3195149)) (node (node (lf 927837191354318982) (lf 16643981391) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751733905) (lf 1135028616763637916) (lf 3227973)) (node (lf 1261021641035644936) (lf 16980025501) (lf 128108608430249) (lf 3309935)) (node (lf 123705863938201) (lf 1477224663142154248) (lf 13651140118577370775602) (lf 85772107743256))) (node (node (node (lf 7231862348606289805445) (lf 13087752250) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 118761685827734) (lf 3490073)) (node (node (lf 14027202705) (lf 17047486560) (lf 14027202705) (lf 14027202705)) (lf 12416622741) (lf 123709823844512) (lf 3178833)) (node (lf 1286173) (lf 1581121) (lf 8389501035) (lf 3424633)) (node (lf 8338730055520019054755) (lf 12175328519692063703106) (lf 3080313) (lf 17046896664))) (node (node (node (lf 40134926016521) (lf 117660629778496) (lf 40134926016521) (lf 40134926016521)) (lf 7449468971) (lf 6241869851) (lf 3227943)) (node (lf 1946361877) (lf 136901614280873) (lf 55531981545509) (lf 3490139)) (node (lf 4228112407) (lf 811075) (lf 139104127590573) (lf 10201653272)) (node (lf 99517413531813) (lf 15906480325) (lf 208915598884956) (lf 138548935098396))) (node (node (node (lf 24740957888517) (lf 16644595832) (lf 24740957888517) (lf 24740957888517)) (lf 3288719401) (lf 8389402717) (lf 3473719)) (node (lf 2080579607) (lf 12953542813) (lf 13208400242012121219110) (lf 3375461)) (node (lf 53328528777241) (lf 918844288368394372) (lf 202317522370640) (lf 13422878792)) (node (lf 3154436131) (lf 6510223377) (lf 3285391) (lf 17047027752))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087637548) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774371) (lf 941365585509941392) (lf 3416479)) (node (node (lf 385041) (lf 13422420040) (lf 385041) (lf 385041)) (lf 35737416605713) (lf 8389369933) (lf 3440955)) (node (lf 87421443301523) (lf 12550774941) (lf 131407277777063) (lf 3539301)) (node (lf 53328528744465) (lf 98531217785703672605851654) (lf 202317387923504) (lf 15033171975))) (node (node (node (lf 2483200005) (lf 1474639) (lf 2483200005) (lf 2483200005)) (lf 1400875) (lf 186922480205844) (lf 3260687)) (node (node (lf 3288473609) (lf 2080975) (lf 3288473609) (lf 3288473609)) (lf 417827) (lf 12913148743045081579550) (lf 3408201)) (node (lf 7969822186296669536392) (lf 35738356244511) (lf 1117020816129425608) (lf 3457393)) (node (lf 123708011454609) (lf 119311039013061) (lf 8121147495) (lf 105563317338136))) (node (node (node (lf 581639) (lf 123157785346106) (lf 581639) (lf 581639)) (lf 11068532859376786292748) (lf 136903762043081) (lf 3326235)) (node (node (lf 1812127763) (lf 138553901154406) (lf 1812127763) (lf 1812127763)) (lf 7986470935) (lf 6913040483) (lf 3424597)) (node (lf 51129505521685) (lf 1441187619047604256) (lf 8389501029) (lf 3187075)) (node (lf 24741763391493) (lf 6241787981) (lf 136904768684216) (lf 105563585773596))) (node (node (node (lf 84122371432581) (lf 138551351017536) (lf 84122371432581) (lf 84122371432581)) (lf 11879702695) (lf 104576584825608357357961242) (lf 3506473)) (node (lf 99516071190675) (lf 136901614182553) (lf 13134568224772871192612) (lf 3318163)) (node (lf 12819095707) (lf 1613893) (lf 1957999) (lf 11543085063)) (node (lf 125905424130181) (lf 778319) (lf 2089198) (lf 105564391079976)))) (node (node (node (node (lf 1597573) (lf 117659287601196) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 745555) (lf 3522821)) (node (node (lf 9961593105864873607174) (lf 136352864600136) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4362477609) (lf 139103322218715) (lf 3440961)) (node (lf 963857191810515078) (lf 12953493661) (lf 1071984270166769830) (lf 3539303)) (node (lf 87046201075363972919820304) (lf 8486430125394151096454) (lf 974899) (lf 15436144742))) (node (node (node (lf 10000343173) (lf 15302295652) (lf 10000343173) (lf 10000343173)) (lf 58827831877675) (lf 12618104422856248672326) (lf 3358995)) (node (node (lf 5436219409) (lf 136353804124246) (lf 5436219409) (lf 5436219409)) (lf 12550840499) (lf 1585320401457348688) (lf 3539273)) (node (lf 32437673631771) (lf 4228341791) (lf 7449960547) (lf 3359091)) (node (lf 2617548835) (lf 8560262138234951729288) (lf 974951) (lf 10201194520))) (node (node (node (lf 1630343) (lf 138550948364346) (lf 1630343) (lf 1630343)) (lf 15906218125) (lf 123709622395033) (lf 3277089)) (node (node (lf 14161207443) (lf 17047715964) (lf 14161207443) (lf 14161207443)) (lf 1396180759026647062) (lf 6913024035) (lf 3359063)) (node (lf 10478164982626875768844) (lf 12953575601) (lf 8389500973) (lf 3416479)) (node (lf 10773096719422698307588) (lf 7315497029) (lf 8389615707) (lf 10469629980))) (node (node (node (lf 92919001391241) (lf 1597519) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 6510321755) (lf 3309867)) (node (lf 99516071190661) (lf 11584834533905444192282) (lf 1062977070778040516) (lf 3440993)) (node (lf 35736342749213) (lf 55530236715013) (lf 13503516619794991923246) (lf 12482723847)) (node (lf 8412490009117514285188) (lf 1958095) (lf 17114710206) (lf 11274936360)))) (node (node (node (node (lf 1597587) (lf 136350985551916) (lf 1597587) (lf 1597587)) (lf 1333088032240467976) (lf 14698602707) (lf 3227913)) (node (node (lf 1302663) (lf 15033172047) (lf 1302663) (lf 1302663)) (lf 106114751783081) (lf 123709890863261) (lf 3547567)) (node (lf 18143619751945) (lf 16980123805) (lf 128108608659625) (lf 3211631)) (node (lf 123705863954585) (lf 44535120437257) (lf 811091) (lf 16912539772))) (node (node (node (lf 11074183301) (lf 2080948) (lf 11074183301) (lf 11074183301)) (lf 10994736874783114616866) (lf 118761685926086) (lf 3408153)) (node (node (lf 14026940553) (lf 126458870415456) (lf 14026940553) (lf 14026940553)) (lf 12416622771) (lf 1585320401323032608) (lf 3260747)) (node (lf 10404369013426501156891) (lf 140200551866543) (lf 109412288176133265261609002) (lf 3252619)) (node (lf 6644129827) (lf 876621) (lf 25233924214) (lf 126454038577176))) (node (node (node (lf 40134925950981) (lf 109964048269376) (lf 40134925950981) (lf 40134925950981)) (lf 3288719399) (lf 1008925627905540248) (lf 3178789)) (node (lf 1677893651) (lf 106115288703129) (lf 15504007331) (lf 3490135)) (node (lf 4228128799) (lf 565315) (lf 59930162339885) (lf 3539325)) (node (lf 99517413499043) (lf 14832771277) (lf 2072701) (lf 125354795368476))) (node (node (node (lf 7379454313395251101828) (lf 15301640259) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26941189365801) (lf 6241869853) (lf 3359031)) (node (lf 1237015) (lf 855786745484361882) (lf 1062977070777794724) (lf 3539297)) (node (lf 53330676293663) (lf 125907840344261) (lf 7449976913) (lf 1105987)) (node (lf 56627600613411) (lf 6510223433) (lf 3227907) (lf 126455112319016)))) (node (node (node (node (lf 872488965) (lf 12886376512) (lf 872488965) (lf 872488965)) (lf 8560118009301034123428) (lf 5570600981) (lf 3326221)) (node (node (lf 1187857) (lf 16644694136) (lf 1187857) (lf 1187857)) (lf 797232803100295312) (lf 53332690034775) (lf 3211591)) (node (lf 1261025489527685128) (lf 16979959965) (lf 136904835899593) (lf 3342703)) (node (lf 123705863938193) (lf 1477224663142137864) (lf 1859795) (lf 92369177608216))) (node (node (node (lf 1105927) (lf 109963645616186) (lf 1105927) (lf 1105927)) (lf 59926672416811) (lf 118211594469526) (lf 3522841)) (node (node (lf 7674638256168252833928) (lf 136354743648356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148056213) (lf 123709823778976) (lf 3211601)) (node (lf 18143888236565) (lf 35738356162593) (lf 7315742765) (lf 3449251)) (node (lf 1351717) (lf 1794253) (lf 136904835801273) (lf 92369446043676))) (node (node (node (lf 40134926082057) (lf 123158187999296) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 6376087635) (lf 3375401)) (node (lf 1677893637) (lf 136901614280857) (lf 59930162274341) (lf 3162463)) (node (lf 6375596055) (lf 1614019) (lf 130307497500845) (lf 10469212167)) (node (lf 95119098552453) (lf 15906611405) (lf 1711436586065690716) (lf 17046929436))) (node (node (node (lf 42334217805837) (lf 16912449603) (lf 42334217805837) (lf 42334217805837)) (lf 4362477615) (lf 6510321693) (lf 3506487)) (node (lf 47830836387863) (lf 16980123835) (lf 13208400238163494748198) (lf 3391845)) (node (lf 35736342732817) (lf 1026932878448541828) (lf 202317522370608) (lf 1105999)) (node (lf 6912532515) (lf 101553310987325458780586000) (lf 3293443) (lf 12081004588))))) (node (node (node (node (node (lf 1106053) (lf 109962706092076) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 1008921229322190992) (lf 3449251)) (node (node (lf 647185) (lf 117661166649416) (lf 647185) (lf 647185)) (lf 4362477613) (lf 6241755165) (lf 3350935)) (node (lf 118207768879251) (lf 16980074669) (lf 1071984270166999238) (lf 3359079)) (node (lf 53330676293657) (lf 98531217821735768159698950) (lf 1007735) (lf 15033491552))) (node (node (node (lf 4630683653) (lf 1695924) (lf 4630683653) (lf 4630683653)) (lf 32438747504683) (lf 1531274456344330260) (lf 3293455)) (node (node (lf 5435957257) (lf 123159664394326) (lf 5435957257) (lf 5435957257)) (lf 417811) (lf 1843297) (lf 3424585)) (node (lf 7969822190145161576584) (lf 4362592303) (lf 1049465172316979368) (lf 3482023)) (node (lf 7084274890716363292816) (lf 128107668971721) (lf 8121147479) (lf 10201096216))) (node (node (node (lf 1122439) (lf 125356808634426) (lf 1122439) (lf 1122439)) (lf 11068532857727317475340) (lf 119311441666201) (lf 3391773)) (node (node (lf 82814444134824463330082835) (lf 17047535718) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1396149972701069334) (lf 7181475939) (lf 3473749)) (node (lf 51129505521677) (lf 1441187619047604256) (lf 7315693645) (lf 3219847)) (node (lf 55528357437477) (lf 7315529805) (lf 136904768684216) (lf 10469531676))) (node (node (node (lf 92918464454789) (lf 17047224384) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 14832853203) (lf 3522857)) (node (lf 99516339626131) (lf 864792845361676440) (lf 1603340847750348836) (lf 3342687)) (node (lf 12819095703) (lf 5167980613) (lf 7449960551) (lf 11543830572)) (node (lf 99517413499013) (lf 909391) (lf 17114710206) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 123156845821996) (lf 1204359) (lf 1204359)) (lf 10920688686960707141640) (lf 679955) (lf 3547567)) (node (node (lf 1187975) (lf 138551887888456) (lf 1187975) (lf 1187975)) (lf 3288670225) (lf 123709890977949) (lf 3473729)) (node (lf 1253401) (lf 16980123829) (lf 1071983720075411622) (lf 3359083)) (node (lf 87046201075363972919787536) (lf 8486466157489704943750) (lf 1007715) (lf 16643981319))) (node (node (node (lf 13221568645) (lf 15436513382) (lf 13221568645) (lf 13221568645)) (lf 32438747488291) (lf 12618104422856248672278) (lf 3490067)) (node (node (lf 82209907429036952849055752) (lf 138552827412566) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12148170915) (lf 12986944728738600452128) (lf 3162443)) (node (lf 32437539397651) (lf 140200686117051) (lf 8255299691) (lf 3391859)) (node (lf 2885984291) (lf 8560262142083443769480) (lf 974935) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 17047175226) (lf 1122313) (lf 1122313)) (lf 8707655931444491223180) (lf 136904298930329) (lf 3359011)) (node (lf 12013756563) (lf 1396180759831953430) (lf 106993846205060452603936802) (lf 3408215)) (node (lf 1302559) (lf 12953575585) (lf 7315497005) (lf 3441021)) (node (lf 10773348921001831055364) (lf 5167947789) (lf 8389615675) (lf 13892812828))) (node (node (node (lf 110512261177481) (lf 14362001475) (lf 110512261177481) (lf 110512261177481)) (lf 16040452263) (lf 68725987057755) (lf 3391789)) (node (lf 99516339626117) (lf 11585104751532957909034) (lf 1062977070778040484) (lf 3473761)) (node (lf 53328528793629) (lf 6778626117) (lf 140203773452463) (lf 12483354682)) (node (lf 1368103) (lf 1712209) (lf 3162371) (lf 117659019165736)))) (node (node (node (node (lf 1597603) (lf 138550008840236) (lf 1597603) (lf 1597603)) (lf 1333091880732508168) (lf 14430134419) (lf 3326217)) (node (node (lf 1433735) (lf 15301640271) (lf 1433735) (lf 1433735)) (lf 106114751766697) (lf 139103322218653) (lf 3178821)) (node (lf 10330320810210796666888) (lf 12148121757) (lf 136904835915977) (lf 3244399)) (node (lf 123708011454623) (lf 1477224663142154308) (lf 811059) (lf 2080775))) (node (node (node (lf 13221666949) (lf 105565599039546) (lf 13221666949) (lf 13221666949)) (lf 10994736881380318601250) (lf 118761685926038) (lf 3424537)) (node (node (lf 11879587985) (lf 136354475212896) (lf 11879587985) (lf 11879587985)) (lf 12148170901) (lf 123709890961617) (lf 3293515)) (node (lf 10404369013426501148690) (lf 140200551866527) (lf 1941613) (lf 3375481)) (node (lf 87650737709102135901454371) (lf 745551) (lf 25233924214) (lf 136349643374616))) (node (node (node (lf 22541666230281) (lf 12885549120) (lf 22541666230281) (lf 22541666230281)) (lf 7449485359) (lf 1794139) (lf 3309861)) (node (lf 1946329107) (lf 136902151184565) (lf 1876069) (lf 3539287)) (node (lf 2080595991) (lf 581699) (lf 68726792233005) (lf 3383707)) (node (lf 125905692565667) (lf 15906513101) (lf 1711436586065690716) (lf 126454307012636))) (node (node (node (lf 1155085) (lf 15435874371) (lf 1155085) (lf 1155085)) (lf 35737416622125) (lf 68725718605853) (lf 3408183)) (node (lf 1677910035) (lf 12953542837) (lf 1892455) (lf 3228003)) (node (lf 18143888220177) (lf 125907571875973) (lf 7449976881) (lf 1597575)) (node (lf 3154452519) (lf 53331750363153) (lf 3252619) (lf 136350717116456)))) (node (node (node (node (lf 1409359877) (lf 1474627) (lf 1409359877) (lf 1409359877)) (lf 8560118005452542083208) (lf 6241689621) (lf 3162383)) (node (node (lf 1140957193) (lf 16912449615) (lf 1140957193) (lf 1140957193)) (lf 864788446912544912) (lf 53332690034719) (lf 3227975)) (node (lf 1261025489527668744) (lf 1564735) (lf 136904835899561) (lf 3375473)) (node (lf 106113677861009) (lf 119310502125765) (lf 1859763) (lf 94568200896536))) (node (node (node (lf 73735) (lf 12482895930) (lf 73735) (lf 73735)) (lf 59926403915789) (lf 123709622509769) (lf 3195163)) (node (node (lf 1204243) (lf 138553766936676) (lf 1204243) (lf 1204243)) (lf 828761849185206420) (lf 123709555343520) (lf 3342673)) (node (lf 51129505521691) (lf 1441187619047604256) (lf 68726792478821) (lf 3473785)) (node (lf 24741763391523) (lf 1794243) (lf 16712007896) (lf 94568469331996))) (node (node (node (lf 79790579942186610048679940) (lf 125357211287616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449468967) (lf 6376087579) (lf 3408169)) (node (lf 1946329093) (lf 106115288604825) (lf 1603340847750594628) (lf 3211615)) (node (lf 6375858207) (lf 1630403) (lf 139104127393965) (lf 10470088732)) (node (lf 125905692598437) (lf 14832738445) (lf 208915598770268) (lf 94569274638376))) (node (node (node (lf 9887797112474236461060) (lf 16913031292) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35737416605737) (lf 68725987057741) (lf 3522871)) (node (lf 5838675991) (lf 12550840493) (lf 13208400242012120989734) (lf 3424613)) (node (lf 53328528777233) (lf 1630279) (lf 1657385143260282928) (lf 1695879)) (node (lf 6912598055) (lf 123709085556937) (lf 3326211) (lf 102266124582956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc84467c2870681 0x11c424e84b091a3 0xfcc24084b488e3 0x10bc2cc82ca8903) (w 0x234e08184a10652 0x23560ff856b09f5 0x235e2d780ff0861 0x211c46cc3690841)) (q (w 0xb6c2e248db907a 0x6740c8809a91bb 0x23863a6873891bf 0x23962da88e38e96) (w 0x173c2ec48e78bb2 0x17d439a86b291d3 0xce2475c0050776 0xf02476c0910126))) (q (q (w 0x1b0a477c48d0926 0x183c34948f18e9a 0x23d6393870091e7 0x142fbc5f70be9) (w 0x17cc3a3862091ef 0x4b447cc005011a 0x5340a5807b025e 0x23f639e868c91f7)) (q (w 0x16e41a188ff8e76 0x240e3ab86749203 0xcfc16489058d12 0x241e2d6827f03f2) (w 0x1bec484c7570e0d 0x243616d85c09217 0x1cda487c1811201 0x1d343a549119206)))) (q (q (q (w 0x176c48ac68b1227 0x1b2248bc1870686 0x1124443460b8c16 0x16e430787429233) (w 0x247624184b09237 0x180604686010c51 0x165c16646298d42 0x184248fc5ad09f6)) (q (w 0x234031861f0e8a 0x1cb6396859a8c23 0x1d22490c4890bb5 0x1d3431a49238eae) (w 0x5960b28468924b 0x142233cc73d0cf1 0x1cea493c4d10a2a 0x60425849298e7a))) (q (q (w 0x183c33f492b88fa 0x24b648987208cff 0x1d2c497c74d0dd5 0x1bc637986f09263) (w 0x24541a449338d22 0x24de28885c0926b 0x168a49cc31f0bd1 0xf742b1493b89a6)) (q (w 0x18843a386b0927b 0x18ca49fc08d0776 0x46433ac6750eae 0x1c7a4a1c2cb1283) (w 0x240c32e49458eae 0x3d44a082cc928f 0x252619089069283 0x16fa4a5c51f0b91))))) (q (q (q (q (w 0xc3c414494d8a22 0x78c10f494f90b6 0x22b24a8c52105b2 0x1fda4a9c451088e) (w 0x1f924aac2dd05b2 0x19aa4abc2d505b2 0x1722335c6430e32 0x1dbc00c49598a3a)) (q (w 0x1cf437f483b9076 0xb9416c88308dff 0x257622885c892b7 0x20724afc5230b91) (w 0x20424b0c2d905be 0x23c439c496383b6 0x19a63a3866892cb 0x18144b3c7390b71))) (q (q (w 0x25942dc49698dfa 0x24be49786c292d7 0x19ba4b6c52312b9 0x1d1c31f466f8e9a) (w 0x25be23e84288c7f 0xd1c349c91b0d25 0x25c647f83469237 0x12d24b9c4890bbd)) (q (w 0x25624bac6050dd6 0x102c212495988a2 0x181e30386ec92ef 0xf4c1be4979896a) (w 0x25b21bec3af075a 0xcbc2f443d385b2 0x25f64b5896e92f7 0x1c844bfc74d0df9)))) (q (q (q (w 0x260e2c284e71303 0x1bf214ac2950135 0x1c9c33848e191c2 0x183c32446718ea2) (w 0xfa41f583ae8c93 0x261e3798752930b 0x262638087270d8d 0x262e1ae835f0759)) (q (w 0x16942da498d8032 0x68c2278126931f 0x264e39387509323 0x19c612486710bb1) (w 0x176a4cac44b0b91 0x173c2ed49978b22 0xd224cdc4891333 0x242c27e499d8d26))) (q (q (w 0x267e1c484389217 0x1cfa4d0c321067d 0x25ac21249a38c12 0xebc1ba840692d7) (w 0x22ea203c985075a 0xf642f149858bd2 0x11ac2f149a587b6 0x134427849a78a6e)) (q (w 0x191e3a686469353 0x13b24d5c55b09dd 0x251438349ad89a2 0x251623d84b48e0f) (w 0x23724d7c5a90b6d 0x14ac11b48dd8a46 0x177a120c2410492 0xb944b649b18aa6)))))) (q (q (q (q (q (w 0xc7c2f488669367 0xcd419b809a936b 0x6540b18984936f 0x26162d4899c832b) (w 0xbc24dcc5231219 0xeea4ddc2a30642 0x26042c246b18d62 0x26fe26984ee937b)) (q (w 0x10f24e0c5230b81 0xb8c2e149c38712 0x271e2c985da938b 0x1d3c362c73d0d89) (w 0x176c48a83449393 0xe5a4e5c5cf0642 0x10ba4e6c399014e 0x146c1c549cf8816))) (q (q (w 0xfec2c2438f871e 0x13824e9c29113a3 0x1abc1dd49d5898a 0x99c04d45f18be2) (w 0x240c3a440b7816e 0x1abe491868084cf 0x1f12491c4150869 0x79410f49d7861e)) (q (w 0x17624edc51f13b3 0x151447349dd91c6 0x1b363ab86cc93bf 0x27860c389350bb1) (w 0x8424f1c1f90429 0x163c2ec49e583f2 0x10c16649e789c2 0x24541a049e98082)))) (q (q (q (w 0x173c19089eb8bb2 0x27be143854d13db 0x27c62d681f90591 0x13441c485130a15) (w 0x27d61fa839a93e7 0x13c41ed802f06f5 0x27de0f2821f09de 0x13824fcc4491299)) (q (w 0x27f62ee89fb8b1e 0x13c24ffc8fd0c6d 0x23bc2f14a0186ee 0x18ee379863a91df) (w 0x16ec08c8a038e82 0x16ec501811a940b 0xcac1644a0380ba 0x17ec35a4a0783ee))) (q (q (w 0x71410c45fb8776 0x282628a84ee8d6b 0x170a505c5a5118d 0x17408f4a0d889e) (w 0x284628e85be941f 0x170a509c17b141d 0x285e1718a158892 0x10a250cc2870691)) (q (w 0xda44bb4a1b86d2 0x138c2ca8424943b 0x13142a484e0943f 0x288e23e8a1a9443) (w 0x139a512c1870231 0x131426f4a2786d2 0x28ae4bf865e9453 0x47c492c9250d85))))) (q (q (q (q (w 0x198c3938638945b 0xa3402e8219023e 0x1b0c37e8a1e945f 0x28c60bc83428dfb) (w 0x1092359c6b30775 0x16242c584e31312 0x1bf430287390b72 0x1bf61fa84b48c0b)) (q (w 0x23f61a388fd0cc1 0x7e44f88947042d 0x12d2519c2a30642 0x36c5094a359266) (w 0x198639e8660946f 0x102c2dc89650845 0xb5c2e04a398b4e 0x28f62ca84e09477))) (q (q (w 0x261251fc8e113a9 0x98c11c4a418302 0x5e406d894284c7 0x187a521c0ff1287) (w 0x291604686bb0e8a 0x198a4a4c2a31291 0x11442e146098c12 0x292622585c2948f)) (q (w 0x16fa331c9a30cc5 0x19e44f849a38a2e 0x131427c46798d1a 0x29361438a409497) (w 0x2612310c6210119 0x183c31e4a4f850e 0x18f639e86368c1f 0x1bf2528c5450bb1)))) (q (q (q (w 0x18de31b873d0dda 0x175c380c9930e01 0x294e0bd84b49327 0x176452ac70109bd) (w 0x29662a284de94af 0x230252dc51f09e1 0x16bc1654a5d8a8a 0x24b42c24a5f81fe)) (q (w 0x2972531c5d914c3 0x1bfc26f4a5d8a3e 0x299e22085c294cb 0x1774534c9c90845) (w 0xd9429b84f294d7 0x28a61b48a2894db 0x23e2537c1f9042d 0x632538c0fb01ee))) (q (q (w 0x17d4325800501a6 0x188c30f87350e8a 0x164421145f5811a 0x29d64828a5e94e7) (w 0x29de19082a3067e 0x23aa53cc47b0845 0x23aa53dc4cb099a 0x13e40fe8a7d8ace)) (q (w 0x29fe1b58a7b09fa 0x137a540c0710759 0x102c1b484251312 0x1c0638084e09507) (w 0x2a162c985970bba 0x1cea543c5450bbd 0x25e61fa85bb12f2 0x176a544c8e9109d))))))) (q (q (q (q (q (q (w 0x16ea545ca791392 0x27762e7854513ba 0x1d34546c7390b75 0x28ac2704a8f8e96) (w 0xeea548c4c513ca 0x120c2ed46b98d72 0x242432e4a938b9e 0x25d43a54a9589fa)) (q (w 0x17024bac3f50e97 0x16bc4584a978a32 0x2a6e2d688c69533 0x1a8a303c6070da1) (w 0x1b461cb842d0d9a 0x219a4b2c9650841 0x1cd430a4a9d8bca 0x1cec39e87228c2b))) (q (q (w 0x2a862d385b6953f 0x46a551c0710441 0x11ec2ef4aa581fe 0x1cf43a78545154f) (w 0x1cd434d4aa98e76 0x1d142f780048d37 0x104424e842c8bdf 0x18161b486049557)) (q (w 0x26a556c0f5086d 0x23942ed4aaf8ede 0x1ae03589d89563 0x16124ecc8e51331) (w 0x238c2ef4ab387ea 0x2ade2058430956b 0x177a55cc58b0845 0x2af62a68abb951e)))) (q (q (q (w 0x176c55fc5910841 0x1d343a786c31583 0x1b0e39d87390e7a 0x1b2636489870bbd) (w 0x16ca39dc54d0bbd 0x2f24c3c4e10b12 0x16a44ec4ac380da 0x2b1e47285de958b)) (q (w 0x1b3439b4ac98a9a 0xa5614d82949597 0x2b362f5831f13e1 0x13c2567c4670869) (w 0x102c2114ad1805e 0x26a60ef89a895a7 0x138a56ac107086d 0x2b1a20ec595083a))) (q (q (w 0x25942db4ad78a8a 0xe2421a49658816 0x2b6e07a82cc95b3 0x189224dc13b0935) (w 0x1dfc1e046258e32 0x42421d47778eee 0x187c3a2864a8eff 0x7bc110464b811a)) (q (w 0x2b762b285ec8443 0x10742104adf8b06 0x2b8e4bd87dc95c3 0x4a2572c32f0bd5) (w 0x21045574ae780e2 0x29a653485da955f 0x1c02380f30241 0x1902574c00f0092))))) (q (q (q (q (w 0x17de09980050bee 0x1be2320c47b13b1 0x1426785ff0d0e 0x1cb63ab872c8df3) (w 0x1a024ecc4891589 0x23d427346818eae 0x23942eb4ac58e7e 0x17cc0024aeb88f6)) (q (w 0x2bb601482148be7 0x2a02312c6250119 0x3fc2174a818712 0xe242834aef8816) (w 0x2bce53985da95e3 0xe3257ac4c509f5 0xd7c1c5438d86be 0x15ce1f685728717))) (q (q (w 0x822105c04b0415 0xfb42b842098096 0x42e024810a8ae3 0x1012086c0490219) (w 0x11c03943e987d2 0x1d6023807480e7 0x2da1bdc35d06f5 0xf841fe40b787da)) (q (w 0xe0e022838287fb 0xe1a1c2c0450709 0xfc02f4387808a 0x18601f806080bf) (w 0x128a031c03f00c5 0xf94252440587ca 0x12961f3856c8947 0x133a1b9c35506e5)))) (q (q (q (w 0x10c10044cf86b6 0x15b603889508403 0xe3a4a8c2e31321 0x16b446a435f86be) (w 0x2356171895c871f 0x1842477c36311dd 0x262c1be4611807e 0x262e1ad8a7a86fb)) (q (w 0x27da469c5af11a5 0x1045384991801a 0x29c61b38a7e93ef 0x122ffc5ff0009) (w 0x17f400245f98bf2 0x17f6301802a800b 0x232015c60d0055 0x187c04646038c46))) (q (q (w 0x236313808c8c1b 0x31a057c62b015d 0x18b4063461f8c5e 0x188e32881b6818f) (w 0x6da313c653036d 0x1adc1dd41b78c9e 0x18ae36d84648777 0x133a232c6d908c9)) (q (w 0x1c3c29a44cf8dee 0x14d638885348c5b 0x166a317c72f0b35 0x1ccc2cd464f8e62) (w 0x31e3ab80c68b37 0x11920dbc757036d 0x1d5c31644658eae 0x194639386a88c5b)))))) (q (q (q (q (q (w 0x1c92329c7270e15 0x1bcc35546a98e4e 0x1ade37986d48d57 0x187a057c6f3015d) (w 0x1bcc315461f8de6 0x1a0e3a686828c57 0x188a2fec74d0bf9 0x1d3431746238e9a)) (q (w 0x1a9e39e86a68c5f 0x193a313c73d0c4d 0x1a54339464f8e7a 0x199e34a86668ce7) (w 0x1b72015c6950055 0x1d1438946958e8a 0x18363a2860c8dab 0x1a6230dc7470c35))) (q (q (w 0x1d1c2f946998e8e 0x1ac63a386b08be7 0x196a34fc7350d3d 0x1cd4267465b8e6a) (w 0x17e638c85f8899f 0x232002c6e50009 0x1b941dd408d8dca 0x185e34386168777)) (q (w 0x191230ec6870c39 0x1a1c32c46458d0e 0x17fe34385fe8cb3 0x621b1c3630031) (w 0xd8400c435d86ba 0xefe1df801886c3 0x62343c86d0031 0x201400c46d990d6)))) (q (q (q (w 0x1b763f480188db7 0x62372c8830031 0x208400c46f38f92 0x1c2e42980188def) (w 0x62387c87b0031 0x21fc00c47118f52 0x6643980188e27 0xf0200ac0150781)) (q (w 0x5c1e0400d801a 0xe0e1ab8382802f 0xe1a1c2c3570709 0xf8c1c1438786ae) (w 0xe161f183848707 0xe321c3c3e3070d 0xfac1c5438d87d6 0xf063be86868717))) (q (q (w 0x1b621afc3eb06bd 0x1d9c36d43eb8ef6 0x1b663b186dc8d0f 0x1bca36dc7990dc9) (w 0x1dac37b46dd8ebe 0x1bce3b9870a8dcb 0x1c4237bc7910e1d 0x1e54389470b8eb6)) (q (w 0x663c380188e1f 0xdf2388c5af15dd 0x16b45384407880e 0x1c662a287f28e27) (w 0x1b9a392c4c70e59 0x14ec49f47278c02 0x1e1447c472f84fa 0xbba398c871112a))))) (q (q (q (q (w 0x89c399c2c90b0e 0x83a39ac2a303ee 0x862107c1f3037e 0x15242c2473d838e) (w 0x25341f787b30e8b 0x60437e47478982 0x1ec43abc47d0e9b 0x1bc44f887b50e8e)) (q (w 0x1a3c34889030d52 0xa8c19083410d12 0x1e7c3d187ab04fe 0x1d7e2c486228e8f) (w 0x7cc0df822b0592 0x20f439a82a313ee 0x15c4348885100e 0x46408f805100ba))) (q (q (w 0x1a3448186810c7a 0x1e1e1a186890d16 0x1741a489ff023d 0xc843ff883d04fe) (w 0x36c0bc87878f0e 0x1ea43a387b68f53 0x108c24386b88f93 0xbbc23185910ba2)) (q (w 0x17fc4fb822705da 0x118e07b80db0546 0x168c1c685010b7d 0x1b6415884170872) (w 0x14c02c84630356 0x46408f87ef01ea 0x1a04478863d14be 0x1a24345868d1206)))) (q (q (q (w 0xc8451880db02f2 0x1fac3ce87f70546 0x1f8c3f687610fce 0x14063e487df0fc2) (w 0x13bc3e4c3db06f5 0x144426887e989e2 0x6f40e387d5100b 0x19844f887d70432)) (q (w 0xd04344868d1206 0x9fc151832100ba 0x1f643cd87bd0f96 0x140628087bf0f86) (w 0x10a41f0835513ed 0x208606d847d096a 0x145c44c887713ed 0x162431348538b7e))) (q (q (w 0x7cc0df822b0592 0xa8c4a4873510a6 0x46434486811206 0x18f408f805700a2) (w 0x36c13f83490d1a 0x268c424462782f2 0x90a429c179120e 0x1acc0e382290a82)) (q (w 0x1094243847506e6 0x1a5c42985990846 0xe444fb88f70bde 0x20e407b827f01b6) (w 0xa94429486b907e 0x23c4337862710d6 0x15c028803f0d16 0x1a3431e8119023e)))))))) (q (q (q (q (q (q (q (w 0x36c0bc827f0692 0x27dc0df821090a7 0xc9c1618839107e 0x14433088530642) (w 0x18f408c811f00ae 0x5e413f83490d1a 0x105c37b485381b6 0x118c46181ab133e)) (q (w 0x212c45683211292 0x3fc42988791136 0xfc028805701ea 0x23c431e811f0232) (w 0x1a24345868d0d02 0x5e406d827f0692 0x27c44d1881290d7 0x28c434488139206))) (q (q (w 0x20543ff82a30642 0x268c3da486b90d6 0x1ed6344890313e2 0x9fc15183210682) (w 0x21ac3cf87a30f6e 0x28443a287f290d7 0x1fca3a2c285014e 0x840118a11143e)) (q (w 0x8ac0fd873290db 0x1d1443684630c22 0x1aa408c811f01f6 0x1a04478897f0c7a) (w 0x1a2c346868f1206 0x28c406d81790d12 0x1e743fb82a30642 0x1f8c3f687610fce)))) (q (q (q (w 0x1cce1c8886b0fbe 0x240c4f889a30fad 0xa8c19083410d12 0x1f0c3ec87bd04fe) (w 0x140628087330f7e 0x2882399c2870b09 0x18a41c34745838e 0xb5c411486b87c6)) (q (w 0xb5c42e486d90aa 0x6fc10a48739056 0xcac231487783e6 0x12d41f080411042) (w 0x36c23e842906aa 0x21cc23e86fc9043 0x47c31e86ed0976 0x170c436805d01b6))) (q (q (w 0x214442b846290f7 0x2094231487f8082 0x10443f82d7103e 0xdac0e2802a88c7) (w 0x23c443b846300f6 0xe6c35686a50cce 0x1a0439a89f110d6 0x17415180db1206)) (q (w 0x9d410b44638082 0xdac13ac9f703ee 0xe6c1ce835707c6 0x17432e86a310ee) (w 0x1614330872290d7 0x178c29b8283042e 0x17443584630586 0xa0c2c2446387de))))) (q (q (q (q (w 0x1aa42f1853710d7 0xfbc231811b0c72 0x5ac0bb88730982 0x21b402e887b02f6) (w 0x219a0b5c0db0b86 0x17a441a846385ae 0x240c52f831f0b86 0xc3c411486d8546)) (q (w 0x46c02e885510e7 0x5ac07f886d0c66 0xb5c2e1416b81b6 0x219443dc83310db) (w 0x206a441c16b10ff 0x20dc4268907861e 0x1f1418787da9443 0x220e51088830f82))) (q (q (w 0x2324538c30f1061 0x220e4418a7b90c6 0x152442f830f1059 0x2bbe0e38a9094ff) (w 0x20b257bc86110be 0x2bdc16b882f15de 0x16fc28b828314fe 0x21fc53fc5c31422)) (q (w 0x2be60f989f695ef 0x240c34082c90e6a 0x2bee02b80510546 0x5340f9807911f5) (w 0x191c164873515fb 0x18cc31a89030d02 0x2bdc53d4aff8546 0xc3c3d24af79106)))) (q (q (q (w 0x1ee4581c7a11603 0x2c1e1878800960b 0x1fe2584c8170ffa 0x2c2e3f087e5061e) (w 0x2c3600b80150ded 0x2c145848af71615 0x11b425145018a02 0xfdc37084b50966)) (q (w 0x83c07d89f711ee 0x474107c0d501ba 0x11043e981870f0e 0x1bc452f87350fa2) (w 0x240c340863d0cc2 0xd04344868d0d22 0x1f2c151832100ba 0x1f0c3ae87cd0f8e))) (q (q (w 0x1d7a1fbc27f0f52 0x2bec0f981bf0456 0x229c15183211042 0x3fc421886f1126) (w 0x47c08c805100ae 0x1a04478863d0de2 0x1a24345868d0d22 0x9fc06d81790692)) (q (w 0x1f440c38a768ebf 0x11143af87c30fa6 0xfde13f83f70896 0x22dc57d847d1571) (w 0x18f421f811f0232 0x1a2c34688ad11e2 0x1ea41a08a770d12 0x1f6419080db02f2)))))) (q (q (q (q (q (w 0xfdc43c889b1096 0xc3c415475f84fe 0x1cd255cc85d1043 0x21dc47d8af78656) (w 0x18240a6807915f7 0x18e448186810c8e 0x284e50986330c6a 0x214442b885500ba)) (q (w 0x5ec23e80db0ee2 0xc3c3b48afa960b 0x12c403c835507ca 0x1824376814d0852) (w 0x240c340864711e2 0x18cc31a86390c7a 0x5ec23e80db023e 0x21ce02e887295f7))) (q (q (w 0x110455c8b0515f6 0x24e452f4afb929e 0x219c3198903160b 0xa8c42a805d0236) (w 0x24e441a4b0981fe 0x18cc481830f14be 0x3fc151811b1617 0x36c57d8b0910e6)) (q (w 0x11f40bd8a1290e7 0xa72509c05d01b6 0x231425e856f0176 0xc7c0fc85eb06a6) (w 0x18cc4818a5f059a 0x16bc07f811b119a 0x284c45c8441115e 0x2194419805d05ae)))) (q (q (q (w 0x223c3c9887d113e 0x2ee15180db10e6 0x2bfa439c9d70f81 0x11f40bd8119136a) (w 0x1dc4428885710ba 0x26d607f85af01b6 0x4624ebc5e91069 0x36c55c817b1616)) (q (w 0x11144a789b501fe 0xa8c43980bb0896 0x2bf416648739442 0x2bfc48186470656) (w 0x3fc08c86330c6a 0x22bc23e817b0b5e 0x2ec22584451172 0x1e4c43e889f01b6))) (q (q (w 0x21cc51082a30fb6 0x21ce0fb8af88177 0x253e3af80bb14f5 0x16c03c83f9015d) (w 0x1540e285fc815f 0x15606f807b06d6 0x23dc301817d015d 0x40c08081f300aa)) (q (w 0x1ebc2d782cb0592 0x1eac3ab87b10882 0x1a2c3d687590f4e 0x1a0439a86910de2) (w 0x9fc1a086891206 0x23da057c3210546 0xfec30188fb01be 0xb2c164810103e6))))) (q (q (q (q (w 0x60446985af096a 0x11143d887af08fa 0x1d643d380af0896 0x1a2c32386cd0f5a) (w 0x1a0439a86910de2 0x9fc1a086891206 0x2c04057c3210546 0x1e8c3d0879b0f6e)) (q (w 0x17f6280894f0f72 0x203431e80ff1449 0x112c222868d101e 0x1ffc19087a91462) (w 0x2c1c3abc7bf01b6 0x205440b87fd0f3e 0x10a22fec5010bfa 0x1fc423e84b5072a))) (q (q (w 0x1fbc22284410fd6 0x18f43788a5f023e 0x1a34348890311e2 0x5e451886890d16) (w 0x1e7406d82a30642 0x253c18787e4929f 0x1f8c3de87f90fee 0x140628085fd0fc2)) (q (w 0x1b722fec05d13e9 0x20ea4dac017002a 0x206a509c017002a 0xc643d04a7b8632) (w 0x208c22288289573 0x22bc222888e95f3 0x11f431b8a3695f7 0x9fc1a0463782f6)))) (q (q (q (w 0x2bfe17385c295fb 0x12d2580c33b0636 0xfd4507839d083e 0x167421a4b0980ba) (w 0x1e82585c3890a0e 0x5c3434b0f8636 0x61c5844b11802a 0x1104411882b1627)) (q (w 0x1bc452f8829088a 0x1a44481863d0d4e 0x1ff457e86890d1a 0xc841518b010636) (w 0xc6c40d4b01961e 0x1f4a580cb01161f 0x2c243e54b158f52 0x18f458a81870f52))) (q (q (w 0x1a44378868d0d4e 0x1f5a3d4c32115fa 0x12ec3d485170c4e 0x1a2448189f10b7e) (w 0xfdc19082a315fa 0x1a24409878687ef 0x5e4518875701b6 0xc8415183f70f7e)) (q (w 0x2bf43da874687ef 0xfdc3cf879b015e 0x1e1a057c3210546 0x5e43af80db10a6) (w 0x2bc3e187ff0f46 0xc6457f40af9602 0x2be21fbc0af0676 0x240c31e8a5f141e))))))) (q (q (q (q (q (q (w 0x5e451886890d1a 0xfdc18c87c101b6 0x2ae419082a3015e 0xc740578a7b015e) (w 0xabc38740af815e 0x61c146834687ef 0x1d1e22285be8c4f 0x231444787578a2e)) (q (w 0x297c4f88a0f115e 0x1a2434689030c7a 0x1f6c0bc80db1462 0xc8415187b9062e) (w 0x1ed62a48a268f53 0x22fc28b81c7111e 0x1a2c4bf894d0b7e 0x1a2448189f1118a))) (q (q (w 0x204e19082a315fa 0x61c08e820f023d 0x110444788b900ba 0x21f43c98813088a) (w 0x198431e827f113e 0x1cd434886f10d1a 0x240c52f88af0d02 0xc841518afd0d12)) (q (w 0x20cc3d488170f72 0xd02057c0af109a 0x19ac11a420f851a 0xc6441842358266) (w 0x10ea335c0af1192 0x4641c4873581ea 0x1f640bc80db0f0e 0x22b4461831b0ebe)))) (q (q (q (w 0x240c31e8a5f13e2 0x205457e86890d1a 0x1edc46488310cd6 0x2bc42583210546) (w 0xc64189881c815f 0x1d7e33386ac8cd7 0x5c00a800d0de5 0x2ec53f88828f0f)) (q (w 0x19ac400881d0636 0x5400686e48f53 0x29fc0b54813802e 0x1ff418a87c10176) (w 0x5ae33587a9061e 0x2c42335c40f0845 0x110425d47a9801a 0x220e252858090a7))) (q (q (w 0x230e14080790491 0x1f7253fc5e91031 0x3dc0634af98bd2 0x14410a40c7881e) (w 0x2bc0b58b029603 0x46402b89f682d7 0x17410c4b03823e 0x15c0c2811e9623)) (q (w 0x2c360068b0c962b 0x2bc0b58a7110c5 0x284e0068a1282d7 0x5ae057816b1441) (w 0xc2c18680bb102d 0x219441982d70b86 0x28861b48a1e8177 0x1c8a538c4c509f9))))) (q (q (q (q (w 0x7e45384b178d4e 0x1a7c1c24a718b5a 0x2ec4644b198c06 0x2be057816b0f72) (w 0x111405dc5170b8d 0x2c6e1bf839682d7 0x15f258ec3ef0979 0x1ae258fc5370aca)) (q (w 0x138a590c46d08f2 0xfd44c14b2386d2 0x15ca4c1c2830a92 0x2c96283850b04de) (w 0x1a34353863d1625 0x13ba589c6910de2 0x168a593c4d10a22 0x11f42114b29819a))) (q (q (w 0x1bc43944b2b81b6 0x26064c0857c8e53 0xa340c38b13068d 0x61c0bc87d2965b) (w 0x2cc62b285e4965f 0x204a599c1c709c1 0x209e2ac8813904e 0x138259ac31d0f81)) (q (w 0x2c741cd4b379312 0x2ce61c087230d4e 0x2cee31a88f11435 0x1a9259ec70509c5) (w 0x2cec51b4b3f92fe 0x46a59dc0db08fa 0x26d25a0c041007e 0x102c59549b5801a)))) (q (q (q (w 0x1e1e42c87869687 0x11a242cc31f15b9 0x2cac0a584090256 0x13b2095c0db08fa) (w 0x108a56ec3750a26 0x4625a2c40d08da 0x131c2704b4781ea 0x11142e44b498a72)) (q (w 0x112c5084b4b8a3a 0x2ee22580ba969b 0xa340c38b130691 0x1f9418787e09627) (w 0x1dc1b2803a969f 0x1fc203bc14d0852 0x13c03b847d0976 0x191c478863d023e))) (q (q (w 0x1a2c34682b90576 0x5e406d8a310b86 0xc6c28087bd129e 0x2d3c19087e10632) (w 0x1f8c3ce87f90fee 0x1ac203bc0af0ec6 0x2d2427380af86de 0x1cb426d84248577)) (q (w 0x7040e485f3081e 0x2d240578a1e8a03 0xdc42f940af8a02 0x166415482ab084a) (w 0x107439640af815e 0x140615481c10992 0x253e1ac835b0e59 0x632518c4cb0d61)))))) (q (q (q (q (q (w 0xf2c1b9418d8c96 0x17cc2078423084a 0x2d4630686210d2e 0x2d4e15481af05e5) (w 0x17ca057cb45015d 0x2bc06a80dd0a02 0x103422c84228a03 0x5c40ae811896ab)) (q (w 0xa2c0c1834696af 0xe1c518872c96b3 0xe6c20780f906ce 0x17450183f5073a) (w 0x180c5a885f30d3e 0x2d043a086ab0c42 0x1cdc4a787430c1e 0x16dc39c88f1168a))) (q (q (w 0x5c41928342929f 0xd641aa84249407 0x11d45aa84649463 0x1092232c40d0262) (w 0x253a5a8c4230796 0x253e00180010556 0x4cc358853305e5 0x28c4595872d16a2)) (q (w 0x2d6e31f8681168a 0x2d761f984790959 0x4cc5a981f30c45 0x2d7e39b86810e72) (w 0x2d7c51b837312dd 0x2d1451885f30466 0x18fc3a1860f1682 0x1cdc34082f28467)))) (q (q (q (w 0xb0c576842896bf 0x14c42bd82f10956 0x5ec0998b5f0a56 0x8cc028811b023e) (w 0x102c2518b5d0d62 0x1a045a28b5b0b2a 0x1aa43a086f10cce 0x28c4057863f0e7e)) (q (w 0x25fc3a1860f1682 0xa8c2db87370e72 0x1cdc51880af129e 0x183434b873912fe) (w 0x2d0431286e30c42 0x2be2db87430c1e 0x1744119cb510d61 0x28c431080af0b22))) (q (q (w 0x1d0c3078b41168a 0x136c10840af8b6e 0x9ec2b5825f099e 0xfd426c8372899f) (w 0x1a5c26785830afa 0x1d0c33385f10d66 0x133e13d873f0d52 0x133c29685290af9)) (q (w 0x4155872d099f 0x1cfc35487370006 0x6c4108400384f6 0xa410c41b183e2) (w 0x6c426742ab80a2 0x1cfc35487430cce 0x14e41b941b184f6 0x15a42c1857d07ea))))) (q (q (q (q (w 0x23dc2f786b30d2e 0xaac0d8872d0552 0x28c42128b510006 0x1aa43338737168a) (w 0x1d0c3078b410e7e 0x4cc5a9400384f6 0x1740e0837312fa 0x17fc0f882170422)) (q (w 0x6c63228b451462 0x133e33381f7042d 0x1ae42f886970361 0x2d740288b451462) (w 0x102c20784a3099e 0x1cdc3408b450006 0x2d043a086f10cce 0x9ec2db87430c1e))) (q (q (w 0x97c16440038dbe 0x1cdc48182610363 0x97417644cf8b6e 0x46410880c504b2) (w 0x160c2be84ab09ba 0x1cdc3408373099e 0x108c39f86a90c1e 0x199c13d84250556)) (q (w 0x17c434b85b70e86 0x9665a28a3116a2 0x85c176c25f0b05 0x1d0c333805d07ea) (w 0x12ae13d873f0d52 0x137411781f10c45 0x133c12c857d0bfe 0x1ae42f8869706e6)))) (q (q (q (w 0x16442128b510556 0x28c400185930b1e 0x1aa43338739168a 0x1d0c3078b410e7e) (w 0xe2db84ab04f6 0x11e42c283cd0851 0xf9425941f187e6 0xd8c2d1422f87c2)) (q (w 0x24a42dd425986c2 0xa344b885ba8957 0x136638d84a4899f 0x14a618c831b0f7d) (w 0xa34298c3210681 0x17be2dd874311e6 0x16141e283c30851 0xf841f38582878b))) (q (q (w 0x253e18d87c48c47 0x133427e4971861e 0x2bb623684b0899b 0x2d0640781e91165) (w 0x23dc31085690d65 0x3bc3854b538be6 0x8410b40e781ce 0x6041a140218422)) (q (w 0x2d6e0de821081df 0x13825aec17f0969 0x2cbc4c24b5f8382 0xa0c146880096c3) (w 0x129c5b08a9c96c7 0x217254ec31b061e 0x159454e85ef097a 0x2d8c2c2857d07de))))))))) (q (q (q (q (q (q (q (q (w 0x178c18783190a6e 0x17be2dd873f0d52 0x20aa54ec31f0bcd 0x14dc1468585163a) (w 0xa340c3898496c3 0x71c51e8b2a96cb 0x28f641687fd0f82 0x28f40bd812b104d)) (q (w 0x207418983150f82 0x19245b285e30a6e 0x1d0c39c897f11e2 0x2c742c2412b8b76) (w 0x1ff45b2c283147b 0x14dc5b0881d0626 0x17bc09585e31056 0x4ae2dd873f0d52))) (q (q (w 0x12ea2f7c5a7139d 0x5dc08f4b61887e 0xa0410c417780ae 0x2da60bc898496cf) (w 0xc6c41b8b630f86 0x4ac40d830f0632 0x24e457e412b80ee 0x1d0c4c34b6b91e6)) (q (w 0x14dc0e38b6b0e0a 0xc642f187a50f3e 0x2bf25b5c7a1061e 0x159418787a5153a) (w 0x1e7c141857d0f42 0x1ecc2f185370ab6 0x1cfc47986a916d6 0x4ac3dd85bb0e86)))) (q (q (q (w 0x5e4527412b80ee 0x3400a870e96d7 0xff2450c8a1002e 0x15f42c2825f148a) (w 0x103c06a8424948b 0x14e426e86b90bfe 0x3544754b6d8a8e 0xaec2a386b096df)) (q (w 0xcb416542bb9692 0x23c42d480ae96e3 0x1d0c3078b150e72 0x1a5c34a84a2815f) (w 0xe35880028d2b 0xf1258ac5a509f1 0x6f410c43c58a9e 0x18842808a4496e7))) (q (q (w 0x15c2c4858f06de 0x86427084e704be 0x71c2be8b110422 0x85a280c2830a92) (w 0x1ae20d6c219035a 0x16442e885d316a2 0x1440e4821896eb 0x23cc1908afc96ef)) (q (w 0xc5c40b85bb0e86 0x20cc1468b690fb6 0x13ca5b4c7b9109a 0x4ac5b44b7989a6) (w 0xc2c40b4b6980ee 0x15a42be853d16f7 0x227c43e80af0006 0x1cfc35481f110ca))))) (q (q (q (q (w 0x16ec39c88f1168a 0x14045bd40039066 0x2be44f887d0f26 0x14f4212840d0d61) (w 0xff4028858506e6 0x7c61e28a0f023e 0x1194358853d1479 0x1aec5ba81f1031a)) (q (w 0x188430686010d36 0x5dc57b83c50c06 0xc3418587db102e 0x227c43e8793015e) (w 0x219434089030f72 0x1cdc00188331172 0x23c43a1860f0cce 0x1cfc354873912fe))) (q (q (w 0xe3dc85a90b76 0xa0c40b830b10c9 0xb2a001c0031066 0x3ec50281550546) (w 0xc2dd87371206 0x2dc2001c7b90b52 0xc343ed40af81f6 0xc06d81f19066)) (q (w 0xb2a001c8650f72 0x8421e2c2c910e6 0x1ad20dfc1bf03e6 0x2da4001450180a2) (w 0xe03b812b109a 0x1ef2095c56709f1 0xc6418d87df16d6 0x1e743fc8b4f0fc2)))) (q (q (q (w 0x1aee20a85a28d6b 0x1da51ec8ff0681 0x24fa001c0030d6a 0x1de44b88750f12) (w 0x1ad6268851309dd 0x15ea5a7c4c916bd 0xdca5afc3e107ce 0xd542104b698556)) (q (w 0xf942564b6b86b2 0x152c2eb4b7b87c2 0x55c1784b7d890a 0xc3418587be82af) (w 0x5cc07d811c96ff 0x1f4c18b880e9703 0x2e160c183489707 0x21c449f4b878516))) (q (q (w 0x10342104b898f0a 0x2e3615189f09717 0x23c41b881c9143d 0x98449f4b8f92fe) (w 0x172c2e6848502e2 0x17642ef83490682 0xb0c10b4b91970e 0x1d743e3893e9727)) (q (w 0x1acc26488f6972b 0x134458a8898972f 0x22661f383e30986 0x281a057c2a3015d) (w 0x131c26f4a078546 0x1ce448988e8962b 0x5441784b998b76 0x15342448b7e9737)))))) (q (q (q (q (q (w 0x2e7e0f484f2973b 0x244c2e78b9d0bb5 0x26625cec5bb0e72 0x95c1084ba19226) (w 0x2e745cc4ba384be 0xaa4264862e973b 0xc945cd83428c5f 0x54c0ae84b09737)) (q (w 0x2e9618887fc82a7 0x15f25d3c4c71665 0x211a5c8c28d1722 0x22545c44ba98a8a) (w 0x2eae23d8ab09713 0x2eb63a786c50841 0x2ebe20c82b10b45 0x2ec6196832b0c05))) (q (q (w 0xe9e25e83a70975 0x2dba48bc47b122d 0x1654210842508e6 0x1141ab83f10392) (w 0x139c58a84df16be 0x1aa41cc839d169e 0x1d4435386c50dfe 0x15141b485d90e9e)) (q (w 0x145c4174b6f80ba 0x1a9c3a74bb39046 0x11ec1fa85d7073a 0x2ed62a2805d06d2) (w 0xfd45dbc17b1289 0x2eee296872c9773 0x2ef61fd81851289 0x2efe15882af0ded)))) (q (q (q (w 0x2ee64cd89311771 0x1f025e0c6510d8d 0x1f242784ba5974a 0x82400581b9164e) (w 0x134428585070ade 0x2f0e35b867c8f93 0x10342398bad0bb5 0x36c0bc8a0e975b)) (q (w 0x2f1e32286b8978b 0xbbc178852b0266 0x2f2e17880c51793 0x2f3626f85950841) (w 0x249408d4bcf86d2 0x16fa5e9c42517a3 0x9bc1044bd58882 0x2f66285850717af))) (q (q (w 0x27da5edc5531665 0xb3410b81c50502 0x16b40fc89e310ee 0x24b42bd428180ba) (w 0x1d442ec49e38bb2 0x159427c4bdd91ea 0x244c543884697bf 0xd2441e868b0a3a)) (q (w 0x61c23d828d1626 0x1d443908b90950f 0x1c1447a897f11e6 0x2dbc1b4858f09be) (w 0x1db42a283a7107a 0x18825c8c83f1072 0x14ec3588329064e 0x2df45c3834108e6))))) (q (q (q (q (w 0x244c34785db0bb2 0x7e410b865f0c12 0xa3441f88390eda 0x7d45a94b7d80ba) (w 0xd9c1fc80f901fa 0x2adc27e84f906d6 0x1b5c38683990736 0x3f61c0805d0d5a)) (q (w 0x210c07e866714dd 0x161c2c785cd10a6 0x20f4424805d16fa 0x2e44423851d0a22) (w 0xa3441f88390eda 0x176c4e48ad296fb 0x24b6496857c970f 0x2a1e5438b7d1089))) (q (q (w 0x1ffc5bec30b1035 0x177a5f0cbdb1723 0x15145f088f50ea2 0x211c28b8849098a) (w 0xe9c4224be18a3a 0xe725f0cbe108f6 0xda42c784df167e 0xfd402e8545176a)) (q (w 0x1f0c186881a976b 0x1e8c5f2c63717c7 0xc343e14be7907a 0x2a0c06d8be297d3) (w 0x2dbe2a28b6f0b1e 0x206c1858b650ffd 0x214c421805d1672 0x2df43ff854d108a)))) (q (q (q (w 0x2dbc42385111092 0x2f9c42288531086 0x2a1c41b8be1107a 0x24d42ef4a878f46) (w 0x172c2e686b89673 0xa9c2f94b658bae 0x15245484b6f854a 0x2e9a5bec1c70506)) (q (w 0x32c0864ba78a82 0x2f86329867a8197 0x2bee5698a1b15f5 0x22bc22286fd111d) (w 0x1b14376847d01fe 0x1b2c307817b0232 0x2bee23e80db15f6 0x22fc28e8637111d))) (q (q (w 0x2bec45f4be395f6 0x22e45f187f90a3e 0x3fc21d88ae95f7 0x1b2c307811901ea) (w 0x1464447838d1436 0xe0a5f1c7950a46 0x5dc07f80fb0c52 0x183c1c784fd0232)) (q (w 0x16b436086cb1212 0x250421b462983f2 0x2b4c2048599115e 0x16b40fc86291656) (w 0x223c28b88c5098a 0x1e4c5f187f91676 0x5ec23e8afb113e 0x1fe24a0c0db1172))))))) (q (q (q (q (q (q (w 0x147428f888f0c6e 0x18de45c8941117e 0x250631d8aad0231 0x13f427c81f514f9) (w 0x29f616b8a6683eb 0x2ab626f81c116d9 0x199c4bf8b8f0422 0x1aca57dc70d0e12)) (q (w 0x159c1c18b3b8d3e 0x11d457d84fb09fa 0x18a42148977090e 0x131406d85ad03f2) (w 0x21ec4328179051a 0x18a644f887d0f26 0x233443dca9d068d 0x242434684fb0aca))) (q (q (w 0x13144f2865d0cc2 0x279614681f90b5a 0x1c7c35f83fd0afd 0x15ac07b89090bfe) (w 0x2c0c0bb8119071e 0x2dbc1948620953b 0x15c4fb82cd059e 0x2424304838f042e)) (q (w 0x16b431986391206 0x137454e828d03f2 0x5e414689e50382 0x36c44f887d0f26) (w 0xdbc1b884c5094e 0x137622583910c52 0x21fa314ca7d1065 0x13dc293844b09ba)))) (q (q (q (w 0x137626b820d0c6e 0x25dc4328629115d 0x36c31d860b178a 0x16540e48aac90ff) (w 0x10a42128a2108ea 0x2a924f2c36901b6 0x18a44578a2180ba 0x1b2c3078bc510ca)) (q (w 0xda443f870313ca 0x13744628517111e 0x36c44f887d0f26 0x262c0fa44dd8c6e) (w 0x223c06d8a2083eb 0x22bc26e88bf0a3a 0x279607f8ab690ff 0xe0443f86330d9a))) (q (q (w 0x18dc31488af0b56 0x14744478511118a 0x29ba314c4dd117e 0x23143148865051a) (w 0x1474447805d0a22 0x18a633284dd117e 0xdac07c898b01f9 0x25dc5a88ab708ea)) (q (w 0x16ac205838115a6 0x18cc366860f01b6 0x10ea07cc63511e2 0x11ac58e40fd8882) (w 0x21fe1c08ad30736 0x3d443f80fd115d 0x36c507811b02d2 0x18ec355860b00ba))))) (q (q (q (q (w 0x2314447838d0c52 0x137445f85110a3a 0x137a26ec6370f2a 0x15d41cb46299302) (w 0x242432884f910ff 0x2a0c4bb86c10d8e 0xda426285ab0702 0x17a40b3810a9303)) (q (w 0x110421a843b082e 0x260445788cd1317 0x223c462838d117e 0x1fe429185190a3e) (w 0x1e5406d863709ba 0x2f0c38844dd821e 0x24542ec463794be 0x2886143854d068a))) (q (q (w 0xd0a53ec6a90d1d 0x1d3a54ec32902ea 0x13442854aa58c9e 0x21042ac8a12955b) (w 0x33e067846895f7 0x11a64848bdf0bc9 0x1612581c28d1621 0x2832394c4b50e52)) (q (w 0x147c2e04b1d85ba 0xd1a5f1c2db17bf 0x1702482c9f1120a 0x5ec08c4be785ba) (w 0x2fb61c789f697d7 0x2fbe4228bd51085 0x11f41fa81810e51 0x113c5e287a28e53)))) (q (q (q (w 0x14642e1883d0fc6 0x292441e4bf18a2e 0x212426284e306d2 0x1b1c30788f517e2) (w 0x102c46d4bf18d96 0x2fc406d842497e7 0x2fc653388430816 0x1b2c30780ff0231)) (q (w 0x1f0c06d817912ee 0x4625fac369161e 0x112c2df4bf7924a 0x124c2468a1297f3) (w 0x20f2420c8410bc6 0x2c42509c517145e 0x1f8a517c7050cce 0x21225fdc81b05b6))) (q (q (w 0x36c0bc8a911426 0x1f0c3d181c704fe 0xb6c18d8b1d0fc6 0x14dc41b87ff1036) (w 0x284e53d88471082 0x1e8c07cc0f91789 0x206c18d8b1d0f86 0x210c3b68839107e)) (q (w 0xe3441e87e31246 0x144428e851f1092 0x1dbc2de8a1315f6 0x1e8a2dec841106e) (w 0xfbc08984b9089e 0x1aac21883970732 0x137c37d87030d9a 0x102c26283691506)))))) (q (q (q (q (q (w 0x1f0a491c3810b56 0x20e441f80f9161e 0x28343d140f98eda 0x211c28f87e301f2) (w 0x20dc524883d1246 0x16f453388430a6e 0x2fc207cc8410bc2 0xc643e187ff038e)) (q (w 0xda43d1881b161e 0x20f442387e3089e 0x145c28885190b86 0x16f441b80f91092) (w 0x16f64c4842081f3 0x248c1b4846b09be 0x2bba2f0c4c50816 0x9c42b8484184fe))) (q (q (w 0x213c491c5e90bca 0x206a509c4f7141b 0x9bc2b987c9121a 0xe2c26885070a16) (w 0x21242df876f0896 0x9be07c8bd51426 0x20dc1378bf5108d 0x113c3d18bd51086)) (q (w 0x3e42df844b107a 0x9be2888bd481f3 0x3e22b9c2d71035 0x23c436740f9920e) (w 0x292617085c09427 0x46a53dca3b1035 0x15c233ac2cd0cea 0x2bbe2f485e50662)))) (q (q (q (w 0x206a57dc4f70a4d 0x1c1c27c4b0f90da 0x2fc60c383468e0f 0x16fa5fac8f30691) (w 0x24945124bfd88a2 0x1e8c07f80db1656 0x1d1c421840b17fa 0x2ff62a4857c944b)) (q (w 0x212441e85171449 0x1f0c2a48b7d0e52 0x206c18c831b0ffe 0x20dc14680f9108a) (w 0x2d0c3d14a25920e 0x14743a38be71086 0x1bf441e4b43908a 0x1a4447886f11686))) (q (q (w 0x11f40c083490d16 0x3e4422831b0f86 0x211c4838837051a 0xfd42c140f9944a) (w 0x3e607c881a920f 0x2fea506ca971419 0x3e43f18a0d01f2 0x283601c837a81f3)) (q (w 0x28962cc858b0789 0x1a8a272c59509c9 0x2d0e1cb84f91212 0x10825f3c40b0859) (w 0x3240864bfb925e 0x186403f4bff8252 0x28342764c018c1a 0x2fd65fa86f4941b))))) (q (q (q (q (w 0xdea601c3f50965 0x134c27884ef0ab2 0x9c0fa87e2980b 0x108428f80c106ce) (w 0x2adc55588db14f2 0x1a94366890911e2 0x1db441c883f0d46 0x102c41e83810b56)) (q (w 0x7d607c884d08f6 0xea61d4836509bd 0x20f428e844b108e 0xdfc02783ef0726) (w 0x195454e860c980f 0x9f43aa81cd11e6 0x2ce42ef828d0522 0x195618b87c28c1b))) (q (q (w 0x10b24aec2dd12b9 0xe041cd46078c0e 0x257e222895e9813 0xe72605c54514c5) (w 0x102453c4bc19782 0x153418587fe981b 0x87a607c0f9109a 0x87a01cc02f0072)) (q (w 0x176a016c02d006a 0x27fc08e40359262 0x11ec54549318686 0x172c2ec4a8b8816) (w 0x9f4397893f1823 0x304629d8c109827 0x146441e85e11091 0x110442245e18a46)))) (q (q (q (w 0x25dc214884308f6 0x175a60ac0f9109a 0x1d3c60bc4df0b1e 0x236c36386c511ea) (w 0xe442a284d708f6 0x29842ef48db86d2 0x2fce23d8bf294c3 0x137a60cc28314c1)) (q (w 0x262460a4c1b8b1e 0xfd43898396983b 0x19442188aab0202 0x1b0436386cd1212) (w 0x16bc3b68839107e 0x1c4e20588450702 0x2aae250849d127d 0x2aac303c6070959))) (q (q (w 0xfd44fa856b00b6 0x13f427f84cb0702 0x20e441f86510ca6 0xe040fc85af0eda) (w 0x5a40904c1f908a 0xfd44fa8945009e 0x10c407a85c103ea 0xd9c60f86d30dde)) (q (w 0x1c4c53c80d10842 0xe442d7838108f6 0x211420580f9109a 0x1b420fac5c3089e) (w 0x14442e446d186d2 0x2c0dc87e88e27 0x1444268850b17b2 0x211420588da93eb)))))))) (q (q (q (q (q (q (q (w 0x211c07c884d089e 0x7d442489f50b86 0xe443b7842b0716 0x151427341f5841a) (w 0x7d450a8842983f 0xc9c0c4893e83eb 0x30861a08349153a 0x8420fac1f50f45)) (q (w 0x1082611c1f9051a 0x23cc6104c2591e2 0x1cac237847f0b96 0x298e2c28a6114c6) (w 0x1e8c0fa82dd1035 0x309e2e685da83eb 0x2112614c2e517bd 0x1124227884317e6))) (q (q (w 0x28a25f9c0f9109a 0x171c28c88490a8a 0x2134614884717e6 0x23c4172839101f2) (w 0x7d43f187a312fe 0x14642e34c2b8d16 0x170c6148bf2985b 0x134c1054bf385ca)) (q (w 0x147c5d44c2f89a2 0x1ffa5d4c0f9109a 0xd0c14381810caa 0x1b145f946558682) (w 0x1702618c3910e9e 0x2ea45314c3385ca 0x20e441f833d1866 0xfd407c884d0eda)))) (q (q (q (w 0x11fe23f8c1294c7 0x2ea42ec85df0b9a 0x298c1a482911866 0x20e441f8a9d0caa) (w 0x3e44268c310eda 0x211c4c48a288cab 0x146428f8bf31092 0x195441b85c1181e)) (q (w 0xb941c88b1d108a 0x177c2ca8a548cab 0xda423d88db14ab 0x2cfc1cb4a638a8a) (w 0x195440d4b3f89be 0x1e8c0fa87e31856 0x195622889c483eb 0x20f25f9c46f0bbd))) (q (q (w 0x206c16e81f5148e 0x278442241f58f46 0x85c27e8585180e 0x182447a86530d52) (w 0xa340fc85ad03ea 0x131407c884d0a8a 0x210a4f0c51d108e 0x211407f846b10a6)) (q (w 0x2fc416785d702d2 0x1a3c33d8751068e 0x7e42d681f513c2 0x14744238545051a) (w 0x1612607c0f9109a 0x211410b84fd180e 0x25fc30486530d52 0x241433b867b030e))))) (q (q (q (q (w 0x7d4607859313e2 0x151414681f90b5a 0x211c26280f9109a 0xf0c49f49058a3a) (w 0x16142e585cd00ae 0x1aa44f0821709be 0x20e441f860911ea 0xa340fc81f50eda)) (q (w 0x131407c884d0a8a 0xca4193851d108e 0xe0c54a49e1920a 0x17cc02b869d042e) (w 0x16b407b80ff13ee 0x164c2ec4a9583f2 0x1d4454a82cd180f 0x241419389e10cf6))) (q (q (w 0x131454881c90382 0xe4428e88470a8a 0x21343b68839107e 0x7e42d681f501f2) (w 0xc7c1a04905851a 0x16b427d85650bd6 0x242442786610d1a 0x20f402e82170cba)) (q (w 0x7d414681f9120a 0x241c07e884493c3 0x3fc42185eb0aca 0x27c4166831f01ea) (w 0x1c8c42789e10b2e 0x85c32e86611206 0x241441e838d00ba 0x13dc0fa876f051a)))) (q (q (q (w 0xd0207ec1f90b5a 0x241614686610d1a 0x4742358169150d 0x7d402e810f179e) (w 0x278607c884d0a8a 0x2782543c0d311ed 0x1aa42c283f910e6 0x1a3c478897f0c7a)) (q (w 0x2ddc107868b0d1a 0x20e441f8905042e 0x7d428b883d00ba 0x213428888470a8a) (w 0x3f4424828d01f2 0x199c5c9811c920b 0x2c5c1ce49e18c1e 0x11cc49f4a918b0a))) (q (q (w 0x1b2c3828bcf162a 0x35408d4a9586d2 0x6b45bb82c30be6 0x2a543078667042e) (w 0x2a441f883f90c42 0x2414193832906d2 0x211c02e8545051a 0x212428b8511107a)) (q (w 0x1db441c883f01fa 0x3f60fa80f9109a 0xfc606a80dd0be5 0xb0c31089058236) (w 0x278410b81ad0306 0xca4193860f0cce 0x116c2448134952b 0x31e20780c70846)))))) (q (q (q (q (q (w 0x211c1cc837f0f91 0x31c2f981c90556 0x18cc31c86091606 0xb0442483f10236) (w 0x21340fc81f30586 0xca41c8820d01f2 0x2a5436586ad109e 0x20e43b681f500ba)) (q (w 0x210a063c63f107e 0x3d41bf84090872 0xe642128c1512ee 0x7d406e836b0236) (w 0xaae5ea8844826b 0x283c07f818717dd 0x2e4e0fa805d0236 0x4444218b090555))) (q (q (w 0x2fba155c1f501fe 0x47416681870b5e 0x4d45b78b930556 0x197433289030c76) (w 0x1ab407e80c7042e 0x17454a86f50d96 0x20fc41c876d03ea 0x18841fc8ade818f)) (q (w 0x213c54a872b018e 0x20fc18f83270652 0x7d402e876d1072 0x85c4a382ce818f) (w 0xaae2a28628826b 0x211c261856506d2 0x21243e4850b0a1a 0x3fc09a81ef03f2)))) (q (q (q (w 0x1104421838b0b5e 0x3e4426876f0b7e 0x7d402e8391041a 0x31c5968845109e) (w 0x2ada063c1f501fa 0x18a62d680ff0702 0x31a332c5990861 0x2dbc31040c7851a)) (q (w 0x2d641a38b7702e2 0x15f439588f30cce 0x15944238545051a 0x2124285850d09a2) (w 0xb3c0f781f903ee 0x1db441c883f14be 0x16bc07e80f9109a 0x21123e4c1f501fe))) (q (q (w 0x240c3448bf90c4e 0x20f407e81f50f92 0x11ec2584627818e 0x210a4a3c1870f93) (w 0x3f43138a958e8e 0x210a313c0c7107a 0x1a44478894115a6 0x61c23d8bf10d16)) (q (w 0x30340fa80f9109a 0x1a2c47880f9109a 0x29ba4a0c1f517e2 0xe241d88849009e) (w 0x235c210884306ca 0xfbc4a080dd144a 0x19843788bbd128a 0x1a4448186cd11e2))))) (q (q (q (q (w 0x2fc4344868b0d1a 0x20e441f818708f6 0x3f40fa80f9109a 0x189c1bf80c7107a) (w 0x102c46b4941851a 0x1a2422286cd1086 0x2fe44228bf11282 0x20f407e81f5051a)) (q (w 0x189e313837f018e 0xfc40288a2d14f1 0x25062cc82a516de 0x1ac45b4845d0841) (w 0xfcc5b285450a76 0x18843008699051a 0x182433b891311e2 0x1bc425a89470cf6))) (q (q (w 0x2ef40c3847b0cfa 0x20e441f867d0de2 0xc9c07c884d0eda 0x189c5fc88450652) (w 0x7d407e80c7107a 0x2ef44f086f48a77 0x3e4426828b00ae 0x189c5fc8845030e)) (q (w 0x7d407e80c7107a 0x3742a2837293c3 0x11745a28b650842 0x251c25a84a307e6) (w 0x18f447889130dda 0x1b9c23d81870c6a 0x31c54a883c88bb 0x284c5694a2d81fa)))) (q (q (q (w 0x7cc1c283f1156e 0x28b407f82cd03f2 0x18844a0853b08f6 0x20f45fc8845030e) (w 0x21340fa80fd018e 0x1804350883901f2 0x189c194832713c2 0x251229dc76d107e)) (q (w 0xeb41f7836517f6 0x117408e804f075e 0x210c42484450712 0x162c2d785ad058a) (w 0x188430086990a76 0x20e441f847b13c2 0xc9c07c884d0eda 0x2fe442281870652))) (q (q (w 0x3f4063883d0c4e 0xac441d40c783ea 0x165c27e40fd855e 0x1b4c33f8653059a) (w 0x13f2162c5ad0dae 0x16642ca82cd17c2 0xb161c082c50862 0x20da22ec5ad01fe)) (q (w 0x211229dc0c7161e 0x20dc29d844117ca 0x20f422e8843018e 0x2fa2313c1f503f2) (w 0x19dc47886539656 0x1114421881b0816 0x14ec313844b108a 0x1b4e063883703ea))))))) (q (q (q (q (q (w 0x213c2f58565123d 0xc7c32986c11212 0x3fc40d86d3059e 0x111442288430816) (w 0x7e4313853b0896 0x31c41b81f50b5a 0x21b428b84548a77 0x14ec424810f0b82)) (q (w 0x31c41b881b05ae 0x1762313c1f50856 0x36c5f446539226 0x1741b48bd30da7) (w 0x2ec49b883d108e 0x21240fa80ff0c4e 0x206c16b85990a76 0x20f205dc0c7106e))) (q (q (w 0x24dc3ab884711b6 0x299c42280f9109a 0x166416b80bb1086 0x31c41b853b1092) (w 0x2ed442340bb9036 0x7d407c884d0a22 0x1704313c53b1092 0x299c422816b107a)) (q (w 0x15cc421853b1092 0x23e20b5c0c7106e 0x20da2b9c1f703e6 0x20f246dc0c714f6) (w 0x14ec42485170c4e 0x3640c6462791b6 0x4740fb81f30bea 0x18e42fac2cd0236)))) (q (q (q (w 0xda41ce46398cf6 0x20fc31c865111f3 0x16bc05d876d1072 0x7d40b5805d01fe) (w 0x14444238517107a 0x189c29d884911b6 0xda45484639818e 0x145c41e81f500ba)) (q (w 0x236c28888470a8a 0x3e4426853b1092 0x4740aa8a5e8ca3 0x247e07f860f0cfe) (w 0x18e448f86ad11f1 0x17405d8651051e 0x145c41e81f502d6 0x212446d8511108e))) (q (q (w 0xda441e428f8a76 0x236c28888470a2e 0x2e4231cc53b1092 0x151431c84e7038e) (w 0x212446d8511108e 0x20dc07c884d0a76 0x101231cc705018e 0x1ab635886518dbe)) (q (w 0x183c33f891f0be9 0x20fc14783f90c72 0x2ec063876d1072 0x20f402e80ff0b5e) (w 0x14ec42488db0a2e 0x2ee31381f502d6 0x2122063c2e10b8d 0x1cba0b5c629152e))))) (q (q (q (q (w 0x14ee148828f8a96 0x7bc23d89c70599 0x2374225821d108a 0x16bc07c884d0a46) (w 0x1f8c16d81f501fe 0x5ac41e45f58176 0x206c16d81db0bea 0x18d448186cd1226)) (q (w 0x1f8c19e811d0c66 0x7d407f82730176 0x211a0b5c2870ffe 0x243428f8ba90bc2) (w 0x24c22fac0bb0fc6 0x206c18b87c302f2 0x3fc14387ff02d6 0x1b4c0fa416b83ea))) (q (q (w 0x2b4c2448be88c4f 0x2f4431380f9109a 0x5ac41b881b0c4e 0x2fa20b5c1f501fe) (w 0x211a31cc1f502f6 0x18d44788a1b17be 0x211423d8639023e 0x20f407c884d14ce)) (q (w 0x2ec3f182db12be 0x18e60fa816b1086 0x23c423d899714f1 0x299c42246d39226) (w 0x3e442686d30e5f 0x236e05d87e305b6 0x18d408f81870e5d 0xb6c31c883711b6)))) (w 0x5ac42180bb0fc6 0x63983ea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8117405154332609020028),(2,14942159955973048942596),(6,119860593524869),(10,119860593524883),(11,119860593524899),(12,1008895386771816544),(16,1333091880732508165),(21,130868728892618215167950853),(22,8560118005452541960325),(26,194072191909980),(28,8560176560494236450949),(42,15384913344988327419909),(47,9740061028098951421956),(48,9740205143287027277828),(49,9740205152083120300036),(53,70126147051758942621581445),(57,900803498022609028),(58,900812294115631236),(59,564532698138107373520033136656),(70,14942214005766452543494),(87,1396180759630569497),(91,1076457628526428294),(93,136901680381993),(99,1121523865061171369),(101,117659757953175),(103,990912328639078547),(115,6678451024144356253720),(119,1441205211435089949),(124,139104932544570),(126,837769048506794042),(133,86871620378770),(134,117658348609682),(149,13208400240362853777478),(154,35665599291092025290702856),(169,1585320401322631191),(171,94905178124557991190716439),(178,990912328639176863),(181,9187316266070696140808),(187,10330361344806667583505),(198,1947304459941199242945950717706246),(202,88521357598816),(214,1333091880732483592),(216,11437512811483008221231),(219,124825206662251983023669283),(223,1333091881000968227),(248,138551418126364),(250,136901680381976),(256,10847144907794660253730),(260,95668787273890),(261,126455515504802),(263,175926223028265),(272,8560118009301033877543),(279,193520556695584),(281,973123633484091252228661723156),(282,17614096474918247351157474233877225490),(288,6085460710890110692861538700902412),(300,801729803912790148),(305,102266461061291),(307,3121463),(311,1121523316178034903),(314,402907283746100504507686421772908233818116),(320,421999318507089066469463930456059356192793),(327,20771398439638892106312108963507863558),(330,7600927850414539522182),(341,4612181469918313087024),(349,118790096313830843238334500),(354,4353895519990728409110),(374,1657368646559064103),(430,887298196832829572),(431,1049456374277546118),(432,950348591616016516),(433,1022406185653944452),(441,11953940561512800755716),(445,112163609419908),(446,70126110225834137407783044),(449,179226167279687),(450,179227241021511),(451,179227241136199),(453,117661167575174),(454,126457260597382),(455,196819494387759),(467,1049462423001047200),(468,7221072671868525058069826462589026),(477,14942340130748496445506),(479,986377388634980484),(480,89070240825423),(482,51509978354137316664296981290180280324),(489,1121506820281933977),(500,114912656949392),(501,900808995714924616),(504,14499438098204489588742),(507,9297974263098257735804),(510,12396644407632368042000),(514,1576312652513886238),(515,574471886044213639015920894084),(526,1603336998251429909),(558,463918595274227737),(561,1144051206966386752),(562,124834135210669771061436436),(564,15238159087667168165958),(568,12986944727088997072925),(575,4237311745023054801961546283528905666748088326),(576,1585320400316006429),(589,1135028616763637789),(593,1576312102422495262),(594,1648378493627318318),(597,3448953),(614,13208400238161615437859),(615,544971293200818208),(620,1819515279467397166),(622,9298280537558255640601),(626,13134568224771864559652),(640,10920688689159931633669),(660,139100367978524),(664,175926223003696),(666,126941712560545388294848554),(669,2535571098588731946571302363709446),(694,8449514108801221181593),(696,16040902830),(697,1582191369562944595469756170027012),(717,15938536383717355175986),(734,196269000245316),(752,5050896939376513226056997024751674),(759,1540297599323136022),(760,14352044320389790793794),(761,14499438098204019703812),(762,9187491960890243866682),(763,1825580282690812405835944039596036),(764,14794586003383372529668),(765,14794766178158820032578),(766,12101501001654193168409),(767,15089733908562725355524),(768,15089787958356128956422),(769,14610172612439680614406),(770,544991085148274708),(771,292183169190877664491053121606),(772,3481897),(773,3514709),(774,1393943593009429415476132279076787845859426308),(775,3547417),(776,193140408490553001469529890820),(778,3252489),(779,3350793),(781,3219725),(782,3350797),(783,129660319644891343849947155),(784,14462598659850004201478),(785,24696709168),(786,14794640053176776130566),(787,9187347845702167773205),(788,1540287703248609305),(789,129661795582611912733114394),(790,124826092376219787239112746),(791,126035018231859363464044579),(795,423386197889794073),(796,75262495274989507758424072),(797,3514649),(798,3449113),(799,3219739),(800,563016481794433083),(802,3350811),(803,3416349),(804,3547421),(805,10662569380665836568582),(807,15532708014095745040434),(808,1765463836863447070),(809,229256563998828),(810,136902688120985),(812,3350821),(813,3252519),(816,3449129),(817,3088681),(818,12618104419006816870422),(819,3547433),(820,3219755),(821,186923150901267),(823,3416365),(824,37783433354926297895436300),(825,3547437),(826,35665156524189462820978696),(828,1445712109395918889),(831,3547447),(832,3383611),(833,3416379),(835,774708206148550700),(841,21542936694),(842,1463722111738232862),(844,3219781),(845,3252549),(847,3252551),(851,3449161),(852,3481969),(853,3514697),(854,262472306053458110236139733022),(855,3121467),(856,14499618272979467206722),(857,14610298737421724516418),(858,1062976521022021796),(859,3514711),(860,15053020595190753755202),(861,124259512541362),(865,207266331197508),(866,3449173),(868,187475122028636),(870,3383639),(872,292184378116674758373177630790),(873,229256563793940),(874,3187055),(876,756693807639068712),(877,139648849559684),(878,729668911339962396),(882,98966919331972),(888,3514721),(889,864780198695960640),(891,1116981777828708472),(892,2150187987981889525463080228667396),(894,1585320401322975264),(895,3449189),(896,1715930838434856996),(899,13614228611633731354694),(901,729666712316706840),(903,1134996176338190460),(904,188022797295641),(905,1121523316177961144),(908,1026913082406707240),(914,124826092412248034099478578),(915,12949965645805820968966),(916,3984933609221654970397),(918,15237560108916392214578),(920,554626153516774707917492453380),(921,1657384041869484077),(922,118761685827607),(925,208915598639149),(926,10920927381589718278152),(930,1603338098971090985),(931,136904768676041),(933,1715924790516776992),(934,12986944727637813633053),(939,136904701567177),(943,2695465),(955,14631403655),(959,972895730300870809),(963,119860459208768),(980,981897982156046380),(986,1603336997580415012),(996,1585335794821480480),(1012,8560320698774136848516),(1026,9187519006128783786116),(1033,14631403700),(1040,139103254880352),(1043,1139541013222342836),(1053,837758600931737658),(1056,3984960646212581957673),(1065,1121520017039089824),(1068,17113669695),(1077,1657384041869320233),(1078,136903694753973),(1081,193138594917351632440735694852),(1083,1333090231465041928),(1085,11807064755925338685472),(1087,12101564071840387219524),(1089,911234489611508778457467584558),(1100,1612414575914721359),(1104,138553096503420),(1121,90673421170501635002310673),(1127,175926223028269),(1128,175926223003693),(1129,12618969115633971109919),(1130,1121523864054538393),(1131,1540278906820018201),(1132,1531279404817858633),(1135,8301962670360853979270),(1136,3088741),(1137,3121529),(1138,25569468534),(1139,563017031751745644),(1140,208915598770235),(1141,2150158270771006118228631549427716),(1142,105565935583377),(1143,1139540463332368590),(1144,3416405),(1145,3547457),(1146,3481957),(1147,14647012050793696116740),(1148,1477236208484032520),(1149,25942680003081725013854013281011702741382419578886),(1150,1337604827618082848),(1151,3088705),(1152,545000430460452896),(1153,3383607),(1154,973105498120805273975304290310),(1155,1657385142522028080),(1156,3383655),(1157,13171506750016075644966),(1158,136904768397481),(1159,4464643543924417740829),(1160,3088695),(1161,3416445),(1162,3121473),(1163,4612235510912603635737),(1164,9187455939787927240776),(1165,4464643526332030255136),(1166,12987070831177568092189),(1168,208915598884893),(1169,2089190),(1170,2793753),(1171,1071983720276500646),(1172,3449209),(1173,1585320401457127453),(1174,209464347951152),(1175,2892117),(1176,2398355970353002627080),(1177,2892097),(1178,209461327560736),(1179,136904701681848),(1180,2089023),(1181,125908175700131),(1182,138554371711148),(1183,2150158270771006118235229424582662),(1185,35665710034611809529569302),(1186,1585335794821365792),(1187,12987070831177568362521),(1188,3800322045598559969312),(1189,1121522215793655977),(1190,136904701681880),(1191,1139516270988230684),(1192,9187491964736656031880),(1193,977391630326628438),(1194,833265447134494760),(1195,833265447134036008),(1196,1121522214787023001),(1197,101716168220792),(1198,1121523864054440089),(1199,1121514518205628585),(1200,101716168220736),(1201,8412530542063915925548),(1202,545000432272597060),(1203,27918278774),(1204,23958855798),(1205,545000431601352724),(1206,1121506820483260569),(1207,1531277204183556116),(1208,139100368142364),(1209,208915598770205),(1210,1715924790516719648),(1211,186922815750164),(1212,544988887400390688),(1213,17114341563),(1214,4464643543924618797076),(1215,3416421),(1216,463926292795432980),(1217,30528955942419845527969828),(1218,66524815949856),(1219,13873554891424628776996),(1220,2924885),(1221,9408960997608574730392),(1222,574469467638996418572978274436),(1223,25233924199),(1224,574473397570418527482049511557),(1225,1607853794636169308),(1226,1121523865665216696),(1228,208915598639163),(1229,208915598368797),(1230,545000430460338208),(1231,8523368657784919367830),(1232,1441187618846277664),(1233,136904701575369),(1234,16980222149),(1235,16979435613),(1236,8560329707622390669481),(1237,9335097462319832473764),(1238,1062977070912282820),(1239,3080313),(1240,1711436584656273453),(1241,136902687924377),(1242,981897982155915292),(1243,9408767324131020636294),(1244,136902688022697),(1245,1414197357566189594),(1246,196270073970736),(1247,1062977070777532579),(1248,136902688047273),(1249,1040449725517078678),(1250,136903694753945),(1251,208915598639155),(1252,3121493),(1253,4612100385331193708576),(1254,1477220814650114065),(1255,1540295950055694358),(1256,1657384043010195473),(1257,1657384043010334737),(1258,1603340847884836900),(1259,1556660),(1260,68727597391901),(1261,75264081708551676410003589),(1262,68727597735995),(1263,563017031751745637),(1265,563017031013466192),(1266,1540295949585793049),(1267,14021128846213328445476),(1268,170432221560839),(1269,4612235516959917588528),(1270,563009331411771440),(1271,68723839295533),(1272,1396172513494843433),(1273,1040457422434017446),(1274,9187519006128784064680),(1275,193138595101796555179694358532),(1276,1121523316177952921),(1277,1603349094557589540),(1278,114861087508179586625798180),(1279,2629913),(1280,8560320698774203957381),(1281,1441187618846138393),(1282,544953148775776276),(1283,1396180759630700585),(1284,8707903660214080315556),(1285,139653412757623),(1286,71335183677961895713243301),(1287,10330505466592283009044),(1288,136904567357641),(1290,136903627571353),(1291,136903627645081),(1292,175926222888992),(1293,1531279404817784852),(1294,1531279404482240532),(1295,13135613059884407619604),(1296,4612235493320216125472),(1297,12544240887016072650772),(1298,6287752498755027936497998284062724),(1299,1603340847750389796),(1300,1603340847884836937),(1301,2924841),(1303,13171304057792448725017),(1304,22817562644),(1305,3800322045598761295880),(1306,1445708812874547232),(1307,10330613570576129957913),(1308,66526628208660),(1309,136904768495797),(1310,207262304419888),(1311,1697916440059617316),(1312,544988885588246557),(1313,35666521704868450111037465),(1314,500913590632868978151307623575490077523974),(1315,136902688047257),(1316,136904768495785),(1317,13208400242012121243718),(1318,544988885588221981),(1319,66524815925280),(1320,208915598884965),(1321,12986944727638283100185),(1322,4612172462718655815748),(1323,4612235516962333802564),(1324,1603350193599430724),(1325,9187509997279993208996),(1326,9372067513856114532461),(1327,1396163717401821209),(1328,563009333223882800),(1329,6862751800905221873722),(1330,1896074823529676868),(1331,136904298913976),(1332,563017029805293588),(1333,4612235516961729691668),(1334,1031448570488528965),(1335,1333122117772058632),(1336,1612345298226036777),(1337,186925231865876),(1338,1445703313302896665),(1339,3210026235240055570457),(1340,1531292599292936212),(1342,3023169),(1343,12752093228),(1344,574474001664461016664517189785),(1345,3984951637365536399380),(1346,4612172462718655553572),(1347,982944339723124794798035222532),(1348,1711507508860788844),(1349,563017030140878868),(1350,3407993),(1351,3121273),(1352,3984857048028190998536),(1353,1711436584387567645),(1355,136904701313193),(1356,17047404663),(1357,17047535735),(1358,175928370536479),(1359,3088753),(1360,25233924183),(1361,70125113957525223174881433),(1362,14056968488198980911154),(1363,208915598770273),(1364,207266331271265),(1365,17614238573116594006839822204813836294),(1366,1044962122512515238),(1367,837765198806908986),(1368,563017031751745628),(1369,1657384043010400304),(1370,207266331328604),(1371,1540295949585793046),(1372,139099831992344),(1373,68727597793372),(1374,68727597662253),(1375,186925231865924),(1376,1711554783766872132),(1377,62870636635070971071570060),(1378,1697916439925129252),(1379,563016481794523228),(1380,563016481794392109),(1381,3088727),(1382,11438129874453697806377),(1383,995415928669397190),(1384,8560320698771720708229),(1385,186923151450132),(1386,972895731106128019),(1387,563016481794465884),(1388,1040450275608510665),(1389,1396198905532006438),(1390,8707903660214080610505),(1391,1657464863356223536),(1392,107606942186586263506944021),(1393,106115422715932),(1394,140203706032315),(1395,65289410679062857581273236),(1396,6789212555029442142343),(1397,4612235524110300315745),(1398,1585320401457340448),(1399,17114644673),(1400,8781695141208057897161),(1401,1711554783766872084),(1402,13208400242012121243686),(1403,11585951426612830773289),(1404,12751962140),(1405,1049464070926041191),(1406,1441187619047579689),(1407,9187451431792065970328),(1408,10920657160113913798661),(1409,10920801290145732263961),(1410,1396256078056275993),(1411,1139510223070298156),(1413,8781695141207386808521),(1414,1117012568181407864),(1416,10920801280799883427865),(1417,436889300391763993),(1418,1603340848153272388),(1419,3023177),(1420,252563344724350988826827685894),(1421,1477290084553793604),(1422,136904298635417),(1423,202326180470832),(1424,15053020599040051101762),(1425,1603336999258365988),(1426,1144041864204927174),(1427,1121526065091354788),(1428,124256760553619),(1429,1531277205123080217),(1430,3578997148810740047897),(1431,1008892082800304153),(1432,2089071),(1433,13134568224772871004201),(1434,139100301926428),(1435,1535786853340037156),(1436,4612172457769041264672),(1437,12064648055249806393410),(1438,1945610570938482724),(1439,32644723813294625893433412),(1440,8264956587270854148140),(1441,292187098531859823111512309828),(1442,186923487027220),(1443,1261090910939324436),(1444,195720251220004),(1445,1121522215726686392),(1446,136904567431369),(1447,1603340847750127651),(1448,186922480279572),(1449,151100326310065394000640701755082638671876),(1450,186923352809492),(1451,10330604558978157584404),(1453,1333156202632519718),(1454,12986944727638283100177),(1455,24696946767),(1456,1013430876867469472),(1457,105564659392553),(1459,10920675176161690656776),(1461,22817767491),(1462,462802131792665102541336481101433465257988),(1463,1769950940862922756),(1464,11437512782894900437014),(1465,1333156202632519688),(1466,123322977940647937864851476),(1468,1062975419295498403),(1469,193520556802127),(1470,56631627194409),(1471,106115019145244),(1472,1261061224058265608),(1473,1008905828776116252),(1474,1441187618107891729),(1475,563017029805334548),(1476,554629177676250378731163729936),(1477,186923151482948),(1478,1396172513494917161),(1479,1878056572702326789),(1482,3164318368661698062457567396986896),(1483,17614319712659435622169271163013873668),(1484,68727597793339),(1485,96725650673923516201844767),(1486,869294242274418747),(1487,8707894651363544965293),(1488,229256563753019),(1489,1333126515751460900),(1490,106114952036380),(1491,1603340297994346537),(1492,9187527989686457704506),(1493,563017031751745633),(1494,68727664762948),(1495,124259512262803),(1496,14610172621787475607558),(1497,1121524412400320584),(1498,4612140935320965554201),(1499,12987070831176628543513),(1500,4612122907727376916505),(1501,124826092412250233525387314),(1502,1585335794820915217),(1503,1116992225403764856),(1504,1535771458297954312),(1505,2810167),(1506,10330505479787026554905),(1507,10441334576763365851202),(1508,28683330126454147512456834814838538996538088325138),(1509,28683330126454147512456834814838538996538088325143),(1510,13135613063734913368132),(1513,3025572286608399564808),(1514,136904768757975),(1515,131402915176610),(1516,8560329705973257404578),(1517,13134644785966536302633),(1518,196271215165548),(1519,136904567095465),(1520,2941239),(1521,136904567070889),(1523,1540295950055694406),(1524,869296994811068444),(1525,10330613546385800347668),(1526,59485042142223985623039405525993390084),(1529,1711436585126076507),(1530,194068164771872),(1531,1535745066797285396),(1532,136904768757961),(1534,1657385142790258733),(1535,534854781291756143354450206856),(1536,1582216129874555527191914881269764),(1537,1585320401457192992),(1538,76473118411309773369925764),(1539,208915598770227),(1540,12101528030949210136584),(1541,563017030409257008),(1544,25502392427),(1545,517249968732870609721648218416341248507910),(1547,114861087508179586625798212),(1548,4612172457770047873065),(1549,1603349094557589572),(1550,107905816856537739483889684),(1551,1603350193599184932),(1552,53171270007002193323556708665327484934),(1553,1333122118912909348),(1554,229254349078596),(1555,208915598639195),(1556,136904566972569),(1558,1121523315305283753),(1559,125909316518055),(1561,136904768299161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ec3f182db14cd 0x147c53188468e5f 0x2ec3f180f9109a 0x2134531883c91b7) (w 0x2b4407e48dd81f2 0x78c11182bf0b3e 0x211446d88dd108e 0x20f431c80d10e5e)) (q (w 0x2ec3f182db12be 0x206c0b5884304e6 0x2124514883c81fb 0x1f8c28c8ba90a46) (w 0x1b34314416b8176 0x2a5c08d88490c66 0x20f407f881b0c4e 0x31c220844b1086))) (q (q (w 0x2ec3f182e103ea 0x257c46d883c818f 0x1f8c170881b121a 0x161231cc8450176) (w 0xe041fa839b162e 0x2ea42918849107a 0x170405d87e30a32 0x3f442286391086)) (q (w 0x18e605d87e305c2 0x211c4c585e11085 0x147c5d48523071a 0x213c31c80c70a32) (w 0x1f8c0fa810f0ede 0x1b8c25140c78176 0xf1c2e585cd0bf6 0x2e0425a8b390bb6)))) (q (q (q (w 0x1a2c489847b0f92 0x1a44378868d0c7a 0x20fc21581870692 0x21140fa80fd1072) (w 0x3e442680c7106e 0x210c07f811c8bc3 0xd24346863d0bc2 0x3f40fa8845030e)) (q (w 0x206a063c0c7106e 0x178606380fd8bea 0x16fc28c85230719 0x213c2fac4411316) (w 0x1dbc06385e11086 0x2ec3f181f5021e 0x17d407e8842818f 0x1f8c0fa810f0ede))) (q (q (w 0x61c1a440fd8176 0x18e607e88448bc3 0x1842397c1f50bc2 0x10841938329072a) (w 0x161c2c882cb014e 0x271c25a80dd0226 0x61c23d86d30bb6 0x244c37880fd108a)) (q (w 0x1a2c348890311e2 0x213441f872f0d12 0x31c05d81f501f2 0xb6c11082cc81fb) (w 0x177c40d85871752 0x3e4426847b0bb6 0x44c02780bb0fc6 0xa3a089c1f5018e))))) (q (q (q (q (w 0x8862ed85df0b9a 0xa3e2e585430bb1 0xca4110846f08fd 0x44e13981128443) (w 0x1bf407c847b1099 0x2a741a183270c22 0x1d543a988f30de2 0x29405d883f0226)) (q (w 0x7c0fa818701fa 0x8841a1401f818e 0x19dc48189130d12 0xd0c369868a8227) (w 0x3e442681f5030e 0x14c240808088ff 0x148c241883d029a 0x76c18b82230f86))) (q (q (w 0x206c16d82870ffe 0x1d4c30d86490de2 0xca411086210eaa 0x1f8c00f847f064e) (w 0x61c0898273009e 0x3f406380a503ea 0x1db407c884d0176 0x183200fc83f1072)) (q (w 0x211c41e8a8500a6 0x147c5d485230906 0x76c18b82230f86 0x206c16d82870ffe) (w 0x20fc0c3801f054a 0x7d407c884d0eda 0x31c02780bb0fc6 0x7e31c80fd04e6)))) (q (q (q (w 0x189c0b583691839 0x147c2918847107a 0x20dc40d886d121a 0x213c05d87e3003e) (w 0x2ee3a585de803f 0x27c40fc859709f5 0x3e660d85d8818f 0x3f605280a70b09)) (q (w 0x13444f98bd715e1 0x5ae1b484248227 0x58609481610249 0x7d60be82910691) (w 0x11fe2b783310bcd 0x16e2306c8e109c1 0x309a313c2110cc6 0x131c5cb447788ee))) (q (q (w 0x198e0f7821a8c73 0x165c306c60d0b71 0x165426f472f8b1a 0x29cc2eb474b884a) (w 0x1ddc15982588edf 0x1172159c015001a 0x5c159477783f2 0x9a413681ba8567)) (q (w 0x29e42c88baa84d3 0x9b62db873911e2 0x1f2644e85591619 0x287a3e7c7cf1369) (w 0x87a41fc8f112fe 0x2b4a424c21d0166 0x11ec2ed48db8912 0x27c413385da91bb)))))) (q (q (q (q (q (w 0x244c4cd42678546 0x25062a289d4923f 0x36c24486c90845 0x265e2e7801e8d93) (w 0x88a4dac1e50445 0x2f744a041dd83ba 0x120c05d49c78a8a 0x265c2ec49e182f6)) (q (w 0x23c44898ac0932f 0x120c0c080ba93e7 0x1c1e383857a8177 0x2f32509c5030bc9) (w 0x17743a786c50dfe 0x298e1fa89e0945b 0x1c0a53dc5710bc9 0x2f0450d4a958d6e))) (q (q (w 0x29aa560c36907ea 0x29ae205848901b6 0x14d62b3822d0a69 0x28b24cbc301132d) (w 0xdc1bd4ad186d2 0x18a454a84e29613 0x177a587c4c506d2 0x36c5114b179226)) (q (w 0x2d96125856296b3 0x19e14d80670445 0x87a5b4c3130ff9 0xe2a039c84900e6) (w 0x1344592438b809a 0x2dde2a688be9093 0x20ca556c5151559 0x15f25b4c54916d2)))) (q (q (q (w 0x1aa13cc54904f2 0x2a42c0406b8a42 0x43409340a98156 0x2e4e048806d1723) (w 0x99e2e7832104cd 0x1d25cbc0ff17d5 0x309435240758162 0x3b40f082be8163)) (q (w 0x2ea62e9872c8d4b 0x2f0611182650415 0x166a4edc06913b6 0x2caa2cdca5f0cfe) (w 0xe0c0954925924a 0x103c2ff86a10d72 0x7c425412b881a 0xe36026838c9097))) (q (q (w 0x2c321afc04d06bd 0x202c3d4489d913a 0x39e07580e68f53 0x2b72405cb7f1749) (w 0x17345d64add89a2 0x44e2898112961b 0x2e52035c06b1321 0x2c60249918f9a)) (q (w 0x11962e98464972b 0x2892063c5ad018d 0x10c2b9435986b2 0x28961f28aaa8ae7) (w 0x2912555c3e716a5 0xa446094a458c46 0x25962d3896496a7 0x15c24c1c1c71305))))) (q (q (q (q (w 0x10c5224ba58126 0xb7c0368120948b 0x2f3e2ce84ec975b 0x289a47ec8fd042d) (w 0x1cf42a48a2b9456 0x79c3874bd1838e 0x192c0c54be583aa 0x13144b48b328c97)) (q (w 0x135423f820897d7 0x2e1a104c50d0a0e 0x105c56a447f8912 0x23c4489876e8a1b) (w 0x2b462a98ad095ab 0x6160c280570239 0x19c62a981c70ce1 0x1d2a5c3c47b0851))) (q (q (w 0xda44c14bef86d2 0x1bfc49489869307 0x16ec56a8738930f 0x19ae06a866a97e3) (w 0x825c7c0dd171d 0xf9c31085f3051a 0x30162c385d897f7 0xe2a606c2db152d)) (q (w 0x5a607c44908a2 0xa343f84c138aba 0x307614687e0982b 0x26ba51fca3f131d) (w 0x15144644c2591c2 0x6f42704c27917a 0x30c651e89ae9857 0x83c61ac8ff135d)))) (q (q (q (w 0x165c2c482c8986f 0x22bc1bf89e48b2f 0xb3c2c682c693cb 0x7241b88c1e858f) (w 0x163648182c6859f 0x2ce20adc15b0231 0x17944524c3988f6 0xfd44de43ed87da)) (q (w 0xa9c07b82cc914b 0x9dc1428620937b 0xa141104c3b8d62 0xe044858a288443) (w 0x2b142dc490b898a 0x7e41634ac586d2 0x30fe0c48600987b 0x3ba620c27f0bc1))) (q (q (w 0x29f42c14c438642 0x311e26481b6988b 0x10844e4c9c90bad 0x312e1b485451893) (w 0x23da626c54d0bb1 0x122c2ef4c4f8052 0x152c2ef4c518a96 0x31561c0842c98a7)) (q (w 0x2e6c2ed845b16a5 0x23cc48982f10682 0x195c0e64c578d02 0x17fc3504005800a) (w 0x195e1fd8b5c839b 0xd1a350c3650755 0x123444e4b5d988a 0x15245994c458926))))))) (q (q (q (q (q (q (w 0x14443f94c598b12 0x272453c4c5b8a32 0x317647a84de9393 0x216a62fc5af115d) (w 0x16b43eb4c618b5e 0x21862d6886098c7 0x26a46fc3ed11bd 0xfb4477409b87da)) (q (w 0x26de1f689b691df 0x5200bc3ed002d 0xfb4006401587da 0xace1f682b2801b) (w 0xa52609c3ed1825 0x16bc455429587da 0x31962d788a887db 0x1fba633c5af110d))) (q (q (w 0x16b41f64c698b5e 0x1fd62d687f487db 0x2312635c939067d 0xd2c2f44c6d8b5a) (w 0x224429187fa98df 0x2e965d2809a98e3 0x232a4e4c47b1391 0x2a3c2ed4c738b52)) (q (w 0x31d661a8342951f 0xe32505ca0b1195 0x236263bc5190a46 0xa3448348d98b16) (w 0x24b649685d898f3 0x2cfa63dc51717f1 0x161c46e4c7d87ea 0x31fe1b4880691bb)))) (q (q (q (w 0x3206193827d0681 0x4a4084806d0135 0x543854c838246 0x321e1ba84f0990b) (w 0x26aa644c3211095 0x2cc42c049ab83be 0x67c0c9809a8b03 0x13c06881208327)) (q (w 0x1c0638085d89917 0x2662646c54d14c1 0x11ec547499988f6 0x238c46e4a8f8b0e) (w 0x238e18f8c3691bb 0x321600680171909 0x1bda0abc1571795 0x21225e5c1d103c2))) (q (q (w 0x3b437b48498a22 0x2b8450d4c8f81ca 0x286e1b4897f11e2 0x1e02570c27f1481) (w 0x32460208045156e 0x180a58cc3e31631 0x1b92649c16d02fa 0x9fc1a440e981d2)) (q (w 0x5b40be86008dcb 0x11dc14786e50d72 0x325e051864a992b 0x17bc565cacb0b6d) (w 0x326e07682be9933 0x32760e881e10031 0x327e39c8545162d 0x2f6a650c5b31182))))) (q (q (q (q (w 0xbfc40b4bdb898a 0xc1e18387fc9947 0x2672652c0470249 0x76436c4ca7850e) (w 0x31fc40846d983d6 0x32a61b884e298ff 0x3176363858f18b9 0x192a655c2ad0b45)) (q (w 0x6e45eb40ab8156 0x3820dcc50b0a0e 0xe122fcc5f90c62 0x10c16341cd839a) (w 0x5d461f40418082 0x2f5e06f8a388c97 0x1bda61fc02100c1 0x32a2656c1d903d6))) (q (q (w 0xa141a34ca98392 0x32c60fc8af4995f 0x1ff2659c38b13e9 0x257218ec31b063a) (w 0xb742e14cb58a2e 0xda40588396996f 0x13d61bb84f48163 0x10e265cc2a70ae5)) (q (w 0x105c08385c518ee 0x22943da4c7785ca 0xd12452c549050e 0x12d265dc6fd1266) (w 0x257c3e840ad815a 0xfd43994cbd8f96 0x108265fc5490e67 0x1d3c37f86c509ca)))) (q (q (q (w 0x330628a84f089cb 0x276e28f82e513b5 0x330e15880e5057d 0xafa4edc00b13b5) (w 0x12243e94cc58b3e 0x332634e8384998f 0x2ada665cc3501dd 0x3b436d4cc99992)) (q (w 0xc844874ccd81ca 0xc6c18187dd109e 0x20d443388bb1196 0x224465a88c6921f) (w 0x1bf465a8890999f 0xcfc46386910de2 0x11f413f83211292 0x1f7440c884f0302))) (q (q (w 0x252618d83190606 0x1bc437e83d31121 0x11f419083450d22 0x206442782870302) (w 0xc6c18c83030fba 0x20d448789490ff6 0x3082487c8671176 0x17341e680ef0442)) (q (w 0x177c3ee88190b96 0xc0417f8bab13e6 0x11ec45188810f2e 0x1ce4489874311e6) (w 0x20d4320884f0b6e 0x219c45d890f119a 0x155c61d8c208443 0x2a7423d85df051e)))))) (q (q (q (q (q (w 0x252617f88188c83 0x228c44087970c82 0x176c2e7884f0b9a 0x21dc3fd464188f6) (w 0x23041b981e3072a 0x17fc17f88190aa6 0x17c435c82bf0d2e 0xf3425a80d101ae)) (q (w 0x19843788a79004e 0x1a3434888f113e6 0x22043cb86410d16 0x172c2c885df1146) (w 0x173c42782ad0b9a 0x1f740c0847b0bb6 0x176c2e7884f0602 0x213a320c2dd08f6))) (q (q (w 0x1f74077832105fe 0x60450c4c3b862e 0x213c18087dd1433 0x23cc61d881913de) (w 0x232c41a86410eaa 0x219c48788cd0442 0xb944a542219176 0x11e41f984b48c83)) (q (w 0x30ee1b78428921f 0x3346206840f0265 0x47a669c40f0e59 0x185c35f405180a2) (w 0x24ce499834299ab 0x29ca600c01d1801 0x28d41a34cd791e2 0x175a51ac29107f6)))) (q (q (q (w 0x37402844e589ca 0x336622285c280a3 0x18824dfc1d9137d 0xda44594cdb8306) (w 0x328e1818ca299bb 0x328c42683190ffd 0x1184207813699bf 0x1b660f186d888c3)) (q (w 0x33863f183010f79 0x3152671c4730bb5 0x5f46574c558816 0x121c1b78420995f) (w 0x7460e8870e99cb 0xda42a28bdd183d 0x1354352825897bb 0x38e07180e884b3))) (q (q (w 0xe2074c28717f9 0x5242104bc19782 0x1b1437f874a983f 0x15141b485d90e9e) (w 0xb6016807299cf 0x72c029802b1679 0x2454490402b80f6 0x33a602e8216967b)) (q (w 0x137a515ca2b1605 0x1422675c35506b6 0x197a58fcb27163e 0x20fe1b48b03107e) (w 0x1ea2137c26f1965 0x33541fe4ced8ab2 0x8ec2b04cd580c2 0x132406a80048ac3))))) (q (q (q (q (w 0xe7426f874b00a6 0x336a677c369144e 0xc5c3e84cdb82e2 0xb6c3d04cf1901a) (w 0x148c4ca4cf385ca 0x36c5fb8a1c932b 0x33140354bf782f2 0xb6c0f18073005a)) (q (w 0x23bc4d5402d8a3e 0x2f0c31440738ab6 0x15442eb48ef94be 0xfc64b4551890a) (w 0xc0417f87be9787 0x60c1488346992f 0x3b4072870e868f 0x5e406d8118998b))) (q (q (w 0x33de5b782ca99eb 0xd2267cc5370af9 0xf1c1fe4cfb82fa 0x85a67ec57d0b06) (w 0xfc0218761051a 0xc1e18183068087 0x26aa67fc595084d 0x3ac07149ab89a2)) (q (w 0x2eb60cf8bac81c7 0x1a924d4c5151351 0x11458c46a585b2 0x2c662d58c54808b) (w 0x31da62ac4d11981 0x111c5404c778892 0x14d62e885349503 0x300231cc35b0c71)))) (q (q (q (w 0xf84055409f813e 0xae1b6802a8157 0x4aa1b6c5af0b35 0x146c540412b8b16) (w 0x2a062d68cb08b37 0x242a29ac53d0a69 0x7944ed490b8b56 0xfe01f809e93b7)) (q (w 0x2faa04fc545130d 0x62451a49878b4a 0x96616c8258946b 0x4aa015c0d90055) (w 0x14544d540d98816 0x1f411b82448257 0x161211bc3b50a9e 0x60465d43b58156))) (q (q (w 0x10345b6454f88fa 0x23c44bf84250e96 0x20fc31a81c10392 0x20fe06d8369178a) (w 0x1124d5c1c71455 0x2adc08e805d00ae 0x28ae1f88cda823b 0x742467c8cf0a51)) (q (w 0xf445e441d183c2 0x8641ca858483c3 0x25fc33086a909ce 0x71c345868d0d1e) (w 0x199452f43d18a92 0x2db65f288168ccb 0xfe614883f91815 0x199648186cd0cc9)))))))) (q (q (q (q (q (q (q (w 0x85c0de81ef163d 0x1344288805d1606 0x3fc3324b03851a 0x2c7e05a83e88ccb) (w 0x29a25e4c4cb09f1 0x1ae25f2c473081a 0x17fa5f5c5570a86 0x283e507805101aa)) (q (w 0x30063e887770fad 0x1ff2605c5190b7d 0x32c664b87c1060a 0x32ee3de83170fbd) (w 0x1bda660c40b0d91 0x13d64df8cad09ea 0x340642183010fa1 0x1c2a681c0610431))) (q (q (w 0x2592682c00f000e 0x5161b48a1d028a 0x20a25c5c4731715 0x13ba683c82f0712) (w 0x4f42114a0d941a 0x18e42714d09827e 0x338e2e68ce29a17 0x27ca629c48518a5)) (q (w 0x17ea686c48506de 0x27cc5b585cb079a 0x338c47885db0bbe 0x314c5a94d0f9226) (w 0xbfc53f4d1199c6 0x169c64c4a7f863e 0x344e1438a7e9933 0x2be22abc5570bbd)))) (q (q (q (w 0x345618f8af98602 0x21e43f385f510dd 0x153459c4d178eea 0x34542448a7f1a26) (w 0xc7c0bc8af894ff 0x12142ab4a7f94fe 0x21bc3c0893e95f3 0x169c5658be69a27)) (q (w 0x24a460285b69597 0x29fc6444d159226 0x24fc5a98b849913 0x244c6718c1118a6) (w 0x2e163a1873911e6 0x34661f18be71125 0x220445187971709 0x213c19183250b76))) (q (q (w 0xc8e53f8c891272 0x1d2436687111051 0x29fe4498d12864b 0x56a5c2cce311d5) (w 0xf9468c415b82aa 0x24e419188349913 0x344e23e814a8647 0x12563ed84951171)) (q (w 0x108a68cc1c70421 0x9ac2b84d1b881a 0x1c9e39384a284d7 0x2caa68ec72301d1) (w 0xfec25a4d1f8812 0x348e19088449a43 0x349606d847d1471 0x1c9a693c5230e8d))))) (q (q (q (q (w 0x2b2a393cc0300b2 0x26b2565c3e307ca 0x178a4d2c9a50ab2 0xc0c41a455f8abe) (w 0xc844278323119a 0x23845f743239272 0x36c0a548e18b72 0x13c3504d2982f2)) (q (w 0x232436988b68d43 0x251c07d84a28da7 0x343c37882cb0dc6 0x1a2434586911206) (w 0xd0c2c985870b9a 0x251e0c3847b122e 0xd043458d150d19 0x251a68ac2870a9a))) (q (q (w 0x5c468849478646 0x244c695c3430682 0x26bc3a1873911e6 0x14ac11e82349a5b) (w 0x176407b82550366 0xbc4177834119c6 0x244c05782cb0592 0x1ce4481868111e6)) (q (w 0x16a44d787370e86 0x334422d84228367 0x18fc5ba82f10266 0x9540c18cdb0c02) (w 0xd0c1a080f70222 0x23c416582c9015e 0x1ce4481868111e6 0xc8c4d787370e86)))) (q (q (q (w 0x3442088c2a30b52 0x1d24099c3411406 0x6ca11ac3230d12 0x6ce2e783230546) (w 0x1ce447989130265 0x1012099c3230e86 0x18041f886e717ca 0xa940b8825519b6)) (q (w 0x297c16383430682 0x1d243aa890311e6 0x29d211ec0ff0646 0x61c48b83430b26) (w 0x23cc1a3452b8646 0x14ac1918755047a 0x1b7c1f88232847b 0x56429981b5080a))) (q (q (w 0x1f3469641b588be 0x212a119c7c70eba 0x34543ff434793de 0xa1c2a689ea8a67) (w 0x212c2e78317102a 0x27ae19187d90602 0x20243b281330b75 0xc8c2998d151006)) (q (w 0x8cc18b830113d6 0x30c2099c32313d6 0x23241918233850e 0x4cc3ed8317102e) (w 0x14ce3498afc8267 0x179402685031749 0x2f544c58337066a 0x4541cd49eb8bd2)))))) (q (q (q (q (q (w 0x1a9c6688a690fd6 0x18fc23583ef0746 0x336c42984bf0e9e 0x280c64081691a22) (w 0xdfc22083430682 0x1d8411a868105e2 0x173c15183230fda 0x316c3fa82ca8747)) (q (w 0x314c52885d902ae 0xe8c345891319c6 0xa8c11a89030d02 0xb6c2e787610fda) (w 0x2f54533898b1096 0xc8c0878d1713d6 0x251a0abc1330b62 0xd0c34886f1045e))) (q (q (w 0x27bc5c1422f830e 0x55c4f7880c846b 0x212c2e78917046a 0x16c41918301062e) (w 0xa8c47742358266 0x244c6038a5e8747 0xd04344868b1206 0x6d231fc2870a9a)) (q (w 0x1adc17782f11922 0xf941ad868311e2 0x18dc1b686770cfa 0x10ac07f82a30596) (w 0x30341f681b58816 0xc8c2e789170856 0xdb463481b486db 0xc0442585cf122e)))) (q (q (q (w 0x16c419182350856 0x251c3e942358266 0x1f343e8815706db 0x173c0da4157846a) (w 0x1efc17f884b036b 0x55c2d7852b0c7e 0x8d409985b10646 0x8d649986fc82af)) (q (w 0xfb65a6826f0719 0x1c6c12884a516b9 0x5a446f83ef13e2 0x214c25c82a30776) (w 0x2944311846b10ea 0x30446298ce30bb6 0x1a3c48189130d52 0xa341a086890d16))) (q (q (w 0x173c02684410646 0x834087898b07da 0x27c45f08a708c6f 0x27ac31b884a8d07) (w 0x4cc0ab85b1021e 0x22ac5a6826e8c6f 0xa8c52889f11152 0x240c4898d010b9e)) (q (w 0xa341a086890d16 0x83409983230c6e 0xc8c117463782ae 0x224c4a388a6845f) (w 0xa9c15288ea8feb 0x314c671802110a7 0x244c33089f11822 0x1a24345868d1206))))) (q (q (q (q (w 0x305445a834103f2 0x83443888950f0a 0x2c0c66e83989157 0x1d5c444439980ba) (w 0x1acc34f83870732 0x1aa46088c5319c6 0x1a3c48986610d4e 0xd0427b868b0d1a)) (q (w 0x21c444a8c151156 0x1fd41068323045e 0xe660ab81330c6e 0x212c31bc54513d9) (w 0xfb44f587d5051a 0xdb410685b11316 0x43c1cc87cd0fa2 0x6d21b6c1570266))) (q (q (w 0xc0400f41b58b5e 0x4cc191852b036a 0x336c028439986da 0x7dc35986b111ee) (w 0x314c67182a7054a 0x18f452f82c71822 0x1a2c34689031226 0x1f3407f820f0d12)) (q (w 0xdb41cc87c70eba 0x23120abc1570646 0x2134457888f0746 0xb6c2fa8995152e) (w 0xdb63ca810f0602 0x22fc3418a131189 0x2f544c5837f07da 0x28aa1ccc7f9021e)))) (q (q (q (w 0x4d40d6811b03ee 0x4d6146832300ba 0x11ac519811515a5 0x112c4d183a7118a) (w 0x18ec09a888f17f2 0x19ec33e88f10c12 0x29dc52f81690cee 0xe644578c5f01fe)) (q (w 0xa34180884d0546 0x1e4c191836d0ff2 0x47a08ac87d113e 0x7fc36f872707e2) (w 0x2bc16484a303fa 0x227c3c988c518da 0x300c1518a5f10fa 0xbc411585f6826b))) (q (q (w 0x161c07d80f705de 0xc5c16482c7102e 0xb440281ef0036 0x21f43c9810f03c6) (w 0xa8c52f88af12be 0xb6c3ed8301109a 0x14e459d8386805b 0xda465f8cef072e)) (q (w 0x4d427b802d117e 0x223c1fa86fd08da 0x297c48788af12be 0x18f435386a90de2) (w 0x240c34088f112fe 0x1a2c346868f0d22 0x213415183430d12 0xc8c3fc830105b6))))))) (q (q (q (q (q (q (w 0x61c43e889f0f26 0x4cc3ed81151172 0x15c5fd402d82ae 0xa9c15280fb0ad6) (w 0x27c461e80c711fa 0x31e146832303f2 0x234c16381851971 0x22ba09ac0ff14be)) (q (w 0x231428b81350e8e 0x18f43308051018e 0x1a3448186cd1212 0x2cb41a1888f0d12) (w 0x45445c8187005a 0x227c3c981330646 0xb60ab87db10fa 0x344208ac5491355))) (q (q (w 0x244c0208825103e 0x26bc39b87391206 0xc8c1a088310646 0x1d0c479834302e2) (w 0x1061918831135e 0x208c41786291051 0x8ba099c6890d9a 0xb9a0abc82b0a56)) (q (w 0x112c2df85c30a46 0x299c2fa82e6830b 0x3444176862083ff 0x1aa467b82c70726) (w 0x14c48186651226 0x1a24345868f00b2 0x3fc19183431262 0x173411e40598b5e)))) (q (q (q (w 0x34443738325080a 0xc8c64083410c02 0x314c67186ac845f 0x1b3448987111822) (w 0x60c11786890d16 0x338c429405980b2 0x244c52f8c1118a6 0x1a2434580531206)) (q (w 0x1640b883431262 0x208c0ff882901fe 0x1dac4128769103e 0x129c191833b021e) (w 0x110460582e680a7 0x614029405994ce 0x43c020815700a7 0xb4419802d0676))) (q (q (w 0x2fbc4d38428805b 0xc8c467404186d2 0xb42dd874311e6 0x142a48a2882af) (w 0x7f406a80dd0df6 0x2c3c22e89810cca 0x1f5c3e887cb0702 0x299c4ca87d518c6)) (q (w 0x83416d8be3181a 0x30020b8c75d0f8e 0xfb413787cb1316 0x60e3de810f169a) (w 0x2df43e58c7b0fad 0x1ef40c187d5022a 0xc6c294832302e2 0xb418d81570fb2))))) (q (q (q (q (w 0x55e6068922822b 0xce20b8c31b0059 0x32fc3ea418382c6 0x7f616d8cbd17be) (w 0x31c3e587570fad 0x1f440fe87bd1626 0x14a43e1828714ee 0x242433086a90606)) (q (w 0x1a24346868f1206 0x1d743e3802d0686 0x1f4c5978c750fb2 0x45608a81710646) (w 0x12f447683d707d1 0x29dc0b485e902e3 0x43c0ff81851052 0x7f640d876b0676))) (q (q (w 0xa1c0fe81111061 0xc7440f8769104a 0xc2440d84970bc6 0x44608a802d0f82) (w 0x7f62228d2715fd 0x7f441183f50b01 0x206c1438a771052 0x178c184831d0a6e)) (q (w 0x7fe0c3833b021e 0x7fc24c84911025 0x20c41a1868f0d52 0x1f04016832318ea) (w 0x454088882b030e 0x4462dd8830805b 0x4562f48b6102e1 0x58c2f282710671)))) (q (q (q (w 0xd0a08ac5e9022a 0x27fc5e24171967a 0xc8c48041ff867e 0x45608a85e2845f) (w 0x4da11ec5a9045d 0x314c07d80f7178e 0x191c48982cb1a52 0x172c2e685cf1206)) (q (w 0x1a2434585930b0e 0x2324244834302e2 0x5e4191889b10f2 0x20c2163c179047a) (w 0x311408a42e78606 0xb4163833b05ce 0xb40bc832318ea 0xb9e181884a822b))) (q (q (w 0x3fc2d789430546 0xbb61918831115a 0x5e41638115047a 0x161c0b84115805a) (w 0xb1e0bc8323045e 0xc8c369868b01dd 0x311a192c8b701b6 0x18c11881fb0382)) (q (w 0x2dbc358862506e6 0x1b8c34d861511ee 0x117c25186e10dbe 0x54c240801d01ee) (w 0x33d408f86fd0962 0x1bc4689814d0852 0x1a4432388f10c7a 0xd0c344868b0d1a)))))) (q (q (q (q (q (w 0xc8c176842b146a 0x226c3c780db02f2 0xc9445b847d10f2 0x5e411e802d022a) (w 0x6bc1774115805a 0x5c466b868a83f7 0x13740b8c4890686 0x36c0bc8323121a)) (q (w 0x8f60b887f88463 0xb40bc80db02e1 0x7fc44742ed8646 0xbb426e8bf9051a) (w 0x5e41918231047a 0x8c608a802d01b6 0x43c19d80530229 0x290a029c2311066))) (q (q (w 0x20b2118c3230546 0x8f607f882317ee 0x2f520ffc28d03fd 0x22a2176c98b1426) (w 0x21bc44387ef107e 0x7a192c7811126 0x8c62d782310606 0x31ec13782ed064a)) (q (w 0xb40878923181a 0x1ff2176c053022a 0xcfc28f8073050e 0x5e41918133047a) (w 0x307419f40739052 0x262c03983230266 0x14c0168179071a 0xcec08a82ed030a)))) (q (q (q (w 0x7bc2c64053821e 0x8f467a8aad0c66 0x8f2039c32301fe 0xe2c414807304de) (w 0xbb40c2805300b2 0x454016833b021e 0x5e419181fe80a7 0x1ce06d88da80b3)) (q (w 0x4ce44480590fe1 0x61645382311171 0x22bc5cb89ff0685 0x303409941ff82f2) (w 0x14c08a802d0eae 0x303408a41339246 0xc8c11a423d9246 0xd6211ac47d02f2))) (q (q (w 0x23c431e8b2b00a2 0x1a24345868d1206 0x2214137ca350686 0x5e419182350fd6) (w 0x4cc11e875708fa 0x4ce4918115005a 0x1a4437886fd1045 0x7f4415847d0686)) (q (w 0xc8c19d810f0266 0x14c08a802d02f2 0x224c13787ee8267 0x11f40bc83230462) (w 0x5c40c281ff181a 0xb406d81790646 0x14c0998923022a 0x18f45cb8828822b))))) (q (q (q (q (w 0x45441583430d1a 0x36c0bc83230266 0x2ce2016c053005a 0x164c52840538a8a) (w 0x1a2c48189130596 0x1d3c69541158d12 0xc8c38286ff11e6 0x2a0c2c78ce68267)) (q (w 0x13dc2b841718a8a 0x7dc66d8a0e830b 0x85c0d686b10d72 0x19846298c1119c6) (w 0x1a2c34689130c7a 0x1f7418d88cd041e 0x1e5c191805d00b2 0xb414688811146))) (q (q (w 0xdbc6088b8480b3 0x137c654891301ee 0x4cc3458115169e 0x1e5c191820f0a8a) (w 0x45601688811146 0x206408a83191199 0x231c54d84c516fa 0x22445a68c7b1182)) (q (w 0x1fec01688cb00b2 0xb44658a6705b6 0x164016883480b3 0x4564a4884e80b3) (w 0xb419181b50c7e 0xb402c88b1094e 0xc6c11887dc8267 0x22c44658133119a)))) (q (q (q (w 0xb441a802d00b2 0x177c52e890c80b3 0xb445d847b106a 0x8a42b4862c8267) (w 0x2041b984c70a82 0x184c30d86990d62 0x117c00e80630c22 0x28d437e842914e6)) (q (w 0x534495811f16ae 0x228c06d847d1a26 0x191c344802d1102 0x1a3431e868b11e2) (w 0xd0c34886f1121e 0x20d200ec1870646 0x233400e87dd0636 0x244c465820d0266))) (q (q (w 0x61c19183430d16 0x7601680591176 0x111456c859d1649 0x231c45885170712) (w 0x228c3cb80c7026a 0x1b3448188cb1102 0x14433086891212 0xc8c1a1868d0c7a)) (q (w 0x1fec5898891030e 0xb402c88bb003a 0x146180884e803b 0x7416387dd0366) (w 0x1660168835005a 0x8bc0bc831b0fb9 0x233400e85b118e6 0x10200ec02d00b2))))))))) (q (q (q (q (q (q (q (q (w 0x16e439c88f112fe 0xb400e88348083 0x25fc48989fc803b 0x1665988a80805b) (w 0x297a063c43d0f05 0x342a099c5b91222 0x4d623c846d083e 0xa1c0748b770af9)) (q (w 0x61e2e78c4c82f3 0x3ba0d6c54514c5 0x3be1908a93122a 0x212a0d9c3390bd1) (w 0x9dc1a041fd8b9e 0x64c11041ff864e 0x315c39c42218342 0x173c2da87370e86))) (q (q (w 0x8be329865e8453 0x1fe2118c3211719 0x71c3f2423593de 0x239a11ec85f1002) (w 0x124652426f8b9e 0xbb62a989e6858f 0x2eb2017c02f1781 0x260048031021a)) (q (w 0x3462018c4831561 0x40c02243238506 0x732192c42f085a 0x102c2f7842d0202) (w 0xd664c48a1c839b 0x16d21b6c5b510c5 0xe1e37f892918b2 0x1eea1c9c4490c81)))) (q (q (q (w 0x36c5cb4399803a 0xda42de87b48747 0x2a5c49b885f047a 0x24dc49143a79002) (w 0x117600e87b687db 0x2d4a22fc1810691 0x11dc1a0834302da 0x11e62b38bc888db)) (q (w 0x15f42c2856b0155 0x126627b89228923 0x14ae478891315e5 0x10dc22283f510a9) (w 0x2d1c42d8409096a 0x1bac244863501b6 0x1cc39c836d02f6 0x12242958b2b0b16))) (q (q (w 0x1534040436d81b6 0x187432281370002 0x2841e485cb0d72 0x338c2ef85db02b2) (w 0x1d3c689814d1336 0xdb436586c50c92 0x14ac37584b5123a 0x122406d885710a2)) (q (w 0x14fc2eb400182f6 0xc043e240818b96 0x173c2418837026f 0x2c7442e85d90bbe) (w 0x11f44a741598a8a 0xdb41d3892286db 0x112442d840b0632 0x215442e82dd0b86))))) (q (q (q (q (w 0x1d3c0ac436d90ce 0x216c20584210d8a 0x219423d8cb70892 0x21541b4885d06da) (w 0xb74523885f163a 0xde45b2822282b3 0x56416e83ec86db 0x173c41b415990ce)) (q (w 0x600087c486f3 0xe9e20589250745 0xe1402b89050d39 0x7e40fb815f008a) (w 0x240c1668a5f03e6 0x10c438887430c1e 0x3fc20587370d9a 0xfb62e7872c8793))) (q (q (w 0x139a21bc101156d 0xf3e2aa8249079e 0xa1c2dd8a9f0b09 0x15a64f6884a8a7f) (w 0x314449f8b5319f5 0x11b223bcc1108ee 0x320462884770652 0x2f6c2a9899288db)) (q (w 0x15ae241873a88ef 0x10e620b81070871 0x1aca033c1e500cd 0x162e1478af919c6) (w 0x87a2c6c4d11411 0x239a10fc0710a36 0xc5c40e45bd86f2 0x17bc2a688008bdf)))) (q (q (q (w 0x219423d8abb10ca 0x25fc0e382ec8bdf 0x304c5bc42ed9226 0x9d643b82748beb) (w 0x17622fbc2e117bd 0x78230dc2f10d5e 0x176c062845b027e 0xbc45cd834311ce)) (q (w 0x1a0447989130596 0x1cdc3a187391206 0x173c19082a30b52 0x4fe49188c6818b) (w 0x28b20f0c2ed1519 0x154c07c445b8a8a 0x18b623e8a5281f3 0x6da319c16f0961))) (q (q (w 0x6de26481f30456 0x8c1e1869506e5 0x12c4316839501f6 0x47c08c896f168a) (w 0x1d0430788f10de2 0x36c2db87430e72 0x2e4231ec47d0b52 0x149a059c0910166)) (q (w 0x149e65b85c108a2 0x14021acc3590f69 0x153443545018506 0x190647f88d08c7f) (w 0x23cc23646459542 0x11b639c89130e86 0x26d2329c1ff1929 0xa342f0466180d2)))))) (q (q (q (q (q (w 0x19962a68c188bc3 0x88a319c47d0c65 0x16ca341c07105be 0x2fd437e468d9552) (w 0x1a6637586fc8d2b 0x1ab63a9870313f9 0x2aa357cb3118f1 0xf423646d38652)) (q (w 0x2812370c7750efa 0x15ea0b9c0fb02e6 0x2a4c36e46e78a8a 0xc3c186883b0f2a) (w 0x44003800f05ee 0x28fc01484de8e23 0x1dcc388876a8e4f 0x16dc39c8913003a))) (q (q (w 0x3c00c8d050b52 0x2aba3a3c011000e 0x1b94190868705fe 0x44003800f0686) (w 0x1e0604b8095011e 0x1b723e6c565120d 0x1c0078011062a 0x189c05282148faf)) (q (w 0x38c16a8120814b 0x11c00880490ed6 0xc6c17446278332 0x48416c876a85d3) (w 0xba43a380470092 0x1d1c02380490242 0xc0c3b542e98b62 0x5a41a18321155e)))) (q (q (q (w 0x25c04a808f05d2 0x16dc3a188f30dba 0x44003800f0de6 0x1d1c07185a90fae) (w 0x1c00780110dba 0x108401385f881c7 0x166415282a70846 0x18c2174c775007a)) (q (w 0x1df406080e11a1e 0x11ec2958795021e 0x14ac3ca40c18f2a 0x16dc23d86c281c3) (w 0x38c3ca85a90b33 0x44003800f0032 0x30401380e08bf3 0x43c17482cb0bf2))) (q (q (w 0x38c3ca847b0e8e 0x1ce447887371206 0x1c00780190b6e 0x62060c5a90022) (w 0x44003800f0b32 0xcf405640e18b52 0x172c1e68c21127e 0x3845d58ce30bbe)) (q (w 0x1bc406083270652 0x1ce43a088f31226 0xf437985b70e86 0x11ec2d487750efa) (w 0x3c00c80e30f2a 0x1b743138011000e 0x4400780070e8e 0x102420580c6807b))))) (q (q (q (q (w 0x1d8a060c04d0092 0x12409082d90f02 0x4ec04781a9008e 0x3443a188f3012a) (w 0x30421181810ed6 0x16dc39c88f10e8e 0xf423e85a90de6 0x4400780070032)) (q (w 0x1c3888018807b 0x244c01e8011001e 0x1dac2d485b70e72 0x86c15e8120807b) (w 0x9cc0b4876305b2 0xc84298834315fa 0xc6418187671076 0x440038049001e))) (q (q (w 0x1d0c479804b008e 0x1e52025c5a90b6e 0x743ad804b0dc2 0x1d8a025c5a90b6e) (w 0x1d9c16c832115fa 0xc0418b81211076 0x12c36e80e70336 0x16dc3ad874311e6)) (q (w 0x1c024800f003a 0xf42d480470022 0x1e5448f86dc807b 0xc3c18687391076) (w 0xf43b989af05ee 0xf60088007001e 0x346a025c30d0db9 0xf43b540c188e6)))) (q (q (q (w 0x31e187876a807b 0xa0c36e83110d0d 0x182431d8ce9146e 0x1c007867b0cfa) (w 0xa8c56681f90022 0x4fc2b88ae51076 0x3c4c5801913ea 0x25c0268011000e)) (q (w 0xf43c88799041a 0x1e32070c391021e 0x3843c187771966 0xe44106803d0f22) (w 0x1dac06d804a81c3 0x3fc1b4840b17a6 0x44003800f0f06 0x12e070878b00ba))) (q (q (w 0x645da80c70f29 0x3843c5804b1316 0x1340088007001e 0x43c01e87910f32) (w 0x170428b8a7a8097 0x1e4404b876b05ae 0x1e64025877b007a 0x25c49b8a7a8097)) (q (w 0x31e01e879105c6 0x102c23d85cf1895 0xc541a78ae881c3 0x20ec0708795061e) (w 0x6417185e9065e 0x1e0c0088007001e 0x1e44024804712a2 0x66407940e1807a))))))) (q (q (q (q (q (q (w 0x3c09382c710da 0xb8c02380070092 0x1dea071c03d0f22 0x38c228844901c2) (w 0x12c3ad80c70f16 0x12e01e87910f32 0x1b6c04b80950365 0xbfc0088007001e)) (q (w 0x644c186870ed6 0x1c01e8791089e 0x1b6a063c011001e 0x44003800f0bca) (w 0x1e2c4fa80e18ae2 0x1e4404b804d018e 0x31e3bd803d041a 0x49c16380e70351))) (q (q (w 0x31c3b58b1d05ba 0x23c02380490eb6 0xf40258791012a 0x1aa456f40498022) (w 0x1bcc00e8048812b 0x4400780070096 0x101c28b80e08093 0x25c047804d008e)) (q (w 0x1bcc00e875b08a2 0x1e44008800f000e 0x2c743b54047807a 0x12400e875b008e) (w 0x1c007804b0de6 0x11e01e87910022 0x1e42024c2e10b85 0x1e6453d803d152e)))) (q (q (q (w 0xf43c882e1012e 0x1e42025c0470ec6 0x29ea026c03d1866 0x743ad804d0a32) (w 0x1d8c02586f30db6 0x44003800f008e 0x1e01e8791012e 0x312c007cc5d0841)) (q (w 0x4fa008c36908f6 0x13dc1c6403d926e 0x12e27b8524808f 0x4fa026c4d1027d) (w 0x142c09f408f8a0e 0x31e284813e812f 0x82a070c50f027d 0x144c09f40e389ee))) (q (q (w 0x3ce28b813e81cf 0x4fa0ccc51b027d 0x145409f41b38a32 0xb1e288813e8417) (w 0x4fa174c503027d 0x15bc09f431189aa 0xe36282813e867b 0x4fa1c4c389027d)) (q (w 0x81c09f4205840a 0x101e4a6813e840f 0x4fa268c99f027d 0x1d5c09f44d593f2) (w 0x1416593813e8a07 0x4fa283c6b5027d 0x2f6409f450995ba 0x143e389813e8a17))))) (q (q (q (q (w 0x4fa288ca97027d 0x26b409f41138226 0x1456578813e8a27 0x4fa28bc4f715dd) (w 0x303409f4519900a 0x14964e1813e8a37 0x4fa104c209027d 0x166c09f456f98b6)) (q (w 0x16664d4813e8ae3 0x282a2cdc4f710c1 0x249c09f45f989ee 0x189e4fa813e8c13) (w 0x4fa318c849027d 0x6e409f46879966 0x1ad627b89da8373 0x4fa36ecc55027d))) (q (q (w 0x30b409f412b8256 0x96612c813e8dc3 0x4fa379c9a3027d 0x13dc60047119616) (w 0x1d1e4d2813e8e27 0x4fa017c4f7005d 0x163409f421f843e 0x4fe65a813e8b1b)) (q (w 0x149a135c4f704d5 0xbdc42544f789ee 0x1c2e00e870a8a4f 0xda42a28a550021) (w 0x9d408d401188f6 0x199c307817700ba 0x9d61c184cc82ef 0x133602682c709e1)))) (q (q (q (w 0x2b1a3abc1c71589 0x11ec563475b8906 0x26e003809a8ec7 0x26da05bc007016d) (w 0x1c1b04767800e 0x1dae003898c86c3 0xd8a1dfc007077d 0x1c1ae4363800e)) (q (w 0xa56003829486bb 0x64a3b9c0071905 0x1c12c4193800e 0x1e003822084b3) (w 0x28a2110c29b1585 0xe042d58ab7152a 0x1dd6103809a8537 0x14423bdc3ef0c7d))) (q (q (w 0x145c01e477d85c2 0x6e45ca850a8f03 0xb1c607845105ca 0x142e0268407007a) (w 0x22e23c1c4510de5 0x2cbc527478b9042 0x1e4600e87b08f1b 0x16a4349c69311a1)) (q (w 0xc64422880f0f2b 0x22e43c5885d0606 0x1342d147999056 0x240c34488d08faf) (w 0x20aa3fac2a313e2 0x10e2402c8b90632 0x14c442244398712 0x20862dd874311e6)))))) (q (q (q (q (q (w 0x1ed2417ca2f144d 0x5243e9483b838e 0x182c210831b0492 0xd6438287030ce6) (w 0xa1c2a481c71076 0x229c2058805101e 0xda445c82dd142a 0x20ac65b84511112)) (q (w 0x1e2c42e801d0f62 0x1fc2402c799116e 0x22ec415880502ae 0x55e4598799116e) (w 0x22ec45c84990a15 0x1e440ab8799116e 0x2b420abc78b10ba 0x1f4c2e7878b8912))) (q (q (w 0x55c17b830d003e 0x203c00e885d0f23 0x170429188890616 0x1fc400e885d05ae) (w 0x217416b8bde8f33 0x1fc43cc88b3003a 0xda42448a2c8f33 0xb5c2e080f31112)) (q (w 0x20160ab801d10ba 0x1514402830d0fa5 0x201600e885d02ae 0x201441fc5cf0a4d) (w 0x7442e85b102ae 0x20fe2d8883e900b 0x1f4c407848908ed 0x55c41f830d0616)))) (q (q (q (w 0x20143cc801d10ba 0xa8c57b828088ef 0x1cc4538b4b1112 0x240c34086670d8a) (w 0x17743a487550e9e 0xb5c43888950a9a 0x203c23b88b30f32 0xbdc00f85cf0616)) (q (w 0x217418687d30912 0x22cc01e8157003a 0x7442e82d708ee 0x1ec416e803c8503) (w 0xb1444444778502 0xa043d881f908a2 0x3d408388a7196e 0x78c23b85ad0fe2))) (q (q (w 0x1d2083c2810f62 0x172409181250a3a 0x48e2ec815680eb 0x159442e834f0bd5) (w 0x242433384ff1846 0xe040fc87490eaa 0x1c343338c22858b 0x163c41f84fd10ba)) (q (w 0x48a2e4c1f902ae 0x8bc10942c5858a 0x17241628121009e 0x6f445d854d0506) (w 0x55c0fc84d71682 0x114444483810fe2 0x7ac03a8449114e 0x1ec416e82bd03c6))))) (q (q (q (q (w 0x11dc2d681070502 0x13da03ac1eb0032 0xa043d8810785ba 0x5746298b888427) (w 0x11e458689cd0536 0x22241c083691632 0x327463b88a707a6 0x1ec42d6838f0426)) (q (w 0x1b3426285450502 0x1c0c35586fb1212 0x6f44a086ff0e9e 0x57603a81571166) (w 0xbfc00f85cf17b9 0x22cc0de815703da 0x57409f888900ea 0x5e20f6c2810f62))) (q (q (w 0xf44390834110b2 0x22ec3c8885d05da 0x7b40f3880f0506 0x22240ab85d50fe2) (w 0xa043d8815d027e 0x331a03ac0751166 0x146c03a41e7932e 0x30c555407582ba)) (q (w 0x288430d81c302a2 0xfe45ee892d19ce 0xc3442e82871a46 0x122424287d31706) (w 0x21c41b48a2d08e6 0x173c150801b0f0a 0x6464d82ad003e 0x1ec403a82dd1986)))) (q (q (q (w 0x5460ab85450502 0x32da0aec1af0009 0xa043d881ed88a2 0x296c1b6858c8427) (w 0x8be35a851f00d2 0xb162878c0f0c4d 0x21721b6c5e51175 0x2e0c185848904ce)) (q (w 0x48a133c157101e 0xe0427f87091226 0x11241b688a70aca 0x15340fc85ad0b9e) (w 0x8bc3f882c504ce 0x54445985d50b3e 0xab400f82131112 0xb7466180191936))) (q (q (w 0x55c03a82810f62 0xa043d882dd0b86 0x55c0f385de8033 0xbfc133801e80eb) (w 0x1d3c37f8bdb101e 0x22cc0ab854500ea 0x54656988a68247 0x17743a786c5142a)) (q (w 0x7c40785cf0a9a 0x122406882f70616 0x76415f80eb0fa6 0x6415782dd0246) (w 0x79e0ab82810f62 0x2b6a0a8c44902a1 0x13c3988127054e 0x7d410b832902d2)))))))) (q (q (q (q (q (q (q (w 0x83c0108c810692 0x1b140a885ad03f2 0x1d3c48188f30cce 0x6ac2ed87490eaa) (w 0x3ac3e9848901a2 0xb7409181d9057e 0x55c14087b1055e 0x21741068019182a)) (q (w 0x1b14539402183ce 0xbfc407873b0e9e 0x122401085cf1096 0xafc06880eb0fa6) (w 0x16c40ab812303b2 0xabc14087b105ba 0x285445340218032 0x151426288891506))) (q (q (w 0xb740ab88b307a6 0x1fa2091c2810f62 0x48c269851f12ba 0x327415f80d10016) (w 0xb7400980210fe2 0xa043d88019055e 0xafc0de8a268043 0x5c43a780d10dfe)) (q (w 0x229c459854500ea 0xb740ab8a15007a 0x4fc4448019055e 0x6601082810f62) (w 0x18c2010c2df1545 0xd8a03ac50f181e 0x173c4ef412389a6 0x79e4728c4c82a3)))) (q (q (q (w 0x14c2109c30d1055 0x208445b4267986a 0x203c13f882b0032 0x644d788b68503) (w 0x2174180828086c7 0x84e41587f10426 0x244c329848b0aad 0xd8c3a1873911e6)) (q (w 0x55c44a88710f0a 0xa0641587f1101e 0x17642e782f71089 0x1ce4489854d02ae) (w 0xa0442e8157101e 0x16d441582130fa6 0x20ac00c88b70b52 0x163c61582be8427))) (q (q (w 0x55c2e78845055a 0x17644b382d912fe 0x6445b81570b52 0x6445b85a911ca) (w 0xfb2140c82b0426 0x1484500436d8546 0x79e2e781e687db 0x78c15f82ad108a)) (q (w 0x22dc2d4880f02ae 0x20ac10982d90032 0x22cc2a982808427 0x84e40781570426) (w 0x1f4c140c4891591 0x203c2d4821301d6 0x55c4158019116e 0xfe61c484348427))))) (q (q (q (q (w 0x16d439c891312e5 0x74186885c88ef 0x2e64422448b8fa6 0x4ec3c6885d05ee) (w 0x203c2a682130f62 0x20ac00c88b702ae 0x20ac10987b10916 0xa062d482808427)) (q (w 0x122e2c3858f0c19 0x244c47884890edd 0x1d0c479853089ef 0x20aa287c5b509ff) (w 0xbe410945578032 0x16d448f87388b93 0x155e2ab88b68bb7 0xda4213859514b1))) (q (q (w 0x163c47a8a588bd7 0xa4c04d46318d8e 0x3141b142938532 0x22dc0ab889510e2) (w 0xc2c42e40198032 0x6641582130032 0xa6600c85c91089 0x21c43c2846d135d)) (q (w 0xa6442e8157112a 0x64182884482af 0x155c0ab87d30426 0x55e29b85048033) (w 0x27ea109c37f012d 0x1d3c39c85d712fe 0x16a404f85450b6a 0x13416381b88533)))) (q (q (q (w 0xf8c1f384f8860b 0x155e24c88a286c7 0x2424216859506c5 0x1741cd86a30d9a) (w 0xd8e1f283e307c2 0xf8426283691685 0x1c1a216c3e707c6 0x181a2e4c545098a)) (q (w 0x224c00c847b0816 0xf8c1f08449089e 0x10b444b460787ca 0x194e00e8856885b) (w 0x62351c40b0da1 0x11ec5bd444b8896 0x25e1c480968d6b 0x5c00a800d0781))) (q (q (w 0x1b462ac85088783 0x622c1c28d0b05 0x113c00c44418882 0x125e24b8018889f) (w 0x620cec19d0031 0xffc00c419b8336 0x124e249801887ff 0x62201c4030031)) (q (w 0x12dc00c44018802 0x11362268018896f 0x6221fc43f0031 0x68c00c44438886) (w 0x123624680188347 0x62247c48f0031 0x64400c4197832e 0x6960d280188323)))))) (q (q (q (q (q (w 0x620d0c1a10031 0x12e400c44c18982 0x12ee25d80188973 0x6225ec4bd0031) (w 0x129c22a4019897e 0x6a625381a888ab 0x1a229c4a708a5 0x67c11040078126)) (q (w 0x67e22384388127 0x186a0dbc1c3036d 0x151435642218b9e 0xc962d783248873) (w 0x73223bc54508ed 0x5ec31e41cd8b5e 0x11340d184c0894f 0x186e1878824897f))) (q (q (w 0x1eb231ec0f31475 0x20944ae86ad803a 0x186c42b889b01e6 0x3a418c88088df7) (w 0x12ac391470787ce 0x1b4444b87070957 0x2b2c53f84150782 0xecc0458089010e)) (q (w 0x215c37d83b9076e 0xfe453f47078c36 0x22c04480871596 0x1bec1dc83b70766) (w 0x2b2c44943f98e0e 0x743d683f9088e 0x209430d88570df6 0x186e356885687f3)))) (q (q (q (w 0x194e412830f0ca5 0x188e14384ab0c45 0x224c23e840b0161 0xf450a844f112e) (w 0x188c44d82dd196e 0xc6440483e307c2 0xc6c4c8830f10ae 0x22c04483b3076e)) (q (w 0x221441283b9010e 0xfe632987ad07f2 0xf941f183e10d45 0xfe62ab83f887cb) (w 0x170a311c44f0b85 0x1a8e16b86538882 0x12e20c2c2710309 0x1722356c4bb0172))) (q (q (w 0x227c1f383e307c2 0x29b42bd45c987f2 0x1aac3548899072e 0x1cdc3a0873f1212) (w 0xf9c1f183e10b66 0xf9c1f086e68df7 0x32da373c3f9113e 0x227c1b187ad0c0e)) (q (w 0x10b21b1c82507f2 0x209416d851117c6 0xb5c16e861a885b 0x151459f4607904a) (w 0xf841f283690b12 0xf961fc889f07c6 0x172230dc6070b81 0x147407988970b56))))) (q (q (q (q (w 0x181c66c88930c36 0x11ec01a8b7a8b93 0xd62c383f9113e 0xf9403bc03d00ed) (w 0x170c22088930b56 0x22c0448087006a 0x181c1dc83b70766 0x29fa01ac5c9110a)) (q (w 0x22404383e50ca6 0xee41db83b30116 0xf962e488850c0e 0x170c1b1844114fd) (w 0xecc0458089010e 0x221430383b9076e 0xf9403b80350b92 0xecc0458089010e))) (q (q (w 0x1fb430383b9076e 0x17244428035085a 0x285402e87ac80ef 0x1b343538c890736) (w 0x11ec5bd86e90dda 0xf8421687ed00ee 0x181c1fc889f07c6 0xd601a85c9110a)) (q (w 0x1de01a86fb1135 0x226a1b1c1e31985 0xf021cdc0351596 0x10d45e7841506ea) (w 0x1ad42bd843f0a6e 0x1d0439f86f10d52 0x227c1f383e10b76 0x29fc1c480e707f2)))) (q (q (q (w 0xedc01a889b0736 0x21c04580890766 0x16a403b40878772 0x209401a889b03c6) (w 0x2e7a03bc087110a 0x2d7c1b288090a6e 0x1aac35483970c7e 0xf842dd87410e7e)) (q (w 0x20941fc889f07c6 0x1dc3f680351136 0x1de0268087110a 0x1b9a043c43f0869) (w 0x226c03b88970956 0x6201ac557006a 0x258a03bc403034a 0x173c018408983c6))) (q (q (w 0x1614050807e8063 0xdac14381cf0492 0x164417b84250f8a 0x15340c385d90f86) (w 0x314c35c86590c3a 0xd46088a310182 0x28622184348117 0x25dc2128cf10812)) (q (w 0x176429b8b7906ca 0x22c64b87c30b9e 0x3c4136852b0912 0x6ac00984d7041a) (w 0x1d0c33980470b4a 0x1aa439c891311e2 0x1fa4105898f0e7e 0x2c1c884d303c6))))))) (q (q (q (q (q (w 0x74400400b81a2 0xc5c045c79f0027 0x28f455040c181d6 0x73e32f8b1081e3) (w 0x23ea136c1a30975 0xd4308439b806a 0xede01a89f68767 0x180a1dcc0350a75)) (q (w 0xd435943c1806a 0xf8e01a887287c3 0x1882046c0350119 0xd431243e5806a) (w 0xfe601a860087cf 0x1ac2212c0350d71 0xd42fd442d806a 0x14ee01a85f08957))) (q (q (w 0xaea1ddc0350775 0xd449f42bb806a 0xf1601a83c48aaf 0x2ec20c6c0350319) (w 0xd45f645c9806a 0x17ee01a8c208be3 0x2c822b9c0350ae5 0xd406c4601806a)) (q (w 0x180e01a8c9281b3 0x18e2303c0350c95 0xd401f4611806a 0x186e01a8bc2807f) (w 0x2faa30ec03511d5 0xd409a4621806a 0x8a601a8228826b 0x3122c5c0350b15)))) (q (q (q (w 0xd40bb40c5806a 0xd601a846c82ef 0x1a1a236c4930f0d 0x12ea26ac78309aa) (w 0x28c0c6462582d2 0x6362b2808e8147 0x26ba31cc44f196d 0xfbc25e464b818a)) (q (w 0x1ac63af85fc8cb3 0x12244cd873b0229 0x73e27b81ce822b 0x34e09780d30295) (w 0x52e22584410715 0x82c2b6806b0fd1 0x17a2035c04d03c6 0xd44d7438b8ece))) (q (q (w 0x65c0d2809a89ef 0x1ace1c48ace832f 0x83a35ac3f50175 0xa8c19086798cf2) (w 0x1b9e01a85b48d73 0x1bb609781310c39 0xb4237dc3ef0031 0x4a407a82bd0cc6)) (q (w 0xc7c1a7834d024e 0x1c1e53e8344869b 0x171a384c18118d5 0x178a291c5230896) (w 0xf5400c470d8926 0x4a23afc4bb0e63 0x11ac25e47678336 0x1e0e19087f48edf))))) (q (q (q (w 0x52e0a5844b0c4d 0x252a1b1c2d906c5 0x3d46454785889e 0x1b1455b8c0915a6) (w 0x1d243a786cd0d4e 0x1914465478d8702 0x1e16190854f0f0a 0x11344658181194d)) (q (w 0xa7c00380b308a2 0x1e14448856d04ca 0x213c1b188b11532 0xc6c3ee82d90606) (w 0x219c18c8819050e 0x31cc34940b3861e 0x206405983931196 0x213c18788670632))) (q (q (w 0x13fc4c740b38606 0xe4e40c8867050e 0xc0c18c830f109e 0xafc075800b119a) (w 0x82c0f182d9055e 0x147c46585211122 0xc6418783928017 0xc5c24487dc8727)) (q (w 0x79c2e788191562 0xab44278393119a 0x17e400586db1936 0xb6428f820b1196) (w 0x5c36303c6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7084252354572324438041),(1,8117405154332609020028),(2,163421384845592134983488684036),(3,1144002826306986102),(4,529896673720650313291829190789),(5,9371995454063859015833),(6,14631403653),(7,4538385486423817601092),(8,68726255525961),(9,105564659351577),(10,14631403667),(11,14631403683),(12,118761215754336),(14,532505),(15,16711630906),(16,70125113998057619821215897),(21,30528992835895347489480709),(22,15385147566807594008612),(23,574463724614195485673014730855),(24,4612231018859995815965),(26,13909408017818669260806),(28,8560176560494236450949),(30,136904567095398),(31,2804112281281264459785),(32,9334597501729909579796),(33,162738995732487),(34,3763460089245669244944),(35,13423403111),(36,136903694753961),(37,1117020815994978407),(38,15369789542),(40,139650124718138),(41,4612140932571649671200),(42,15384913344988327419909),(44,1612428861244219433),(47,9740061028098951421956),(48,9740205143287027277828),(49,9740205152083120300036),(51,70126147015730145602445445),(53,69217792390001097794855014),(57,1531292598621413401),(58,9372067511658098139238),(59,972888033383817312),(64,1711436585059000412),(67,968389382096076896),(68,815244452360388652),(69,105564660236332),(70,1823983139865886726),(71,1071984269831225446),(73,7674714822310257369228),(74,1914170042116341808),(75,8560307181928007909478),(77,11678236816),(79,1896084170720714788),(80,968389381894381664),(81,237703832053155936910962663430),(82,89464975294995695208267793),(84,1657385143259897873),(85,237708969987889299084955287558),(86,12986944727636202749969),(87,1396180759630569497),(88,3726656679140393558086),(89,76776124629454081976770713),(91,131403519107230),(93,4612172460518827106333),(96,864790644794761260),(98,13909408048055306428475),(99,1071984269830963302),(101,117659757953175),(103,990912328639078547),(105,85837127659278206108901395),(108,59485042142225497149419964613219368964),(112,1071980969417031782),(113,95668720124007),(115,128108474212454),(116,1657385142790397997),(119,563003284097818653),(120,544983388030222384),(121,136904835670118),(124,14021128846212858413101),(126,202317387407369),(131,9187505468939475034215),(133,86871620378770),(134,117658348609682),(136,25234964660),(137,8449577170191053504614),(138,1711507508525244445),(142,465552803321273189368193285553768548737046),(145,125909316288644),(149,1139536611417333862),(153,4464643538426658177049),(154,7220787912107812699934351209578500),(155,864793944939560988),(159,1121506820281802854),(162,102763159234220713580961821),(165,9187509992330311286880),(168,563016481794465851),(169,1585320401322631191),(171,1121522212303380582),(172,1121501872479477824),(173,1261042532360593428),(174,163421384956286111873895546884),(176,7969822189595405746312),(178,990912328639176863),(181,1531279404146696212),(184,563005484597583892),(185,544988883306356756),(187,8782464117575845374360839639957508),(188,13577938670708035428397),(193,864796144299262113),(194,16040583271),(195,208915598368813),(198,1044959371652358246),(200,88521357631584),(201,106114550341785),(202,88521357598816),(203,106114550341728),(204,128106594902118),(205,88521223381088),(206,88521223315552),(207,968384431072108646),(208,88520954880096),(209,106113677860960),(210,106113677795424),(212,7084274890716363227233),(214,4612140935320965455897),(216,11437512811483008221231),(217,136904835407974),(218,4612118411824532512793),(219,124825317383253220443627555),(220,8560307172579944472678),(223,1333091881000968227),(230,56826951243935376399795333594215399428),(231,2535568617569611725198221054779412),(232,9297974257601974780028),(238,70124486732196270763475077),(240,563016480653156393),(243,563016481794121773),(246,136902688022681),(248,138551418126364),(250,175926222757905),(253,94905178124557991190765603),(254,102262970998904),(255,175926222905389),(256,10847144907794660253730),(258,92919941062758),(259,96218610196582),(260,77077802695555673788579942),(261,128108473950310),(263,175926223028265),(265,1044959369504800839),(271,60755311598653848641806438),(272,4612172441275964211226),(276,20771641897878173663428691559058915334),(279,5111783783479126996225695233024133),(280,1396172513696243753),(281,66524816064557),(282,9297915653625099952168),(283,6085460716632877279920251086323741),(286,8412580083309285474341),(288,6085460710890110692861538700902412),(300,68613218786218541195608166),(305,102266461061291),(307,66524816039984),(308,8338788606713825362083),(309,16040419431),(310,990910678230573152),(311,563016481794523195),(314,886463599936526388546416984099),(316,1657385142790250541),(320,68727597277213),(327,208915598762029),(329,97318390276254),(330,106114751733918),(332,563016480653541412),(333,3984960646214058582038),(341,4612181469918313087024),(345,119860459159732),(349,14500744178934429007908),(354,75264081780617516919496806),(355,136904835899494),(359,1603350193598963717),(371,139100368601146),(372,131407277514854),(374,1878069770868596777),(386,9187509981884951339110),(387,16980074540),(392,15235047526),(398,16979828780),(401,1333121018059104294),(402,846781817947980025184741867536),(414,140203772993638),(419,837738258221244461),(422,421986028052827889640198507912934802243634),(428,3726634156192105267220),(430,108312768168068),(431,128107467563177),(432,116009349562500),(433,1031423831812808851),(438,15237573619715274326075),(441,11953940561512800755716),(444,864793391426134080),(445,112163609419908),(446,70126110225834137407783044),(449,179226167279687),(450,179227241021511),(451,1896081970354823209),(452,118210990497894),(453,17114292368),(454,131407277252710),(455,196819494387759),(460,17046896705),(461,3166831053069703132748883200831401373210902534),(465,1261061227816394777),(467,53332152655897),(468,7221072671868525058069826462589026),(473,21762362033678585266511876),(474,61146678544042320883858389470298701830),(475,19948973277232295430979588),(476,309517956370640773950334025734),(477,1824016129241743426),(479,120407396073604),(480,1783450743219552262),(482,6287839150930852826277568493780996),(484,7646760600722744304602854602252294),(487,107605466447052119063502884),(488,11843264599019292565545),(489,1121506820281933977),(496,1783483732595408962),(497,19948788832309556472315908),(498,1765436344710070278),(499,1805968741356404742),(500,114912656949392),(501,900808995714924616),(502,8449626709787021705349),(504,14499438098204489588742),(507,9297974263098257735804),(508,1841997538375368710),(510,12396644407632368042000),(511,114912724066400),(512,114912723607648),(513,114912455172192),(514,1576312652513886238),(515,136904567357542),(526,1603336998251429909),(530,1837526928123854914),(534,1769972933713297474),(539,1540295949585793043),(540,1927609366770057252),(543,119311441666144),(544,136903762042976),(545,119311441272928),(549,136903761928288),(550,119310501748832),(551,136903761535072),(553,1117012018962432097),(554,977398780306587745),(557,563017030409355332),(558,136349643374657),(559,1441205211434975261),(560,1270060728543592475),(561,1144051206966386752),(562,15238541878789134327828),(564,15238159087667168165958),(566,9335047916674335113280),(568,12986944727088997072925),(571,563016481794465821),(572,1612353544966168646),(575,563017029469315092),(576,1585320400316006429),(581,554009281868636196),(582,139103053766752),(583,121510732996704),(584,61146678561387988617476065163821121542),(585,139103053652064),(586,9298154421375527026716),(587,139103053258848),(588,2089063),(589,1135028616763637789),(593,1576312102422495262),(594,1648378493627318318),(595,4464562479132534087705),(597,1806001730732261442),(603,121510599204960),(604,120960776274016),(605,120960775880800),(606,120960239009888),(607,8117504251668567629920),(608,990910679237263456),(614,1121522214451314790),(615,544971293200818208),(616,7969961829224621981798),(618,1121522212572176486),(620,1819515279467397166),(622,9298280537558255640601),(626,37783433354955438107951140),(634,614089594669226564500239564920),(635,4612230990270545764358),(640,1333090231464960005),(641,136903627710566),(642,1121526064956604518),(643,1062975419631042662),(644,1062975419899781222),(645,1139547610291576934),(646,118761685459091),(647,545000430460428336),(648,136901547073638),(649,1062977070777794662),(650,8781695138458540515430),(651,17114341479),(652,9187509982984194261094),(653,136901345747046),(657,1121506820483260512),(658,968389382095683686),(659,106115019767866),(660,139100367978524),(661,229256563752980),(664,175926223003696),(665,4464643526332030230569),(666,15495746963707577983021),(669,1751958535203815490),(671,544994933908971565),(679,3578997148810740105245),(680,1711436586065633357),(683,262470491963644309505084358662),(687,139102986543277),(688,130307430383661),(692,6862751811351320469552),(693,1711436584387452957),(694,8449514108801221181593),(695,1121524407165812776),(696,7933005282983690838118),(697,19948788832312304915841028),(704,1657464857853296688),(705,1657385141381111849),(709,1783634368037142573),(710,1062975417483559014),(715,170430946590758),(716,1031432078418583654),(717,105561103065152),(734,58035302093314102133620800),(740,1783460091014545414),(749,563016481794121757),(752,1441205211434917913),(757,107606942294677603977076756),(759,9298023790597852897344),(760,7261357683376508504022022390677508),(761,14499438098204019703812),(762,8449590678241492107427),(763,136904567169193),(765,6490633545776634918179284158119942),(766,12101501001654193168409),(767,15089733908562725355524),(768,1837526928593756226),(769,14610114065644726231046),(770,544991085148274708),(771,15089873537195483340806),(772,1071982616738316390),(773,3514709),(774,4464643549974147907620),(775,3547417),(776,30529029805961730265759748),(778,3252489),(779,3350793),(781,29015916919841163728584713),(782,262470491963644302907209203716),(783,129660319644891343849947155),(784,15053106174029839482925),(785,136901546942560),(786,120960775356449),(787,9187509982986476257382),(788,1540287703248609305),(789,129661795582611912733114394),(790,1585320400517308441),(791,126035018231859363464044579),(792,1535796200665292868),(793,1585320401456848925),(795,563005483121074224),(796,136901345615968),(797,3514649),(798,1121506821087338598),(799,1657393387718156329),(800,207262304395309),(802,544983388030197805),(803,3416349),(804,3547421),(805,563016478304510011),(807,15532708014095745040434),(808,1765463836863447070),(809,136903627571296),(810,136902688120985),(811,1585320401322614801),(812,120957017260113),(813,3252519),(816,70126146975193350909665413),(817,6789194545579271716903),(818,563000536325267497),(819,3547433),(820,3219755),(821,186923150942227),(823,3416365),(824,37783433323401100503883788),(825,3547437),(826,35665156524189462820978696),(828,463906499908223017),(831,3547447),(832,3383611),(833,70125113998057619821199513),(835,9187509990683191869542),(838,563016481794465889),(841,545000430460428333),(842,3579082721601907982368),(844,1873550777474687008),(845,3252549),(847,3252551),(848,8560226109437931724809),(849,1121514517668733024),(850,815249400431583365),(851,3449161),(852,3481969),(853,3514697),(854,120960775757920),(855,13577952109486422892585),(856,10957802869084200968217),(857,8154447287659701805158),(858,4612172460518357344285),(859,3514711),(860,56629211389993),(861,124259512541362),(865,207266331197508),(866,3449173),(868,563009332552376345),(870,3383639),(872,1139536613565079654),(873,1947311887884293657978207954206726),(874,3187055),(876,1031423831544315944),(877,139648849559684),(878,1031432078150107238),(880,1121515066820468838),(882,1441187617906696224),(883,37783396506484043696807942),(886,2150123604822501335320604474130436),(888,3514721),(889,136903694819430),(891,1116981777828708472),(892,2150187987981889525463080228667396),(893,118757994004561),(894,1585320401322975264),(895,3449189),(896,4612235516962333802532),(899,1661864000788758560),(900,11807064678409768927261),(901,729666712316706881),(902,139104060285024),(903,1134996176338190460),(904,8781695132960982376550),(905,64683287197444554772152345),(908,1026913082406707240),(914,124826092412248034099478578),(915,107598862544213225643982853),(916,3984933609221654970397),(918,15237560108916392214578),(919,544994935318143012),(920,995414278663307360),(921,13577290080341199429677),(922,118761685827607),(925,208915598639149),(926,10920927381589718278152),(930,1603338098971090985),(931,1139538264443166822),(933,13135613063734913171476),(934,12986944727637813633053),(939,36574359961388217981575209),(941,4612231018860734324765),(943,118761014427744),(945,563016481794523233),(947,65288783368158364619047008),(949,70125667436400930001584260),(951,114359947493469),(953,534855083523274103454310801556),(954,761200156850913382),(955,463918595274252313),(957,1657439570226421801),(958,136902151053414),(959,972895730300870809),(960,1148554809546645688),(961,463906499706855465),(963,119860459208768),(965,4612235513112163622941),(966,63308215658810748692219287814187647049),(970,66524816039981),(980,119860459044908),(986,1603336997580415012),(996,9335169524312118607992),(998,1657456061022019632),(999,119860458913820),(1003,125908175700070),(1012,8560320698774136848516),(1029,12952371228),(1033,14631403700),(1043,1139541013222342836),(1047,32644723700687040875364377),(1053,1603336997580415017),(1056,3984960646212581957673),(1061,12483231802),(1077,1657384041869320233),(1078,136903694753973),(1085,11807064755925338685472),(1087,12101564071840387219524),(1089,911234489611508778457467584558),(1102,136354073247864),(1104,138553096503420),(1106,3726679192189721223204),(1121,90673421170501635002310673),(1128,175926223003693),(1130,1121523864054538393),(1131,1540278906820018201),(1132,1531289301026570313),(1134,207266331418721),(1136,102763159310793453997727764),(1137,105011481157673),(1139,563017031751745644),(1140,208915598770235),(1142,105565935583377),(1144,3416405),(1145,3547457),(1146,3481957),(1147,14647012050793696116740),(1148,1477236208484032520),(1152,545000430460452896),(1153,3383607),(1154,973105498120805273975304290310),(1155,1657385142522028080),(1156,3383655),(1157,3984960646214058582054),(1159,193520556679200),(1161,3416445),(1162,3121473),(1164,9187455939787927240776),(1165,4464643526332030255136),(1167,229256563482653),(1168,208915598884893),(1172,3449209),(1173,1585320401457127453),(1174,563017031013466160),(1175,2892117),(1178,209461327560736),(1180,2089023),(1181,125908175700131),(1182,138554371711148),(1184,1603350193733672996),(1186,1585335794821365792),(1193,977391630326628438),(1194,833265447134494760),(1195,833265447134036008),(1196,1121522214787023001),(1197,101716168220792),(1198,1121523864054440089),(1199,1121514518205628585),(1200,101716168220736),(1202,66526628208708),(1204,23958855798),(1205,545000431601352724),(1206,1121506820483260569),(1208,139100368142364),(1210,1715924790516719648),(1211,186922815750164),(1212,544988887400390688),(1213,17114341563),(1214,4464643543924618797076),(1215,3416421),(1216,463926292795432980),(1217,454916893577682985),(1218,66524815949856),(1219,4464598511229094699049),(1223,25233924199),(1228,208915598680123),(1229,208915598368797),(1230,545000430460338208),(1232,1441187618846277664),(1235,16979435613),(1239,3080313),(1240,1711436584656273453),(1241,136902687924377),(1244,136902688022697),(1245,1414197357566189594),(1246,1396180758221234195),(1247,1062977070777671843),(1248,136902688047273),(1250,136903694753945),(1251,563017030543646756),(1252,4612235516962065235988),(1253,4612100385331193708576),(1255,1540295950055694358),(1256,1657384043010195473),(1257,1657384043010334737),(1258,1603340847884836900),(1259,1556660),(1260,68727597391901),(1262,68727597735995),(1264,4612172460518826811417),(1265,563017031013466192),(1266,103372455699943674038108185),(1268,170432221560839),(1270,563009331411771440),(1271,68723839295533),(1273,229256563753028),(1280,8560320698774203957381),(1282,544953148775776276),(1283,1396180759630700585),(1286,8707908163813707972808),(1288,136904567357641),(1290,136903627571353),(1291,136903627645081),(1292,1441205211434950685),(1293,1878056576125313060),(1294,1531279404482240532),(1295,13135613059884407619604),(1297,12544240887016072650772),(1298,2150175607069896720337866078683142),(1299,1603340847750389796),(1300,1603340847884836937),(1302,4612235516962333753412),(1303,13171304057792448725017),(1304,22817562644),(1307,10330613570576129957913),(1308,66526628208660),(1309,136904768495797),(1310,207262304419888),(1311,544994935452770340),(1312,544988885588246557),(1314,7464194158209324258287834796113936),(1316,136904768495785),(1317,13208400242012121243718),(1318,544988885588221981),(1320,208915598884965),(1323,4612235516962333802564),(1324,1603350193599430724),(1328,563009333223882800),(1329,4612172460518357049369),(1330,1896074823529676868),(1332,563017029805293588),(1333,4612235516961393713177),(1335,1333122117772058632),(1336,1612345298226036777),(1337,186925231865876),(1340,1531292599292936212),(1344,1612349146651205673),(1346,4612172462718655553572),(1347,982944339723124794798035222532),(1348,1711507508860788844),(1349,563017030140878868),(1350,3407993),(1351,68727597883489),(1352,3984857048028190998536),(1358,175928370536479),(1360,25233924183),(1362,14056968488198980911154),(1363,208915598770273),(1365,18444864046566870888793636277804122116),(1368,563017031751745628),(1369,1657384043010400304),(1370,207266331328604),(1371,1540295949585793046),(1372,139099831992344),(1373,68727597793372),(1374,68727597662253),(1375,186925231865924),(1376,3726679202635618353160),(1378,4464643549974147702820),(1379,563016481794523228),(1382,11438129874453697806377),(1383,995415928669397190),(1384,4612235513113438920749),(1385,186923151450132),(1386,1878069771338743828),(1387,563016481794465884),(1392,4464548950738714566685),(1393,106115422715932),(1394,140203706032315),(1395,65289410679062857581273236),(1397,4612235524110300315745),(1398,1585320401457340448),(1402,13208400242012121243686),(1403,11585951426612830773289),(1404,208915598516269),(1405,1049464070926041191),(1406,1441187619047579689),(1408,10920657160113913798661),(1410,1396256078056275993),(1411,1139510223070298156),(1412,112163609419925),(1414,8389353540),(1416,10920801280799883427865),(1418,1603340848153272388),(1419,229256563884124),(1421,1477290084553793604),(1423,114912656949385),(1425,1603336999258365988),(1428,124256760553619),(1429,1531277205123080217),(1432,2089071),(1433,13134568224772871004201),(1434,139100301926428),(1435,1535786853340037156),(1436,4612172457769041264672),(1439,32644723813294625893433412),(1442,186923487027220),(1444,195720251220004),(1447,1603340847750127651),(1448,186922480279572),(1450,186923352809492),(1452,12544240887016072650777),(1453,1333156202632519718),(1454,4058644019924580040736),(1457,105564659392553),(1458,138554371571889),(1459,10920675176161690656776),(1460,869293692451397733),(1461,22817767491),(1462,9297974255401676275756),(1463,1769950940862922756),(1464,11437512782894900437014),(1465,1333156202632519688),(1470,56631627194409),(1471,106115019145244),(1472,1261061224058265608),(1475,1531292599292821524),(1477,186925366075460),(1478,1396172513494917161),(1479,1878056572702367749),(1481,534854781291796676850608128145),(1482,9335097462318087569571),(1483,10330613578271906013204),(1484,68727597793339),(1485,96725650673923516201844767),(1486,869294242274418747),(1488,229256563753019),(1489,1333126515751460900),(1491,1603340297994346537),(1492,124825944748214654507376690),(1493,563017031751745633),(1495,124259512262803),(1497,1121524412400320584),(1499,12987070831176628543513),(1500,4612122907727376916505),(1501,124826092412250233525387314),(1502,1585335794820915217),(1503,1116992225403764856),(1509,9150400305012298367096),(1510,13135613063734913368132),(1512,3726571092053426774024),(1513,3025572286608399564808),(1515,544986138285416453),(1517,13134644787066249257001),(1518,563017030409199652),(1519,136904567095465),(1520,2941239),(1521,136904567070889),(1523,1540295950055694406),(1524,869296994811068444),(1527,13135613063734913212436),(1528,563016481123303444),(1529,1711436585126076507),(1534,1657385142790258733),(1535,534854781291756143354450206856),(1537,1585320401457192992),(1538,208915598860396),(1540,12101528030949210136584),(1544,25502392427),(1547,114861087508179586625798212),(1549,1603349094557589572),(1550,98967321321521),(1551,12544155302677281153037),(1554,2924665),(1555,1135043460841013357),(1556,136904566972569),(1559,125909316518055),(1561,136904768299161),(1562,2629753),(1563,66524816064553),(1564,4612172460517820334112),(1565,1531279404817817620),(1567,6004246896784072951436411433779209),(1568,11806353092075116109849),(1569,1441205211435065373),(1572,4612235516961729691716),(1573,4612235513113438994505),(1575,119988433544692036161126406),(1577,25502392397),(1584,117660630048832),(1586,125358687838308),(1587,117661166919752),(1591,17114341561),(1592,1144051210186719272),(1593,17047683191),(1594,66524816064544),(1598,32644723813303971742269508),(1599,1026930677746540588),(1600,21475369007),(1602,119860458881048),(1603,8560320698774472695972),(1606,563000536325292077),(1607,9150400301163202388088),(1608,188030850613255),(1611,102816484261916),(1612,66526762426390),(1613,6789217068525211033733),(1615,207266331271260),(1616,9371972878887090569308),(1617,102816484917292),(1619,545000430460313632),(1620,1603336999258103813),(1621,124258908332213),(1622,9150616484391481917560),(1623,11806208975237772714001),(1624,12549718044),(1627,136903694655641),(1629,815243894483910684),(1631,13577258555143807836205),(1632,563009332887920665),(1633,828761848245592211),(1634,9297974253752878801020),(1636,118487348426660913416306710),(1637,544988885588361245),(1638,1144013822027309205),(1639,9372067485267738280008),(1641,15237560108916391952403),(1642,237708971094869580593655521284),(1644,136903627710648),(1647,99514124288044),(1648,815243895423434780),(1649,25502392411),(1650,1531279404146728989),(1652,10920801280799883444249),(1653,195720318328899),(1654,9335119980317432447020),(1657,136901614182424),(1659,973114566983057902888948908036),(1660,202326045212720),(1662,111233572112012157292773392),(1663,1531278305306116116),(1665,6004246896784072951435311922151428),(1667,905332938588864598),(1668,1531268955497537563),(1670,229256563826765),(1673,10478187500625012670484),(1677,186923151482900),(1678,1891572323413663789),(1679,1531339878292496409),(1680,1585320401322639377),(1682,544988887064485913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2c3ee84f710cd 0x232c4408797062e 0xe4c0f388188727 0x13fe61488cb18e6) (w 0xbdc3ee86e710cd 0x1e5c27f884f0602 0x30a463988cb1102 0x1c45ca86da89ff)) (q (w 0xb6405982230cc2 0x2e005836303c6 0x2e00584ff1199 0x188a059c3211995) (w 0x31f227fc8cd0022 0x113c26283810a92 0x285465b851b1162 0xf4c448836905b2))) (q (q (w 0x13fa2fcc00b1182 0x22442fc88190632 0x2c46082d907a6 0x23c44bf8bcc89ff) (w 0x1b6e0e1861c8bf3 0x103420780df083a 0x23c44bf84210852 0x1e4627f8c728f0b)) (q (w 0x1e6627f88cb0b72 0x1f7418b80f91031 0x23041b486c30912 0x1ce4489897f0016) (w 0x11d424384248f5b 0x9406b84210bfe 0x139c58a85950992 0xda426f8bef004b)))) (q (q (q (w 0x20643ee8549090f 0x1eb446683190636 0x1e6439c88f112fe 0x2c46088810f2e) (w 0x12242f188cc8bff 0x1b6a3d6c53708d6 0x23323d8c5550a82 0x1ec440c83190726)) (q (w 0x1034207841d01be 0x1e5c3d684210852 0x13fc00588c11102 0x154c18d88cc8727) (w 0x2c46083171032 0x1f744b48392883b 0x1e4427f88cb083a 0x13fc4b488ca8727))) (q (q (w 0x943a547ad8f22 0x22043cb87ad09be 0x961c9800b1182 0xc04139850f109d) (w 0x664186822310ce 0x137c27384c5037a 0x232c00588c105b2 0x25a4038879109fe)) (q (w 0x232c1c980250fba 0x17fc448879109fe 0xe4e1908c74804b 0xc0c43380b3109d) (w 0x2ce27f88cb061e 0x233457585cf00a1 0x13fc465841d0636 0x327c550441d8f22))))) (q (q (q (q (w 0x13fc465800b1182 0x143e20e87dd08fa 0x1f7428780b31199 0x113422388b1083a) (w 0x213a059c5ff1122 0xc6418188190d26 0x13fc465830f10ce 0x103c30e450f8f22)) (q (w 0x333468d84230356 0x1a4e440879701a2 0x154c0d4830b1031 0x58409485df000e) (w 0x1ce448980810d26 0x11f428788cd0b66 0x232c16c841d0fba 0xdbc038879109fe))) (q (q (w 0x2c460802506e2 0x1e2ff88910166 0x13fc465800b1941 0x234440c41a98f22) (w 0x1076181884f0632 0x68c43381a9119a 0x1c400382d90252 0x2cc2d9874311e6)) (q (w 0x13fc46585ff1122 0x3642b841a98f22 0x108c0d584c71162 0x344666869315a6) (w 0x16cc39b89090352 0x13fc46588810f2e 0x23041b8836f0f22 0x224401283650016)))) (q (q (q (w 0x3ac3b3400b8bfe 0xc3c20e8866804b 0x1f740058489119a 0x16cc3a188f3004a) (w 0x232c16c80b3000e 0x2244038879109fe 0x1ce43cc40078bfe 0xea2003c00711e2)) (q (w 0x28a2005c3ef0aea 0x25fc35584f910fe 0x1cdc39c87411212 0x961c084c506d2) (w 0x1224059c30f1199 0x219a0d4c0db0852 0x1eec00e83a9861a 0x6a43ee441d800e))) (q (q (w 0x7443388f1083a 0x16da0d4c0070f76 0x22c220ec8cb18e6 0x1a8c28d88910c52) (w 0xb4c4d788cb0a46 0x1c3dd801d10ce 0x13e60d487390d9e 0x8342e0801118e1)) (q (w 0x1eec00e886705a6 0x1ce427c841d000e 0x7443380b30352 0x2b520d4c0070f76) (w 0x1eec06d84890a8a 0xc3c433441d800e 0x1c3dd84f9803a 0x143e63885c089ff)))))) (q (q (q (q (q (w 0x10743ee82fb1511 0x1c3dd801d10ce 0x13fc46685451226 0xda428788cb151a) (w 0x219c169820d0352 0x6a600387bb003a 0x219c2fb8a8d1195 0x107600387bb003a)) (q (w 0x244c27c81151199 0x230418687dd083a 0x1c3dd801d10ce 0x1e5c01a40078352) (w 0x24141f241159102 0x13406341a9876e 0x72458040c7858e 0x32a41b7861c883b))) (q (q (w 0x2d3c2eb858f09be 0x33fc65444f98102 0x17ca27fc0df06e2 0x33dc16480f703e6) (w 0x152430641f396de 0x143e2d284c5038e 0xf041db869f04e9 0x2c207dc0ff01f6)) (q (w 0x235213ac40b0702 0x28c08d457581e6 0xa2c53740a38232 0x8b411385568517) (w 0xc0c18788368bff 0x1a4e02684ee8c1b 0x20da0f2c1e507d9 0xbdc09b43ed97d2)))) (q (q (q (w 0x17bc3e2413787da 0x17be07f8c9887db 0x1a7e2098101085d 0x4ca3a5c44d15cd) (w 0x81404b41338b52 0x6142f447678622 0xa1413b83c08f23 0x1e5e20184c084ef)) (q (w 0x6843ccc4030031 0x1f4e23584c08f5b 0x6860d081950135 0x177a3f6c4890a55) (w 0x113409347f18906 0x246444647f580e2 0x1314591480592a6 0x77603481dc9013))) (q (q (w 0x13142a285cf14ad 0x4c40968556901f 0x2d5421686509043 0x14a43ed465196a2) (w 0x20ae24684bc904b 0x4a241fc5590029 0x154c5354845806e 0x1234249889c9093)) (q (w 0x215e290822290a7 0x22a42cc44b0de5 0x2176288877d05ca 0x2c4430c9a7167d) (w 0xe0420583f5102e 0x170c406844f0022 0x131463f82e5142a 0x30a440889b3100e))))) (q (q (q (q (w 0x2c640a82e50a22 0x2054437ccb70ff9 0x205c008880708a2 0x1ff2438c8150f3e) (w 0x20543cf887385ba 0x206243bc8150b82 0x204443b82c70932 0x21ba40cc81510e2)) (q (w 0x1e7c40c886f889e 0x124c3d44819902a 0x21bc40a47a9891a 0xc743df486f8f3e) (w 0x1ff2438c47d0f7f 0x21fe40c8877861e 0x21c434a81810f7d 0x170c228880716c6))) (q (q (w 0x20543cf80b10fbe 0x21fc400881910de 0x2c63cf881510e6 0x1ddc34340138026) (w 0x1a1e106842b0722 0x4c3cfc2d70ff9 0x36c4054819902a 0x17420580ff17a6)) (q (w 0x110440680130162 0x2054225880718fe 0x3fc14d885c90df 0x20442a2886f0fbe) (w 0x203422588070162 0x17dc42ec8150882 0x1f7a437c8150026 0x217401e886f0eee)))) (q (q (q (w 0x1104225880d100e 0x170c40c88150162 0x4a40cc819102a 0x206440b801390ee) (w 0x11f406d8ac09033 0x21be00e80b090bb 0x2dfc17b8bb90ffd 0x205c40c80b10ffa)) (q (w 0x206643788010026 0x2002438c5c11029 0x2052439c86f1016 0x21de40c880719b2) (w 0x4c40b85451981 0x21dc40688730162 0x204428e88708027 0x206440388150026))) (q (q (w 0x205443788010f3e 0x2c622687ac8027 0x16323b3c1990ecd 0xa9c669479f8112) (w 0x202c2ed87fe854f 0x176e00985a905ee 0x14c45cd83b90bb1 0x338c3ff82a30b9e)) (q (w 0x1a0440187651962 0x244c3a188f30e6e 0x16dc01a88010e72 0x200c3b285db1002) (w 0xf821dcc0130b52 0x1ff21f0c5cb0b9a 0x6342bd43b98772 0x63629b84eb09d2))))))) (q (q (q (q (q (q (w 0x13a6026856309e5 0x176e19086250685 0x156410d8b1f1055 0x121c408808919da) (w 0x14a416c85e30a6e 0x25fc16487fd03de 0x1cdc39c890311e2 0x11340b489af100e)) (q (w 0x1f7c04585db0686 0x16a44018765051a 0xc8415180130676 0x2263d4853104e6) (w 0x2260448c430f7d 0x22e16c807110ad 0x4c044864b102d 0x152c11440899006))) (q (q (w 0xc8415185a911ce 0x30d404442298b9e 0x8c10c40138026 0x14a661f82168113) (w 0x18722a5c1891a41 0x2894192447988f2 0x5d4194891a864b 0xc9c0d845db8b52)) (q (w 0x14be2978bba8363 0x4e00983070ffd 0x4c1dcc3b9102d 0x239c4bf8c1a8027) (w 0x18962da85450e72 0x11be2e6846f1561 0x70416680a501f5 0x7cc2f98b6f04c2)))) (q (q (q (w 0x29c44de83830d3a 0x2962d481f91502 0x2c1a07dc17b12f1 0x4e3fe83b90026) (w 0x9b2010c2070041 0x12740e641c1889a 0x7ce4c387e0839b 0x11b2136c28913a1)) (q (w 0x11d42104289891a 0x2dac3c243b9881a 0x15542a088f106d2 0x103c206861c88db) (w 0x14c4426440d8842 0x5d40c483e48aab 0x12d422c84b28c97 0x23dc08183c088b3))) (q (q (w 0xda41b780d88207 0x218413a40d9898a 0x12ce1c084c506d2 0x15243b2c3130025) (w 0x1ea628b87dc8f0b 0x27043e547ad8efa 0x19ac5f984f88f7f 0x11ec478897f1226)) (q (w 0x1a741f889c88cd7 0x2c141c28593054a 0x19ac33b86cf11ae 0x13e21c2c5450816) (w 0x83a27cc5d70b9a 0x2ce23efc5df122a 0x2e442247fd8302 0x2e61d7837d075a))))) (q (q (q (q (w 0x1ff21bec5e51069 0x1e441be43ad8906 0xdf641186f3106a 0x6841d7c3ef0981) (w 0x177c559858508d6 0x212c48986a9066a 0x83c4f6868b0d1e 0xdf467987e1183a)) (q (w 0x16c441a831f021e 0x1bce41685450b86 0x1bce37989c51039 0x12e23c8c48d1025) (w 0x1ff61f48813091a 0x23b43fe84930abd 0x4c1be8391060e 0x6045988b5c8abf))) (q (q (w 0x157c1fa831d0f82 0x157e40e831f06fa 0x1e421e8c3d10681 0xf442af47918926) (w 0x33cc40e87e1183a 0x20cc41a85c305c6 0x20b41be831f0de6 0x312a1e8c9d7021e)) (q (w 0x102c1b484210c62 0xbe617c80128abf 0x1f8402e828317a1 0x1e8418980130092) (w 0x12641984d707a2 0x36c318c3150f81 0x1ff641d87648de7 0x1b1c3be88f50fc2)))) (q (q (q (w 0x20cc379816b1302 0x20a4205844f0f42 0xf42024c0490882 0x743d0416b889e) (w 0x12440e816b0de7 0x1124379404989ae 0x200600e881c8fff 0x23e02682c7011d)) (q (w 0x33a432e89031599 0x2b9440d82a303f2 0x1ac410b465d9002 0x31c04781ef06fe) (w 0x23e3e6805d0cba 0xc7c1978b8d1035 0x1c7c48188010bd2 0xc1426640c7811e))) (q (q (w 0xe741bf8365018e 0x23c39186a70bfa 0x23e02e820d07ea 0xfd439186a711f1) (w 0x31e047882d00ba 0x2aca182c7850b01 0xc14419439d8a8a 0x20041fa8305873a)) (q (w 0x23e063808f105a 0x25fc0088b691451 0x17dc416877d0e42 0x17dc41683051002) (w 0x20041fa808f0fc2 0x31e28b8800811f 0xcbc16582a31035 0x21744054305863e)))))) (q (q (q (q (q (w 0x1df43f0805d0506 0x13360478801018e 0x2edc37a860f146d 0x4c189883307ea) (w 0x23c2fb87e10506 0xc4e266882d1002 0x17dc3f082831015 0xc4c04784cd105a)) (q (w 0xa8c552408f9002 0xe143f043138b9e 0x207c3b485c105c2 0x4721c2cbb31002) (w 0x10bc254827b0942 0x18ec35b857b0afa 0x102c33d867d0d52 0x25ec40d82a3160a))) (q (q (w 0x1e143f082090aca 0x20b41c288331492 0x2ecc2d780ff1002 0x474637803c823b) (w 0xc142f4411d9002 0x16bc07f88010413 0xdfc46b86d70cfe 0x20a420580c7023a)) (q (w 0x23e0478823088a 0x20a407f85af0411 0x31e400808f0882 0x4762fb86870fc1) (w 0x82606a84850c21 0x10845c58a5901ba 0x102c478897f143a 0x19dc063427b86d2)))) (q (q (q (w 0x474416804904f6 0x112c41188010ed2 0x12604784411052 0x20040248c6f0b85) (w 0x23e23e86308093 0x108436388f50ff9 0x12cc3be87e1011e 0xda41fa840b1066)) (q (w 0x112441188290022 0x20b41e8816b08a2 0x11a2047c0490f42 0x23a063c5ab0702) (w 0x1243d082e30f02 0x208c228837c811f 0x5ae20383d0823b 0x144213dcc2909a9))) (q (q (w 0x2cd2171c5b112b6 0x1aa4357430588fa 0x4c18284210d8e 0x20cc17187e11306) (w 0x9ec416801106d2 0x1ffc22788290816 0x23c40e849902d6 0x12602487a1023a)) (q (w 0x11ec2eb408f906a 0x5ae22085be823b 0x187406a815b0145 0x2e3c2a8848908e6) (w 0x159405440a39226 0xc7c19485ed0aae 0xd241478c5319c6 0x244c35481ff0682))))) (q (q (q (q (w 0x1d0c39c873f11e6 0x44206ac2870a9a 0x2acc1da4111811e 0x1da406a883482b7) (w 0x35640e8111103e 0x1614194801d0155 0xa1c01a8ca70682 0x7fc39f86a90a9a)) (q (w 0x16a42db874311e6 0x7fe26585348157 0x1f3a147c54d0af9 0x1252171c8a1092e) (w 0x1e92171c2e30926 0x3bc3cd430582b2 0xe1600e879c86fb 0xc8435c81570fbd))) (q (q (w 0xed623d888e82af 0x1eca1e8c01d0f5d 0xb0c1a04445803a 0x75e0eb801288d3) (w 0xb8a0a5c14b080d 0xfc466442e3891e 0x19340c7447381fe 0x77c341418f87ce)) (q (w 0x169452541df8a42 0x125621f8076891f 0x95e2c282570af5 0x1e7224bcbe3011d) (w 0x151459c828d19e6 0x23c17f884a8953 0x15ac00985b11336 0x6041a4868b1226)))) (q (q (q (w 0x125c3ce87a5051a 0xc6618c8012892f 0x2802265c3871a39 0x4a266c1eb01ce) (w 0x153427981e983d2 0x124c64244d58a6e 0x78c6434517891a 0x145e28b85e28a6b)) (q (w 0xc3c3d2828719f1 0x159455c80130f42 0x1aa43dd85e50a2e 0x1e9414383410d1e) (w 0x2ae400987a1061e 0x145e3dd85e9063e 0x2ff22a8c54910d5 0x23cc38445818506))) (q (q (w 0xa0c00945bf8e56 0xff41fc86be8bdb 0x18c618188468bfb 0x14dc2ad85ed0af9) (w 0x17d62fa80128bdb 0x32609380c90251 0x12a093c32110cd 0x87610d821d00e2)) (q (w 0x1c5407e8c090949 0x18ee2bd842d0aae 0x6425d83d507d1 0x108406386c08cbb) (w 0x78c15682be818f 0x9662cf82588cf7 0x12ea33ec0db1471 0x6233fc1a30886)))))))) (q (q (q (q (q (q (q (w 0x15c5b3468787d2 0x108c2ca8b3280af 0x4a357c8f112fe 0xc5c009430b8616) (w 0x76e0ed8012862f 0x4a0eac1d50025 0x156c00942ff85fe 0x15762ae80128ab7)) (q (w 0x8e2127c24f0025 0x8ec14f42398476 0xa7611d829c853f 0x4a14bc2970025) (w 0x934009424b8496 0x158e11d8562849b 0x98a041c23b0105 0x8ec5b142638476))) (q (q (w 0x4ae09580128d63 0x24f211ec23b0479 0x166400946b78476 0xa4e14980128b33) (w 0x4a11dc23b09d1 0x77c00941dd83ba 0x77e1c4885a8027 0x118e16e839908c5)) (q (w 0x13a62e1844f0731 0x118c274830b10cd 0x1116222885e88c7 0x18da02cc90900b1) (w 0x52c2228637851a 0xb6c1c2801d0f72 0xa8c16d83850cf2 0x157c22246798642)))) (q (q (q (w 0x1b5e00e87b9007a 0x102c2628369018d 0x2f7c35c879c818f 0x1eac36b80c70f66) (w 0x170c220844b0f5e 0x1ee43cd84890cf2 0xc5c18c830b003a 0x18e42d882ff1096)) (q (w 0x11fc42d40c788c6 0xc6443285cf0882 0x36c2d882ff1096 0x31c18283170f8a) (w 0x1cd442d46798616 0x215402e87770cea 0x1d2233ac1f9008e 0x217c2a285dd00b2))) (q (q (w 0x1662cd86751422 0x215442f836908b5 0xa8c02c88590296 0x19e42e182db0fca) (w 0x1f142e7848901b6 0x118c063830510ca 0x212c18b83190616 0x1f5202cc5b105fe)) (q (w 0x31e18b88250c6e 0x1e6a029c28d00a5 0x8c222dc7cb0e26 0x1c2a118c6891206) (w 0x219200ac015001a 0x618c83170002 0x3761b880dd143d 0x151c09a84c90819))))) (q (q (q (q (w 0x2d242738a1f09c6 0x1640008304826b 0x16407780c68003 0x31e2d882ff1096) (w 0x4fc447828d0a9d 0x310a077c01d0f72 0x31c41280ef0462 0xc6418b884b0642)) (q (w 0x135c02c85b105fe 0x8c60c084a881df 0xaea206c0110fd5 0x118e00d88f7035e) (w 0x330c15f82af07d5 0xf041f2846303b6 0x4c44e5829104fa 0x1f2c0c0812d025e))) (q (q (w 0xc5c16e840d0022 0x1d3c37f847b01de 0x1d2434082ef1376 0x173c15180591332) (w 0x42d8884b0642 0xa4600887aa84fb 0x44434877904f9 0x400e80590522)) (q (w 0x10361b880d884fb 0x193c27084df035e 0x1d8426285ad0e32 0x135c1e9813f0fce) (w 0xbbc13e837d0dfe 0x1d243a786811212 0xa8c19089990b9e 0xc5c2d880591096)))) (q (q (q (w 0x6be000801d01de 0x28a40f7857709f5 0x6cc10d88d9098a 0x1a448488f112fe) (w 0x1c3c37486eb03ba 0x153c15786fd04e6 0x25b466182bf111e 0xb7423e818103b6)) (q (w 0x1ee419088250ff2 0xbfc18c884b035e 0x16c402c80ef062e 0x1fa20d7c001003a) (w 0x6ce4ac851f045e 0x11ec0c089751335 0x6cc3fc8cbb0fd6 0x212c18c805912b2))) (q (q (w 0x6ce16e85b105fe 0x6044cd89751115 0x1f5445f896d08fa 0xc6402c81b30fe6) (w 0x16c417f884b062e 0xafc2cf81b385ba 0x8be16e8001035e 0x9f60f481db0fe5)) (q (w 0xdf63dc84970f35 0xc5c13e822f088a 0x402c801d0632 0x11ec0ab422f835e) (w 0x402c801d0f72 0x16c417f884b045e 0x6bc22281e90632 0x212c35c82c482af)))))) (q (q (q (q (q (w 0x16c400082ff12b2 0x55c16e822f041a 0x22fc063822e82af 0xc6400081af02ae) (w 0x1ae40d940c78616 0x22fc4ac84d30a32 0x31c072870f16da 0x1bf44978a2282af)) (q (w 0x3bc3fc896d111e 0x1f6c23e818102ae 0x31c07580d100b2 0x221c3a687d081df) (w 0x11ec2958a8b0dd6 0x1fb434c888a82af 0x743d98cb708a2 0x55a0d7c18108f6))) (q (q (w 0x285465b845114e6 0x1e720d9c47b05ba 0x6cc11887ab1382 0x14c2ef874f0d8a) (w 0x11ec00e85450022 0x7f40ab41b38302 0xb7450a895905fe 0x3440d981af06fa)) (q (w 0x16c400e80c70182 0x29a20abc5d500b2 0x1f4420582ff03fa 0x3443cd82dd142a) (w 0x11ec2d8801d018e 0x31c060815700b2 0x7418c87b880b3 0x3bc42540c180b2)))) (q (q (q (w 0xb74076831905fe 0x16c406380590182 0x20da000c30b0002 0x108a02cc2ff0616) (w 0x2dc2060c40f01ae 0x52063c2a302a6 0x743d54015802e 0x3be00e87b8802f)) (q (w 0x23c36686290a35 0x1fe406d8a1d0d82 0x18820abc7b9115e 0x1ddc44841af87f2) (w 0x7e420e41b38ff6 0x75c2fa40a5814a 0x71c2a9802c83af 0x7e615183c4805b))) (q (q (w 0x1120fec5450e01 0x28945f3842f02a6 0x74619879a845f 0x8c628f85f70f8a) (w 0x1e6a13ec2871919 0x1eb43e2801d0c46 0x285425987d086fb 0x1efc1fa80110fb6)) (q (w 0x1f141be801d0f36 0x144411887d50f5a 0xdf600e87c48463 0x8c417282e10f36) (w 0x12416b837c8463 0x682024c7dd0f36 0xb74047437d84e2 0x4431c40498092))))) (q (q (q (q (w 0x25fc41d440f811e 0x1ef404780010cbe 0x1e6c02e873d0462 0x170407987cb081e) (w 0x23c00082830092 0x116a02ec2310f7a 0x2bec0b585c7089e 0xa0c0248391073a)) (q (w 0x250437f872309ae 0x23c00081c700ba 0x4da0b5c2310f7a 0x112c3cd8c41030e) (w 0x135c02485c3020e 0x1bfc3a7870511e6 0x5ac3e581c71282 0x1ef4047800100ba))) (q (q (w 0xfd413e405d8462 0x110422d410788f6 0x188c2e085c30a3a 0x1f5402482310f7a) (w 0x9f409b416b80ba 0x1c84489847b11d2 0x14743e58ab307ea 0xa0c024816b0b82)) (q (w 0x1f5404780010a9a 0xf411887bd00ba 0x176024805d0faa 0x199c1418b110f35) (w 0x3cc3e587b50e0a 0x1f5400081c70b82 0x8c43de8049007a 0x18e4452897082d7)))) (q (q (q (w 0x1ef400081c702d6 0x1f2c01e87d50462 0x1f6c02485c101e6 0x1f7424c808f00ba) (w 0x1762a687628093 0x1cb20b5cab5131d 0x29420d8005054a 0x28a426f82a70e4e)) (q (w 0x240c2d284c5147e 0x1d0c33387371212 0x2964d7873912fe 0x8a2118cc970f81) (w 0x1f1411887c30f8e 0x1d7402487d90f52 0x2ac64b427d8a9a 0x23a43e187c70eba))) (q (q (w 0x16942d987391226 0x1f643d487c504fa 0x5aa055c7c10092 0x1f64055847b04fa) (w 0xc0c3e040ab8092 0x9f605587db02d7 0xc643e042a58f86 0x2ac3ed82a511a2)) (q (w 0x1f642dd874311e6 0x2ae3d487c50092 0x155a152c49d15d9 0x174439242a78652) (w 0x1243ca87d8881f 0x25c42ea88250f86 0x13620b5c16b0f82 0x73430e441b811a))))))) (q (q (q (q (q (q (w 0x3b40348128839b 0x10be4bd87c2883b 0x1c43b3819f0ed5 0x61c217419f8332) (w 0x10be0b587db1226 0x62c04284a50151 0xeec0aa864d0e36 0xd041a487630956)) (q (w 0x30146718c531822 0x1f12054c54d050e 0x1f1c3ee80a9085e 0x23cc0b587db0156) (w 0x1aa439c89130e86 0x1243ec85bb0e7e 0x7457187c48157 0x1f6c0c387c30156))) (q (q (w 0x16ec39c891302d6 0x202c055c0490fb2 0x1f6c3e380c48317 0x1243ec85bb02d6) (w 0x1f0a024c18b0f8a 0x12605580490462 0x158a009c2970025 0xabc49d40ab87b6)) (q (w 0x1aac58d818c82d7 0xd9439f86a90e82 0xb7c4ab87e08317 0x122427c418d8676) (w 0xe7466742318a8a 0x1c3fd828317b6 0x2acc44842978002 0x1aa414b88c112b2)))) (q (q (q (w 0x15ac3a787510dfe 0x1c3fd82830a9a 0xa5e16b80b30002 0xa5c1cec30d0091) (w 0x2f6c07942978c72 0x6b43a788910dfe 0x1fec2e080b30ad6 0x232c16b8001000e)) (q (w 0x153453140b3873a 0x1474448830f119a 0x230416b80010b82 0x2ce1ce88cb0166) (w 0x43c059839910cd 0x2244517883a8167 0x219c16b85c30896 0x1fec14181c7003a))) (q (q (w 0x2cc4658001000e 0x22c422581b281e7 0xb5c35185c3007a 0x23041cc800710ce) (w 0x232c08780b301e6 0x60423e86948167 0x1e0c00f830104fa 0x256444880750c72)) (q (w 0x1fec16e80010506 0x1eec14b8159000e 0x13a203ac8cb0166 0x56416e8891114a) (w 0x71c05987bb052e 0x232c00080751182 0x4fa079c0070ff6 0x23042a480f31082))))) (q (q (q (q (w 0x1eec14b815900ea 0x1fec46580010166 0x14c466f4075800e 0x3ce18b80488167) (w 0x1220d9c0c10461 0x49c29942318636 0x1fec1818319109e 0x1c18788670b52)) (q (w 0xc74024400780ea 0x22040628050824f 0x12400388cd0b76 0x14602483a900ea) (w 0x16ec39c8913030d 0x213c03a8007119a 0x16ea062c30b05ee 0x3144338075022a))) (q (q (w 0x1e0288007119a 0x11ec028c3f50cc9 0xa0c2a68ab280eb 0x1e0038834818b) (w 0x15c208ac447033d 0xecc08d427d86ee 0x1b40648b928237 0x66e0cd8048852f)) (q (w 0x12218ec6d9057d 0x3440758ad308fa 0xe66236848686ef 0x1f9400e81ed0f39) (w 0x25437743a9861e 0xfd42a786fd063e 0x1e7431c818108fa 0x1fac00e8287000e)))) (q (q (q (w 0xc6c1d487e50092 0x2563fb8001061e 0x1fdc000854d0e65 0x1fbc2d5878c8753) (w 0x21b42e084490ade 0xc3402489e10f3a 0x5a41d487e505ae 0x1aa400883f5128a)) (q (w 0x177c3a986f10ea2 0x1fe4000854d08f6 0x21b21d4c7f7012a 0x33643f743bb88a2) (w 0x1241dd879d00e6 0x1d3c36282d7061a 0x42a6847b0bbe 0x1fac3fb80950ff2))) (q (q (w 0x60443d442f8752 0x15342ef875511e6 0x1c00082870ff2 0x193a227c7f70fca) (w 0x173c15f85ad0542 0x113c0248ce101d6 0x6f40e581c301b2 0x1594262894109be)) (q (w 0x4fc28e857d0fe6 0xa1c3ce895d12aa 0x1fac21787e5003a 0x242437f86a90752) (w 0x177c3a4874f0ea2 0x15343b087e708f6 0x1fdc00080950ff2 0x7431c879c81b3)))))) (q (q (q (q (q (w 0x188c3ce43a98fee 0x17743a786c500e6 0x212c3f784890b9e 0xc3417b86a30092) (w 0x3641d487e505ae 0x404a87f90a9a 0xa0402440958fee 0x4b40d740d98ff2)) (q (w 0xbc42ee82270262 0x173c342874f05de 0xc2c06c8094835f 0x3663f2830f061a) (w 0xea63a188f31431 0x25417f89d90fc5 0x2543fc8489157a 0xc0c3ca87e2885f))) (q (q (w 0x36404a842f0632 0x338418d8234812b 0x36404a80491976 0x3660e188f6812b) (w 0x8d654689130ad5 0x1f9218dc5a908ed 0x16fc0034385870a 0x113e16b8384885f)) (q (w 0x12f41ebc3d70ac1 0xfb61f6886288b7 0x1a06ac0d51065 0x179c003438b8716) (w 0x11b62f4800688c7 0x125e42a80c510c9 0x20c2171c13b05c5 0x5c42a4499811e)))) (q (q (q (w 0xbc411388208953 0x36c23244ab85de 0x131c2a084e08967 0x684221877289b3) (w 0x13a60e587b089c7 0xe66478897f0731 0x187227cc2050375 0x91c27dc22b045a)) (q (w 0x108406f80d70292 0x19cc305897719ca 0xda427387050e06 0x104c06c41498816) (w 0xae39684e10056 0x206a06cc0ef10c9 0x10d2209c83313ba 0x24e40034519808e))) (q (q (w 0xcf619e80068a3b 0x2e1a171c2e30091 0x13c415f836501a2 0x90c03e85fe8a3f) (w 0x150c1d6407d8492 0x1a5c34d853b04ee 0x37c25083c306e6 0x108c49584b508e2)) (q (w 0x1d4c36286f10842 0x102c0c0856b0e9e 0xa8c327427788f6 0x173c20584b58b5e) (w 0x11fc456453b9096 0xc8417f884a8a83 0x15be13483388a87 0x13e22bbc543041d))))) (q (q (q (q (w 0x15dc17787f7044a 0x1d243aa868111e6 0xc2c43185431242 0xbfc42582a30b9e) (w 0xc4446483170092 0x756157831903aa 0xd140b081810899 0x6640ee82730526)) (q (w 0x92c330429380d2 0xc4645e820b0f3e 0x2234188815d17b9 0x83c09787f70526) (w 0x1a0447989bb05de 0x21e44cd87490eaa 0x6c0ea8c8f0f1e 0xa8442583210b9e))) (q (q (w 0xafc17f80490dee 0x75464783171986 0xa3417f85688037 0x76c0f487f7184e) (w 0xc2c43185d50036 0x1a040fd80048037 0x8840148749025e 0x151440789c714a2)) (q (w 0x10240b540058b9e 0x1aec2a04029884e 0xadc64784d303ae 0x1445e85cf01a2) (w 0x212c19082a30d72 0x124185886305fe 0xc64464801b062e 0xea097c8790f1e)))) (q (q (q (w 0x2efc2798069049a 0x1fdc0ed82bf0b3e 0xa8c35c8005117a 0x218c17f884b0642) (w 0x6c18b80490616 0x21e43c783191192 0x4f423f403b825e 0x28413988ad1396)) (q (w 0x11c275874d049e 0x7940178033111a 0x167c2d082af177e 0x1445e803b0912) (w 0x1fdc0ed88790f1e 0xc5c024801b0d72 0x89417887530de2 0xc843a4868105de))) (q (q (w 0xa8c2e7830b10c6 0xc6446482ff1096 0x1bdc0688028805f 0xd8c0178c9b063a) (w 0x22f401d848906ca 0x76c43c878f000a 0x12400d86b90fee 0xc843a786c5062e)) (q (w 0x212c151830b10c6 0x266c18c88c905fe 0xc5c17f80491096 0x1a2a002c3191192) (w 0x2324244820f1742 0xc8418b83190092 0x1416a895510c6 0xd02002c2ff1096))))))))) (q (q (q (q (q (q (q (q (w 0x6e13f82ed0d16 0x18aa014c9ed10c5 0xbe2088131093a 0x2e40cf87750071) (w 0xb644a9857102c2 0xe240cc8c8f00e2 0x1a019c8ad0ece 0x25ec003403995ca)) (q (w 0x12841b3863a8077 0x278c296842104ae 0x1aa4378802f095a 0x102c39686a70d8a) (w 0x1d3c3a8875307ea 0x222c4548c650e92 0xeec50a854d0e76 0xb543c48875117a))) (q (q (w 0x12424185cf0546 0x2a942ec402f861a 0xf0c1e384e68143 0x4be2f280068173) (w 0x192a098c3010091 0x10b44f482c904aa 0xd541e683430682 0x164c2e5890311e6)) (q (w 0x1d8c39b87430d86 0x11ec2db8ab108de 0x181c05683f8827b 0x1da454e83270bf6) (w 0x1d04378874311e6 0x1b0c1e68425027a 0x23c45b5846f0ec6 0x2ac42e585b70e72)))) (q (q (q (w 0x237408840ad88f6 0xc2441940ad815a 0xea4088413d815a 0x4f4183804902bb) (w 0x44209ec0ad1066 0x67e09e881b0c82 0x1d0c4798c43024d 0x20cc09e881b0222)) (q (w 0xb22056c19f015a 0x5ec0a641118642 0x1594231413d81b6 0x67e1b785fc829b) (w 0x28a426f858502da 0x13142a48287194e 0x4340658b2883ab 0x75e17286228197))) (q (q (w 0x178c18384930565 0x1f9c11487e283f7 0x8963fb87f90ec2 0x12126c5210a69) (w 0xb6c22740058002 0x9562d7869e849f 0x1332045c1e30115 0xb6420e4293809a)) (q (w 0x6de15481b68593 0x52a035c2d900d5 0xa8c088414b8a36 0x4f623e813c8223) (w 0x1be2154c5a90ead 0x16ac01242db86b6 0xb962d783c8804b 0xd32180ca310ca1))))) (q (q (q (q (w 0x16bc23943098696 0xc46143842e861b 0x1a18bc32f000d 0xccc003431d8662) (w 0xcc619b8006865f 0x122003c335000d 0xc5402440eb81d6 0xbee17d8048862b)) (q (w 0x1220cec19d0091 0x4ec09c40498322 0x20e09d80828273 0x4ba09dc13b034d) (w 0x69e2bd81918aca 0x12ec35680490135 0xcce41788548093 0x616097818508d9))) (q (q (w 0x1f9411e86b1105d 0x15240c283050a36 0xc3219ac00110be 0x1b3c20584b50992) (w 0x2a9c3358a8b0e9e 0x2154281885910b6 0x4dc43285cf066a 0xc14428877112e2)) (q (w 0x146c3f280010a92 0x2e5a19ac85f030a 0x216c23e86af0c6a 0x42a4850310b2) (w 0x217c0c2851b0fca 0xccc182833501b6 0x146c3f2823d0d62 0xc14000885f0a92)))) (q (q (q (w 0x6140a54333830a 0x10cc3eb43358666 0x101c15a84550c4e 0x216a01ec159007a) (w 0x146c01e8503074e 0xcd40c28333060a 0x102c0228430807b 0x2bdc05780ff02b3)) (q (w 0x6142818c6110b6 0x1b343408903026e 0x1d4c3788bbd0e92 0x1aa40628497060a) (w 0xcd42a68aa70ea2 0x401e897110ca 0xf60c2851b0fca 0x207205ec4030179))) (q (q (w 0xc7c231403d807a 0x102c21042b58aca 0xcce0a6857a860b 0xbd219ac2730cc5) (w 0x162431241398272 0x16ec39c897f09be 0xf4431854505eb 0x126219bc85f06d2)) (q (w 0x1abc39c4343861e 0xd5624d80ea869b 0xd6e197831d0135 0x1fe445f82a9111d) (w 0x23821e1c8c90753 0x16e406d873911e2 0x1ee446488bf111e 0xf261518132878f)))))) (q (q (q (q (q (w 0x129a010c0210325 0xa4c38743a7874e 0x9f408a440786c6 0x105c0f2836084fb) (w 0x20cc17b884c86c3 0x1cdc48182cd0546 0x36407a85b70823 0xd842d481ef09a2)) (q (w 0x105e13e804d040a 0x10fc06c83a703e1 0x22fc13e87b9082e 0x16dc20880d8874f) (w 0x10463dc80ff0b52 0x104410284071065 0x223c0f783a7115e 0x2ada1d3c8bf0ff2))) (q (q (w 0x16e439b86cd0426 0x22bc2d387b901fe 0x1fe44478521012e 0x15b44194097809a) (w 0x22fc1d380970427 0x1fe204bc7f9111e 0x2d92109c8bf0426 0x1c3c09189bf049a)) (q (w 0x148422681a10592 0xe9e045826506c6 0x38a203ca4101d5 0xe9c20382bf055e) (w 0x22c0f1827304ca 0x1fe4109883305b2 0x13ba071c865117e 0x994617824d0ac6)))) (q (q (q (w 0x148404581e30ada 0x38c41980138026 0x118a045c7f9117e 0xcf414e40e3867a) (w 0x1a4a109c46306a6 0x8a424c42658ac6 0x8a214ec769103e 0x2132114c8bf10ea)) (q (w 0x2a1c1cd44078642 0xbc2208c32b0b92 0xbc630e86ed0ba6 0x11821fbc2b107ed) (w 0xf9c68984230c86 0xc9c142864911e2 0x26743a187390652 0x11f42db8c750726))) (q (q (w 0x1e4c06880eb0302 0x90412a8c4e850b 0xf04371866d080a 0x51c19383e7011a) (w 0xd2451e816d02fa 0x23cc39b86cd0a62 0x25dc23a87430ce6 0x23639c88f115a6)) (q (w 0x4e20a3c4430efd 0x10d4231841504d6 0x2344578443028e 0x1e4c3f4820b008e) (w 0xc7c38781ab10fa 0x23cc298884d0682 0x23609182870e86 0x34404683a70ad9))))) (q (q (q (q (w 0xa142da80ed07ee 0x23607580e503a2 0x814470821f111d 0x23445f81d50a92) (w 0x23c44bf86a91902 0x1d0c39c873f11e6 0xa1c4ce85b502fa 0x1c3c0688793050a)) (q (w 0xb6407281d101da 0x1524470408d81d6 0x2b3c1ea83548273 0x82c02384bb0032) (w 0x4e445f81230fd2 0x3442dc873911e2 0x68c07281d101da 0x110c2d4808d10ca))) (q (q (w 0xf7c2604047911e 0x26c20180930106 0x4c14a821d0406 0x16c43fa87670212) (w 0x11c22181a305b2 0x744076870f01d6 0x16a4046886501ca 0x2aac29e857a8027)) (q (w 0xd9c1b5816f0c3a 0x11e23e897907ea 0x223c3b3840d0115 0x108c0608657008e) (w 0x23c437886a9168a 0x1d0439f88af1212 0x16e451c87370e72 0x21f43c9847d12fa)))) (q (q (q (w 0x11e2d4820d0356 0x7fc1c084370c39 0x48c42687e90416 0x28741b588bf05ee) (w 0x1b3447881c1111e 0x11d439b87391252 0x16e44b5846b0796 0x4c457840b1472)) (q (w 0x34443e8793008e 0x3b438781ab01d6 0x23443280e503a2 0xc6445f40138b52) (w 0xbfc1148846808f 0x175400088bd0f12 0xa342fd4047808e 0x1d8c36185cb079a))) (q (q (w 0x23cc2d4847b1756 0x1ce44898ce30e86 0x23611888be8117 0x11c4f78131108d) (w 0x1e54023408d811a 0x13dc45f40e58c62 0x1e2443a808d01ca 0x1d54479845e81cb)) (q (w 0x48e14388bf0ad6 0x222c2a7832105cd 0x188c0918cb708a2 0x22f4143808d05ba) (w 0xcec222804701ca 0x11c187885e808f 0x102c4af88a8811b 0x39653186c91116))))))) (q (q (q (q (q (q (w 0x188c45480730f65 0x11c42f82d70d46 0x1eca091c08d117e 0x1b1409180e5005e) (w 0x16c424485dd0e9e 0xe74000854d05ae 0x217c17b88470b9e 0xbe04688bf008e)) (q (w 0x1ecc0398cd91151 0x1aa4062888b0776 0x15ac3a787510d8a 0x1fcc023885f05ae) (w 0x23445f8001005e 0xbe023885f073a 0xe7442385cf14d5 0x1ecc35188a905ee))) (q (q (w 0x22fc000854d0c46 0x217c16b802f011a 0x2e7445e402f808e 0x217c17b8847005e) (w 0x13c08b402f808e 0xb441958044811b 0x53c09080f5156e 0x87c14a835103de)) (q (w 0x11615180710d06 0x217c017830f117d 0xd6c236402f808e 0x316246867e808f) (w 0x241a017c02f1059 0xca40ad40e58322 0x1de03b8046822f 0x148a091c33d0341)))) (q (q (q (w 0x97c30d413985c2 0xc8c10c857d02aa 0x1a2c32f87210692 0x71c2a982ed0036) (w 0x218c3fb814f84fe 0xbc24c80050c72 0x3cc40e415b821e 0x11341d785508357)) (q (w 0x27c42a846b0e46 0xbc0cd83370532 0x56c3f281ab047a 0x208c1b482f48407) (w 0x87e079802f0a8a 0xff425280fd0515 0x6c421686bd0e2a 0x175c1b785930b9a))) (q (q (w 0x15f46758c170102 0x1f4c14685450b0a 0x244c354858507de 0x1cfc481866712fe) (w 0x16a439b87430e72 0xe442a2828d135e 0x80c10f819b089a 0x1f8210fc15b005e)) (q (w 0x2a210fc21f01e6 0x23cc48986a90922 0x1ce439f8ca70652 0x26bc2d482330e86) (w 0x1d843f38553050e 0x80c0ad821f029e 0x3e20adc02f021e 0x16ec39c897f1226))))) (q (q (q (q (w 0xf443140f986d2 0x18e411888c88407 0x66c25d421f8932 0x56c10f422985c6) (w 0x161407e8cd48483 0x1cfc33386a90432 0xdc42c485b50e86 0xa3427384e106de)) (q (w 0xfbc2b2858281fb 0x20ca12ac019025e 0x56c093826b81e6 0xbc2a483a8850b) (w 0xe4461280fc8517 0x15240e3810f0516 0x9040ad8865005e 0x8c440e40fd850a))) (q (q (w 0x6460c884ca8517 0x90407e802f0516 0x8c43f040fd850a 0x3f60ad80fd0ff2) (w 0x1edc0adc0010931 0xa161018241803a 0x1e82173c01d0a2d 0x1ee217ac01d01e6)) (q (w 0xbd40d543298a2e 0x740a741ab81fa 0x3bc10181ab005e 0x3be07e820305ce) (w 0x2e9c1e283e30145 0x15c0df82111746 0x199c4bf8b8f0b52 0x1d0c39c89030c1e)))) (q (q (q (w 0x16ec245872f0e6e 0x1c8c14785530532 0x1ac402bc1c7013e 0x3bc0d588510ee2) (w 0x28e07e87a5005e 0x28e051828b10c9 0x3bc0f0801d0651 0x28c07e802f0356)) (q (w 0x28c07e83848147 0x12ec1be846c8147 0x8f402c40ef825e 0x2074101829913b2) (w 0x1660518489005e 0x122406d854517e1 0x1ab409d40fd8406 0x29c441413b8976))) (q (q (w 0x184c38a8061010a 0x11d406b8d1a810b 0x8c04282bb0be6 0x8645d384e7169e) (w 0x199c478897f0d52 0x261c3a187390e7e 0x71c2d385b9158a 0xa2407740238a92)) (q (w 0x43c011885b0886 0x1ac410188510ee2 0xb942db40858632 0x1524397882f0b4e) (w 0x59c09d414f838e 0x10fc236843b0512 0x21540a7885b0712 0x21428b882f130e)))))) (q (q (q (q (q (w 0x71c10188510ee2 0x219418c85490d62 0xbc051881d00b2 0xda40078ad080b3) (w 0x1474078400f8aa6 0x12644148c1d010b 0x1b0c2dd40f180b2 0xc6c24c413b86d2)) (q (w 0x1e44077414f805e 0x110c0a788330357 0x2912078c0a301e2 0x1bfc10883cf1076) (w 0x1d3c32f87210ce6 0xb40be816d0eaa 0x71c24480530e76 0x3a0a7c55304fe))) (q (q (w 0x53c00241e18816 0x9840cf4211805e 0x1bfc107804309be 0x1d3c49688f30cce) (w 0x5b42c385890eaa 0x2b1c2ef8a6102fa 0x4ec146854500a6 0x28c108813b8912)) (q (w 0x5f6078802f00b2 0xda42058c1f06b1 0x15fc0d086fa833f 0x4bc236856504e2) (w 0x9240cf88ad0886 0x1bfc339860b0e46 0x71c41d87050e06 0xffc2b0419f8a92)))) (q (q (q (w 0x26c4298796841f 0x846226833d0342 0x1134147c85301dd 0x232413f819f111a) (w 0xbc02c80a3000a 0x67e0be80f10c72 0x22ba15dc319111d 0x64418c828d010a)) (q (w 0x1aa412a4191805e 0x9c41a081a10d1e 0x110c097846d063e 0x5f40cf828d0322) (w 0xa12078c0f100b2 0x74194814f0276 0x164051802f01e2 0x28e15a857c80b3))) (q (q (w 0x1f82078c095011d 0x1d2a02cc059012a 0x8340cd80eb12ae 0x131418683008277) (w 0xdb431780af081e 0x23c436689030546 0xcf4024414f8816 0x216c052843f025e)) (q (w 0x11ac10188510ee2 0x1240a785ee8093 0x21443b882ff106e 0x16a442a813b0f4a) (w 0x2c5c17f83790406 0x20742dd87370e72 0x16401783370a8a 0xc6c10140498406))))) (q (q (q (q (w 0x80a024c049005e 0xc6440e40a58b52 0x1260248865029f 0xcdc42a813b1039) (w 0x294101802f08ee 0x25fc243413b80b2 0x5f62dc873911e2 0xce40c8c1670fe9)) (q (w 0x4bc23682710306 0x178c1eb84b8833f 0x5f442a844d0512 0x4ec43285490516) (w 0xbc10188510ee2 0x3a09dc0a50092 0x3e244878b0b22 0x88c1648147016d))) (q (q (w 0x66408a83890e22 0x1a1a05bc071089a 0x124c138818311da 0x110c077812f08da) (w 0x95622d85e281df 0x822012c0250b65 0x23842fc84df0396 0xda42a98b8b158a)) (q (w 0x16e439c897f11e2 0x10406d82308413 0x1dc41048865103a 0x6743cc40418406) (w 0x8241c585bc8413 0x175a104c203087e 0x164c0ce84030ede 0x1c19881330136)))) (q (q (q (w 0x20dc489846d063e 0x16a42da826f0e72 0x82442d85530406 0x10442a88650aa6) (w 0x4ec3d282030b52 0x1e118802f0092 0xa2418181830975 0x10fc097846d04e2)) (q (w 0x178c10784bc833b 0x28e408c846b02d2 0x21540ce885b01fe 0x1243a1860f0082) (w 0x36c10185a90b6e 0x106017813b0f4a 0x219423b80071039 0x12601782030b52))) (q (q (w 0x12440e8041000d 0x1060028498800f 0x23a4024ccb11035 0x16a42da87391226) (w 0x16a423b80f30a8a 0x466651884c81ff 0xee429c82a71201 0x33941b4817d028a)) (q (w 0x7d4205873911e2 0x2a843a188f31902 0x99c19a81108277 0x1c417f8111909a) (w 0x76c16c813b0576 0x2a8439b89031066 0x22bc135887d0f26 0x3fe02085a901fe)))))))) (q (q (q (q (q (q (w 0xca412084f705e9 0x67600e87590f4e 0x11ac56b40ff81fe 0x8260cd84bb0b52) (w 0x2aea05bc2d9016d 0x110c104820f8912 0x82607f80410a8a 0x3204480816d07c9)) (q (w 0x14e42a3842d03ea 0x16a41b4817d0772 0x21f439c88f111e6 0x9063c989af0e86) (w 0x1c4058838b0221 0xb6428e8241111e 0x240c114883303b6 0x16a422189af0e6e))) (q (q (w 0x1c07f80410412 0x1a07fc02f00b2 0x184207fc0ff033a 0x2f7405080c30396) (w 0xa8c2e783210442 0x2c3424281311096 0x22341b481e102e2 0x154c0cd80eb0e96)) (q (w 0x102c31c878f005e 0x2ffc3fa40c38b5e 0x2982088c071089a 0xd7c2628af50016) (w 0x86c11181ef040a 0x2e4c5e58099053e 0x1d2c0648111191e 0x18e445685af0aa6)))) (q (q (q (w 0x5e204cc071089a 0x26c43a886a9029a 0x5a41a2831f005e 0x242447986ff0132) (w 0x1d243aa874f111a 0x30c24489b10abe 0x12644ad8639115a 0x1c0178059050e)) (q (w 0x2640eb88c88133 0xc9c369409980b2 0x8cc4c280c38a7e 0x3ac3a580f90ef2) (w 0x35416c831b0336 0xbc2a9801d050e 0x264064c00700b2 0x5c6098884c81f3))) (q (q (w 0x1e4c2a4864502fa 0x329a0cec8af10fa 0x674447874b02d2 0x16a406a82d90026) (w 0x1c02c809901f2 0x163c1554099805e 0x9a437b40f9925a 0x67616484e3177e)) (q (w 0x2f2c221819b01d6 0x5a4068819c83b7 0x1b1437f83450bd6 0x1cec3aa874f11e6) (w 0x2f2c22181db0912 0x9620cec31f050e 0x76e286859d0a32 0xa1c0ce814d01f1))))) (q (q (q (q (w 0xda42a9850d03ae 0x3e6221839103b6 0x5360cd80eb0e95 0xd14657816d1489) (w 0x118c1bf831f09fa 0x5e41b785650016 0x23cc37f86a909be 0x1d543a787511212)) (q (w 0xa1c39d8a610e92 0x122401784c50aa6 0xcc03885ad029a 0x12644ad80f9111a) (w 0x75c003802f1192 0x26422180590856 0x5f408b400b81fe 0x15241438ca70466))) (q (q (w 0x16e439f86a9003a 0xb6400984e304a2 0x21f43c985a901aa 0x32040fa81d481f3) (w 0x25fc354814d016e 0x1cfc16c81d111e6 0x26bc06a87430e72 0x16a43c980f9111e)) (q (w 0x110c286800b0192 0x1c02c802f0132 0x23cc234400b81fe 0xf44382890b0536) (w 0x170c00b84411452 0x93c28d89b9050e 0x154c3d0820d0f6e 0x329a00bc01d0652)))) (q (q (q (w 0x7411984f70186 0x1d643d385a90aa6 0x2c00b801d0652 0x1c02c802f01fe) (w 0x7402085168017 0x106221828e802f 0x208a04cc3191051 0xe5a05bc5d50576)) (q (w 0x26741ab8ceb0af2 0x23c41b481450276 0x1d04355873912fe 0x11340d540c38b66) (w 0x1b3464880c3016e 0x5c04c85b30e6e 0x740058517005e 0x16a40938319000e))) (q (q (w 0x266003800b002e 0x341a05bc30701dd 0x51c16c837f091e 0x2c41c5809b033e) (w 0x10ac39b8909016e 0x4bc23682710aca 0x7428b8099135e 0x2c003802f002e)) (q (w 0x37c308401780b2 0xee467284df0202 0x23c44bf82cb143a 0x102c344868b1206) (w 0x95204cc3690b5e 0x75c00b816910a6 0x164003801d0a2e 0x26419f40b78016)))))) (q (q (q (q (w 0xbc2a4888d016e 0x175410f878f050e 0xc0c42583210546 0x75c00b88ad0932) (w 0x2c003801d0a2e 0x6540c8409980b2 0x75c236812f0422 0x4bc138846c816f)) (q (w 0xb445f08af48187 0x87423181ef0aca 0x1fd415e80f502ce 0x68404d829f0e96) (w 0x5c02c81d7005e 0x7400585170162 0x26405b80c3000e 0xc0c42582a30642))) (q (q (w 0x22b42d7849912b6 0x1c00e851703ae 0x75c02080590016 0x2c003801d0a2e) (w 0xc0c421400b80b2 0xc7c11940419052 0x1c00b800b08da 0x1eda005c80b000f)) (q (w 0x1da00bc001000a 0xe7424c4059887e 0x2cda04cc00700ef 0x221c42480730b1e) (w 0xca2007c00f0f56 0x1524225800f09ba 0x1a8c0e385c30b82 0x416b80950c72)))) (q (q (w 0x264003802f0932 0x23dc06b839a801f 0xcb42e4832b031e 0x139c1b784ab036e) (w 0x1bfc46184ff09b2 0x1a0432486730d8a 0x17743a487550e9e 0x2a1417b884b0b9e)) (w 0xbc00b81c70aa6 0x1e3c43c80070676 0x9b8912 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711589932),(1,8117405154332609020028),(2,99516070953004),(3,15302393952),(4,529896673720650313291829190789),(5,125350768377884),(6,14631403653),(7,9298280534812430106720),(8,68726255525961),(9,623976489928857850098068955181),(10,119860458881089),(11,99513855737880),(12,118761215754336),(13,4612140917728041345065),(14,532505),(15,16711630906),(16,574464933872088021575065084006),(17,20106622175038337279152825274233716742),(18,4464643547225368748105),(20,74960484928847244666822704),(21,20741978003038459980674491630238538571674051251318296808726534),(22,15385147562958698946601),(23,1867876),(24,4612231018859995815965),(25,5030602143118729316726528925286486),(26,13909408017818669260806),(28,15973490875),(29,1581243),(30,16711680064),(31,2804112281281264459785),(32,139102582915130),(33,162738995732487),(34,17176050816110005027344413479553323510964868852019778925584400),(35,1581200),(36,98959939174428),(37,1117020815994978407),(38,15369789542),(40,4612122918173677035561),(41,4612140932571649613856),(42,15384913344988327419909),(43,170161290082666552990263902709463940014086),(44,118210990448736),(46,563016481794433069),(47,9740061028098951421956),(48,9740205143287027277828),(49,9740205152083120300036),(51,70126147015730145602445445),(53,8449424030211402571878),(57,1531292598621413401),(58,563003284634574889),(59,12952993820),(62,3345258796717257054352151905022835399761985542),(64,1711436585059000412),(65,918811848412078109),(66,66526292484144),(67,968389382096076896),(68,10920783266401373945861),(69,933444573017588635725461790726),(70,10330793692020162609172),(71,2039988),(73,7674714822310257369228),(74,12148080680),(75,76166901973243554691612712),(76,125352379416604),(77,5030602137072033962609404457230360),(79,1896084170720714788),(80,37783433399995283075121202),(81,202317387784240),(82,12885876800),(84,517290348698313165346608335559787607719960),(85,138554371514413),(86,98964167467073),(87,1396180759630569497),(88,110511187435616),(89,11806731426880750485548),(92,1603336998117548068),(93,4612172460518827106333),(94,60755016410204726159802464),(96,186923150974995),(98,9335038907825880506464),(99,106396909638891155814309919),(101,124259176530071),(103,990912328639078547),(105,85837127659278206108901395),(106,138551351476269),(108,138551351246972),(110,13135613059882260045829),(112,1071980969417031782),(113,12752117862),(114,202316649668656),(115,128108474212454),(116,1657385142790397997),(117,99516071190556),(120,16711483432),(121,12147064860),(125,4464548965584000491545),(126,7084112729787521540121),(129,1764733057506782404837633412874244),(131,563003284634738733),(133,86871620378770),(134,117658348609682),(136,529899092125741408206529437792),(137,8449577170191053504614),(138,7933005268139209949286),(140,1135006620221653036),(141,46524440299866092451272149403598716932),(142,1711436586065690721),(145,1076448831896076384),(147,16978903068),(149,1139536611148349484),(151,238),(152,12550840348),(153,544983387828797465),(154,59157542081787204807990477927345078276),(155,99510097756188),(156,1121506821087240288),(158,1279075622433529868),(159,1121506820281802854),(164,147018765838924488739890679219576511897606),(165,1121522213444173920),(167,139101106339884),(168,563016481794465851),(169,1585320401322631191),(171,5111783778942924784294559668830237),(172,6936876269128961092661169501683728),(173,16711090220),(174,810701263603081245),(176,7969822189595405746312),(178,990912328639176863),(181,125908175724707),(184,1135006620221653020),(185,544988883306356756),(187,8782464117575845374360839639957508),(190,299617156803692281706473299974),(193,864796144299262113),(194,103),(195,208915598368813),(197,113950003286802361452462153),(198,106115288473640),(201,106114550341785),(203,106114550341728),(204,128106594902118),(208,95668317397088),(209,106113677860960),(210,106113677795424),(211,24696946768),(212,46524318605406657152520180476988669956),(214,4612140935320965455897),(215,571695147480755868290649956702293539815430),(216,11437512811483209547823),(217,63145551179439413330179975019571159046),(218,4612118411824532512793),(220,8560307172579944472678),(223,1333091881000968227),(224,990902431893364832),(230,31240946837329234178337148489411290233657595314180),(231,2535568617569611725198221054779412),(238,70124486732194070666453036),(239,7416487439517048553536),(242,1031448572972048517),(243,563016481794121773),(244,125906229436460),(246,136902688022681),(248,138551418126364),(249,54407860533662014723891245),(250,175926222757905),(252,6287839150930852866809965140115460),(253,9335115470667940364332),(254,563017030409404452),(255,1891570674280390701),(256,10847144907794660253730),(257,12885884992),(258,92919941062758),(259,96218610196582),(261,128108473950310),(263,68727597793309),(265,477902285929746992829968465965),(272,4612172441275964211226),(274,9298276008123058102312),(279,2158009647101631356655397356424155403496761307877806833670),(280,16980025372),(282,563016480384720925),(283,6085460716632877279920251086323741),(284,102266259726381),(285,76170776163349484110921773),(286,8412580081103282741285),(293,15906250796),(294,8449626711988192583849),(299,202317387923503),(305,102266461052973),(306,76170886956408315099004973),(310,1657384043010170897),(314,3800484193329906057289),(315,20771215915286340095733191483718868998),(316,1657385142790250541),(317,136904566841446),(318,8449577170191120539750),(320,68727597277213),(328,7379382245353436487704),(329,1031434827734229094),(330,106114751733918),(331,65289890294408774029615249),(332,563016480653541412),(334,98964435640379),(338,1585320401255981088),(340,4464598510127704023081),(345,119860459159732),(354,75264081780617516919496806),(355,136904835899494),(356,7969808684294551576709),(359,1603350193598963717),(365,262474119626695481120495026180),(369,121504357154844),(372,131407277514854),(374,1878069770868596777),(376,3501361288521887063642556414527506987639422980),(380,12953542700),(381,12953542684),(383,12550840364),(386,186923151450180),(387,16980074540),(388,51511966315042466886360027987945898034),(389,12953493548),(392,1661881593176104989),(393,14056981998997863022651),(394,16980123676),(395,12953575611),(396,16980025388),(398,12953575599),(401,1333121018059104294),(402,3813571725621935590526700506198746183715913734),(404,83571205996568),(407,12953575583),(409,202322891079760),(414,16040452198),(417,16980123768),(419,837738258221244461),(422,113945243450312863898738708),(429,12953575568),(430,108312768168068),(432,69219342069648768820912290),(433,1031423831812808851),(438,15237573619715274326075),(441,11953940561512800755716),(443,12544601205777688698967),(445,112163609419908),(449,179226167279687),(451,1896081970354823209),(452,118210990497894),(454,131407277252710),(455,196819494387759),(460,1032472521535482127274790330374),(461,3166831053069703132748883200831401373210902534),(462,12953493532),(465,1261061227816394777),(470,4612172460517820334109),(473,21762362033678585266511876),(474,1135017063770464328),(475,19948973277232295430979588),(477,1121506821087338649),(479,120407396073604),(480,1783450743219552262),(481,623996741613263875462319145005),(482,6287839150930852826277568493780996),(483,5111781307295857595729725069557789),(484,544983387828871193),(489,1121506820281933977),(496,1783494180170465346),(498,1765436344710070278),(499,1805968741356404742),(500,114912656949392),(501,900808995714924616),(502,9298276011416828248092),(504,14499438098204489588742),(507,1135006623913246844),(508,1841997538375368710),(511,114912724066400),(512,114912723607648),(513,114912455172192),(515,1135009369000779839),(518,886396201694803493125003427846),(519,124825944788752548711850034),(520,25942679986747672941148068486619007466936899518468),(521,1135009372759335013),(525,33551602663442038795665414),(530,1837526928123854914),(534,1769972933713297474),(540,1927609366770057252),(545,119311441272928),(550,119310501748832),(553,1117012018962432097),(556,1585320401255923744),(558,136349643374657),(561,1949886),(562,15238541878789134327828),(566,190),(568,12986944727088997072925),(572,487303957633032748544044605217021907484676),(576,1585320400316006429),(582,139103053766752),(586,968384433756446816),(588,1474680),(589,1135028616763637789),(593,1576312102422495262),(594,1648378493627318318),(595,4464562479132534087705),(596,109964048924744),(597,3501383071578177821898116451357111458084290566),(601,15238541878789134327833),(603,121510599204960),(605,120960775880800),(606,120960239009888),(607,8117504251668567629920),(613,4464607517326421893161),(615,544971293200818208),(618,8449626707039047622765),(622,9298280537558255640601),(625,64986551989824697419333728),(626,37783433354955438107951140),(628,269901457261869364899290955782),(634,614089594669226564500239564920),(636,68310876614821645363994726),(637,1825605051164074658084740332044292),(639,107606942186586261694947333),(640,1333090231464960005),(642,1121526064956604518),(643,1062975419631042662),(644,1062975419899781222),(645,1139547610291576934),(647,544992186539024425),(648,136901547073638),(649,1062977070777794662),(650,8781695138458540515430),(651,139098422247448),(653,136901345747046),(654,63),(655,56496895906931820876679616801593598049),(658,968389382095683686),(659,106115019767866),(660,732940295017587030204640067600),(661,229256563752980),(663,15237542090670196015154),(665,4464643526332030230569),(669,15532996248321663975511),(671,544994933908971565),(677,1585320401322909713),(679,3578997148810740105245),(680,1657380193578623017),(682,11807051216543113814064),(683,262470491963644309505084358662),(685,139104127590444),(686,130307497500716),(688,130307430383661),(689,138554371571757),(693,1711436584387452957),(695,559606933243827390010071736478),(696,7933005282983690838118),(697,19948788832312304915841028),(698,1121506821087109222),(704,1657385142790234153),(709,1783634368037142573),(710,1062975417483559014),(715,170430946590758),(716,1031432078149599276),(740,1783460091014545414),(749,544988885588246559),(752,1441205211434917913),(757,107606942294677603977076756),(758,13577943179263451447337),(760,7261357683376508504022022390677508),(761,14499438098204019703812),(764,1878060425020145732),(768,1837526928593756226),(769,14610114065644726231046),(770,544991085148274708),(772,1071982616738316390),(773,3514709),(774,139100368142394),(775,3547417),(776,30529029805961730265759748),(778,3252489),(779,3350793),(782,262470491963644302907209203716),(783,129660319644891343849947155),(790,1585320400517308441),(793,1585320401456848925),(796,136901345615968),(798,1121506821087338598),(799,1657393387718156329),(803,3416349),(804,3547421),(805,14462684238689358585862),(809,136903627571296),(810,136902688120985),(811,1585320401322614801),(812,120957017260113),(813,3252519),(814,972887481413402720),(816,70126146975193350909665413),(818,563000536325267497),(819,3547433),(820,3219755),(823,3416365),(824,37783433323401100503883788),(825,3547437),(829,8449451060056510767252),(830,544986138285416473),(832,3383611),(838,563016481794465889),(842,3579082721601907982368),(845,3252549),(848,8560226109437931724809),(850,815249400431583365),(852,3481969),(854,120960775757920),(855,126034501646459155645800468),(856,105556404969513),(857,8154447287659701805158),(858,4612172460518357344285),(859,138554371711021),(865,207266331197508),(866,3449173),(868,563009332552376345),(870,3383639),(872,1139536613565079654),(874,3187055),(877,17614319690372283231802289712321839108),(878,1031432078150107238),(880,1121515066820468838),(882,1441187617906696224),(883,37783396506484043696807942),(888,3514721),(889,12080840769),(891,1116981777828708472),(895,3449189),(899,1661864000788758560),(901,729666712316706881),(902,139104060285024),(903,1134996176338190460),(916,3984933609221654970397),(918,15237560108916392214578),(919,544994935318143012),(920,995414278663307360),(925,208915598639149),(930,1603338098971090985),(931,1139538264443166822),(941,4612231018860734324765),(943,118761014427744),(945,563016481794523233),(946,16980123692),(947,968384432145981542),(957,1657439570226421801),(963,119860459208768),(965,4612235513112163622941),(986,1603336997580415012),(996,9335169524312118607992),(1003,125908175700070),(1012,8560320698774136848516),(1016,1711436585126076445),(1026,977365239832690760),(1028,1603338098971320356),(1029,12952371228),(1033,14631403700),(1043,1139541013222342836),(1045,1139531116207931488),(1055,1139541013222342803),(1061,12483231802),(1102,136354073247864),(1104,138553096503420),(1106,3726679192189721223204),(1128,175926223003693),(1137,105011481157673),(1140,208915598770235),(1142,105565935583377),(1144,3416405),(1145,3547457),(1146,3481957),(1147,14647012050793696116740),(1153,3383607),(1156,3383655),(1159,193520556679200),(1161,3416445),(1162,3121473),(1167,229256563482653),(1172,3449209),(1178,209461327560736),(1184,1603350193733672996),(1186,1585335794821365792),(1194,833265447134494760),(1200,101716168220736),(1202,66526628208708),(1205,545000431601352724),(1211,186922815750164),(1212,544988887400390688),(1214,4464643543924618797076),(1215,3416421),(1217,454916893577682985),(1219,4464598511229094699049),(1223,25233924199),(1228,208915598680123),(1232,1441187618846277664),(1239,3080313),(1240,1711436584656273453),(1241,136902687924377),(1244,136902688022697),(1251,563017030543646756),(1253,4612100385331193708576),(1255,1540295950055694358),(1257,1657384043010334737),(1258,1603340847884836900),(1260,68727597391901),(1266,103372455699943674038108185),(1268,170432221560839),(1270,563009331411771440),(1271,68723839295533),(1273,229256563753028),(1282,544953148775776276),(1283,1396180759630700585),(1286,8707908163813707972808),(1291,136903627645081),(1292,1441205211434950685),(1293,1878056576125313060),(1299,1603340847750389796),(1300,1603340847884836937),(1302,4612235516962333753412),(1309,136904768495797),(1311,544994935452770340),(1318,544988885588221981),(1328,563009333223882800),(1329,4612172460518357049369),(1330,1896074823529676868),(1333,4612235516961393713177),(1340,1531292599292936212),(1351,68727597883489),(1352,3984857048028190998536),(1363,208915598770273),(1373,68727597793372),(1374,68727597662253),(1375,186925231865924),(1378,4464643549974147702820),(1379,563016481794523228),(1384,4612235513113438920749),(1385,186923151450132),(1387,563016481794465884),(1392,4464548950738714566685),(1397,4612235524110300315745),(1404,208915598516269),(1406,1441187619047579689),(1412,112163609419925),(1418,1603340848153272388),(1429,1531277205123080217),(1433,13134568224772871004201),(1442,186923487027220),(1444,195720251220004),(1447,1603340847750127651),(1448,186922480279572),(1452,12544240887016072650777),(1453,1333156202632519718),(1458,138554371571889),(1461,22817767491),(1463,1769950940862922756),(1465,1333156202632519688),(1470,56631627194409),(1472,1261061224058265608),(1475,1531292599292821524),(1482,9335097462318087569571),(1484,68727597793339),(1491,1603340297994346537),(1492,124825944748214654507376690),(1495,124259512262803),(1503,1116992225403764856),(1515,544986138285416453),(1521,136904567070889),(1529,1711436585126076507),(1537,1585320401457192992),(1555,1135043460841013357),(1563,66524816064553),(1564,4612172460517820334112),(1565,1531279404817817620),(1569,1441205211435065373),(1572,4612235516961729691716),(1587,117661166919752),(1594,66524816064544),(1600,21475369007),(1621,124258908332213),(1622,9150616484391481917560),(1627,136903694655641),(1631,13577258555143807836205),(1633,828761848245592211),(1634,9297974253752878801020),(1650,1531279404146728989),(1662,111233572112012157292773392),(1665,6004246896784072951435311922151428),(1667,905332938588864598),(1668,1531268955497537563),(1670,229256563826765),(1679,1531339878292496409),(1682,544988887064485913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b42f580591119 0x17743a786c50dfe 0x173c06d848914d6 0xbc01d884b184e) (w 0x232424c809b000e 0x3e04c800f0fee 0x206a02cc35b0425 0xbe42da8739123e)) (q (w 0x3c00580070b52 0x20ca005c0070616 0x26e003800b0616 0x11ac391877b097d) (w 0x208c0e38299013e 0xbc2a980070552 0x2de003800f073a 0x1c05b839d0f41))) (q (q (w 0x122414c40b78136 0x26c00780b7038e 0x5443f140b7805e 0x2dc061c7e105ee) (w 0x3c2d48007005e 0xb8c0e083c2816f 0x1c00785b10a92 0x1cc424d40c9805e)) (q (w 0x11340e088af0d66 0x1e4c2d883c30046 0xca406481a310fa 0x26c5be85490506) (w 0x3c05b87f9005e 0x1db402b409b800e 0xa0c19d83171072 0x71c04f874f11d2)))) (q (q (q (w 0x16042b284630aa6 0xbc0e3809f0e46 0x2c04d800f000e 0x1c2d480c28017) (w 0x2e007800b005e 0x25fc1e281c901b9 0x1cdc39c890311e2 0x213404e82a30b72)) (q (w 0x21f418f831706b6 0xbc003846d0b52 0x26c007800b0ff2 0x3e16f82968017) (w 0xc5c425831f0369 0x122456887aa80af 0x1dc24c80010c72 0xc5c42585cf0272))) (q (q (w 0x15c3c588868137 0x4e404d807702b6 0x212c2e782e10ca6 0x17aa02bc46d062e) (w 0x17743a786c50dfe 0x1ab40688c2708d6 0x173c18e844309c6 0x223416f83171096)) (q (w 0x2c02b835b0162 0xc2a04dc02f000e 0x122424c8c490aa6 0x22b420583690132) (w 0x1edc058888d0136 0xd6c005802f00ae 0x1c18b884b0b9e 0x8b461d84aa8133))))) (q (q (q (q (w 0x1b143a4868105de 0x36c24481af0bba 0xc2c2a982a30b9e 0x1e3c43c80770932) (w 0x26404e884b00ae 0x1c18f831706b6 0x15e236800b005e 0x104a04cc553041d)) (q (w 0xc5c02b802f073a 0xc2c209409b800e 0x1c18b8057005e 0x15c04c802e813f) (w 0x15e236809b013e 0x1dc0ab86390931 0x194c09c888f041a 0x1a04cc8c905c2))) (q (q (w 0x20ca04dc46d0696 0xf7c041409f80ae 0x69404984bd0012 0x86c1c682228013) (w 0x228422b8149037a 0x1e4c2a48025025e 0x2420088af10fa 0xca40368111111e)) (q (w 0xc7c2d488af0266 0xc5c42682a3034a 0x7c404c832f052a 0xe62012c35b0616) (w 0x12ec447867708d6 0x1b422180b10612 0x16a443e8793005e 0x1812049c30b034a)))) (q (q (q (w 0xbc44783c709d2 0x36c2d8887d0f26 0x3dc25984950f72 0x1ce448188f10596) (w 0x24c3dc85b90e6e 0x7c404f830b004a 0xc5c1ad884d0546 0x15c04c85a9063e)) (q (w 0x26c01780070016 0x1d7c159400b88da 0x20a2012c0c50886 0x15e418881b0792) (w 0x24e00383430015 0x207c3b482830045 0xc3c18a87651052 0x145c012830f0fc2))) (q (q (w 0x7e2011c30f05fa 0x199c3f0881f0a02 0x16e439b87431206 0x27404985a90046) (w 0x1d9418f835b069e 0x1c17e830f1036 0x8e236802f0016 0x68c00784b70011)) (q (w 0x10042b085e2801f 0xc543b2800f0012 0x8c1ad832f0a2e 0x204a004c0070016) (w 0x2406284430ebe 0x1c28b81a3061e 0x208a004c46d0016 0x207c3b4817d092a)))))) (q (q (q (q (q (w 0xd0c2d885a900ae 0xc54187831f06b6 0x11b43b2854905fa 0x1c0058009005e) (w 0x260568498800f 0x6ca005c007103a 0x1ce4478897f1226 0x1f944328489135e)) (q (w 0x214401e83ed0406 0xfc124400f8ee2 0xc8c10c867304ba 0x197c3aa817507e6) (w 0x26c402983ad0cca 0x152423d82ed0036 0x7b4447401b838e 0xa1c4c1801b01b2))) (q (q (w 0x133a011c0950002 0x155c32584b102be 0x10b430a852904be 0x2fcc2a5857d07c2) (w 0x10c5b58081023a 0x244c68686f10d52 0x1d0439f866711e2 0x5c2dd87430e72)) (q (w 0x11ec00d80110a8a 0x147461b401b851a 0x8c00d88c9004b 0x1c0058095001e) (w 0x2a3c3b1400b805e 0x6e2b28580801f 0x1c01e80fd07d9 0x2c00e802f0016)))) (q (q (q (w 0x2c08780d88047 0x8e093800b8046 0x159419281df01c1 0x16040f781f707f6) (w 0x21443b883230aa2 0x1d0c33387370d9a 0x25fc5d3873f0d52 0x80c2d485b90e72)) (q (w 0x2e4261859510aa 0x15443a287b51666 0x1ce439f897f0d52 0x152410185a90b72) (w 0xbc011823d007f 0x127c3194023800e 0x184c03082150ae6 0x199c5a785f30c3a))) (q (q (w 0x1d0437886570e86 0x4d41b78b491436 0x25fc23e84ff0182 0x14e2dd873911e2) (w 0x14a02bc14f0015 0x152410188510ee2 0x1c0118057047a 0x1c0048023805e)) (q (w 0x2418c800a8013 0x2c118800880c3 0x6c45a4841a8013 0x25fc2d489e90bb6) (w 0x1cbc39b87391206 0x28fc265827f0b76 0xe1c39189d3038e 0x1c1c2c0400b8a92))))) (q (q (q (q (w 0x4bc2368565063e 0x8c004818104fe 0x260038061005e 0x15a011c203003a) (w 0x16ec3a188f30bc2 0x2600480070046 0x240e3800b007d 0x26003802f0046)) (q (w 0x2e00480f10fed 0x1f9400380950159 0x2b5a004c00b0012 0x2194101847b014a) (w 0x8e1fa81a68017 0x2e017800b000d 0x8a01fc0170931 0x3a02bc73f0d52))) (q (q (w 0xbc01f80618a8a 0x163c532403f800e 0x2062ef8a2d0e9e 0xfc00b808f1191) (w 0x23cc62181188127 0x3cc2d485b30e86 0xfc049800b015a 0x2e005801d000e)) (q (w 0xfe0a984a1139d 0x2a049c14f0015 0x31d424c4099824e 0xc64183881b0642) (w 0x1c00580990302 0xfd4199400b8126 0x102c1b7822e8127 0x89c11684e518ce)))) (q (q (q (w 0x1b841778449100a 0x62434086cd0de2 0x272c3a48753138e 0x1de44348aa70b9e) (w 0x1524452888f076a 0x2661518321050e 0x102c18284db0141 0xb24224880518ce)) (q (w 0x272c1f586c502d2 0x11ec00885cf0e9e 0x6f466182a3154e 0x17a04dc20d12aa) (w 0x2c5430081890c2e 0x23cc4bf85f9068a 0xfd4548872b0e42 0x21f44478369197e))) (q (q (w 0x72c15f82af0136 0x15241e98099037a 0x255400e802f050e 0x80202fc321041a) (w 0x14ec168865b098a 0x201407a83c10b5e 0x4a409082270456 0x6240ba807105de)) (q (w 0x2234481868102d2 0x173c3a4874f1396 0x1e3c474847b0022 0xc84151805f1192) (w 0x255407581311096 0x15240038009041a 0x1264101800b050e 0x4c4425405f805e))))))) (q (q (q (q (q (q (w 0x17c3dc89ed0133 0xa1c0178549003a 0x17e24c82030016 0x29440e8151026d) (w 0x3a04dc02f10ca 0x23440b8400f8a92 0x16a42d9874311e6 0xbc04d80d5001e)) (q (w 0x17e003805f0016 0x26e02f82310931 0x8c404d80ad000d 0x17c118881d00be) (w 0x26e0b9811a80bf 0x184c1f280631701 0xe3c2f8809b07e2 0x28a40e181cb04da))) (q (q (w 0xecc0d4409f89c2 0x2c0ae80068143 0x35c17840b780be 0x9b41b785670736) (w 0x137c0e181cb01d2 0x152426289d5071e 0x242434082a308fa 0x1a2c4bf86470d12)) (q (w 0xc841a2868f0d52 0x1f205cc2870302 0x30420783710db6 0xc141528657121e) (w 0xcc2d7840b007e 0x19bc47886f10172 0x1a2434586910d9a 0x212c1518321068a)))) (q (q (q (w 0xf4c43c878f0606 0xbc2a4818108fa 0x2dc004805f050e 0x223203ec00b000e) (w 0x21a405c40c38e52 0xc0c42587290ef2 0x17c00380c30a22 0x152405b800905b2)) (q (w 0x1f40058287005e 0x1f44dc845c80fb 0x32fa05cc0b70012 0x2e400e87ab0622) (w 0x2c003802f00fa 0x24d43f8407d80be 0x60400483d31192 0x152403e80b700be))) (q (q (w 0x2c1438007005e 0xa1c61c80d8816f 0x2c01780b70a92 0x1f402f80070302) (w 0x1ca41d6888e816f 0x1f405b82870a92 0x17c0058007005e 0x17c526800a80fb)) (q (w 0x56203ec00700fa 0x92412380f504a6 0x5a40bf81430242 0x128c05384ae816f) (w 0x18e30986df00c6 0x1cb2053c5530eb5 0x3442e982bf0542 0x3041b784230c3a))))) (q (q (q (q (w 0x23c42fc81ff081a 0x6f40e181cb1212 0x28fc39b87391252 0x13142a4847d131e) (w 0x1dc44b0860d0b4a 0x2e6101881d10a2 0x25fc26f840d1655 0x1ce40e1890911e2)) (q (w 0x15244c78a3f0e6e 0x120c56b40c3898a 0x1e9405c88650193 0x21443b885a50186) (w 0x11c430840b98406 0x11f401f84e1016e 0x103c0e640b781a2 0x6f40e182bf0542))) (q (q (w 0x3441818837016e 0x102c569881d12c2 0xdbc1b8857110b6 0x17e437880c106ca) (w 0x1b3433988f112fe 0x1cdc3a187390e82 0x21443b8847d0b66 0x29403883910406)) (q (w 0x347a070c0b90a92 0x1ce407a852511e2 0x34942dd8a0510b6 0x2e406d817b0406) (w 0x219205cc0e10f4a 0x1c01780b9046a 0x80c02f800b0012 0x504179400980fa)))) (q (q (q (w 0x8fc09e405f848e 0x192447a880909be 0x2d641b486cb0d8e 0x3d404640b9898a) (w 0x29402b85b8811b 0x2442a82030a92 0x1c017800b00fa 0x20cc2d2868c8013)) (q (w 0x2e18a8077073a 0x70c206836d0a4d 0x242437f89d509be 0x23242b587490e9e) (w 0x1e3c2d684990686 0x2c4d984c510f2 0xbc2a480070012 0xdbc5d4861c80af))) (q (q (w 0x17e40ff840d0182 0x70c0e5890911e2 0x28fc39b87391252 0x1524262847d131e) (w 0xa8c40f87690b4a 0x15c00582fd1036 0x1de004802f000e 0x2c03b80a71065)) (q (w 0x1c02b85a50012 0xc3c0044077805e 0x127c1c1847880fb 0x1a741f28633007e) (w 0x3041b786570be6 0x23c42fc86f1071e 0x1e4c43e86cd1212 0x1ce43a081c30396)))))) (q (q (q (q (q (w 0x263c51f80a70e6e 0x16942a484c508fa 0x2c02b807700fa 0xe440178009000e) (w 0x2df432a87f68017 0x15c2a481f280af 0x15e0058009005e 0xe203bc009061e)) (q (w 0x23a42c0884b0aca 0x250437f874f0e46 0x1fdc0e380771192 0x2402b83bb0016) (w 0x25203bc02f0a92 0x1dc4c380570016 0x22005c02f0a92 0x1b40234057862a))) (q (q (w 0x6f42c282730446 0x28fc35487e1031a 0x16e41fa873f0a1e 0x1c2a4804b1046) (w 0xbc2d8800b0012 0xc3c025c4990b4a 0x102c189406d8012 0xbdc402801f1332)) (q (w 0x7e446888f196e 0x285c457847d04e9 0xe7400883f51192 0x1b426285ad003e) (w 0x1c004800b0096 0xe74004401f805e 0x2c44780a700ef 0xbc2d2806d0096)))) (q (q (q (w 0x28a2005c007003e 0x2c2dc873912fe 0x7c2d2802f0a92 0x1aa42a4809e8017) (w 0x1cfc484860f12fe 0x16e439b87430e72 0x13143b4881f0f42 0x17cc031401f8b4a)) (q (w 0x2c00f80068097 0xbc2878499005e 0x24187801f8932 0x24240e1840c80c7) (w 0x2043a489c70e5a 0x13140c385cf0546 0xa42036c5ad0a92 0x2063db87b91372))) (q (q (w 0x17cc110812d07c9 0xe3c069826d0822 0x192435481c30396 0x1d543a889c71212) (w 0x120c2e782a30e92 0x21e43c788c90ad6 0x27e0bd8549098a 0x2e426e877900d9)) (q (w 0x21a2036c9b908fa 0x26e4036887d035a 0xe74040809f0b82 0x2df4293809505a6) (w 0x24005801f00c6 0x7a036c02f000e 0x30a00fc009073a 0x3243c987b910fa))))) (q (q (q (q (w 0x18c0058007003e 0x2e03685a5005e 0x7e0b082950041 0x12c2010c5010789) (w 0xb2c0aa841f02be 0x18e1db80a10136 0x9e412f82610b2d 0x138406e84c900c6)) (q (w 0x9b43978ac509ce 0xbec40d40638a92 0x16d439c8913030e 0x15c41980090b52) (w 0x11ec14c40578932 0x70c0e6406d838e 0x102c569840f016e 0xdc41b785711052))) (q (q (w 0x11f406085f906ca 0x1b34151881f0ed2 0x208c038897f11e2 0xbf440d85a90a92) (w 0x19cc37886a90046 0x1d0c39c87410e7e 0x6342d485b50e6e 0x1a82040c5490fc2)) (q (w 0x17e408f83ef1a0e 0x11f406d862d1a4a 0x1d0c307873902f6 0x6642dd87410de2) (w 0x1cfc35480231046 0x152404087a10b76 0x2c0048007005e 0x8e3f080570932)))) (q (q (q (w 0x20cc2a984831575 0x1264003802f0046 0x36c357402380ae 0x26bc39c847d00a6) (w 0x71c40f87690a92 0xbc24c80070046 0x15e03e802380ae 0x12aa03bc0770045)) (q (w 0x339420783250656 0xcc2d7840b0cae 0x8c0058011111a 0x120c017878f10f2) (w 0x1b3434082a30b9e 0x1bc43a786c50e92 0x212c003856b0ea6 0x2c28d82f71192))) (q (q (w 0x8c004809500ae 0x2341d5401180ee 0x22b41b283890a4a 0x1cc214840907de) (w 0x120c06d86c9128a 0x664531888d02f6 0x223430786c50de2 0x298c3aa874f0ea6)) (q (w 0x146c46487b70ad6 0x1dc00880950a92 0x8c0058007005e 0x6f4022401180ae) (w 0x1e4c169884d016e 0xbdc44780710332 0x15c4457837715a6 0xd941b8836f0cae)))))))) (q (q (q (q (q (q (q (w 0x17e437880c1111e 0x19cc478897f0732 0x1ce43a089030d9a 0x11f42d987370e86) (w 0x16a443e87930a92 0x66400f81288067 0x8d4019401f80e2 0xbc0088057000e)) (q (w 0x1dc004800b0046 0x70c0e5804a8067 0x18c5a28173023e 0x11f406d867d0182) (w 0x1cdc48185a902f6 0x25fc47887430c1e 0x1aa43a086f10e72 0x1e4c1c889af0e7e))) (q (q (w 0xac251404590fa 0x155c37184c70ba2 0xa8c05783e70782 0x116412b82f7109a) (w 0x11444783f51806 0x1bc4354848104da 0x1d0439f890312fe 0x26bc2d487370e72)) (q (w 0x1e4c43e87b902f6 0x1c01982350a92 0x4403b80090046 0x1fe2015c02f00ae) (w 0xbc0158057001e 0x2322007c011000e 0x240058575061e 0x182c18240118046)))) (q (q (q (w 0x289c23e83690e06 0x23244478a17115e 0x1c008839d061e 0x152400781c70012) (w 0x1702008c023005e 0x23243dc82d709ba 0x24008802300ae 0x1b5430c401180ee)) (q (w 0xb3c113807f094a 0x131c33986ff0486 0x7f433887550e9e 0xe442585cf030e) (w 0x9b42c0801b07e6 0x11ec01687210c7e 0x15240e3800b0012 0x44017800f0506))) (q (q (w 0x434090401b800e 0x18545958d028047 0x1ec2ca84a50e2e 0x9242708b4904b6) (w 0x19cc37f85810486 0x1c841fa83fb0c16 0x10e43aa874f0cbe 0x120c2b582ed14c2)) (q (w 0x2c00380110036 0xa0c0178549038e 0x43c029400b801e 0x21f43c98549038e) (w 0x36c1a685ba8023 0x15c23e80110f72 0x2c007802f0a92 0x3c0368077000e))))) (q (q (q (q (w 0x2e01780070016 0x20cc00587650011 0x3c1858008801f 0x18424c400f8016) (w 0xc2c0178007001e 0x3122003c0090016 0xdc00f40098816 0x25842b88447022a)) (q (w 0x3e08081028017 0x208a008c3e90979 0x2e3f088290016 0x206a00dc4d7000d) (w 0x8943f2401f8076 0xb60518afc8057 0x1a017c375000d 0x13cc003403383c6))) (q (q (w 0xe62778006806f 0x1a022c4ed000d 0x1574003404b8ab2 0x15e00d837280a7) (w 0x1a030c1d9000d 0x74c003406383d6 0x1ce278800680db 0x1a03bc827000d)) (q (w 0x1f24003407d972a 0x2063f4800680ff 0x1a046ccad000d 0x2834003409b89ea) (w 0x19e0338006813f 0x1a050c509000d 0xb1c00340a38dba 0x29e2828006814b)))) (q (q (q (w 0x1a057c113000d 0x6c25340b781ce 0x30e28380068173 0x1a064c747000d) (w 0x13400340d38a26 0x3762c68006809b 0x1a070c609000d 0xb1400340e78416)) (q (w 0x3ae368800681d3 0x1a077c661000d 0x142c00340f183ca 0x1ae035800681ef) (w 0x1a07ccbe3000d 0x1f5c00340fd86c6 0x40e11d800681ff 0x1a086c83f000d))) (q (q (w 0xa4c003411184f6 0x4560a580068227 0x1a08bc599000d 0x19ec003411989aa) (w 0x47612680068237 0x1a08fc12b000d 0x156c003412783d2 0x4b62f680068257)) (q (w 0xb6a099c16b000d 0x62c00341358036 0x4ee00d82768273 0x1a09ec51f000d) (w 0x6c04b414184ca 0x25e13e80068037 0x1ca003c361000d 0x23a09cc0dd0272)))))) (q (q (q (q (q (w 0x13409c41438002 0x38209cc3f501ce 0x6e406140e1840e 0x51602680b70712) (w 0x48206ec03301b9 0x1a422982950212 0xb2408980ed01de 0x814039819306ba)) (q (w 0x1ac07e8033040e 0x15340494069809a 0x208c4cc881b062e 0xc441940939066) (w 0x3b640582f91036 0xe4434d802700ad 0x162c57c89f30a56 0x20cc40f809308f6))) (q (q (w 0x1cfc35480ed1226 0x15e2d485b70e72 0x6a049c33d01c1 0xe8c05c40e1841a) (w 0x32c08283be8173 0x28c090807700da 0x2b4c1b280d1008a 0x25c005807112ca)) (q (w 0xcec026839101e2 0x2e16f80e7041a 0x27c1fa8537034d 0x1e840c9800b1046) (w 0x32418a847d0172 0x183c02680e70126 0x1aa439c88f10e86 0x2e2d485b70e7e)))) (q (q (q (w 0x514038c5650259 0x25e05b804d0a2a 0x9c2b98b5b00e5 0x2594569803f06ca) (w 0x13405b80971052 0x199c39b86cd103e 0x1bc439c88f10e86 0x16dc39f86a90e82)) (q (w 0x208a013c7e10b52 0x30432b802701ca 0x1aa400587e10506 0x1d0439f88f10de2) (w 0x1d942d485b70e72 0x2e02b831508fa 0x3843dc847d01f5 0x37429b85a90ec6))) (q (q (w 0x39c1698069073a 0x2afc57540278016 0x2ac039403f88f6 0x2dc026803900af) (w 0xd9429b803e8157 0x2a01cc0730072 0x2244be403f873a 0xf0447b80df038a)) (q (w 0xbdc4268a07018e 0x1e4c3fc8283037e 0x2dac32b830b0e76 0x23c448986f10182) (w 0x1ce43a089030cce 0x11f42db87370e86 0x2c013803f0b52 0xe2005c00b061e))))) (q (q (q (q (w 0x2072013c73911e2 0x16da01cc00b015a 0x13406c85a9004e 0x1cc1ed8b64804f) (w 0x8141ae80ef009a 0x37416c806b01fa 0x39c026803300e6 0x39c0198027007f)) (q (w 0xaa013c0390016 0xfb401c82ff004a 0x22a015c0270016 0x26bc3f1884d1072) (w 0x23cc46880430262 0xe44d787430cce 0xac013800b07da 0xc417f88368057))) (q (q (w 0x943fc403190ca 0x2dac0188043006a 0x1d0c39c866711e2 0x11f40138039135e) (w 0x962d4800b0056 0x1743fc8ae110c9 0x9c00585a9004a 0x8c401c40258056)) (q (w 0x310c41e4027804a 0xac41ae811310aa 0x102409980ff1956 0x4e447988f10842) (w 0x11f44d787430e72 0xcc0518365009a 0x216c5eb85f28057 0x195c063809707ca)))) (q (q (q (w 0x1aa450381bf0182 0x240c33388f10de2 0x1d0c39c87410e7e 0x183414189af0e6e) (w 0x21442d4831908fa 0xc601587e50ee2 0x23dc1e08a070c19 0x23c402a81bf0182)) (q (w 0x5bc0bf89030cce 0x25e439b87430e72 0xc442a86b10b72 0x11f442887710fca) (w 0x29342d4802b0632 0xe400580270632 0x9624c800b804a 0x36c3a786c5170d))) (q (q (w 0xd942e787b70bba 0x1cc42580690a6e 0xb4c01980dd073a 0x134073802505ee) (w 0x9e00588c908f6 0x2bc0a2806100ad 0x92015c0b7009a 0x96c1174031873a)) (q (w 0x6f41f9852f00be 0x29842be82a30b9e 0x29e432b884b027a 0x1aa437882f705aa) (w 0x1a0436686730d8a 0x1d3c3a887530f6e 0x1cec36487490eaa 0x22b420585af0062))))))) (q (q (q (q (q (q (w 0x2efc141854d0056 0x1341c880b70226 0x1fdc23d88790f1e 0x232401380250616) (w 0x14444640318016 0x1fdc012830b0062 0x2c464847b004e 0x51409d88ac804f)) (q (w 0x1e3c09883ad0a6e 0x1fdc13f88c910f2 0x7400b87b7007e 0x2c1c8802710c6) (w 0x245457e4031804a 0x223201ac3211332 0xd4425803100ea 0x9400b803f0fee))) (q (q (w 0x9c431801d0f6e 0x8c4013c00b1192 0x44c37b4031804a 0x1ac2a78205111a) (w 0x2ebc42587b70642 0x1fc181801d050e 0x47c18780dd10c6 0x94013800b009a)) (q (w 0xe7c09240358062 0x6e415c80cd0742 0x30c069809b057a 0x218c00e87b7009a) (w 0x3fc05b8035061e 0x940058113177e 0x1c40974039804e 0x268434786a90072)))) (q (q (q (w 0x9fc0c083031096 0x1fdc187831910c6 0x94013800b0062 0x1a544464039806a) (w 0xc640c0827f0072 0xd43fb830f10c6 0x9c012803108fa 0x1c043400b8016)) (q (w 0x7a003c04d0712 0x16a4405883303ce 0x9e379881c804b 0x354419829d0091) (w 0x7a012c025103a 0x1b9c40e401f93b2 0x207c3b48833003e 0xc2a00fc0250b52))) (q (q (w 0x1cc1ed80258282 0x374073804d0066 0x4dc00e87a28063 0x16a407981e70262) (w 0xd9408c4035803e 0x1342dc8ac70d86 0x7c01a84890b52 0xc2c140839c806b)) (q (w 0x20dc41c80a88073 0x1cfc47989130d52 0x16d45cc87430e72 0x3cc2a6810f0b52) (w 0x4c400f80350072 0x1db43734035803e 0x16a44ec88371072 0x7c01c803505fe))))) (q (q (q (q (w 0xd601a8489157a 0xdec16c824b03b9 0x6c02980d90722 0x39c06e8031022e) (w 0xc2c00f401b841a 0x1d0c47980b28073 0xe4432828d135e 0xd400f801b0ff2)) (q (w 0x46c47985548037 0xa1c16c80130e86 0xc443280d90b72 0x27940dc40138b52) (w 0x13405b80ab0056 0x16a42db87370d9a 0xe7406d8177111e 0x16dc3a186670a02))) (q (q (w 0x4c3fc85a910fa 0xd9435b80448073 0x704457846b12ca 0x4c02680b70056) (w 0x40a015c0390f72 0x6405a81291612 0x66221865d0ebe 0x16404880650045)) (q (w 0xb5466182bf07ee 0x6ec13183528047 0xb3416581ef063e 0x13ec122403f809a) (w 0xfc007810100f2 0x2d441b280370a6e 0x331415b846512ee 0x22bc205802301a2)))) (q (q (q (w 0x21f43c9804d0032 0x23c433982a305aa 0x281c1ce873900aa 0xbdc42687371206) (w 0x6fc01c87b90346 0x223c2dc87430cce 0x1fe414185a90056 0x172416540238026)) (q (w 0x2fc09088f701ea 0x864387804f00b6 0x6f40308063057a 0x199c02a81bf0046) (w 0x1cdc3a187391206 0xa8c015888f0b72 0x68c1ce82f7109a 0x1e4c01c87b905aa))) (q (q (w 0x1fe414185a910fa 0x14bc25240238026 0x16a42948cfd0582 0x14f41ca853e8057) (w 0x25ac1618425042e 0x30406b861f08ea 0x15468488f716de 0x1afc38e82370056)) (q (w 0xf941fc86150cd2 0x7d4640816d0c06 0x102409886e515fa 0x6fc42682ad0b46) (w 0x199c47886a911a2 0x1d0439f88f30ce6 0x26bc39b87430e72 0xa0c0118865003a)))))) (q (q (q (q (q (w 0x16a400d80130ff2 0x7c01a879310fa 0x1f2009c00b009a 0x1d9c003401b80da) (w 0x20c03780bc800f 0x33c07f401f81e2 0xd2c03383bf0832 0x7c00d82b3091a)) (q (w 0x11b4197835b052a 0x24c06481970076 0xc543b2804d01ce 0x240c33380208037) (w 0x7e2db87370e86 0x694201882b0565 0x3ac01d846d06b6 0xaca010c00b0026))) (q (q (w 0x2740078829018a 0x11b418f835b0596 0x281c1518769103e 0x3e40d801b0fc2) (w 0x3a011c04b0e19 0x199c02a8329037e 0x1d0c39c801f1206 0xa0c2dc82a30e6e)) (q (w 0x207c3f088231036 0xc543b285a90baa 0xd6c04e831f0036 0x8401d802308da) (w 0x212007c00b0026 0x47c40e8041050e 0x14fa003c00705d6 0x1dc0d0848d0cb2)))) (q (q (q (w 0x27c29b881d004e 0x47c011804d000e 0x28a003c09301ce 0x3c41d283bf00da) (w 0x12f425d841907d2 0x60c159848d02ca 0x1c236833911da 0x1e011804d0126)) (q (w 0x4ac2f1848d03f5 0x1f84299881c8037 0x1c236831f0036 0x2c00985a9001e) (w 0x13415784f8800f 0x2ebc086400f8066 0x23b40c180108037 0x44c006848d08da))) (q (q (w 0x8e4007801b06ba 0x28c02580930606 0x13408f803301ba 0x2c0098007061e) (w 0x1cfc354812c801b 0x178c09785b50aca 0x1f943c385a9091a 0x48c097400f8046)) (q (w 0x252008c48d0976 0x34007846d11c6 0x2c0098007061e 0xd6c200889c800f) (w 0x12f4005800708da 0x2c4023400d8016 0x4e0038498801f 0xba4012401b873a))))) (q (q (q (q (w 0x6d44568415087a 0xc5c197884b0216 0x4bc236808d063e 0x232402683bd175e) (w 0x1c00580130f6e 0x65c1ad80e2803f 0x2c0068021834a 0x126c1ee80a0804b)) (q (w 0x9600d801f004a 0x6f40938283039d 0xf741ec8119006e 0x2234010800d0936) (w 0x6c06d801f004a 0x1fdc464804d0f6e 0x1c00580130062 0x22b41b280088037))) (q (q (w 0x158c0468019006e 0x1341de8baf001e 0x142a681a305aa 0x173c1ce84890016) (w 0x4c00d82f71096 0xdb2004c0071192 0x1ec115822d026a 0x924121840b0b5e)) (q (w 0x110c0de80c1115a 0xf741ec875f006e 0x1b14004800d0936 0x1d243aa874f0ce6) (w 0xa0c24485cf0bba 0x68c1ce884b0a9a 0x1fdc00d82f7000a 0x1e3c02680130062)))) (q (q (q (w 0x1600388c90016 0xa1c09880291095 0x232400980170a9a 0x1c0028863003a) (w 0x3601687f68013 0x1d4406e88f30d52 0xa1c39d85630eaa 0x122424c80170a9a)) (q (w 0x218c00e83bd0012 0x227400388c9000a 0x1a94040400f800e 0x6602680e70066) (w 0xec4039804f16e5 0x47401783ff0fee 0x1edc02680b7089a 0x1cec3aa8667050e))) (q (q (w 0x122400e8499002e 0x2c00288630012 0x3e00780071192 0x1edc15680190019) (w 0x1d5447982870a9a 0x5c39d87510d52 0x24244801d0932 0x3c464800510c6)) (q (w 0x126400b8347000e 0x23240028863003a 0x4444e4005800e 0x140118007089a) (w 0x68425e40098016 0x4bc476833d07d2 0x2274011848d08da 0x218c00e87b70012))))))))) (q (q (q (q (w 0x8c009830f0606 0x160058007000a 0x18f40024007811e 0x3644f780988013) (w 0x42d88009007a 0x12a2004c005000e 0xe7401e80d9020e 0x1400380010012)) (q (w 0x1c08a80050222 0x28ec0034001800a 0xf2003c005014a 0x1cec3aa88f31432) (w 0x36400084890286 0x14003808f027e 0x1408a808e8013 0x12a42a686b48017))) (q (q (w 0x4ec402400d81b2 0x1b141fa8b6b0ef2 0x1cec2a6874f0176 0x11f401e81430b62) (w 0x101c1568018801f 0x3c447854f01d2 0x2400682dd0b8a 0x23c0a182870016)) (q (w 0x2940008007007a 0x58c2b74001800a 0x119c23683030006 0x13415780610266) (w 0x23c07c80150baa 0x1c06480f7007a 0xe0008005014a 0x12a429b87290461)))) (q (w 0x1c2c0318113014e 0xa1c00a8baf0006 0x23c0a1800b0192 0x407b8007007a) (w 0x6140268005014a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h30 h42 h44 h52 h56 h58 h63 h64 h94 h111 h117 h120 h122 h123 h125 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4002,(R u1 Z5 1),(R u1 Z5 1)⟩,Z940,Z2052,Z3328⟩,⟨⟨(R Z270 u5 5),(R Z4101 u63 63),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1194,Z2344,Z3589⟩,⟨(R u27 Z509 27),(R u94 Z1532 94),Z2623,Z3780⟩,⟨Z774,Z1773,(R (R u56 Z2883 56) u64 64),Z3923⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4021 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1021,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3384⟩,⟨⟨(R u7 Z338 7),Z4129,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1235,Z2389,Z3651⟩,⟨Z593,(R u27 Z1554 27),Z2689,Z3827⟩,⟨Z802,Z1848,(R u121 Z2944 121),(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4055,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1097 u30 30),Z2255,Z3445⟩,⟨⟨(R u1 Z389 1),(R Z4157 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u27 Z1352 27),(R Z2487 u128 128),Z3707⟩,⟨Z657,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2760,Z3863⟩,⟨Z868,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z3962 u26 26)⟩⟩,⟨⟨⟨Z163,Z4074,Z163,Z163⟩,(R u7 Z1149 7),(R u37 Z2294 37),Z3510⟩,⟨(R Z461 u26 26),Z1438,(R (R Z2563 u52 52) u58 58),Z3753⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1703 65) 101),(R (R Z2802 u117 117) u120 120),Z3899⟩,⟨Z904,(R u37 (R u7 Z1962 7) 37),(R u94 Z3204 94),(R Z3981 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z964 u91 91),Z2064,Z3335⟩,⟨⟨(R u7 Z315 7),Z4107,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u56 Z1198 56),(R u42 Z2348 42),Z3614⟩,⟨Z526,(R u94 Z1536 94),(R Z2642 u123 123),Z3786⟩,⟨Z778,Z1799,(R u57 Z2920 57),Z3927⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4026 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1027,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3390⟩,⟨⟨(R u7 Z342 7),Z4141,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1253 57),Z2444,Z3656⟩,⟨Z598,(R u27 Z1559 27),(R u37 Z2706 37),Z3831⟩,⟨Z808,Z1866,(R u57 (R u27 Z3003 27) 57),Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4060,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1102 u30 30),Z2259,Z3458⟩,⟨⟨(R u65 Z415 65),Z4165,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R u27 Z1363 27) u28 28),(R u57 Z2497 57),Z3713⟩,⟨Z670,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2766 56),Z3873⟩,⟨Z880,(R u37 Z1909 37),(R (R Z3104 u122 122) u128 128),Z3967⟩⟩,⟨⟨⟨Z181,Z4079,Z181,Z181⟩,(R u71 Z1169 71),(R (R Z2325 u111 111) u125 125),Z3519⟩,⟨Z477,(R Z1442 u91 91),Z2573,Z3758⟩,⟨Z758,(R u42 Z1726 42),(R u56 Z2810 56),(R Z3903 u26 26)⟩,⟨Z908,(R u101 (R u71 Z1988 71) 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z992 u28 28) u52 52),(R u57 Z2076 57),Z3351⟩,⟨⟨(R u71 Z320 71),(R Z4113 u63 63),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u56 Z1202 56),Z2365,Z3618⟩,⟨Z547,(R u94 Z1540 94),Z2675,Z3805⟩,⟨Z788,Z1818,(R u57 Z2924 57),Z3934⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4031 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1036,(R Z2194 u44 44),Z3417⟩,⟨⟨(R u71 Z365 71),(R Z4146 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1271 121),(R (R Z2458 u44 44) u64 64),Z3663⟩,⟨Z609,Z1588,(R u37 Z2716 37),Z3837⟩,⟨(R u1 Z821 1),Z1870,Z3052,Z3953⟩⟩,⟨⟨⟨Z155,Z4065,Z155,Z155⟩,Z1129,Z2269,Z3479⟩,⟨Z440,(R u27 Z1367 27),(R u121 Z2516 121),Z3719⟩,⟨(R u7 Z707 7),(R u94 Z1646 94),Z2770,Z3877⟩,⟨Z892,(R u37 Z1913 37),(R u57 Z3123 57),Z3972⟩⟩,⟨⟨⟨Z187,Z4089,Z187,Z187⟩,(R u71 Z1175 71),Z2333,Z3531⟩,⟨(R Z488 u106 106),(R Z1470 u30 30),(R Z2591 u122 122),Z3762⟩,⟨Z764,(R u42 Z1732 42),(R (R Z2855 u117 117) u120 120),Z3909⟩,⟨Z918,(R u56 Z2023 56),Z3318,Z3992⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4016 u63 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z996 u28 28) u52 52),(R u121 Z2109 121),Z3372⟩,⟨⟨(R u71 Z330 71),Z4122,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1220,Z2375,Z3633⟩,⟨(R (R Z569 u28 28) u44 44),(R u94 Z1544 94),Z2682,Z3823⟩,⟨Z796,(R (R Z1842 u44 44) u52 52),(R u57 Z2928 57),(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4051,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1073 u69 69) u117 117),(R Z2220 u123 123),Z3436⟩,⟨⟨(R u71 Z369 71),Z4151,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u94 Z1325 94),(R (R Z2482 u111 111) u128 128),Z3670⟩,⟨(R Z647 u69 69),(R Z1600 u91 91),(R u56 Z2754 56),Z3859⟩,⟨(R u65 Z840 65),(R u37 Z1880 37),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3958⟩⟩,⟨⟨⟨Z159,Z4069,Z159,Z159⟩,(R u7 Z1141 7),(R u37 Z2278 37),Z3496⟩,⟨Z451,Z1434,Z2547,Z3733⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1677 1) 37),Z2796,Z3895⟩,⟨Z899,(R u101 Z1936 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3977⟩⟩,⟨⟨⟨Z261,Z4097,Z261,Z261⟩,(R u56 Z1186 56),(R u42 Z2340 42),Z3575⟩,⟨Z497,(R u94 Z1528 94),(R Z2615 u52 52),Z3774⟩,⟨Z770,Z1757,(R u56 Z2875 56),Z3915⟩,⟨(R u27 Z926 27),(R u56 Z2030 56),Z3323,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4003,(R u1 Z15 1),(R u1 Z15 1)⟩,Z944,Z2055,Z3330⟩,⟨⟨(R Z298 u69 69),(R Z4102 u63 63),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 Z1195 56),Z2345,Z3591⟩,⟨(R u27 Z512 27),(R u94 Z1533 94),Z2626,Z3782⟩,⟨Z775,Z1787,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3924⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4022 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1022,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3385⟩,⟨⟨(R u7 Z339 7),(R Z4130 u63 63),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2406 u63 63),Z3652⟩,⟨Z595,Z1555,Z2693,Z3828⟩,⟨Z803,Z1850,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4057,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1098 u30 30),Z2256,Z3446⟩,⟨⟨(R u1 Z392 1),Z4159,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u27 Z1358 27),Z2488,Z3708⟩,⟨Z663,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2762,Z3864⟩,⟨Z871,(R u37 Z1906 37),(R (R (R Z3101 u122 122) u123 123) u128 128),Z3964⟩⟩,⟨⟨⟨Z164,Z4076,Z164,Z164⟩,(R u71 Z1158 71),(R u37 Z2296 37),Z3512⟩,⟨Z467,Z1439,(R (R Z2565 u52 52) u58 58),Z3754⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1704 65) 101),(R (R Z2803 u117 117) u120 120),Z3900⟩,⟨Z905,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3205 u122 122) u125 125) u128 128),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4007,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z969 u91 91),(R u57 (R u42 Z2067 42) 57),Z3337⟩,⟨⟨(R u7 Z316 7),Z4108,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1199,Z2349,Z3615⟩,⟨(R Z540 u91 91),(R u94 Z1537 94),(R Z2644 u123 123),Z3789⟩,⟨Z780,Z1813,(R u57 Z2921 57),Z3928⟩⟩,⟨⟨⟨Z61,(R Z4027 u26 26),Z61,Z61⟩,Z1028,Z2170,Z3397⟩,⟨⟨(R u7 Z343 7),Z4142,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1254 57),Z2450,Z3658⟩,⟨Z599,(R u27 Z1564 27),(R u37 Z2710 37),Z3832⟩,⟨Z811,Z1867,(R u57 Z3013 57),Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4062,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u94 Z1117 94),Z2266,Z3469⟩,⟨⟨(R u65 Z427 65),(R Z4166 u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R u27 Z1364 27) u28 28),(R u57 Z2499 57),Z3715⟩,⟨(R Z675 u30 30),(R u94 Z1633 94),(R u56 Z2767 56),Z3874⟩,⟨Z883,(R u37 Z1910 37),(R u57 Z3110 57),Z3968⟩⟩,⟨⟨⟨Z183,Z4080,Z183,Z183⟩,(R u71 Z1171 71),Z2329,Z3522⟩,⟨Z478,Z1447,Z2579,Z3759⟩,⟨Z759,(R u42 Z1727 42),(R u56 Z2813 56),(R Z3904 u26 26)⟩,⟨Z910,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3262 u111 111) u123 123) u128 128),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z993 u52 52),(R u57 Z2080 57),Z3352⟩,⟨⟨(R u71 Z321 71),Z4116,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1209,Z2369,Z3619⟩,⟨Z548,(R u94 Z1541 94),Z2676,Z3818⟩,⟨Z790,Z1825,(R u57 Z2925 57),Z3935⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4032 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1041,Z2198,Z3432⟩,⟨⟨(R u71 Z366 71),Z4147,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1282 u91 91),(R (R Z2460 u44 44) u64 64),Z3665⟩,⟨(R Z621 u5 5),Z1589,(R u37 Z2719 37),Z3841⟩,⟨(R u1 Z823 1),(R u37 Z1873 37),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3954⟩⟩,⟨⟨⟨Z156,Z4066,Z156,Z156⟩,(R u7 Z1132 7),(R Z2270 u106 106),Z3481⟩,⟨Z441,Z1431,(R u121 Z2523 121),Z3721⟩,⟨(R u7 Z710 7),(R Z1657 u128 128),Z2771,Z3878⟩,⟨Z894,(R u101 Z1932 101),(R u57 Z3124 57),Z3973⟩⟩,⟨⟨⟨Z189,Z4090,Z189,Z189⟩,Z1182,(R u42 Z2335 42),Z3534⟩,⟨(R Z491 u106 106),(R Z1472 u30 30),(R Z2592 u122 122),Z3763⟩,⟨Z765,Z1735,(R (R Z2856 u117 117) u120 120),Z3910⟩,⟨(R u27 Z919 27),(R u56 Z2025 56),Z3319,Z3993⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4018 u26 26),Z35,Z35⟩,Z1017,(R u42 Z2122 42),Z3373⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4126,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1225,(R Z2380 u106 106),Z3635⟩,⟨(R (R Z570 u28 28) u44 44),(R u94 Z1545 94),Z2683,Z3824⟩,⟨Z797,(R (R Z1843 u44 44) u52 52),(R (R u57 Z2929 57) u58 58),Z3939⟩⟩,⟨⟨⟨Z87,Z4052,Z87,Z87⟩,Z1076,(R (R Z2221 u111 111) u123 123),Z3437⟩,⟨⟨(R u71 Z370 71),(R Z4152 u63 63),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u94 Z1326 94),(R (R Z2484 u111 111) u128 128),Z3689⟩,⟨Z652,Z1606,(R u56 Z2755 56),Z3860⟩,⟨Z859,(R u37 (R Z1888 u5 5) 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3959 u63 63)⟩⟩,⟨⟨⟨Z160,Z4071,Z160,Z160⟩,(R u7 Z1145 7),(R u37 Z2285 37),Z3501⟩,⟨(R u42 Z453 42),Z1435,Z2551,Z3739⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1678 1) 37),Z2797,Z3896⟩,⟨Z901,(R u101 Z1937 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3978⟩⟩,⟨⟨⟨Z264,Z4098,Z264,Z264⟩,(R u56 Z1189 56),(R u42 Z2341 42),Z3577⟩,⟨(R u27 Z499 27),(R u94 Z1529 94),(R Z2616 u52 52),Z3775⟩,⟨Z771,(R Z1760 u106 106),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3916⟩,⟨(R u27 Z928 27),(R u56 Z2031 56),Z3324,(R Z3998 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z947,(R Z2060 u120 120),Z3331⟩,⟨⟨(R u7 Z305 7),Z4103,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1196,(R u42 Z2346 42),Z3593⟩,⟨Z520,(R u94 Z1534 94),Z2627,Z3783⟩,⟨Z776,Z1788,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3925⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4023 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1023,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3386⟩,⟨⟨(R u7 Z340 7),(R Z4131 u63 63),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 (R u27 Z1250 27) 57),(R Z2408 u63 63),Z3653⟩,⟨Z596,Z1556,(R Z2694 u120 120),Z3829⟩,⟨Z804,Z1855,(R u57 Z3001 57),Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4058,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1100 u30 30),Z2257,Z3449⟩,⟨⟨(R u1 Z398 1),Z4160,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u27 Z1360 27),(R u57 Z2490 57),Z3710⟩,⟨Z665,(R (R Z1630 u30 30) u64 64),(R u56 Z2764 56),Z3866⟩,⟨Z876,(R u37 Z1907 37),(R (R Z3102 u122 122) u123 123),Z3965⟩⟩,⟨⟨⟨Z178,Z4077,Z178,Z178⟩,(R u71 Z1161 71),Z2299,Z3514⟩,⟨Z469,Z1440,(R Z2566 u58 58),Z3756⟩,⟨(R u71 Z745 71),Z1712,Z2806,Z3901⟩,⟨Z906,(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4009,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R u57 (R u42 Z2070 42) 57),Z3338⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4111,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u56 Z1200 56),Z2358,Z3616⟩,⟨(R Z545 u91 91),(R u94 Z1538 94),(R Z2645 u123 123),Z3792⟩,⟨Z782,Z1814,(R u57 Z2922 57),Z3930⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4028 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1032,(R Z2191 u44 44),Z3401⟩,⟨⟨(R u7 Z344 7),Z4144,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1268 121),(R (R Z2456 u44 44) u64 64),Z3660⟩,⟨Z602,(R u27 Z1565 27),(R u37 Z2712 37),Z3833⟩,⟨(R u1 Z814 1),Z1868,(R u57 (R u27 Z3014 27) 57),Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4063,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u94 Z1122 94),Z2267,Z3472⟩,⟨⟨(R u65 Z428 65),(R Z4167 u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R u27 Z1365 27) u28 28),(R u57 Z2503 57),Z3716⟩,⟨(R Z678 u30 30),(R u94 Z1634 94),(R u56 Z2768 56),Z3875⟩,⟨(R Z885 u26 26),(R u37 Z1911 37),(R u57 Z3111 57),Z3969⟩⟩,⟨⟨⟨Z184,Z4083,Z184,Z184⟩,(R u71 Z1172 71),(R u42 Z2330 42),Z3524⟩,⟨Z480,(R Z1468 u30 30),(R Z2588 u122 122),Z3760⟩,⟨Z761,Z1728,(R Z2832 u63 63),Z3907⟩,⟨Z913,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3263 u111 111) u123 123) u125 125),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z994 u28 28) u52 52),(R u121 Z2102 121),Z3353⟩,⟨⟨(R u71 Z327 71),Z4118,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1213,Z2370,Z3620⟩,⟨Z557,(R u94 Z1542 94),Z2677,Z3820⟩,⟨Z791,Z1831,(R u57 Z2926 57),Z3936⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4033 u26 26) u63 63),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1046 u5 5),(R (R Z2217 u111 111) u123 123),Z3433⟩,⟨⟨(R u71 Z367 71),Z4148,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u94 Z1315 94),(R (R Z2461 u44 44) u64 64),Z3666⟩,⟨(R Z623 u5 5),Z1594,Z2722,Z3854⟩,⟨(R u1 Z830 1),(R u37 Z1876 37),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3955⟩⟩,⟨⟨⟨Z157,Z4067,Z157,Z157⟩,(R u7 Z1135 7),(R Z2271 u106 106),Z3488⟩,⟨(R u42 Z444 42),Z1432,(R u121 Z2529 121),Z3722⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1666 1) 37),Z2772,Z3879⟩,⟨Z895,(R u101 Z1933 101),Z3158,Z3974⟩⟩,⟨⟨⟨Z190,Z4091,Z190,Z190⟩,Z1183,(R u42 Z2336 42),Z3572⟩,⟨Z493,(R Z1499 u125 125),(R Z2593 u122 122),Z3764⟩,⟨Z768,Z1750,(R u56 Z2862 56),Z3913⟩,⟨Z921,(R u56 Z2028 56),Z3321,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4019 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1018,(R u42 Z2126 42),Z3380⟩,⟨⟨Z334,Z4127,Z334,Z334⟩,(R Z1231 u120 120),Z2383,Z3644⟩,⟨(R (R Z571 u28 28) u44 44),(R u94 Z1546 94),Z2687,Z3825⟩,⟨Z799,(R (R Z1844 u44 44) u52 52),(R u121 Z2942 121),Z3940⟩⟩,⟨⟨⟨Z88,Z4053,Z88,Z88⟩,Z1080,(R (R Z2222 u111 111) u123 123),Z3439⟩,⟨⟨Z386,Z4155,Z386,Z386⟩,(R u94 Z1331 94),(R (R Z2485 u111 111) u128 128),Z3690⟩,⟨Z653,Z1614,(R u56 Z2757 56),Z3861⟩,⟨Z864,(R u101 Z1891 101),Z3098,Z3960⟩⟩,⟨⟨⟨Z161,Z4072,Z161,Z161⟩,(R u7 Z1146 7),(R u37 Z2287 37),Z3508⟩,⟨(R u42 Z455 42),Z1436,Z2560,Z3750⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1692 65) 101),Z2798,Z3897⟩,⟨Z902,(R u101 Z1939 101),(R (R Z3183 u30 30) u58 58),(R Z3979 u63 63)⟩⟩,⟨⟨⟨Z267,Z4099,Z267,Z267⟩,(R u56 Z1191 56),(R u42 Z2342 42),Z3578⟩,⟨Z500,(R u94 Z1530 94),(R Z2618 u52 52),Z3776⟩,⟨Z772,(R Z1763 u106 106),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3919⟩,⟨(R u27 Z932 27),Z2033,Z3325,(R Z3999 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4005,(R u65 Z19 65),(R u65 Z19 65)⟩,Z950,(R Z2061 u120 120),Z3333⟩,⟨⟨(R u7 Z306 7),Z4106,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u56 Z1197 56),(R u42 Z2347 42),Z3613⟩,⟨Z523,(R u94 Z1535 94),(R Z2641 u123 123),Z3784⟩,⟨Z777,Z1791,(R u57 Z2919 57),Z3926⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4024 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1025,(R (R u42 Z2142 42) u58 58),Z3388⟩,⟨⟨(R u7 Z341 7),Z4140,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 (R u27 Z1251 27) 57),Z2435,Z3654⟩,⟨Z597,(R u27 Z1558 27),(R Z2696 u120 120),Z3830⟩,⟨Z805,Z1861,(R u57 Z3002 57),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4059,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1101 u30 30),Z2258,Z3452⟩,⟨⟨Z410,(R Z4161 u63 63),Z410,Z410⟩,(R (R u27 Z1362 27) u28 28),(R u57 Z2493 57),Z3712⟩,⟨Z667,(R (R Z1631 u28 28) u64 64),(R u56 Z2765 56),Z3868⟩,⟨Z877,(R u37 Z1908 37),(R (R Z3103 u123 123) u128 128),Z3966⟩⟩,⟨⟨⟨Z179,(R Z4078 u63 63),Z179,Z179⟩,(R u71 Z1165 71),(R u101 Z2307 101),Z3515⟩,⟨Z472,(R Z1441 u91 91),(R (R Z2567 u52 52) u58 58),Z3757⟩,⟨(R u71 Z748 71),(R u42 Z1723 42),(R u56 Z2807 56),Z3902⟩,⟨Z907,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z991 u28 28),(R u57 (R u42 Z2074 42) 57),Z3339⟩,⟨⟨(R u71 Z319 71),Z4112,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u56 Z1201 56),Z2359,Z3617⟩,⟨Z546,(R u94 Z1539 94),(R Z2646 u123 123),Z3801⟩,⟨Z783,Z1817,(R u57 Z2923 57),Z3933⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4029 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1034,(R Z2193 u44 44),Z3408⟩,⟨⟨Z360,Z4145,Z360,Z360⟩,(R u121 Z1270 121),(R Z2457 u44 44),Z3661⟩,⟨Z605,Z1583,(R u37 Z2714 37),Z3835⟩,⟨(R u1 Z817 1),Z1869,(R u57 (R u27 Z3015 27) 57),Z3952⟩⟩,⟨⟨⟨Z141,(R Z4064 u63 63),Z141,Z141⟩,Z1125,Z2268,Z3477⟩,⟨(R u65 Z430 65),(R (R u27 Z1366 27) u28 28),Z2511,Z3718⟩,⟨Z705,(R u94 Z1635 94),(R u56 Z2769 56),Z3876⟩,⟨(R Z888 u26 26),(R u37 Z1912 37),(R u57 Z3112 57),Z3970⟩⟩,⟨⟨⟨Z186,Z4087,Z186,Z186⟩,(R u71 Z1174 71),Z2332,Z3528⟩,⟨Z483,(R Z1469 u30 30),(R Z2589 u122 122),Z3761⟩,⟨Z762,(R u42 Z1729 42),Z2850,Z3908⟩,⟨Z917,Z2011,Z3317,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4015,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z995 u28 28) u52 52),(R u121 Z2106 121),Z3359⟩,⟨⟨(R u71 Z328 71),Z4120,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1219,Z2371,Z3632⟩,⟨(R Z568 u44 44),(R u94 Z1543 94),Z2681,Z3821⟩,⟨Z794,(R (R Z1839 u44 44) u52 52),(R u57 Z2927 57),(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4050,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1049 u5 5),(R (R Z2219 u111 111) u123 123),Z3434⟩,⟨⟨(R u71 Z368 71),Z4150,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u94 Z1320 94),Z2472,Z3668⟩,⟨(R Z625 u5 5),Z1595,Z2753,Z3858⟩,⟨Z833,(R u37 Z1879 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3957⟩⟩,⟨⟨⟨Z158,Z4068,Z158,Z158⟩,(R u7 Z1139 7),Z2276,Z3495⟩,⟨(R u42 Z447 42),Z1433,Z2541,Z3724⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1672 1) 37),Z2773,Z3881⟩,⟨Z897,(R u101 Z1934 101),(R (R Z3179 u58 58) u64 64),Z3975⟩⟩,⟨⟨⟨Z247,Z4093,Z247,Z247⟩,Z1184,Z2339,Z3574⟩,⟨(R u27 Z496 27),(R u94 Z1527 94),Z2594,Z3769⟩,⟨Z769,Z1754,(R u56 Z2863 56),Z3914⟩,⟨(R u27 Z922 27),Z2029,Z3322,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4020 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1020,(R u42 Z2135 42),Z3382⟩,⟨⟨(R u7 Z335 7),Z4128,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1232 u120 120),Z2386,Z3645⟩,⟨(R (R Z572 u28 28) u44 44),Z1553,Z2688,Z3826⟩,⟨Z801,Z1846,(R u121 Z2943 121),Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4054,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1095,Z2254,Z3443⟩,⟨⟨Z387,Z4156,Z387,Z387⟩,(R Z1338 u122 122),(R (R Z2486 u111 111) u128 128),Z3696⟩,⟨Z656,(R (R Z1627 u28 28) u30 30),Z2758,Z3862⟩,⟨Z865,(R u101 Z1898 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3961⟩⟩,⟨⟨⟨Z162,Z4073,Z162,Z162⟩,(R u7 Z1148 7),(R u37 Z2291 37),Z3509⟩,⟨(R u42 Z458 42),Z1437,(R (R Z2562 u52 52) u58 58),Z3752⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1698 65) 101),Z2799,Z3898⟩,⟨Z903,(R u101 Z1940 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3980⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4100,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1193,Z2343,Z3579⟩,⟨(R u27 Z503 27),(R u94 Z1531 94),(R Z2619 u52 52),Z3778⟩,⟨Z773,Z1765,(R u56 (R Z2882 u52 52) 56),Z3920⟩,⟨(R u27 Z935 27),Z2048,Z3327,Z4001⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
