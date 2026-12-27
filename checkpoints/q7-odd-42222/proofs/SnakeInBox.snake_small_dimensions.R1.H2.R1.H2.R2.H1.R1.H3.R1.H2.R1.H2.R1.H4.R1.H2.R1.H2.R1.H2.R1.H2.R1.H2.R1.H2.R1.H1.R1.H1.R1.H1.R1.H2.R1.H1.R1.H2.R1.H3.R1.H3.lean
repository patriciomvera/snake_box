import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2376026 : Store4 := (node (node (node (node (node (lf 286725) (lf 125905424130211) (lf 101553310987325458780586000) (lf 3195205)) (node (lf 95118293082253) (lf 1062946280693907596) (lf 1135030266232520860) (lf 10201653272)) (node (lf 1677910035) (lf 4228177943) (lf 68726792233005) (lf 123156577386536)) (node (lf 10671579287) (lf 1859779) (lf 3211529) (lf 16913031292))) (node (node (lf 4630585349) (lf 1368103) (lf 186923151294484) (lf 3178833)) (node (lf 5435957261) (lf 11745452199) (lf 15369789603) (lf 15301640199)) (node (lf 101715094462613) (lf 1116998273120764056) (lf 202317522370608) (lf 102266661453876)) (node (lf 53330676293649) (lf 1468216364241534982) (lf 3408153) (lf 16912449615))) (node (node (lf 188423) (lf 101716168335525) (lf 1117015867454570696) (lf 3514795)) (node (lf 1812111379) (lf 35737416572945) (lf 131407277777123) (lf 10201194520)) (node (lf 10404369013426501156891) (lf 4228341791) (lf 2072701) (lf 109963645616186)) (node (lf 123708011454617) (lf 12175328519692063703106) (lf 3195173) (lf 16644866148))) (node (node (lf 92919001325701) (lf 102816082665643) (lf 6510321693) (lf 3482023)) (node (lf 29138736029701) (lf 12550824083) (lf 7449976939) (lf 14362574876)) (node (lf 121506572181645) (lf 175926223028256) (lf 17114710206) (lf 125357211287616)) (node (lf 29139809902627) (lf 14832738445) (lf 3522869) (lf 29139809902627)))) (node (node (node (lf 1335429) (lf 99517413531813) (lf 1008921229322191048) (lf 3342663)) (node (lf 385041) (lf 3288719403) (lf 1843297) (lf 11543830572)) (node (lf 118208171548823) (lf 170428463366166) (lf 139104127393965) (lf 138549740404776)) (node (lf 35736342749213) (lf 4899512325) (lf 3195149) (lf 14362935368))) (node (node (lf 4630814725) (lf 127004935774371) (lf 118761685827734) (lf 3424597)) (node (lf 3288604689) (lf 16040452263) (lf 195720318328900) (lf 16912539772)) (node (lf 101715094446217) (lf 1414164371814563866) (lf 202317387923504) (lf 12080242740)) (node (lf 123705863954589) (lf 1646665) (lf 3522841) (lf 15034138720))) (node (node (lf 1237127) (lf 8560118005452542083208) (lf 6376087579) (lf 3424613)) (node (lf 10403094675) (lf 97318524526761) (lf 1071984270166999206) (lf 15436283928)) (node (lf 120407060603027) (lf 140200686117051) (lf 208915598770268) (lf 123157785346106)) (node (lf 1335331) (lf 119860593524930) (lf 3457321) (lf 16913318012))) (node (node (lf 110512261243017) (lf 1417261) (lf 8389369933) (lf 3449251)) (node (lf 3556941829) (lf 20669964308) (lf 1941613) (lf 138548935098396)) (node (lf 990879889489035404) (lf 106115691389105) (lf 3227907) (lf 17047224384)) (node (lf 55528894275619) (lf 647239) (lf 3522871) (lf 55528894275619)))) (node (node (node (lf 1335443) (lf 125906229469349) (lf 14430134419) (lf 3490121)) (node (lf 1433745) (lf 7449468971) (lf 1585320401323032608) (lf 12886007872)) (node (lf 18143619768341) (lf 101716973658265) (lf 1957999) (lf 105564659515436)) (node (lf 18143888220177) (lf 97926681079912863791333380) (lf 3244303) (lf 16644636744))) (node (node (lf 10000375941) (lf 1035923583015338118) (lf 123709622509721) (lf 3211615)) (node (lf 14026940557) (lf 26941189365801) (lf 1603340847750348836) (lf 92369177608216)) (node (lf 7969822186296669536392) (lf 104466155389082) (lf 15168323762) (lf 125356405981236)) (node (lf 88521223381137) (lf 1477224663142137864) (lf 3391773) (lf 16913186940))) (node (node (lf 22541666164741) (lf 32438747504683) (lf 120960977617050) (lf 3359083)) (node (lf 7748434236364146507923) (lf 97318390276241) (lf 128108608659625) (lf 92369446043676)) (node (lf 981886983952621714) (lf 140200551866527) (lf 2072812) (lf 138550948364346)) (node (lf 11476967587) (lf 7315628109) (lf 3391789) (lf 17047715964))) (node (node (lf 7379454317793297612932) (lf 97318390292645) (lf 123709890977949) (lf 3391869)) (node (lf 86321931657349) (lf 101716973740197) (lf 68726792478765) (lf 102265856147496)) (node (lf 4228128799) (lf 106115624272032) (lf 3326211) (lf 1753155)) (node (lf 55528894308389) (lf 1695943) (lf 3375425) (lf 55528894308389)))) (node (node (node (lf 1089541) (lf 125906229436549) (lf 22817767492) (lf 3244363)) (node (lf 927837191354318982) (lf 11879702699) (lf 123709823778976) (lf 1105999)) (node (lf 1261021641035644936) (lf 136902151184553) (lf 139654017630414) (lf 125355869110316)) (node (lf 53330676293661) (lf 918844288368394372) (lf 3424531) (lf 15033172047))) (node (node (lf 13221666949) (lf 1333091880732508196) (lf 136904298930377) (lf 3408225)) (node (lf 11879587985) (lf 35737416605737) (lf 8707908163813707907236) (lf 105563317338136)) (node (lf 32437673631771) (lf 35738356244511) (lf 16711876792) (lf 17047126068)) (node (lf 123705863938193) (lf 8560226109437932765320) (lf 3244321) (lf 16644833376))) (node (node (lf 40134926082057) (lf 58827026554915) (lf 8389369947) (lf 3375473)) (node (lf 1946329107) (lf 12550840499) (lf 136904835899593) (lf 105563585773596)) (node (lf 86322065875085) (lf 1581121) (lf 2089198) (lf 12885549120)) (node (lf 12013854883) (lf 14832738501) (lf 3391797) (lf 12013854883))) (node (node (lf 9887797112474236461060) (lf 130304007577765) (lf 139103322218653) (lf 3506557)) (node (lf 702645114753925252) (lf 101167217918100) (lf 8389500973) (lf 109962437656616)) (node (lf 4228112407) (lf 581699) (lf 3482023) (lf 15301640259)) (node (lf 55528894275589) (lf 6510223433) (lf 3506497) (lf 55528894275589))))) (node (node (node (node (lf 9518817198302440767492) (lf 99517413499043) (lf 123709085556937) (lf 3227973)) (node (lf 95118293049477) (lf 1062944631225090188) (lf 1135028616763637916) (lf 10470088732)) (node (lf 2080579607) (lf 516135) (lf 139104127590605) (lf 125355600674856)) (node (lf 12819095707) (lf 1613893) (lf 3227913) (lf 2080835))) (node (node (lf 2483134469) (lf 2751782947) (lf 118761685926086) (lf 3244369)) (node (lf 2214731785) (lf 12819226795) (lf 15504007331) (lf 15301927012)) (node (lf 101715631349911) (lf 1531963) (lf 1657385143260282928) (lf 105565196386356)) (node (lf 87046200935750735069642768) (lf 127008023060679) (lf 3424537) (lf 16913129596))) (node (node (lf 319495) (lf 128105521225897) (lf 1008925627905540248) (lf 3539297)) (node (lf 1812127763) (lf 4362477609) (lf 131407277777095) (lf 14362542104)) (node (lf 102815008792731) (lf 11732417495893935505438) (lf 208915598770268) (lf 12482895930)) (node (lf 123708011454609) (lf 1679555) (lf 3375401) (lf 138553766936676))) (node (node (lf 110512261111941) (lf 102815948431523) (lf 68725987057741) (lf 3506545)) (node (lf 1677893637) (lf 837768498751226002) (lf 7315742763) (lf 123155772080156)) (node (lf 720662262378037388) (lf 1441187619047604256) (lf 3162371) (lf 15436611648)) (node (lf 55528088969251) (lf 15906480269) (lf 3359031) (lf 55528088969251)))) (node (node (node (lf 1597573) (lf 95119098552453) (lf 941365585509941392) (lf 3408201)) (node (lf 9961593105864873607174) (lf 4228259887) (lf 1585320401457348688) (lf 12080701492)) (node (lf 711652314142883974) (lf 106115288703145) (lf 138554371768524) (lf 17047027752)) (node (lf 35736342749209) (lf 55530236715013) (lf 3244301) (lf 123158724870216))) (node (node (lf 10000343173) (lf 127005338443943) (lf 118211594469526) (lf 3473749)) (node (lf 5436088337) (lf 16040583343) (lf 195720318328868) (lf 2080775)) (node (lf 119309428007061) (lf 102816351084699) (lf 1859795) (lf 13893009460)) (node (lf 106113677910169) (lf 1477224663142154308) (lf 3195163) (lf 15302574180))) (node (node (lf 1368199) (lf 8560118009301034123400) (lf 14832853203) (lf 3457381)) (node (lf 10403111059) (lf 106114751783085) (lf 1044962122311188646) (lf 16644243480)) (node (lf 120409073885339) (lf 140200686117039) (lf 208915598770268) (lf 125356808634426)) (node (lf 2617548835) (lf 5436448781) (lf 3506473) (lf 2080998))) (node (node (lf 6198790635083801870468) (lf 11068532859376786292772) (lf 8389369885) (lf 3187075)) (node (lf 86321931657363) (lf 169328347742228) (lf 8389501035) (lf 17046929436)) (node (lf 1302559) (lf 106115691389089) (lf 3252619) (lf 13422362691)) (node (lf 29140078370853) (lf 778319) (lf 3359035) (lf 29140078370853)))) (node (node (node (lf 1597587) (lf 125905424130181) (lf 14698569875) (lf 3539273)) (node (lf 1302663) (lf 4228243495) (lf 123709890961569) (lf 1105987)) (node (lf 18143619768329) (lf 136901614280873) (lf 7449960495) (lf 13087637548)) (node (lf 35736342732825) (lf 125907840344261) (lf 3260687) (lf 138551887888456))) (node (node (lf 11074117765) (lf 1384489) (lf 136903762043081) (lf 3244383)) (node (lf 10805715081) (lf 35737416622121) (lf 130307766132901) (lf 94568200896536)) (node (lf 7969822190145161576584) (lf 102816283967642) (lf 136904835801273) (lf 15436513332)) (node (lf 106113677893785) (lf 119310502125765) (lf 3490077) (lf 2080982))) (node (node (lf 40133852209157) (lf 58827026571307) (lf 1810525) (lf 3285391)) (node (lf 1220629) (lf 106114751766673) (lf 136904835915977) (lf 94568469331996)) (node (lf 1286173) (lf 864796144299262110) (lf 2072796) (lf 17047175226)) (node (lf 12013838499) (lf 14027432133) (lf 3457325) (lf 12013838499))) (node (node (lf 1155085) (lf 97318390292621) (lf 139103053766813) (lf 3416479)) (node (lf 99516339658901) (lf 101716973740181) (lf 8389501029) (lf 105564391079976)) (node (lf 6375612447) (lf 106115624206496) (lf 3350935) (lf 1753283)) (node (lf 55528088969221) (lf 1958095) (lf 3408193) (lf 55528088969221)))) (node (node (node (lf 872488965) (lf 6641602578041397330052) (lf 22817767444) (lf 3260747)) (node (lf 1187857) (lf 11879702695) (lf 123709555343520) (lf 1695879)) (node (lf 1261025489527685128) (lf 136902151184537) (lf 131407076245678) (lf 16644407340)) (node (lf 35736342700049) (lf 1026930679425286276) (lf 3490067) (lf 15301640271))) (node (node (lf 13221798021) (lf 1333088032240467976) (lf 123709622395033) (lf 3440993)) (node (lf 14027071633) (lf 26941055115281) (lf 1044961022799544484) (lf 10201096216)) (node (lf 32437539397651) (lf 4362592303) (lf 136904768684216) (lf 105565599039546)) (node (lf 123708011454621) (lf 8560262138234951729288) (lf 3277089) (lf 138553498501216))) (node (node (lf 79790579942186610048679940) (lf 58827831894059) (lf 68725718605853) (lf 3408241)) (node (lf 3556941843) (lf 12148170915) (lf 136904835899561) (lf 13087506460)) (node (lf 121506572230805) (lf 35738356162593) (lf 17114710206) (lf 13893107776)) (node (lf 8338730055520019054755) (lf 15906480325) (lf 3424565) (lf 8338730055520019054755))) (node (node (lf 9887797121270329483268) (lf 130303739076749) (lf 139103053652125) (lf 3539325)) (node (lf 810731505810817156) (lf 828761849185206420) (lf 68726792429645) (lf 11274936360)) (node (lf 6375596055) (lf 1614019) (lf 3514795) (lf 15302418532)) (node (lf 88255274378863047984037892) (lf 53331750363153) (lf 3522881) (lf 88255274378863047984037892))))) (node (node (node (node (lf 1106053) (lf 125905692565667) (lf 123709085556881) (lf 3211591)) (node (lf 112711552966797) (lf 1062946280693858444) (lf 1135030266232406172) (lf 11274616839)) (node (lf 10256524826167014998022) (lf 516119) (lf 139104127590573) (lf 15436415016)) (node (lf 12819095703) (lf 5167980613) (lf 3326217) (lf 2080963))) (node (node (lf 4630618117) (lf 3154452519) (lf 118761685926038) (lf 3342673)) (node (lf 3288473609) (lf 16040452267) (lf 1876069) (lf 2031623)) (node (lf 88520954912905) (lf 172627486793770) (lf 1657385143260282928) (lf 13087703092)) (node (lf 87046201075363972919787536) (lf 7896134315035445444742) (lf 3473689) (lf 2080847))) (node (node (lf 581639) (lf 6789194545579406164104) (lf 1794139) (lf 3375461)) (node (lf 1234000593027235859) (lf 3288670225) (lf 131407143297191) (lf 123155503644696)) (node (lf 120407194837147) (lf 106115691405487) (lf 25502392428) (lf 13893058618)) (node (lf 8264866511433774596240) (lf 1794253) (lf 3408169) (lf 17047519332))) (node (node (lf 92919001391241) (lf 95669055742114) (lf 53332555702301) (lf 3539313)) (node (lf 3556974613) (lf 1482805) (lf 7449960491) (lf 125354795368476)) (node (lf 990879889489084564) (lf 1441187619047604256) (lf 3187075) (lf 16644571200)) (node (lf 29140078338083) (lf 8707854109071898083468) (lf 3408183) (lf 29140078338083)))) (node (node (node (lf 1204359) (lf 125905692598437) (lf 1008921229322190992) (lf 3424585)) (node (lf 1187975) (lf 7449485359) (lf 1585320401457348640) (lf 12482723847)) (node (lf 963857191810515078) (lf 106115288703129) (lf 130307430383788) (lf 98967589650476)) (node (lf 53328528793625) (lf 6778626117) (lf 3162383) (lf 125357748158536))) (node (node (lf 11074084997) (lf 127005338427555) (lf 123709622509769) (lf 3490133)) (node (lf 10805715085) (lf 8781505959783715651750) (lf 195719848296484) (lf 2080903)) (node (lf 6789122479188201341064) (lf 104466155454634) (lf 1859763) (lf 14362771508)) (node (lf 123705863954585) (lf 1477220814650114056) (lf 3277083) (lf 1884374))) (node (node (lf 1630343) (lf 8560118009301034107016) (lf 14832853147) (lf 3506533)) (node (lf 12013756563) (lf 106114751783081) (lf 136904835916005) (lf 138548666662936)) (node (lf 120409073868947) (lf 140200686117023) (lf 208915598770268) (lf 15436562490)) (node (lf 1306066984232058915) (lf 6241755205) (lf 3522857) (lf 16913465468))) (node (node (lf 7379382255801213173892) (lf 11068532859376786292748) (lf 68725718491165) (lf 3219847)) (node (lf 99516071190675) (lf 169328347742228) (lf 68726792478821) (lf 94569274638376)) (node (lf 2214846491) (lf 869299194036617376) (lf 3285391) (lf 13423370312)) (node (lf 55528357437477) (lf 909391) (lf 3277119) (lf 55528357437477)))) (node (node (node (lf 1597603) (lf 99517413499013) (lf 981902380672499858) (lf 3162443)) (node (lf 1433735) (lf 7449468967) (lf 123709823844560) (lf 1597575)) (node (lf 18143619751945) (lf 136901614280857) (lf 1648378493627121710) (lf 109962706092076)) (node (lf 53328528777241) (lf 125907571875973) (lf 3326223) (lf 17047289928))) (node (node (lf 13221601413) (lf 26940786647049) (lf 119311441666201) (lf 3277151)) (node (lf 11879456905) (lf 3288719401) (lf 1062977070778040516) (lf 98966247473176)) (node (lf 7969822190145161560200) (lf 1564735) (lf 16712007896) (lf 16644472884)) (node (lf 123705863938201) (lf 128107132035271) (lf 3522845) (lf 125359358771296))) (node (node (lf 22541666230281) (lf 32438613270563) (lf 6510321755) (lf 3309935)) (node (lf 1677893651) (lf 106114751733905) (lf 136904835915945) (lf 98966515908636)) (node (lf 10478164982626875818004) (lf 1144019871287591070) (lf 16980476124) (lf 13087801408)) (node (lf 15235063971) (lf 14832771277) (lf 3522861) (lf 15235063971))) (node (node (lf 24740957921293) (lf 130303739125925) (lf 139103322218701) (lf 3441021)) (node (lf 99516071190661) (lf 101716973625493) (lf 7315693613) (lf 11274838056)) (node (lf 2080595991) (lf 106115221553312) (lf 3416479) (lf 15033172035)) (node (lf 29140078338053) (lf 1712209) (lf 3440961) (lf 29140078338053)))) (node (node (node (lf 1409359877) (lf 8412490009117514285188) (lf 22817570836) (lf 3293515)) (node (lf 1140957193) (lf 12819243183) (lf 1013430876934635680) (lf 1753223)) (node (lf 1261025489527668744) (lf 136901614182553) (lf 139654017433774) (lf 138550008840236)) (node (lf 53328528744465) (lf 1026932878448541828) (lf 3277079) (lf 2031695))) (node (node (lf 7231862348606289805445) (lf 1333091880732508168) (lf 136904298930329) (lf 3473761)) (node (lf 14027202705) (lf 3288703017) (lf 1062975421309026468) (lf 13087473688)) (node (lf 50031738724379) (lf 4362592287) (lf 136904768684216) (lf 12482797626)) (node (lf 106113677861009) (lf 8560262142083443769480) (lf 3326241) (lf 17047486560))) (node (node (lf 79791760533807327459983364) (lf 10994736881380318601250) (lf 6510321741) (lf 3441009)) (node (lf 29139004497941) (lf 12148170899) (lf 128108474212521) (lf 109961632350236)) (node (lf 88521223348365) (lf 1441187619047604256) (lf 2089150) (lf 14362869824)) (node (lf 1351717) (lf 13758931085) (lf 3473717) (lf 1351717))) (node (node (lf 86321394720901) (lf 792728653582860428) (lf 1135030266232520908) (lf 3383707)) (node (lf 810733704834072708) (lf 99517749035156) (lf 68726792429613) (lf 13892911144)) (node (lf 10805829783) (lf 1630403) (lf 3547567) (lf 2031683)) (node (lf 95119098552483) (lf 5436416017) (lf 3547567) (lf 95119098552483))))) (node (node (node (node (lf 1204357) (lf 125906229436579) (lf 123709085524113) (lf 3227975)) (node (lf 253969) (lf 1433647) (lf 1576312102422429726) (lf 11275395112)) (node (lf 118207768879251) (lf 319511) (lf 130307497500845) (lf 16644374568)) (node (lf 1318945) (lf 6778593349) (lf 3178765) (lf 13422420040))) (node (node (lf 2483200005) (lf 3154436131) (lf 972895731106496662) (lf 3391829)) (node (lf 5435957257) (lf 12819226791) (lf 59930162274341) (lf 2031751)) (node (lf 119307817394325) (lf 172627486793754) (lf 202317522141232) (lf 109963242962996)) (node (lf 106113677910173) (lf 8486430125394151096454) (lf 3490073) (lf 2080975))) (node (node (lf 1122439) (lf 8560118009301034123428) (lf 6241869851) (lf 3391845)) (node (lf 10134659219) (lf 4362477585) (lf 1071984270166999238) (lf 125354526933016)) (node (lf 102814874558611) (lf 106115691405471) (lf 25502392412) (lf 14362820666)) (node (lf 8265006124671624773776) (lf 1794243) (lf 3424553) (lf 2031846))) (node (node (lf 110511187435657) (lf 102266259726498) (lf 68725987057693) (lf 3252619)) (node (lf 3557007381) (lf 20669964324) (lf 1630363545496281130) (lf 16644276252)) (node (lf 990879889489084556) (lf 175926222913568) (lf 3195139) (lf 138551351017536)) (node (lf 55528357404707) (lf 663631) (lf 3506487) (lf 55528357404707)))) (node (node (node (lf 1335431) (lf 99517145063557) (lf 14698602707) (lf 3457353)) (node (lf 1302673) (lf 3154468903) (lf 1585320401457250336) (lf 12483354682)) (node (lf 1253401) (lf 136902151184565) (lf 138554371571884) (lf 102266124582956)) (node (lf 53330676293663) (lf 6778560517) (lf 3211535) (lf 15436677192))) (node (node (lf 13221568645) (lf 783718705347707014) (lf 136904298930391) (lf 3539285)) (node (lf 11879456909) (lf 1450033) (lf 1603340847750348836) (lf 85772107743256)) (node (lf 7969822190145161576596) (lf 104466155454618) (lf 1728691) (lf 123157382692916)) (node (lf 123708011454623) (lf 1477224663142154248) (lf 3326235) (lf 2031830))) (node (node (lf 1122313) (lf 1400875) (lf 14698569883) (lf 3539301)) (node (lf 14161240211) (lf 106114751766697) (lf 128108608659657) (lf 17046896664)) (node (lf 981871590655615122) (lf 140200551866543) (lf 16980476124) (lf 16644522042)) (node (lf 11208532131) (lf 5167947789) (lf 3244331) (lf 2081016))) (node (node (lf 7379454313395251101828) (lf 11068532859376786243596) (lf 139103322218715) (lf 3375485)) (node (lf 99516339626131) (lf 169328347742228) (lf 59930565189677) (lf 98967321215016)) (node (lf 2214846487) (lf 106115624272048) (lf 3293443) (lf 1597519)) (node (lf 29139809902597) (lf 1712335) (lf 3350935) (lf 29139809902597)))) (node (node (node (lf 873787397950718084) (lf 125906229502117) (lf 6241689621) (lf 3195211)) (node (lf 1433759) (lf 7449600047) (lf 123709823844512) (lf 13422878792)) (node (lf 1261025489527685140) (lf 106115288604825) (lf 140203773452463) (lf 14362705964)) (node (lf 35736342732817) (lf 125907840311429) (lf 3358995) (lf 1753167))) (node (node (lf 11074183301) (lf 10920688686960707141640) (lf 136903762043033) (lf 3318163)) (node (lf 14026940553) (lf 4362477615) (lf 1062977070778040484) (lf 102264782405656)) (node (lf 1269787) (lf 4362592315) (lf 16712007864) (lf 138550545711156)) (node (lf 106113677893777) (lf 7969930299079227113608) (lf 3178785) (lf 15436873824))) (node (node (lf 40134926016521) (lf 58827831877675) (lf 68725987057755) (lf 3342703)) (node (lf 29139004465171) (lf 864788446912512144) (lf 128108608430249) (lf 102265050841116)) (node (lf 10478164982626875768844) (lf 1144019321196232862) (lf 16980476124) (lf 109964048269376)) (node (lf 11476983971) (lf 15906513101) (lf 3375413) (lf 11476983971))) (node (node (lf 24740957888517) (lf 97318390243469) (lf 123709890863261) (lf 3473789)) (node (lf 99516339626117) (lf 101167217918116) (lf 8389501005) (lf 13087604776)) (node (lf 4228112411) (lf 565315) (lf 3449251) (lf 15033983072)) (node (lf 55528894341157) (lf 6510223437) (lf 3473729) (lf 55528894341157)))) (node (node (node (lf 2483101701) (lf 8412526040113556504708) (lf 186923151294484) (lf 3342667)) (node (lf 2214731789) (lf 16040468655) (lf 15504023779) (lf 15033491552)) (node (lf 88520954929301) (lf 864792845361676440) (lf 202317522370640) (lf 17047060524)) (node (lf 53330676293657) (lf 1630279) (lf 3375385) (lf 2031823))) (node (node (lf 73735) (lf 1333091880732491784) (lf 136903761928345) (lf 3490145)) (node (lf 7674638256168252833928) (lf 4362477613) (lf 1062977070777794724) (lf 109961363914776)) (node (lf 10404368998033204142098) (lf 4228341807) (lf 136904768684216) (lf 13087752250)) (node (lf 123705863905425) (lf 8560262142083443753096) (lf 3359011) (lf 15436906596))) (node (node (lf 79791760605864921497911300) (lf 96218878664867) (lf 8389402717) (lf 3457393)) (node (lf 1946361877) (lf 12550824099) (lf 136904835670185) (lf 13892812828)) (node (lf 121506840682645) (lf 175926223028272) (lf 17114710206) (lf 123158187999296)) (node (lf 24741763391523) (lf 15906611405) (lf 3506485) (lf 24741763391523))) (node (node (lf 95117487743109) (lf 1062946280693907620) (lf 1008927827197264028) (lf 10200743943)) (node (lf 1237015) (lf 101167217803412) (lf 59930162339885) (lf 14362673192)) (node (lf 12819112095) (lf 1728707) (lf 3178761) (lf 2031811)) (node (lf 99517145063587) (lf 6510223377) (lf 3178821) (lf 99517145063587))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12423e9c2bf06bd 0x1062232c3f708ca 0x1d043a587d5870e 0x1f660dd83728faf) (w 0x1f6e0dc81a90131 0x176a2ecc6730bb1 0x11d41e447dd8aee 0x19cc31347df88de)) (q (w 0x17ea3f1c5f30fc3 0x103c21545fb8afa 0x1f9e330864a8fcb 0x1fae25587e98bba) (w 0x15a6001856b0ad1 0x55403d813b0b16 0x19b42c7456b82ae 0x162e001808b0ace))) (q (q (w 0x55403b813b0272 0x19a42fa407782ae 0x1c008821c8fdb 0x178e33e85e28fdf) (w 0xdba3f8c3130a6d 0x19cc33847f38616 0x151c3fbc5f30feb 0xd823fdc3610ff3)) (q (w 0x67c3fd47fd8fee 0xa040e882668ff7 0x13c05f47ff850a 0x200e2bd862c9003) (w 0x1e22402c7dd0ce9 0x7c41734807886e 0x1f8e3f1841a9013 0x202e0d781c30131)))) (q (q (q (w 0xb9a406c1f705cd 0x15cc2ca480f83d6 0x165630485738116 0x15fa408c4530a85) (w 0x22c02f858d0cd6 0x20560df80989027 0x177a40bc46b0a8d 0x19f433748199006)) (q (w 0x17862be85e09037 0x42a40ec4e90aa1 0xc9a065c1810196 0x664246481f826e) (w 0x15f42f4482188c2 0x208e3fa865a8bd3 0x19c4412c6730c71 0x18fe320863e904f))) (q (q (w 0x1fdc1b348298bf2 0x20b626685369057 0x14c2417c3350ab9 0x19b430b48318942) (w 0x20ce04583c10b1e 0x1f1241ac4cd0a69 0x84412448378ab2 0x1eba41cc4dd0622)) (q (w 0x1c1a41dc43f086a 0x14fa41ec3150622 0x1a3c00b483f89b2 0x19a4324473f8e7e) (w 0xc7418b87648c93 0xc7418887349083 0x211621f853e9087 0x155a423c4df0a7d))))) (q (q (q (q (w 0x17642f948498a0a 0x213628285509097 0x191c2ba85f306b9 0x8241858244909f) (w 0x20943134851859e 0x3b417c48258922 0x137c422485385ba 0x174633985d090ab)) (q (w 0x15522d5c66d0b55 0x11ac2a6485788a6 0x15d431c849090b3 0x20fe21f883e8aeb) (w 0xef41dd83d30739 0x2156188885487a7 0xbda42dc2db05ed 0x19cc323485d83fe))) (q (q (w 0x12c4430c65b10bf 0xb3404c48638a52 0x174e33085d290cb 0x19cc32d48678cee) (w 0x16d2313c5290c4e 0xfc41de45b58afa 0x15e42ee486987de 0xa740bf809890d7)) (q (w 0x21be320867890db 0x21c632586610c55 0x12b21a3c3470131 0xeea439c2eb0fd2) (w 0x5c43ac37b06fa 0x21e6330867690ef 0x219e13788670a89 0x103243dc3a3084d)))) (q (q (q (w 0x21a41dd83bd0726 0x21f62ae87bc90d3 0x21fe1ed83d90a9d 0x16c242bc4e910ad) (w 0x80c17b45b18ce6 0x85c28284b69103 0x221610182fc9107 0x9fa443c49f0969)) (q (w 0x206420e488984c6 0x223622f84909117 0x223e1a5834d0131 0x100c24e489186e2) (w 0x225623c85529127 0x154a44bc4fd0a99 0xb2404c489988a6 0xb36166836e8593))) (q (q (w 0xcca1a3c345068d 0x50c199489b84c6 0xd3c1a88098913b 0x6b40bf887c913f) (w 0x228626f87f090fb 0xc9a2d9c57b0b65 0x185c1e048a3866e 0x218643085288c2f)) (q (w 0x14da452c4a1096d 0xe8c21548a789be 0x22ae27485569153 0xcb2456c31b0a71) (w 0x18b420f48af84c6 0x18a22bdc5df0af6 0x22c633a86298cd2 0xcdc2a387f706c5)))))) (q (q (q (q (q (w 0x22d63f482e69167 0x39417448b7895a 0x21ec29584ca9173 0xa94196487b8746) (w 0x19d245dc51d0556 0x20142a248bd8cd2 0xffc29442ed85da 0x18541e048bf858e)) (q (w 0xa7c04c45658aca 0x48c24d46158172 0x206e40d85ea9183 0x922461c40f0845) (w 0x194c2f648c58426 0xb6417b45ed8b26 0x324226814e918f 0x53e32384aa8193))) (q (q (w 0x191e2a287f706bd 0xafc27c88c9866e 0x21ee269887a9197 0x127c1d184cf0995) (w 0x233e1fc83ae919b 0xe620d6c1ad1029 0x12dc25d83db005e 0x20d240ac2130492)) (q (w 0x19d42a548d1886e 0x168a2bbc5db0aee 0xe5425d48d38fda 0x235e32085a691ab) (w 0xa8615081d704cd 0x186a46cc0850509 0x10722b6c3c10ada 0x134425b461b81ca)))) (q (q (q (w 0x237621e853891b7 0x14d246fc0590239 0xe0c21048e189b2 0x23960ca88de91c7) (w 0xc6c473c4370a71 0x23ae15f836691d3 0x1184476c3870841 0x45a478c0e711df)) (q (w 0xe1c25848f3833e 0x172433085a491eb 0x186630c83c091ef 0x183247cc3f90921) (w 0x67c1d883650fda 0x1fb42e348fb87f2 0x20a424847ed86ca 0x239606f88e491fb))) (q (q (w 0xbda1eec3dd0979 0x171a47fc2110616 0xc3c29b45c78cd2 0x1884335858c9203) (w 0x15e42e446218116 0x240e04282828af3 0x22a482c4d30a69 0x15f42d4458f8b1e)) (q (w 0x16a633485a28afb 0x169a483c4f30a89 0x18ec47c490990de 0x168e2d186691217) (w 0x150c325c8790c95 0x243632584a890f3 0x243e16982cb0131 0x1514488c8230a51))))) (q (q (q (q (w 0x245621785389227 0x1722458c8b10835 0x3fc21545c990d6 0x245e0f882ea90d7) (w 0x162e08181010b15 0xeea48cc45f0835 0x21c4254491b80d2 0x192e32584aa923b)) (q (w 0xba248fc41101a1 0x169e2d386410bbe 0x1e143d387df0aa5 0x169e2d3811c8fbf) (w 0xd9a0a7c673029d 0x8fa339c11b11a6 0xb6417e492183e2 0x169e07285a69247))) (q (q (w 0xbfa30fc61f0781 0x119c2a349258616 0xba440c841a924f 0xac092806c9253) (w 0x15d433841258166 0x19c626a85368aeb 0x14c2495c31305fd 0x199c2c1492d8946)) (q (w 0x24be22f854c8b07 0xa301c6670c05 0x5a22b1c66b0ac6 0x592498c0810362) (w 0x98c0ed4933828e 0x7f4131827c926b 0x24e610984b6926f 0x176e2ed88bd0a8d)))) (q (q (q (w 0x18c46248bd85d2 0x12141e2848080c7 0x8ac28b84c88903 0x23161fc8528890b) (w 0x18b6316886f0a99 0x58a437c4f90a99 0x223c2ae493b826e 0x24fe16a8864927b)) (q (w 0x25060fb81eb0e05 0x108a2bbc57705cd 0x61404c49438896 0x24ee49d8326928b) (w 0x12e24a3c02f0975 0x109225cc20d093e 0x172411c4949820e 0xe8c21145c985d6))) (q (q (w 0x120e0a984829297 0xe724a6c34906e5 0x2040b1439d86f6 0x2546226832e929f) (w 0x164a4a9c1f10e31 0x17b404545938ca6 0xd0e15a82c50686 0x10a22f6c0d311c5)) (q (w 0x19b42e046538746 0x1a5434d83c88b83 0x1a6e07388bc8d2b 0xd5e048808f06ad) (w 0x16de2c6866b0b6d 0x22a45ec55f0ed1 0x14442b045b78b6e 0x1b1a4aac52711c7))))))) (q (q (q (q (q (q (w 0x151a4abc6b103e2 0xf8414048b19162 0x51c19743e187be 0x21b605c886c92b3) (w 0x2fa2f5c67d0bd5 0xe1c1d6495b8252 0x257e133827c92bb 0x1a6a2b3c5670005)) (q (w 0x164c045469b88d6 0x246a2cec59d0b27 0xe8c263491b8746 0x32e02480ca92c3) (w 0x492064c15b0191 0xa941324125808e 0x1c6023807082b7 0xe921d3c37d074d))) (q (q (w 0xfcc28e43a586fa 0x14661f985188a3b 0x10521cdc37b0735 0x12c118441586fe) (w 0x8be025822e8463 0x42a28dc3f30a35 0x124086410b8092 0x10261f78408821b)) (q (w 0x102a206c3ef0819 0x11c03643ef87de 0x1ae023806a80db 0xe62037c04700dd) (w 0xb6c440439986f6 0x18561f986148817 0x1002082c0410209 0x1141d0440187ce)))) (q (q (q (w 0x16e01f805a8743 0x17a02ec03f00b9 0xfac243405f807e 0x14561f68514890f) (w 0x20e21c8c3770721 0xb6c442483980d2 0x21ee219887a9103 0x204a25cc4d10971)) (q (w 0x21d41e94813807e 0x21d61f988ba87a7 0x162a40ac00b1029 0xb0c1a1458b8082) (w 0x15c62b880028687 0x22a001c56f0005 0x1634045456f8b22 0x16362cd80c48117))) (q (q (w 0x3122c8c5990189 0x16fc0e640c58b2e 0xf0630e83c0839b 0x312273c65109cd) (w 0x19f40e640c58cfa 0x139e33e84e6839b 0x197a2cbc6610c1d 0x190430845998cc2)) (q (w 0x1636320858c8b37 0x16422dfc6690c19 0x17f42ea45918cd2 0x17362fe85cc8bab) (w 0x1622045c66b0115 0x19b430045898cda 0x159e33685668bfb 0x181a300c66d0c2d))))) (q (q (q (q (w 0x18dc00146078cce 0xf0631b83c08007 0x16ba2c2c5ef0b09 0x17bc2de45af8bde) (w 0x15c62f785708b7b 0x5a1c0c381002d 0xf0c00b437b86f6 0xdfe1bf80168787)) (q (w 0x5a1bec37d002d 0x1dbc00b43c7878e 0x18363b680168bdf 0x5a307c713002d) (w 0x1e1400b46118dee 0x18763bd80168c2f 0x5a31bc6db002d 0x1c9400b46418ee6))) (q (q (w 0x197e3aa80168ca3 0x5a330c77f002d 0x1e0400b46678d7a 0x5e3bb80168cd3) (w 0xf22009c0130791 0x541e4400b8016 0xfa41bc83a0802b 0xe861f883a686f3)) (q (w 0xdf21d2c3f10749 0x1a642f7437d809a 0xf2634b860c874f 0x18421f8c6890c1d) (w 0x1ab430b45ef8d0e 0x183e351861c8c1b 0x1902308c6830c6d 0x1a2c32846178d3a)))) (q (q (q (w 0x18de348865e8c3b 0x199a320c6a70cc1 0x1aa433446518d02 0x5e34f80168cbf) (w 0xf1a330c86907a5 0xb84199414d829a 0x1b92333c3c7029a 0xcca334c6d103e2)) (q (w 0x199e226866705be 0xd1c04c81430661 0x19ae27987028663 0xb2e16582d30661) (w 0x19b617082df078d 0x19f615b84eb1065 0x8fa341c08104f9 0x66447c468983da))) (q (q (w 0x1a661ed83988d23 0x127c34fc4bb096e 0xafc29446bd899a 0xfa42ca83788db7) (w 0x88c0ef823a87d3 0x894158823c83bf 0xaf429442b18b16 0x1bde18787688b2b)) (q (w 0x162a389c30f0a71 0x4c32047258446 0x11542434755802a 0x18cc248848f0edb) (w 0x1dce2ae87388edf 0x233a392c2250e49 0x4c308477780b2 0x4c39f477b802a)))))) (q (q (q (q (q (w 0xe8c1db477f802a 0x1ec421987928f03 0x11842d188e48f0b 0xae41af45a3832a) (w 0x221618f853890d3 0x237c1d884170921 0x108a20bc05907f2 0x67c20b48bb8a56)) (q (w 0x16fc31f841692c7 0xb7407782f892cb 0x5a24b4c01712cf 0xb0c47d496b81ee) (w 0x10cc29a48fb80b2 0x1e4c4b7c4d312db 0x23d24b8c7b10f92 0xb0c1af497389ea))) (q (q (w 0x3dc077864092eb 0x25e62e6861292ef 0x54009800b0c6d 0x4c005861c92f7) (w 0x10bc24b497d802a 0xaec03a826e92ff 0x31608080c480eb 0x47215dc059047d)) (q (w 0x1d524c0c055033a 0xb4c44847558016 0x134c264498386ea 0x1dfe005877e930b) (w 0x23824c3c3870959 0x8941f449898866 0x237c11d88cf031a 0x166c2bc898100b2)))) (q (q (q (w 0xbac2ef85dd11ae 0x16fc32e498b81ca 0x10cc269853c931b 0xe0c1cf83aa931f) (w 0x13a428884b5098e 0x165c2cc85290a4e 0xfd424c4991893e 0x13a428885209327)) (q (w 0x13d41fc8862932b 0xaa428e4863857a 0x258a28ec4c70996 0x18fc2fa85bf0b52) (w 0x133425b49638bf2 0x118420d4997893e 0x18fc331499981be 0x198c2be89649337))) (q (q (w 0xfe429386650cba 0x67c4b183648cc7 0x64c37149658586 0x14442ac499d833e) (w 0x12aa4d0c521133f 0x1cac4be49a383da 0x16843f088ec8e57 0x269642f860a92fb)) (q (w 0x37c230897d11c9 0x269e425836092fb 0x26a6020803f0231 0x1dea4a9c1eb12a5) (w 0x22ac255477b8016 0x1d6e3ad897a9357 0x238a4bdc5e105d5 0x238e1af8521066a))))) (q (q (q (q (w 0xb5a4d6c84b05cd 0x12d204bc097011e 0x106a4d7c393099e 0x10e4470445588aa) (w 0x67c4b183669363 0x7c44c349638586 0x5400985ee9367 0x85417f49b58016)) (q (w 0x1bf637e89b4936f 0x45a4dac5530e11 0xd824dcc18b02f6 0x107219cc18b0672) (w 0xf3420e49bb86ee 0xa411f43cd8836 0x129c29049bd80a2 0xad414982970472))) (q (q (w 0xdfc1c08530894f 0xf9c1f68526937f 0x10401f811a9383 0x163c28986189387) (w 0x19424e2c5670ad2 0x8f24e3c0ef01ee 0x524e4c239003e 0xd824e5c20311b2)) (q (w 0x66c08e49cd8332 0x3dc39f49cf80aa 0x274e0f184aa93a3 0x275615e82c30e21) (w 0x1e924ebc5991341 0x4724ecc3350aba 0xd820c8c0550322 0x4c32f49db833e)))) (q (q (q (w 0x1e8e3d180150016 0x14a414a86210801 0x77411f46218a42 0x8fc0e5823c93bb) (w 0x1440f9823e93bf 0x278e25084bc93c3 0x15ba1c0c4a10701 0x103c29849e58336)) (q (w 0x26a44dd883293cf 0x127c26784b69353 0xf9c1f6851e93d3 0xf9c1f5848a93d7) (w 0xb14055852893db 0x11a427b8542858b 0x3bc07b801693df 0x5d419349f18dc6))) (q (q (w 0x634081811a93e7 0x27d60cd83668207 0x1e0c41949f78582 0x7842b349f98d56) (w 0xe3c0f984ac93f7 0xbda4ffc85f13fb 0xb6c4e84a01842e 0x274617b82ff05ba)) (q (w 0x8f2501c0590721 0xa3411c4a058602 0x5ec2464a07852a 0xde41d7417b82de) (w 0x19d431484209413 0x104c16e85309417 0xd0419f856e941b 0x1fee22f87fa941f)))))))) (q (q (q (q (q (q (q (w 0x1512508c6490951 0x13cc509c387121a 0x1c9c2698732942b 0xec42df8674942f) (w 0xe1c22f83f90a86 0x223250cc4f300b2 0x28761fc8a1b832a 0xb140c682b507d1)) (q (w 0x18fc20b88cf0a52 0x19e42be85bf0b32 0x150c33d86750cee 0x63602c845f07f2) (w 0xad616e82db0c81 0xb1640b88271439 0x150a50ec5970c55 0xbf2505c45f1416))) (q (q (w 0x13a40c64a1f81de 0x259c1f8418d932e 0x8641f84a218da6 0xbfc16e82db042e) (w 0x1a6425d4a2385f2 0x8bc00481cf132e 0x127c26584c70a2e 0x13e415e89128d33)) (q (w 0x289e2668698944b 0x28a606f819311bd 0x138c09f85af0c3d 0x30c2d7c325064e) (w 0xe1c2544a2b864e 0x28be2178534945b 0x131c117c2a9045d 0x176c45c4a318996)))) (q (q (q (w 0x19d431487d48bb7 0xb9a519c45f0a8e 0x28d62a28805900a 0x151251bc4f303e2) (w 0xbe251cc7e70cee 0xfe43134a3b85ba 0x28f641185208c4f 0x1d3251fc30f1305)) (q (w 0x178445c4a4189a6 0x290e07289190c5e 0x1e12522c82b0a99 0x5f4085478591da) (w 0x10cc47c8792948f 0x18a431d84610f62 0x2094476463b832a 0x37c31d8784904b))) (q (q (w 0x168c3c9463b88c2 0x1e1631d87c309b2 0x1c2426d863b0f85 0x1ec231dc7bb0f0a) (w 0x15f408b80ff0852 0x1e4c1d088ed0c5e 0x1e1635484df09aa 0x25f43c984d30f91)) (q (w 0x118431d87850e12 0x18ee06f87bb032a 0x136c3c985a30e11 0x1eec31d87c309b2) (w 0x1e160f888728c77 0x163a439c30f1229 0x55c0bb807b0b12 0x21cc39b417782aa))))) (q (q (q (q (w 0x114c0c3849690e7 0x292e44582ea9493 0x28a43b388730f61 0xe1c06f841c90e7) (w 0x18bc2be8872949b 0x1e4c1c38785149a 0x18ec06f87c909a6 0x21ce21784288c77)) (q (w 0x1f224c9c4531325 0x18ee31d87c3099a 0x42a526c209118d 0x10a4208855d030a) (w 0x29462178a4f8846 0x18ec38484d50f91 0xb8617089588c77 0x292a457c2df115d))) (q (q (w 0x186a00fc01f0042 0x17643f082eb0052 0x38400f811d0b42 0x23b443884b08053) (w 0xc4c52640e1870e 0x292e2cc85f692b3 0xba22d3c19f0b4d 0xd82526c9191032)) (q (w 0x1492529c33d031e 0x24922a4c5491046 0x127c2654a558422 0x2966066845094af) (w 0x296e2948a4b06cd 0x14a252ec2c30575 0x23724cdc4911336 0x136c29b48dd862a)))) (q (q (q (w 0x1d24517874694bf 0xfe40cc899a94c3 0x292c290499b88c2 0x299621c853494c7) (w 0x1dfa3c2c0e50f09 0xaea533c47508de 0x299a534c64f0b9a 0x1062533c5530e8a)) (q (w 0x146a535c4a910e2 0x29b62ae85590556 0xe1c3c24a6f8ea6 0x28ba538c74b0f0b) (w 0x14143874a73899a 0x262c0ee81eb132e 0x10cc3a087850e96 0xc6435b86f10e8e))) (q (q (w 0x1d3429a85370636 0x1d2434689010e42 0xe2c3924a7594ce 0x4644c083b10476) (w 0x177446b859b0af2 0x7c41fc80590bbe 0x134c3a58741122e 0x1d3439e8743099a)) (q (w 0x39453a8a670e92 0x11cc23d877e8717 0x1b5a392c5530e8a 0x10cc3a087250b46) (w 0xe2c390830f0a72 0xdd21c5ca670e92 0x1dfe0db85a385aa 0x21960d3886506dd)))))) (q (q (q (q (q (w 0x37c0ca84611049 0x223c432482587f2 0x1b5c3bf87531122 0xc643a58741104a) (w 0xe2c37884db09be 0x299c3a487450d1e 0x23a435b438b94ea 0x12aa1c5c7470716)) (q (w 0x67c1b24745903a 0x21962fd83668eff 0x1d244cd87250dad 0xe2c39d82c314ce) (w 0x154a392c55109d2 0x1544286889187be 0x29d64b687469303 0x1c9639287411482))) (q (q (w 0x39c1b3884b05d1 0xfe42934a778332 0x1d0421f88e094f3 0x29f62ec82e894f7) (w 0x29d2537c67114dd 0x29fe39286f109be 0x177c31f88990921 0x1adc390819f1172)) (q (w 0x1c94378831d0626 0x1d041fc838b0e76 0x29bc533874914fe 0xe621c5c7250de2) (w 0x8344cb47258076 0x161c03c4a678a0a 0x1c9425a40798116 0x1c9610482f68b0f)))) (q (q (q (w 0x123a432c8650c85 0x140c1cc4a6f87f2 0x29fe25084bb096e 0x29c2540c1dd05f9) (w 0xc544224a71899a 0x211e2198846908b 0x257a50eca1d0761 0x922105c20b0106)) (q (w 0x922017c02f0076 0x151a01bc02b006e 0x19f42a2403b904e 0x209e27585448cfb) (w 0x12c2541c1f10471 0x2a160f88a399472 0x1f5a543c4f30955 0x13cc252845f123a))) (q (q (w 0x15323ebc3870752 0x176417349119222 0xaf44884a898b8a 0xb040d083669517) (w 0x14fe266853e951b 0x28c400481cf0d3d 0x2a3e266849f0996 0x1d1a548c4f30961)) (q (w 0x6844194a9391ce 0xd7c1b38a530676 0x2a4e54986b6952b 0xe2c3a883871521) (w 0x7c440485dd0fce 0x2a661618238952f 0x13341d286990ea5 0x1d341d4868f11a2))))) (q (q (q (q (w 0x1c841198a970e96 0x2a4e35b8a93062a 0x297a54bc4570a8d 0x10dc3a34a9b863a) (w 0x2a7e26a874c953b 0x1adc18e8a9d0a7a 0x2a4e54986f1153b 0x14da550c4d50a79)) (q (w 0x118c33e4aa3863a 0x12a44d283aa954b 0x2a9e21b853c934b 0x29065498a410e81) (w 0x29ee35b8a9314f5 0x1c8453d8a370e95 0xe2c3a88a41108a 0x1bc454987410d6e))) (q (q (w 0xcd41af4a41953a 0x28b22afc5110abe 0x217c1c5875109e6 0x134c3a089750be6) (w 0x29ee3a684cd0e96 0x15f42e68a050235 0x14a44c683b0940b 0x2a4e3278a2c931b)) (q (w 0xc042b380d50231 0x173411e89df13c2 0xff42c78a930afa 0xcec19e8387131a) (w 0x16427982c314f6 0x134c26687410e96 0x1a3439e87430e9a 0x2636520838b0ea2)))) (q (q (q (w 0x278606a80e30acd 0x66c180858f0232 0x1734502823d13be 0x281619e833b0afa) (w 0x106c223846b0281 0xe7c34c4141818a 0x7cc4de874b075a 0x15e452e81410ace)) (q (w 0x278408c859f0b4a 0x1d4411183010e9a 0xcf41d482330716 0x281431786130ea6) (w 0x1cf43468a4100b2 0x1d220a0c5ab0e86 0x67c5304447945e 0x169652088df0b3f))) (q (q (w 0x4443a38417088d 0x167c08d41119482 0x172c46b85a50222 0x184c4c68141047a) (w 0x290402c8a050c86 0x4463a1873d0d1a 0x4442c783fd12a9 0xcf43a98a050cca)) (q (w 0x1cf43a183350676 0x44652080590d1a 0x29820a0c42f0e8d 0x29044c6811112ca) (w 0x263453a41118586 0x1cfa088c1110e82 0x12ea20bc2db05ba 0x28643a5459f83ba))))))) (q (q (q (q (q (q (w 0x29041c58751099a 0x263c3a085370e9a 0x1d1c3a689150e92 0x1d2c0ee818c8b4b) (w 0x1d443468a191316 0xc3c390874d0716 0x2904088873b0b4a 0x29045388747088e)) (q (w 0x169418787210e9a 0x1d02088c1110e76 0x1d1c3a6811112de 0x6361c383b08223) (w 0xdd2223c3190a79 0x61c1ba45a58376 0x44437883130b57 0x23b452f874a8b97))) (q (q (w 0x172c08e85a10fc2 0x1d4448a874908be 0x211c3a082af0716 0x1d1c08886f10626) (w 0x1f8448c45cb9482 0x1cfe48a87488d33 0xc4c1c587510d32 0x1cfa3a6c1110de2)) (q (w 0x1d342d0811d033e 0x1bc418985cb0e76 0x172e52087470222 0x44437883131229) (w 0x136c3eb874a8e7f 0x444378838b0ea2 0x1d443eb87408e9b 0x251c20b47d78716)))) (q (q (q (w 0x84412682fb0a5a 0x1d243a687d70e96 0x1d042e580d30e7e 0x4443788313108e) (w 0x1d422e5c747055e 0x172c390838b1486 0x2a7c37845cb9482 0x172c3a48a2f0222)) (q (w 0x50422345cb8e8e 0x1d020a0c1110de2 0x1c843f888470e9a 0xe2c3a8845f0bb6) (w 0x44437883191482 0x1d1a223c7470e92 0x135426f83a114a2 0x1a3c3a984470282))) (q (q (w 0x4443788a41021e 0x111e22f85468283 0xd9c39fc5f30fea 0x1d2452085cb033e) (w 0xe2c3a881410e76 0x135426f83a08b97 0x1d362178a510a6a 0x1a3c2e587470ea6)) (q (w 0x4443788a41021e 0x1a3c3a687468b97 0x4443788a41021e 0x1d1e0cf83668d1f) (w 0x1d1c3ebc68f0e91 0x111c3a449479482 0x251c2f987f50d1e 0x1d42347c38b0ea2))))) (q (q (q (q (w 0x15123a4c38b088e 0x115c55244f189e2 0x1d424a3c33d0a8e 0x204c47c838b08be) (w 0x18fc52983610676 0x1d2433d86790bf6 0x1a3c05281110e86 0x172c00e8a41033e)) (q (w 0x1a6634c85f28e93 0x1d44520819f06c2 0x119403d49558716 0x119c3a0815700a6) (w 0x274412686d709be 0xc4c15f870f0412 0x16d431f82e90e42 0x19ec33c85890bc2))) (q (q (w 0xcec19e89470b1e 0x13c378874912aa 0x294520819f055e 0x1d44088868f0b96) (w 0x1d0c39e868d0716 0x50439d40538fae 0xba2029c75300a6 0x8c41224111934e)) (q (w 0xdbc16d81250696 0x28fc10482f71256 0x14dc26f8671059e 0x5062ba854c824b) (w 0x123a0a2c14508a1 0x2582053c0a70146 0x91624f88cd045e 0xe2e0db81a70131)))) (q (q (q (w 0xba2247c1f10961 0x7a40fc856701ae 0x4d40be813081af 0x15d6163836682fb) (w 0xd2c2ad45cb832e 0x39c177468d8a2e 0x116e22d85468d1f 0xba22bbc1f70aed)) (q (w 0x1c3e2f086d781ce 0x1562276c4ed0a89 0xb8c4df472187e6 0x54009800b0d2a) (w 0x108c218810a8e77 0xdfc1be86170856 0x1cf634a8013002a 0xf723a0c20710b5))) (q (q (w 0xa9c0ed43dd87c6 0x140c3aa42a78546 0x1b7c3bd43e38f3e 0x1d0e16c832e8dbf) (w 0x149c32d885f0959 0xdf42654749870e 0x80624f82130402 0x91e12380b50491)) (q (w 0x15ba3bdc6750a8d 0xc9a12dc61904b6 0x4fe2c985ad027e 0x1b1a2d6c45f0831) (w 0xab41c547d789e6 0xf6c1ce436d86da 0x251e107892a90b7 0x255630780ef0dc9)))))) (q (q (q (q (q (w 0x37c235862d0835 0x251e07b89469317 0x185c42ec2db10b9 0x9324c6c967128e) (w 0x208c2a1498f8426 0x208e279845f0a42 0x269e0ca84670281 0x5024e8c7f50a8d)) (q (w 0x147a0a0c4670332 0x130c2ac4a05933e 0x2436486854a9483 0x15624d3c3f9134d) (w 0x28744764a618a36 0xe2a538c38707f2 0x29d61ba836f0696 0x255637280f712a9))) (q (q (w 0xe6253dc3871219 0x6842484a938072 0x1fd42a643fb87f6 0x2a7e43888f4953b) (w 0x8c2477c0df11dd 0x93425d829b093e 0x2401580370072 0x93629784228463)) (q (w 0x92250eca1d0831 0xe92036c24700da 0x127c28e4247809a 0x295e2688a56874b) (w 0x1492031c4dd00c5 0x2a12552c0ab0152 0x251c3064a8589e6 0x2aa6189896710ba)))) (q (q (q (w 0x1e9c00a80130c19 0x2ab60f888b69557 0x2abe07a820f05f5 0x2aae3d3800b1555) (w 0xe823a7c0530e9d 0xb6420b43a1809a 0x1d563cf8754882f 0xfa23cfc0f3138d)) (q (w 0x127c4d74045808a 0x26be16e8a1e87d3 0x802122c4cf0489 0x18c40a420189a2) (w 0x20563d289f880c7 0x29fa105c0090415 0x3a400f49c78012 0x4961858124803f))) (q (q (w 0x2712390c7211279 0x270431043ed87da 0x19f6163867c8c43 0x218a062c0d50189) (w 0x24428d486383da 0x18860218620927b 0x8f24e2c14b08a1 0x7f449a47ed8fda)) (q (w 0x108a49ac2df0946 0x14bc4fcc5590986 0x1f245208a4e943f 0x43c3d88a2f085e) (w 0x21744a3865e94ff 0x15843e84ab192ce 0x259433183350a22 0x28222b0c2c3033e))))) (q (q (q (q (w 0x27842c5860507fa 0x16fc08e811b01c6 0x17d411282230b52 0xb0c02c83650fda) (w 0x1eec53f87d08237 0x68a1fec7930ac2 0x10c424b45618b6e 0x16de22b88328b17)) (q (w 0x13ee27d84630a99 0x2512331c4111291 0xdd41b8829d016a 0x52c1974945808e) (w 0x282627e8a7a9293 0x108253dc20705f9 0xe1c4314ab388be 0x2ad61a4832c90c7))) (q (q (w 0x226a20dc0e50835 0xbe2336c14b0cda 0x22442a8489b85b2 0x2ae61898670956f) (w 0x212e1af884b1011 0x2aee21b843f048d 0x75c11686830661 0xb2c1aa41d7839e)) (q (w 0x141c00a4683853a 0x2afe2848014957b 0x3c004866d0029 0x19b404280149583) (w 0x212a561c00f0012 0x1c9c3c687570586 0x1cbc425875e958b 0x1c02563c7b50e02)))) (q (q (q (w 0xb0c3774ac98586 0x81455e82829597 0x2af6525835e840b 0x2b363e084f30f99) (w 0x13a4567c1dd0955 0xb22568c28104fa 0xb26007893705a2 0x17ca168c2291269)) (q (w 0x1f4249ac975029e 0xfd44004ad3956a 0x13a40ee8529047e 0x76a400c28104fa) (w 0x36c2b34ad58946 0x1e06219878095af 0x1c9c397838711f5 0x11ec00a48fb8d6a))) (q (q (w 0x155400780090cda 0x1ae43c2875695b3 0x2b763f0841895b7 0xfe42ac85110e91) (w 0x1a0c00a84770f76 0x77414e82d7011e 0x1e4c14082cb055e 0x2433682050f86)) (q (w 0x98c14181fd001e 0x1d264578ad91586 0xe6c3a483e50029 0x3c004866d040a) (w 0x22ba3a4cac304c6 0x1d2405e82d7053a 0x7f400782810596 0x1d2656182630506))))))))) (q (q (q (q (q (q (q (q (w 0x134c26583a30f61 0x1f340ea81cf0e92 0x2b0c131828315b2 0x22ba3a4cad90f92) (w 0x53c2e24ad9866a 0x128c3e4414f83e2 0x53c11c822103b6 0x53e13182df03e2)) (q (w 0x10cc1d184d307a5 0x1aa56fc7b10f92 0x1b341fe8adf016a 0x53c39b892301e6) (w 0xabc3e180090466 0xf7c0b3406b8ece 0x1c2444e82c8829f 0xb7c165827900d6))) (q (q (w 0x1d2455f87cd09d2 0x19b41318ac3040a 0x2002035c009001e 0x245c2ee85790b32) (w 0xb0c3e187d1113e 0xcb438487370ece 0x2afc102816901a6 0x3c004866d0e92)) (q (w 0x1ac13e8203126e 0x200616f82631586 0x200444ec3e10029 0x3c004866d00d6) (w 0x213c47a480184c6 0x1f0c26484d30f26 0xcd438487670586 0x1e043d8484f830e)))) (q (q (q (w 0x6c405986cd07fa 0x21d400a889f07ae 0x216c3e684e9109e 0x77449b8709040a) (w 0x1ac13e81d5039e 0x1d2455f87671586 0xcb400780090cda 0x1f2416f82631002)) (q (w 0x243368749157e 0x1d2455f8ad3001e 0x24336826305be 0x80c39c406b801e) (w 0x23d4229887887fb 0x13cc1cd872707ca 0x11dc21c88928737 0x13242888823158e))) (q (q (w 0x2f419a839b09a6 0xcb400a886d113e 0x7540ee82df07fa 0x24336820503fa) (w 0x2b0c14082cb055e 0x1ac1018263001e 0x34c40881688737 0x19242f08675122e)) (q (w 0x24b21f2c4f30c9e 0x1d5c3c08749882a 0xf9454888f50706 0x24d416b80b5017a) (w 0xcb419a886d053a 0xb2c27981fd0022 0x243368ac30502 0x98c03581dd001e))))) (q (q (q (q (w 0x24d21cdc39b05be 0x200656d83e595b2 0x1d221f2c3e50ed1 0x117c07047498022) (w 0x25fc56289350ebe 0x6c40b480d30e92 0x1c8a3a4c33503ba 0x5a43ed880111f6)) (q (w 0x227c44e874901f6 0xf941968335069e 0x9e427482df0022 0x19b413182050736) (w 0x774101800f0012 0x24b21f2cac300d6 0x19b4008841505be 0x132c1d1800f0012))) (q (q (w 0x7560ea83e509a6 0xf962a1897b0cf5 0x22ba3a4c0e508be 0xd16007838b068a) (w 0x8fa400c3e108f9 0x256c1a348118b8a 0xf5c411c37306ea 0x5a407d82811582)) (q (w 0x19b403585411002 0x2b0c165827d0406 0x3c004801104c6 0x22740b44801868a) (w 0x19b4165834501a6 0x98c561800f0012 0x1f1447a8794909f 0x287243cc5dd0fce)))) (q (q (q (w 0x1c9c449c059070e 0x21e417587310d6a 0x261403880bf07ea 0x3ec0b4845310ea) (w 0x16943ec831b068e 0x75c55a84a30022 0xd140ee828109d2 0xb2c13e82031002)) (q (w 0x24336820505a2 0xb7c1318ac3001e 0x98c55a87cf109e 0xb4455a870b05be) (w 0x191a0ebc2df04c6 0x28d21a2c27d055e 0xcb419a834503ba 0xb4413182df0cd6))) (q (q (w 0x2b0c102806b0de6 0x3c004866d04c6 0x7522d2c1d705a2 0xefa0eac1cf03ae) (w 0x1d5c323c43909a6 0x5a447a83df08fa 0x2e405a80bd10be 0x172416b85c501a6)) (q (w 0x216c110829b1506 0x75413e828303b6 0x128c2a082df0eca 0x169403584f305a2) (w 0x2b0c10281d70ec2 0x3c004866d04c6 0x9f40ea87648b93 0x8143b085c9055e)))))) (q (q (q (q (q (w 0x2433682631586 0x17262d281d7001e 0x98c14181cf0735 0x2b644ba439b9586) (w 0x172417387dd0bea 0x2b641a245c98b4a 0x7c4141876109d2 0x8142d285c903ba)) (q (w 0x2433682631586 0x16960eb806b001e 0x80c14184e90689 0xb7c131832d066a) (w 0x98c56182050e62 0x1ac00780090cda 0x23dc08c43458b4a 0x10722e4c059047a))) (q (q (w 0x8f42e287d98fc2 0x213e02c83871003 0x2440478355115d 0xa6c16b409183ae) (w 0xff414dc27d03b6 0x2b0c13182df0122 0x16940eb82d10946 0x17408083088123)) (q (w 0xfc31185830ad2 0x160c2dc81a286ab 0x3142c8805d02de 0x174089830887fb) (w 0x19741fe85630afe 0xd5420085290cb2 0xfc2fd85e906ca 0x174080858c87fb)))) (q (q (q (w 0xd542c185690bce 0x199429484010c46 0x2a421fec03f07fa 0x68a0f9c1f3071e) (w 0xfb431280c50b7a 0x1484020816f0802 0x178c32e83090a52 0x1fb411e85c30b8e)) (q (w 0x13cc16181f307fa 0xe3e22f845908d2 0x272429483550801 0x178c2e6865d047a) (w 0xe3c322864f0c92 0x117c23484f30586 0x1dd4323876a86ab 0x5a406983550efa))) (q (q (w 0x9f405c80b5017a 0x7240a98221039e 0xd5622f84530136 0x169410181d50e69) (w 0x14844ff83ec83ab 0x5bc080865d0b8a 0x172408d8a11047a 0x1e7407986cb00b2)) (q (w 0xb0c39a877d0d4a 0x200208dc0d3070e 0x10544bf86c500b2 0x34c00880f3125a) (w 0x3ec21e849c82df 0x46c0b7872f071f 0x117c1aa8169070e 0x44229846908b2))))) (q (q (q (q (w 0x13cc16181c90012 0xe3a08dc2210136 0x72600480110192 0xd560b483df0029) (w 0x217c51641c98392 0x1cbc1fc85290cb6 0x72627982c30392 0x285c1dc84c50ab1)) (q (w 0x2442d81c90e4e 0x2f405a80b9040a 0x1e2c34c877e8393 0x107a1c7c2c30d7e) (w 0x46c1c3816f0c4e 0x34c11084f30586 0x3cc3c0897f071e 0x248c20a80d30192))) (q (q (w 0x169400881c9125a 0xccc09b835110b6 0x2f405a80b903b6 0x1ac25181d504fa) (w 0xd14004866d040a 0x98c196889f1586 0x246007809105be 0xd9418481130479)) (q (w 0x2a742f985e50b8a 0x46c1aa80f30d96 0x216c1108333026e 0x76c14d80b9017a) (w 0xb7c101827d0506 0x19b41318ac3040a 0xb44251800f0012 0x13cc16185a503ae)))) (q (q (q (w 0x1cca089c06b068a 0x244208dc7bf03e2 0x1c0437c845f07f2 0x14c420a897f0f02) (w 0x32600880c90e0e 0xcd43b189ad12e9 0x2a620b7c8af0e66 0x46c0b741c99512)) (q (w 0x19b41318ac3040a 0x1a0a08dc00f0012 0x25c196829d14c2 0xb7c08d820304fa) (w 0x8cc00782631586 0x5be49b87048237 0x53a0eac11b0e09 0x7f416482830286))) (q (q (w 0x22bc0b7886d03aa 0x3c1318ac30236 0x4a407d411b9582 0xcc41c580bf02d2) (w 0x24008836d055a 0x2b0414083d707c2 0xb2c13e8203039e 0x4a61318ac3001e)) (q (w 0x6dc0b4882301f5 0x80c28c8129068e 0xa0413e83e107ae 0x4408d82cb156a) (w 0x241318ac305be 0x1d8207dcac1001e 0x98c5618205068a 0x75c00780090cda))))))) (q (q (q (q (q (q (w 0x44c3b2411b81f6 0xcb438383350e6a 0x3ec16881d70b4a 0x242089c2df04c6) (w 0x46c1cd809195b2 0x1d72094c0fb0226 0x1ae442787570f02 0x2d418a80d30252)) (q (w 0xbdc49182af0442 0x80c13e81db0536 0xb7c16881d70946 0x98c561820510b6) (w 0xf5c004800f0cda 0x3ec089811b0736 0x24439141299582 0x75c08d839b0252))) (q (q (w 0x24608980fb0b4a 0x59c25182df0191 0xa6c04b80b50172 0x13a442d83df07ae) (w 0x9f41418923055e 0x169404886ef0406 0x3ec25182d103ae 0x2b0c102806b1582)) (q (w 0x3c004866d04c6 0xc4c42e400985be 0x2462f0880c80d7 0x1e9a064cab71555) (w 0x5207dc3f30ab2 0x2adc2a9811388e6 0xfe4430411b81f6 0x53e185885c8253)))) (q (q (q (w 0xbda089c47b0225 0x85c491416f861e 0x1742c1856e83ab 0x7f6525852683af) (w 0x1532102c0f305fd 0x15d214dc4f708da 0x7f41b242ad8342 0xb261c3861a83fb)) (q (w 0xbac165c3830b3d 0x26b41b342d18c36 0xcc6544823e85bf 0x1f343dd842f0f61) (w 0x11d42378754868f 0xdb627a89a286ab 0xd601a83dd0731 0x1e2c2ef88031231))) (q (q (w 0x3943c282eb0f26 0x1f84168438f83e2 0xb46309860b0bc2 0xbaa1c7c38f0f85) (w 0xe6e0f884f30fd6 0x1be2168c0e505a1 0x1c0a1f0c4d509a6 0x24721f9c4d5099a)) (q (w 0x1c0c33582c9070e 0x24621fec6f90e12 0x18c03644018c5a 0xb22236c49f0402) (w 0x39447945199032 0x146628c88b88ac7 0x5422bac46f0dbd 0x11360b18169089a))))) (q (q (q (q (w 0x7c42c6c7eb05cd 0x154442684e90f8a 0x167e07d87da8b23 0x202a04cc0fb0131) (w 0x3ec0d645b981f6 0x16f607d888e835b 0x21b22e1c0fb113d 0x3ec00a45c981f6)) (q (w 0x179607d890e802b 0x2a009c0fb0025 0x3ec4e5400b81f6 0x17a607d8a3e8bcf) (w 0xe2a311c0fb1305 0x3ec092438b81f6 0x189607d873a824b 0x29d2313c0fb0e79))) (q (q (w 0x3ec55f462d81f6 0x191e07d893e8c8b 0x169232cc0fb1289 0x3ec1a245a581f6) (w 0x2607d8008868b 0x1ef207dc0fb0225 0x1f12089c7d11486 0x44c51784cd146e)) (q (w 0x16443d987cb0fa2 0xb243e241138e16 0x1f442ef8a671006 0x1e543de8a431172) (w 0x1ecc26a896f145e 0x24a2089c1130f96 0x19b607285919132 0x1a0e3368a430fa1)))) (q (q (q (w 0x16408c83070475 0xdb43e289b10f2a 0x235c2bc87e701ca 0x7ac40785df0bba) (w 0x1a0c3de81130e3e 0x1ecc26a8a2e8227 0x44c385423b8f96 0x44e34187bd0476)) (q (w 0x8ee4a089530dd9 0x149a183c0150c2d 0x1f742cc85f50abe 0x524228436d8bba) (w 0x1e4c3a2878c8a4f 0x1e340f882e70fd2 0x1a0e2a887c88abf 0x24a43f384531355))) (q (q (w 0x39445c81f10bba 0xd7234cc78d0f26 0x280c11e4733905e 0x26f42b282930bfe) (w 0x39430d89bb1352 0x5e414588128acb 0xa41b082ad06ce 0x3940cf85a711e6)) (q (w 0x1f742fa85df11ae 0x293c3d640299172 0x43c47088350742 0x22643e141798226) (w 0x157c07287851252 0x237c524841a8b4f 0x1ed43c688d71006 0x22e4521839b0bbe)))))) (q (q (q (q (q (w 0x14d426985a701ca 0x13cc341439b82f2 0x17743f384ab09d2 0xe6c3df88b903e2) (w 0xb241f9417982f2 0x1c1440183e10737 0x14d40bc88b90bbe 0x17fe274854482f3)) (q (w 0xd7c413818b0ac9 0x1e143c5456586ce 0x154c3d846838f6a 0x24a422984330e77) (w 0x1e4a39ec17901ca 0xd1c3bb876b8aa6 0x1cf4513839f0aa6 0x24a422982d10226))) (q (q (w 0x127c0bc853301ca 0x10cc21c87a88227 0x13a42a2811285a3 0x19d430d8383096a) (w 0x22e42ef87dd1006 0x44e0bc8533093e 0x154c3e4845f0f6d 0x3944948a2f08a6)) (q (w 0x5e429981130f5a 0x25b42a9838e8227 0x44c29984890e76 0x3940bc892908a6) (w 0x1e243c287aa8e7b 0x1dfc51786828eff 0x44c0bc853305a2 0x44c48c873c8227)))) (q (q (q (w 0x39445c85df1006 0x114c22f89b48227 0x28bc07289290e02 0x5e429981130dfe) (w 0x137c4b6873a8227 0x14d426a87ac82f3 0x296400945338886 0xd8239ec5030a62)) (q (w 0x235c2b1819f060a 0x22e43ee85f50bbe 0x149e2078526860b 0x12ec3ad82410402) (w 0xb243b0849f0a06 0x1d9c36c87570a9e 0x14cc30d8383060a 0x394494845302f2))) (q (q (w 0x22e42ef88031332 0x43c08984890632 0xc142a987c8860b 0xc16072892908a6) (w 0xb243ab87870051 0xc1426d84d50f7e 0x8cc494845302f2 0x200c07281130632)) (q (w 0x14d2014c8b90bbe 0x12ea0bcc4df05a2 0x1eac24f8a570482 0x91c3c482c90f5a) (w 0x804208873c860b 0x1ed424f84bb0482 0x1e2c2a782c90f6e 0xe0c1828a2f068e))))) (q (q (q (q (w 0x14d4494861b08a6 0x22e42ef880301ca 0x806089802902f2 0x13543df82c90f1d) (w 0x5e4100824189b6 0x177c40181130052 0x17fc25a40299172 0xb243db87b5093e)) (q (w 0xe0c1828a2f0f16 0x5e43ee86750c36 0x177c40180291232 0x90408980e51172) (w 0x200c014891902f2 0x44c07288b90bbe 0x44e23986fc8053 0x157a0bcc69907c1))) (q (q (w 0x20b41f0878d146e 0x806014853709a6 0x177c40185a70735 0x134c41682011172) (w 0x8062a080290a6e 0x394494845f071d 0x20b4269820107fa 0x1224014853709aa)) (q (w 0x80452187c88403 0x15040bc42018cda 0xa429b882d09a6 0x22e42ef88030592) (w 0x5e6014882d0f56 0x134c0bc877f07f9 0xa429b84d5105a 0x2454341870082f3)))) (q (q (q (w 0x135441684d302f2 0x5e610080290a6e 0x24543db42418f5a 0xa410081790482) (w 0x5e63c287188053 0x1002100c93d0131 0xc16279824188be 0xf221a3c0290f9d)) (q (w 0x115c33e438f802a 0x1d521cdc54708c6 0x1b9c1f0c47b08e6 0x1294161856487fb) (w 0x15e4494845908d2 0x1f7433a85f50bba 0x200c07288d7139e 0x1c1c3ce88b90bbe))) (q (q (w 0xa43b2866d0f9a 0x115e51b87c08803 0x19b43e687070802 0x29343e644018052) (w 0x1ee407280290b22 0x140c2a744638052 0x86c1bd84ba8a67 0x1a54009800b002a)) (q (w 0x21342a98ab708e6 0x4c005860e8437 0x2c00a80168abf 0x4c18345638026) (w 0x11d429943078016 0x15961d18a4e8a67 0x11422d3c383110d 0x12642028755081e)))))))) (q (q (q (q (q (q (q (w 0x17fc22989288bff 0x175c2f58327026e 0x1d3c2dc82e90f5e 0xcd41a4834b0b7a) (w 0xa435380e50aba 0xd1e2008463068e 0xb7a200c4730aa5 0x1a0e0fb866d857e)) (q (w 0x23e234cc4e91349 0x83438d473d8076 0x83627484f9096e 0x132a3bfc5090ea9) (w 0x10b426b83a31176 0x13e425c871a8f03 0x21aa25cc54509d2 0x20bc3aa8309081e))) (q (q (w 0x8342a247878a66 0x156426287870f9a 0xa43d784d1093e 0x19d42eb85e308c6) (w 0xd1c11088b90fba 0x13162168564841b 0x1f3c08782c90f22 0x279a164c0290f5e)) (q (w 0x11b42078451019a 0x12e43e685330eaa 0x106c30d84530706 0x134424f820d0f02) (w 0x200c33a82c90f82 0x22e43d785df0fba 0x43c1908463068e 0x1f1c01487cf05ca)))) (q (q (q (w 0x207c2ff40cd8052 0xcd41a485bd0e9e 0x200c20d84530aba 0x22e42eb85df0bd6) (w 0x134424f84850b72 0x3341a387af0d4e 0x33601484630f9e 0x1e4406685190f81)) (q (w 0x1f3c08787af098a 0xa43e384630052 0x3361c388b68053 0x1f143ca820d83e2) (w 0xeaa190c70b0593 0x14d21a3c62b0b2e 0x1b3c3d9841b886e 0x215c29444638052))) (q (q (w 0x1924401865d0832 0x1f441c389870c9a 0x7c41618a3707f2 0x133426987c50f2a) (w 0x118e38584630f7a 0x1da42318a2f0f65 0x134c16444638f96 0x1f2c3858463099a)) (q (w 0xb2418e8aa08593 0x1ecc01486cf086e 0x1062164c7cf0f96 0x178431482e70596) (w 0x29e2165c67b0cea 0x28f42a244638586 0x106427485a688db 0x1e3451b87928973))))) (q (q (q (q (w 0xfe41b644c58df2 0x5c42db436d8586 0xab41b38547052e 0x17d433a846312ea) (w 0xb0c2ee87dd0b32 0x9c06d89fa8a33 0x2992299c2e905ce 0x215c254456589a6)) (q (w 0x5c425381d68b4f 0xa416f89750146 0x17d42ee85990af2 0xcc445b82e70fba) (w 0x101424d41d78586 0xf3c0128078894f 0x12a4438841e8b73 0x4e42b4825a8bff))) (q (q (w 0xc9c192813b027a 0x3c407586408277 0x96e314890a81e3 0x1b1a30dc8990831) (w 0xa44168957019a 0x1b0c29c84330d7e 0xa4172831f0d92 0x1e0648287ac819b)) (q (w 0x20d43c3c20d0f55 0x1bfc3c087890f5a 0x1e2451387868f03 0x1bfc3c0843f1576) (w 0x106a3c0c0cd0f5a 0x7c40e4441b89a6 0x33420d87808393 0x27040eb441b8592)))) (q (q (q (w 0xcc401082c303e2 0x22dc0e482c30086 0xb9c2ee85990752 0x1d8c4c487bf03e2) (w 0x106c38282c90f02 0x11cc1a2855e8087 0xd920ebc6e50e32 0xc0c0458331831e)) (q (w 0xfe402e8a070afe 0x14844e0803f003a 0xa44088529117e 0x23042b1401d8586) (w 0x148c4f3842907ea 0x156428884c10986 0xbac541801d143e 0x17ec2f085cd0cba))) (q (q (w 0x12ac327864910be 0x13a416181d703e2 0x44e08986d0803b 0x15444688553003a) (w 0x10dc29c8535156e 0x15c1988044803b 0x24841d58303044a 0x17ec2e6859b1506)) (q (w 0xe1c4c3864f0c9a 0x15e1fc81f10586 0x74274819914b5 0xdb41fc880f0aa2) (w 0xc0c0e4401d8586 0x726161878d1096 0xa4428a80030ca9 0x118c29480c109c6)))))) (q (q (q (q (q (w 0x17ac2cc8327064a 0xcdc1af85f10bee 0x7bc0f086a10ef2 0xba4173805303e2) (w 0x7241b683f9003a 0x189a001c2c311a2 0x48c2c584750016 0x1574461842906a2)) (q (w 0x7641b87b50986 0x1d12060c3870e29 0x7c417385dd0fce 0xd4a00ec01d0393) (w 0x130c2ae84290212 0x740e488370a2e 0x14d446885390006 0xe0668781086e))) (q (q (w 0x7629a840f13f1 0x18920e4cab70df9 0xc0e441d7956e 0x1e040668437003a) (w 0xcec27b85b68007 0xd7c2a28547104e 0x63c0d085f50cea 0x7617382df0fba)) (q (w 0x17d411c830306bd 0xb9c2ee87dd0af2 0x5430741c98586 0x26fa16fc00b0026) (w 0xf640a3832b007a 0x6c449880b502c6 0x236413082d7011a 0xf62d280851206)))) (q (q (q (w 0xbae0cc882b124d 0x271454a84530ff1 0x25d2181c445081e 0x14e02983370e7e) (w 0xb0c181803d05bd 0x1de428c82e901a6 0x1e04468879b0d42 0x13a43348053019a)) (q (w 0x244c27b84eb05d6 0x7740f8823b0f86 0x131416183f90392 0xc066878111a2) (w 0x1b9201ec2c90086 0x114c4bf81b50d36 0x25d42f987f50a8e 0x7c43da87c3105e))) (q (q (w 0x334468803d0392 0xb2402180030f02 0x19d4529839a807b 0xb9c00e87dd0bea) (w 0x1c0c3358a12803b 0xf438486f9106a 0xc0668781086e 0x150a001c2c90086)) (q (w 0xf633b862b0972 0x1d5c468820d0ec1 0xc06687810de6 0xb2453680430592) (w 0x10e18e8aa68007 0x13540148aa30d85 0xba2066c96f00a7 0xadc1af420d9116))))) (q (q (q (q (w 0x19404c423b8676 0x19609781350212 0x17d4181c82f0fa5 0x2714171432b8fba) (w 0x2c20789e708e6 0x271c35e8503000e 0xcac17381dd132e 0xb9415f8a770d5e)) (q (w 0x33451786c5093e 0xa453386b309aa 0xb24001805311a2 0x111c22f82ca85c7) (w 0x28bc36282e30d9a 0x1354014849f11a2 0x1a62165c00300a6 0x159c302855106f2))) (q (q (w 0x1aec1fc88b703d2 0x1942171c0290cfe 0x3a4171432b8026 0x1b141c3820d01b6) (w 0xa435f84d5145e 0xb8c50a86cc85c7 0x14c01486c70d7e 0x14c1658043019a)) (q (w 0x1d72021c00309aa 0x10c35c8841154e 0x10e001802909aa 0x1eb4364831d11cd) (w 0xe01480030086 0x73c4f383e313d1 0x127c12288cd03b2 0x14e1c984ba8087)))) (q (q (q (w 0x181420c8379068d 0x36c424856708a6 0xc352877d041a 0x1c6c28284bd0706) (w 0x7740f781e103d6 0x1d943e3849f0392 0x1d3a066c3f90006 0x141c3aa41c9866e)) (q (w 0xfe41c389a483b3 0x108c1cf83a30f22 0x13a42848755081e 0xf3c012817683c3) (w 0x17d40ab841f06c2 0x177c3ee85b31006 0x118416382b705d2 0x960cc8a7701ce))) (q (q (w 0x9bc257823b0b71 0x1f742e987e70bea 0x63c0d081990bba 0x13d434182bf05ce) (w 0x1db405341ef83ee 0x18cc02d808707f6 0x7c30486070b0a 0x18e41d583b106f2)) (q (w 0x149200fc0290c16 0x21da02dc4e9133e 0x21fc1ca87550a4e 0x8a4034891b07c2) (w 0x1a9c4668043099e 0x10940c083528087 0x11cc228855d138a 0x11ec1cc4087881e))))))) (q (q (q (q (q (q (w 0xf8c2a788871272 0x1c1c2688485010e 0x1b9c0218791019a 0x213438d82bf14ee) (w 0xa436582c9093e 0xc3b287af0f8e 0x21e1fe854e8087 0x7bc38d81e1004a)) (q (w 0x1a943ce80430f82 0xc3d787c70eca 0x7ec0e58308804b 0x20bc212897501fe) (w 0xb2413481d9081e 0x9c33785e3094a 0x1df400e85e105d2 0x294c156858f0b82))) (q (q (w 0x17ec11d86a50f3a 0x1ebc22f85470cf6 0xc3b280250f9a 0x10e181871a804f) (w 0x118c48984e10a29 0x1e4438383f90586 0x9c25b89e909a2 0x294c2b986570086)) (q (w 0x17ec2cc82ad0476 0x117c2a3867b0cee 0x7743e382c9093e 0x1df401287cd003a) (w 0xc3b286a50f3a 0xba456b858e804f 0x1784156823b14a6 0x7e40f4867b0bf6)))) (q (q (q (w 0x7401387c1120e 0x1e743be80250f9a 0x9600187650d4a 0x145c0d683550b15) (w 0xb22013c6a70ab2 0x1a6c37340438ab2 0x162c1ea875508e2 0x10c28b81ad0936)) (q (w 0x1ee401387cd0d4e 0x1b2c3e387af004a 0x9600182c90052 0x1b9c013c3e10aa5) (w 0x1c6c15f8a770087 0x9421887b9109a 0x1d9401486cb0f5e 0x134438340a78006))) (q (q (w 0x163c1c185330976 0x1784314823b0832 0x7740c781a10bf6 0x7439e867b0cea) (w 0x29c3e6845f088e 0x1a943be879d093e 0x1d9421a87910f8e 0x1ebc01284310f72)) (q (w 0x7600180290d96 0x1f8442f85a70fa9 0x28cc02b801f0f9a 0xfe400e87c1070e) (w 0x1ee421a87910eca 0x1b2c3d780250862 0x1b3a001c0030052 0x134c190401d8636))))) (q (q (q (q (w 0x74416853d09aa 0x10dc367401d8052 0x7601487b3003a 0x114c35780e71251) (w 0xc6417285530436 0x281200fc31b0052 0xeac1c184b509d2 0xfe401e85970b32)) (q (w 0x1b3422f839f093e 0x1afc3628a27003e 0xc643618989145e 0x133424f882d0636) (w 0x1b0a00ec01d0052 0x114c3ea401f8052 0x261c32688030aa6 0x7c363896f0d7e))) (q (q (w 0xa400e831912ae 0x9451b86cc804b 0x7436383190d62 0x16b436240258052) (w 0x200c30d86cd122a 0x1afc4c383870c9a 0x14dc26a84d312ae 0xa4363801f004a)) (q (w 0x114c39d401f803a 0x261c32688030832 0x1e2437f838703e2 0x14dc33884d30f56) (w 0x7c18d801d0a82 0x7c18d8536804b 0x9448387b080af 0x1e244c386490cea)))) (q (q (q (w 0x135437f81f109a6 0x239c00e87ab00ae 0x1b2400ec01f0636 0x96456801f8052) (w 0x7400f84370f59 0x26200ec003004a 0x4ea00fc1bd0356 0x20142a34025870a)) (q (w 0x29e325854480af 0x258403382a90131 0x19e24f84cf119a 0x233c299860506f1) (w 0x33600e86a50efa 0x10a09dc01d0f9d 0x6ae00e859101ce 0x244209dc55d0275))) (q (q (w 0xe4c1dd41ad89f2 0x3320dec4cf0746 0x165c4c885e1046a 0x151c01e80570cf6) (w 0x6ac3e6845f07f2 0xc1ac88410e0e 0xf600e80290d96 0xf601e84a70f71)) (q (w 0x19c0de88c30ea9 0x1d5202bc6a70746 0x103c2ac84c3007a 0x1a9c2de8429084a) (w 0x4ec1a680570f22 0x1b2c3e780030f5e 0x113201ec01d0052 0x2894373871b0102)))))) (q (q (q (q (w 0x210438383f90d36 0xa4365800306b2 0xe240124067803a 0x200c184841f0446) (w 0x175c2ef85e30bd6 0x1df43ce80e705d2 0xd6442087070d4a 0x7400180290d96)) (q (w 0x1b9c058844c804b 0x125c22980250936 0x41c09080670f72 0x15c3c8803d01fe) (w 0x1b2c3d781ab0f9a 0x1d3c1a683350052 0x4ec2de809b0692 0x7435380030f9e))) (q (q (w 0x1c1c0d587cd08ae 0xa436583591082 0x24ea012c01d0006 0x1b9c2f5871b0102) (w 0xfe4073866f144a 0x16f43a789290a8e 0x1a9c09d83350692 0xd6442087070f9e)) (q (w 0x117c41d87910256 0x6ac3e684310f72 0x1b2c00187af004a 0x1eba012c01d0052) (w 0x941ba403d803a 0x34c17640578006 0x1c1c09a81eb09f2 0x179432380b50e36)))) (q (q (w 0x9401486cb00ae 0x4ec35385bd069a 0x6ac3e680030f9e 0xa442a44025803a) (w 0x112409f85af0512 0x2234245838502e6 0x18fc19283270832 0x19d433c85eb0c52)) (q (w 0x151c07380db0cde 0x1ee422f83f91162 0x9441d84310f22 0xd242de874f0136) (w 0x1e74001813b066a 0x1b2c35386a50efa 0x1f3c0d587cd0052 0x12c03d003a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1572917),(4,102815948365981),(5,14631403653),(9,14631403667),(10,14631403683),(11,1008895386771816544),(14,2039861),(15,869290396399902854),(18,15503458357),(19,16980574365),(20,434201),(23,8560176560494236450949),(26,8449626709239144939661),(27,8560118005452541960325),(29,23690453084),(33,16980574236),(34,39035750039568),(41,8560320698774472695972),(45,1657464866510340144),(46,9740205143287027277828),(47,9740205152083120300036),(49,70126147164348933305843845),(50,4381532844222661455497714086346886),(53,136901345747107),(54,574464631308560197744541761668),(55,900812294115631236),(56,900812294652502148),(58,90673421170501635002310673),(59,25942680003081725013854013281011702741382419578886),(60,1582216129874555527191914881269764),(67,139104865845276),(69,14351918195407746891782),(72,238051045842989),(75,105564995911839),(76,95668115996806),(83,68726725320740),(96,900814490252648492),(98,227050896171027),(100,17047724250),(101,10403119255),(107,973113961892958792121441296390),(112,3984951634066061688852),(120,1116981778567078037),(125,139103053308061),(129,1261061224058265608),(130,1252017190694215698),(133,86871620378770),(134,117658348609682),(136,292768064196575252),(137,9335047908976142647324),(141,16979878045),(146,77078208348275562740260998),(148,1607844447109324848),(160,4612172460518827106333),(162,990912328638914717),(166,8080516166485946712196),(167,106115020169379),(173,131403183644834),(183,1121502422235496612),(187,25942680003083386629978382538154258800297690316804),(188,68915117726787131853316121),(189,1585320401322631191),(190,7969822189595405746312),(198,1477236208484032520),(200,10330361344806667583505),(214,563000536325292077),(228,12482781247),(230,1860009738398629923),(234,1031427131153162388),(235,139102852169908),(236,1117023015085490349),(239,1333090231465041928),(249,1603350193598963717),(254,4058644019924580040736),(256,1076486766456979590),(258,828761848245624985),(261,56221544649715656646959237),(279,131402915176610),(280,70126146975189502283391109),(285,21475369007),(288,68726725287956),(290,8523427204579470934178),(291,14362935495),(294,118761685827763),(301,1535780805421899808),(333,208915598516253),(336,12483649703),(339,8338788606713825362083),(342,175928370536465),(344,402907283746100504507686421772908233818116),(346,136351590015108),(349,10920801280799883427865),(354,563003284634443801),(358,869299194036609193),(360,136903761928288),(367,125358956970084),(368,104466155282579),(373,563003284097728541),(386,68726255525908),(387,14631485644),(405,8043699239531991564312),(412,1441187618846138393),(417,23576378033474275484352518),(427,139650796044433),(444,2670663),(445,887298196832829572),(446,109412279795844),(447,950348591616016516),(448,1031449119036588164),(453,869290396399935622),(455,8043699260422309838920),(456,11953940561512800755716),(460,112163609419908),(462,125358017388676),(464,15436677319),(466,1144041864204951750),(467,89070240825423),(480,14942340130748496445506),(481,923326993851793540),(483,986377388634980484),(484,900808995714924616),(486,22817644564),(489,70126110225834137407783044),(494,1031448573240443021),(496,139104865722525),(497,1139547061073256666),(498,4612172457768235859988),(500,1062976521022054601),(502,18444864046566870888793636277804122116),(503,114912656949392),(504,774708206148550700),(505,1121524415822856232),(512,16980336797),(516,123159329734856),(517,101167217877155),(518,123159329734800),(522,119861130453138),(523,99517815881786),(547,25502392417),(550,56220954281838906400981132),(554,186923487027220),(557,208915598630941),(562,1585320400316006429),(566,68726859595824),(576,138553499295900),(577,1135028616763637789),(579,192420910940190),(583,13134568224770857803817),(627,1860047126492176426),(630,208915598762085),(632,208915598762029),(637,1711436584656314445),(650,201218077835310),(653,16040902830),(654,1144041864204927174),(671,1121523316177961144),(688,1947304454500553425822304321011718),(689,123159933714528),(690,136904701649097),(692,14647012050793696116740),(693,25942680000359466078481550488527759928556655788036),(694,14794766178158820032578),(695,14610172612439680614406),(696,15089733908562725355524),(698,9335065932722917834780),(699,4612172462718655569965),(701,169880721063956),(702,3547417),(705,3252489),(707,71335183677961895713243301),(708,3219725),(710,59380406329380),(711,14462598659850004201478),(713,14794640053176776130566),(714,1657384041869320233),(716,3481969),(717,3514697),(718,10293634499191645536262),(719,1013405584475791494),(721,869295894494970001),(724,3449113),(725,106115221553185),(727,427412765409751285535571500934932556120082),(728,3416349),(730,3547421),(734,1148524020670529670),(735,3449161),(737,1148522920890466438),(739,3449129),(740,105015240040582),(741,175926222757905),(742,3547433),(744,3416365),(746,3547437),(748,3416373),(749,68725651185689),(752,3547445),(753,3383607),(754,869292046472691846),(755,71334666952927559860641949),(756,77078208348275562740187270),(757,3383611),(758,186930198388828),(759,756693807639068712),(765,3547457),(766,3219781),(767,486444291267788820),(768,14499618272979467206722),(769,3252549),(771,3252551),(774,139648849559684),(775,1026909785281298532),(776,729668911339962396),(778,1076457628526428294),(779,117658617004164),(780,14610298737421724516418),(782,810737003167514676),(783,15053020595190753755202),(784,7464194158209324258287834796113936),(785,9408708773486634729606),(788,3449173),(790,9408708773486836031622),(795,864780198695960640),(797,9298280537558255640601),(799,3514721),(800,136350314676356),(802,1139541012483776675),(803,869292046204256390),(804,3449189),(808,729666712316706840),(809,1040450275608436886),(812,869295893890916489),(815,1134996176338190460),(816,574471886044213639015920894084),(817,118761685459091),(819,8154447271713762754692),(821,1026913082406707240),(822,292763115857412128),(824,136904701313193),(825,2398292919958219440136),(830,63140865323836744350787136037151031302),(836,10920927381589718278152),(838,140203236270255),(839,169328347742237),(840,12986944727637813633053),(842,14631403655),(847,8560320698774136848516),(875,20669964317),(877,1657384041869484077),(879,119860458913820),(891,1144051206966386752),(894,119860459012136),(903,29058572317),(905,136903694753973),(912,140200685731974),(914,828761849185280169),(917,119860459110452),(921,1441292072853569568),(928,125906430894243),(929,104466155479194),(931,1441205211434975257),(932,4612172460517014929433),(934,77078208492409442245214342),(935,1523770),(938,16644784332),(941,119860459208768),(949,120959701844040),(951,14611406626778482212894),(953,12752158772),(955,12101501001654193168409),(957,28186746972),(959,1139547061073166509),(962,454903698095939609),(975,815240603533221912),(977,138553096503420),(1003,1026904286313685016),(1004,27984953364),(1006,3449141),(1007,17047724257),(1008,3416405),(1009,21542699028),(1010,120410953269398),(1011,3481957),(1015,1026915284316102803),(1016,136904768397481),(1017,869299193835290793),(1018,3416445),(1019,3121473),(1021,563003284097843225),(1022,209461327675424),(1023,8707700969090300878988),(1025,3514709),(1027,1121515617649893448),(1028,169331569106985),(1030,169331569106989),(1031,169328347815977),(1033,193140408490553001469529890820),(1034,76770700660638330011238416),(1035,25502392349),(1037,3121467),(1038,2072685),(1040,1585320401457127453),(1042,454916893577551897),(1043,25502392427),(1044,2892097),(1046,136904701681848),(1047,2089023),(1048,125908175700131),(1049,2150158270771006118235229424582662),(1050,136904701681880),(1052,8449514108801221181593),(1053,14564270233),(1054,101716973527080),(1055,1121522214787023001),(1057,101716168220724),(1058,1121523864054440089),(1059,1121514518205628585),(1060,139103590645933),(1062,16980418733),(1064,7121258459103539544200),(1065,101167217713299),(1066,1121506820281933977),(1068,208915598770205),(1070,101167217844387),(1071,3416421),(1073,454916893577682985),(1074,194068164771872),(1075,4612172433578443177996),(1076,1441187619047579689),(1079,208915598639149),(1081,1121520016703406230),(1083,574469467638996418572978274436),(1085,9187518998432269516950),(1086,88521357598816),(1087,16980222149),(1088,99517413482644),(1089,9335097462319832539309),(1090,9187451431792065970328),(1091,1062977070912282820),(1092,8707705472689861066915),(1096,16980484301),(1097,3726656678040411906073),(1098,16980385949),(1099,1711436584656273453),(1101,102816686710932),(1104,136902688022697),(1105,172627688120346),(1106,1062977070777532579),(1107,136902688047273),(1108,1040449725517078678),(1109,16980344941),(1110,136903694753945),(1111,104466155413667),(1112,8389361684),(1113,4612100385331193708576),(1114,23958298660),(1116,20669964313),(1118,130854770163776),(1119,1657384043010334737),(1122,1657384043010400304),(1123,102816686710948),(1124,563009331411771440),(1125,68723839295533),(1128,1121523316177952921),(1129,2629913),(1130,8560320698774203957381),(1131,3514649),(1133,8707903660214080315556),(1134,136904298635417),(1135,10330505466592283009044),(1137,13578244930325969379376),(1138,10330613570576129957913),(1139,136903627571353),(1140,136903627645081),(1141,175926222888992),(1142,1531279404817784852),(1143,12544240887016072650777),(1144,12544240887016072847389),(1146,1603340847750389796),(1148,1585320401322975264),(1150,1445708812874547232),(1151,1031430429688086697),(1152,136904768495797),(1153,8707786535833684967581),(1154,136904701575369),(1155,25502392421),(1156,3121433),(1158,563009333827960900),(1160,563009333223882800),(1162,136904298913976),(1165,574474001664461016664517189785),(1167,7932901677101242024083),(1169,102816485245076),(1170,869294245227561108),(1173,1121495824360308884),(1174,127007687327907),(1175,208915598770273),(1176,8117346601489669456017),(1177,8117409653533988520083),(1185,995415928669397190),(1187,1121495824360251525),(1188,986392784549593245),(1189,1040450275608510665),(1190,1148524020402356384),(1191,6383294111765882896529),(1192,995415926924337330),(1194,8412530538214551486492),(1196,1121499123700572329),(1198,1477236208014245896),(1199,56221544649715656311455884),(1201,436889300391763993),(1202,3578997148810740047897),(1203,101167217746067),(1204,67706635115478962431623264),(1205,8117382631936224231557),(1206,136904768676041),(1207,136904701567177),(1208,138555176222792),(1209,1603336997580415012),(1210,175926223028265),(1211,1116992224263118997),(1212,2695465),(1214,3726679192188110479385),(1215,1121520017039089824),(1216,16980410540),(1219,195719848337444),(1220,136904567349449),(1221,68726724730905),(1222,9187442420194831835293),(1223,70126146975193350909526149),(1225,123705796304977),(1226,202326180470832),(1227,1121526065091354788),(1228,186923486519321),(1229,3984933609221654970397),(1230,1008892082800304153),(1232,202327253155888),(1235,4612172460518357049369),(1236,462830544142487053136747127508755028279312),(1239,99516809453715),(1240,136904567431369),(1241,1603336997580480553),(1243,828761848849531013),(1244,10330604558978157584404),(1247,801729803912790148),(1248,24696709168),(1249,153933775577095),(1251,9335097462318087569571),(1254,1441205211435089949),(1255,10330469437794794242065),(1256,27985420380),(1257,1603340847750127651),(1258,105564659392553),(1259,233663334547504),(1260,647231),(1261,1441205211435089945),(1262,1333156202632519688),(1263,1333091880732483592),(1264,14499438098204489588742),(1265,1062975419295498403),(1266,980472087565787576298069237766),(1267,124259512541362),(1268,1062976521022021796),(1269,24696946767),(1270,193520556802127),(1271,25502392397),(1272,8264956585624875040796),(1273,1414164371814473751),(1274,1441187618107891729),(1275,1441187617638129681),(1278,195719848075269),(1280,1031425481885761709),(1284,563005484933128237),(1285,563009333559328788),(1286,124259512262803),(1287,14610172621787475607558),(1292,4612140935320965554201),(1293,12987070831176628543513),(1294,414375151082700808),(1296,55617266198335830102474780),(1297,1031425481885515820),(1298,68724845813801),(1300,10330505479787026554905),(1301,427412765409751285535571500934932556120087),(1303,136904768757975),(1304,8560329705973257404578),(1305,68726255525961),(1307,68726255165481),(1308,563009333827764260),(1309,101167217672339),(1312,140203370799303),(1313,68725986730009),(1314,4612172457769041264672),(1315,88520887820434),(1320,9408960997608574730392),(1321,175928370536479),(1322,1031430429688012948),(1326,10920801290145732263961),(1327,136904567095465),(1328,17114644654),(1329,176478999117872),(1332,13171304057792448725017),(1333,59380406648900),(1334,2089190),(1335,1585320401457192992),(1336,3726679202635618353160),(1337,1121523316178034903),(1340,1657385142522028080),(1341,1031423832416870548),(1342,27984830484),(1343,9408974521602266857497),(1344,99517748903973),(1346,563005483322351657),(1347,195721459179556),(1349,4612172457770047873065),(1350,1441205211434917905),(1351,9187519006128784064680),(1353,112163609419925),(1354,53171270007002193323556708665327484934),(1355,208915598680155),(1357,136904566972569),(1358,229256563884124),(1359,1535786853339832356),(1361,136904768299161),(1362,1657385143259897873),(1364,1144051206697853085),(1365,17047437516),(1366,55529901039657),(1367,6789217068525546578053),(1368,76171513943032193944363132),(1369,1531292599292821524),(1370,1148524020402372778),(1371,2072781),(1372,136904701288617),(1373,136903761911961),(1374,202864257908784),(1380,1008898681950707761),(1381,810740296265924657),(1382,138555109965933),(1383,195724143591525),(1384,13134874509134783414373),(1386,8523197496257114570915),(1390,27985150020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2376026,get4 s2376026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2376026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3c012868d003d 0x7436586a70006 0xe00e87c70052 0xcbc13081430131) (w 0x11ec3ad401d865a 0x54195402588e6 0xe425d40298016 0x15e0018738807b)) (q (w 0x1902033c9f31455 0xe92066c1ff041e 0x3d43204121899a 0xb4037412b81da) (w 0x23c0bf812d00df 0x4ee1c38adc811f 0xe1c42f81f10959 0x81c10c8636827f))) (q (q (w 0x11340c1816282e7 0x51c4a780988357 0x28c2b041bd801a 0x72e23985628147) (w 0x7860ff820f0c6d 0x7a6230825b11e1 0x4c20f7c44f0829 0x6640f44131808e)) (q (w 0x5ce0b982fc83d3 0xf22060c0c10e31 0x15420fcc0130016 0x73c11741fb8966) (w 0x220a0e7c4cb098e 0xbf2106c4cf093e 0x864320421b842a 0x39c088422f840e)))) (q (q (q (w 0x96e1018888846b 0xa4607983151135 0x2112154c247151d 0xc5417c42c989a6) (w 0x14e2171c0f30597 0x3d44db42ed862a 0xc860f282e68607 0x13d415f812912e5)) (q (w 0x23e441483628253 0xbe416e80cc8657 0xcc642e812b05fe 0x1b6a082c59d0209) (w 0xd1e27a834587f2 0x35e2c780d705cd 0xbea173c4d10975 0x35a1aac2dd01da))) (q (q (w 0xd8411d80a90312 0x14b417d40a986be 0xe16284855486db 0x3d4306438988f6) (w 0x86417f439b81da 0x1e5416487ca874b 0x12dc1ca83808757 0x23aa1c0c4d9097e)) (q (w 0x11cc01443958332 0xfdc24843fb88f6 0x254423f43fd88ba 0x47220ac553156e) (w 0x14243ad405180a2 0x106e00d80788833 0x83c10482dd07e1 0x1ac189892b05f2))))) (q (q (q (q (w 0xffc47e8364883f 0x3dc2f743ff858e 0x1bb400480ef084b 0x93c19444298da2) (w 0xc4c4a389688653 0x3dc32f445780d6 0x118e004897688bb 0x14e2028c0e300a1)) (q (w 0x118c37340e38866 0x25dc37344638e36 0x117622e86e8890b 0x163a248c2071149) (w 0xe1c3da44a78336 0x85410185ee895b 0x83c1f844af8dda 0x12be257820903fe))) (q (q (w 0x151a25cc0cd0e0d 0x11a430044bf88b2 0x102c09582f8898b 0xe1c2798a3889c3) (w 0x128c55789be89d7 0x854101864089ef 0x68e05581a28a33 0x205a01bc03700d9)) (q (w 0x242408b45278fee 0xbfc16d84248a67 0x10964b384af05ee 0x59423884770025) (w 0x10a44914165828e 0x265c4ca84c88853 0x1ba4077845c8a7b 0x150e0c589e488bb)))) (q (q (q (w 0x64c06f8533102d 0x152653982a88a67 0x7e22afc5750aa5 0xe3a0fcc7150c8a) (w 0x2a21c7c0130016 0x129a054c5fb0bc2 0xc4c35a44a78316 0xdb40314567863a)) (q (w 0xc4c108806d006e 0x20c320403789b6 0xfc051406d82d2 0x64c06f81168147) (w 0x136e274852086db 0xba22b9c19706cd 0xc3410240db81b6 0xba61888aae840b))) (q (q (w 0x246a173c49f05cd 0xf7c0894575886a 0xcc618883308227 0x8c22bcc3131561) (w 0x61404742138426 0x27604e841a811f 0x272118c4d70ae9 0x6841ff403f807e)) (q (w 0x68618884f6813b 0x1c1c36583310e69 0x1b6078806c87ff 0xcaa20dc4af05fd) (w 0x1a7a195c4610332 0x544df403d807a 0x33c0f744f78016 0x28a43ec85a0819f)))))) (q (q (q (q (q (w 0x248a0f7c0df070e 0x15d638d84630412 0x1462194c1370651 0x374088416582ca) (w 0x88429e40dd8326 0x16452e823d03ba 0x446161849f099a 0x15c222cc4591161)) (q (w 0x14646f805101aa 0x32e21580cb08a1 0x15a229ec4d50a69 0x7d417743218642) (w 0x7d619080e981d2 0x237a177c587096d 0x743734571830e 0xb6420f86a70e36))) (q (q (w 0xb842578428803b 0x2a0411b44298da2 0x15416c86730602 0x27dc2fa85c70582) (w 0x34c04d801d0852 0x107c2ba401d866a 0x209c2ae881480ab 0x1aaa04dc4bf066a)) (q (w 0x7404d42378aba 0x270c1a1401d93de 0x19ec2fd857d06ce 0x1542148323003a) (w 0x7619e833501a6 0x26e25f89ef0cf9 0xc064e788d313ed 0x1ac51089470da5)))) (q (q (q (w 0x15423189590626 0x209c4f789a880ab 0x1f843fa85a9097e 0xb0c1b385f30bea) (w 0xf3441943018602 0xc04214434388b2 0xcf400e833500aa 0xf3c0bb401d8676)) (q (w 0x55c21080a50036 0x15f42da8629023a 0x37c40b867b0cea 0x106299804108d6) (w 0xd9a02ac7f5102d 0x10600e80410a4e 0x16c40aa81370e85 0xd9a052c0df08d6))) (q (q (w 0x2942f980410516 0xafc00ec335003a 0x29622b87008083 0x29120bbc5010a99) (w 0x14a2180c4690a02 0xcec19e80790142 0x8c11b85f70b32 0xcb4127826d04d6)) (q (w 0x17cc2e882d9066a 0x1d343b840a186ce 0xf36349877d0dea 0x282214c55d0f05) (w 0x74020830109f2 0x10427c8a448143 0x76050846b003a 0x9aa020c2970a41))))) (q (q (q (q (w 0x17542b4826d0046 0x8e337867b018a 0x12fc27884c50a99 0xf2c48840238046) (w 0x1754136807908d2 0x600084f90cf6 0x12fc27889ef0c01 0x4dc12780230002)) (q (w 0xb64214832f065a 0x150c253823709f2 0x64c0cd818b046e 0x741ad83350676) (w 0x11dc042896a8003 0x25241708aab0c1a 0x1ef438f86eb115e 0x419a82d90aba))) (q (q (w 0x740c38193033e 0x7623481768003 0x2011c0f70435 0x27841a1400193b2) (w 0x72203cc25704aa 0x19f44fa40018002 0x28641389ef1066 0x282062c1d90e35)) (q (w 0x19d425f85f50cea 0xcec19e88b90fba 0x1ce43c187a50d56 0x552000c82f0002) (w 0x8420e40a188c2 0x4742438a6f1026 0x862c9863508aa 0x55637484770f75)))) (q (q (q (w 0x13da0bbc1ed0471 0x1d520c5c6950026 0xb0c01041c9956e 0x76626f896c8043) (w 0x86e43f8503110d 0x20bc00087df0fa1 0x10540a580c8846f 0x82064c2d90e86)) (q (w 0x1e943558747055a 0x200c31f85f5033e 0x22e42ef87dd11ae 0x3943de833d0676) (w 0x1d4c11b80c90e72 0xcd400087d1066e 0x59417e4001905e 0x1b9c16c871b08c6))) (q (q (w 0x15344c985248043 0x17cc2fb87f50b32 0x8415f84f906be 0x1a9c2cf85590a22) (w 0x1fec3dc40218dce 0xd3c3e680010042 0x32600087fa8043 0x863a780210ab9)) (q (w 0x16bc03380d5022d 0x12fc2a2854707a2 0x17d42f587f50b52 0x41b085f10be6) (w 0xad4077891e81ab 0xa0413f80830a32 0xa242c780790e36 0x17ac3148325049e))))))) (q (q (q (q (q (q (w 0x1df43ce866f0cea 0x26c15786e70d4a 0x1a943be879d0002 0x19c14783088297) (w 0x151c27184691066 0x17ac3fa8325097e 0x23242f885f30bc6 0x8a456a406786be)) (q (w 0x82c4d782b50c82 0x146c16187070412 0xa242c780790e36 0x17ac3148325049e) (w 0x13a42a2866f0cea 0x66c03382af0296 0x1e74191800101aa 0x1b9c2ac86a50efa))) (q (q (w 0xd4c0b58183030a 0xd643d785590556 0x1f34010855d0646 0x19e465874e8043) (w 0x80203cc7fd0a89 0xd3c2ac804d0986 0x15745178a5106a2 0x1bfc189898c81ab)) (q (w 0x1be408a83ae8297 0xfd41da85bf1162 0x25fc24d867508a6 0xd7c19c81870136) (w 0x1a141cf842f06c2 0x1c1204dc0010df6 0x17cc3fa890707e6 0x29443a783130136)))) (q (q (q (w 0xf3406a8a2f122a 0x29204dc021021e 0x840a5809b0192 0x45606486e2814b) (w 0x26e05286e10136 0x2964d885490741 0x1954143851503f9 0xf040c3859f07ea)) (q (w 0x114c3bc897f092a 0x12fc2a389071382 0x1fd42cc882713de 0xb0c1af85f30bee) (w 0x294026842f0002 0x26c119810f14a2 0x26c42a4414b8042 0x1fd448387ab0f5a))) (q (q (w 0x52c161835f0be6 0x26c11980210002 0x59606487a88297 0x16408884ad0759) (w 0x4444b7878a8223 0x12fc30c860706f2 0x16fc2cc882713de 0x17d42fb87f50b8e)) (q (w 0x2b243db835f0be6 0x406487750f32 0x840a581650466 0x13cc46441118136) (w 0x35437282c30e9e 0x4541198a51014a 0x8408781110dc2 0x17c44ba409b8136))))) (q (q (q (q (w 0x1c2206ac5e3014b 0x26c01086e90af2 0x4444b289708223 0x840008a7f0f76) (w 0xc39a40218136 0x324001872e8137 0x14e426f831e8193 0xc7a088c4390a6a)) (q (w 0x1cb408ac9150e9a 0x52e1ac810f0d16 0x2454217853d063d 0x324001814a82cb) (w 0x1cda04dc0210136 0x86010809b0006 0x8444a8ab70abd 0x32655c8a6c8137))) (q (q (w 0x158c3a389d70bed 0x9c06486fd0586 0x154455b847309d2 0x9e04d80210aa6) (w 0x3261b0819f0ac5 0x1b74536896f0dc1 0x26742a9845311f2 0xd842fc863f0dc6)) (q (w 0x44ce86e70042 0x32a013c09b004e 0x764442409b881e 0x11cc39540cb8866) (w 0x842a9847b0297 0x23d2013c0270daa 0x17cc064416b83ee 0x2254072800114fa)))) (q (q (q (w 0x3262a9847308f6 0x1b8c08a804d14a1 0x1f7437085f513b6 0x43c06486e71172) (w 0xb94010800106b2 0x149c1b04021804e 0xd744698a28804f 0x39623785528193)) (q (w 0x64c00080270f99 0x9c07281c8804f 0x78c0e640278042 0xe4402f8259044e) (w 0x160c2b486010b26 0x18cc31886350c06 0x6c0808449090e 0x23e4246817b08ca))) (q (q (w 0x55c210836d023a 0x1f842d4863f0142 0x17cc2fa85f90b62 0x404e83610be2) (w 0x1e7435280df0326 0x9c3dc84610efa 0xb0c06440278042 0x29445208a2e8193)) (q (w 0x1bfc0f787aa81cb 0x15942a480e50f12 0x840878a6d1572 0x29443d640e5804e) (w 0x9c07281110742 0x1cb2080c10f06b2 0x4040b2800101ba 0x841ac810f01ca)))))) (q (q (q (q (q (w 0x406440e5804e 0x14240fc40c98326 0x32438041018e2a 0x844b78ab90f16) (w 0x44653680e5004e 0x17cc08ac7e11331 0x5960c9800106c2 0x1cba088c0210222)) (q (w 0x1c9a06ec00101ba 0x17e453e863f11f2 0x37423083610be6 0xd6408781110196) (w 0x8406f81930002 0x1ea2013c0e5004e 0x394013802102ca 0x9e2798a448043))) (q (q (w 0x187c11284a700a1 0x12fc11e89df0c02 0x16a42e389ef104e 0x25d42f985f50fea) (w 0x32437588950fa2 0x1e94355800100b2 0x14601082c30f06 0x1443ca85650f95)) (q (w 0xc4c38580210f9e 0x14601087cf122a 0x1ecc028802100ad 0x144c27340518042) (w 0x1ec1c884ef04a6 0x16042c485fd0c02 0x112400d805f1026 0x26e404e88f90842)))) (q (q (q (w 0x2840ab8821023a 0x1e0c3d280df08c2 0x1f842d885f10042 0xff42fa85a90be6) (w 0x41b085f90c7e 0x22e439c401b833e 0x8cc00d86eb1552 0xd842f985d90f9e)) (q (w 0x1443de819f0002 0x14ac28e40018042 0x134c1d184331296 0x1f3c00dc7cb0f66) (w 0x438589630f2a 0x601080510f7a 0x72a010c13b0c71 0x20404c405188f6))) (q (q (w 0x3bc306405f8ffe 0x13cc4d3407b81ee 0x2861a9855c813b 0xdfa064cacd1191) (w 0x1bca065c219040e 0x3763b0871103da 0x12aa072c0490261 0x8447c411189fa)) (q (w 0x5da010c19908c2 0xf14286411d857a 0x55e00086ce8263 0x1b2a0b2c82d14d9) (w 0x6641b341778002 0x16f403e81aa82f7 0x19f2003c0070692 0x116c1af83610312))))) (q (q (q (q (w 0xb1c15b856080fb 0x2664314877a830b 0x10dc3ae419388d6 0x1b620cdc3150a72) (w 0x217c4c3419f8326 0x9bc1e784b08357 0x31c52341c989fe 0x19f42b940c7823e)) (q (w 0x209c22d829b1066 0x72e233886e823f 0x41e2088107084d 0x13c400e84bf0c31) (w 0x76624f88da803b 0x4420f1c29904cd 0xac2088c85f03da 0xc6452f41df83be))) (q (q (w 0xc9c40d854483df 0x7f653687ca83f3 0x73611182550399 0xf2100ca9f11dd) (w 0xf617f82f70a5a 0x1652105c2d91569 0x3d417e422389f2 0x89e030898e844b)) (q (w 0x23e211bc4f91515 0x18e447c425390ca 0x95e33c854a84ab 0xe242a984730d29) (w 0x9ae20683b684b3 0x29e2140c5530d51 0x11bc34a42878a22 0x1244394289956e)))) (q (q (q (w 0x1a2a147c6a7009a 0xa3c34e4297955a 0xa6641a81fc851f 0x134156ca8f03f9) (w 0xac61d486a70466 0x5c50c85510d51 0xac4351869d14a2 0x1340078005001a)) (q (w 0xac608786a70d5a 0x12c024887b03f9 0xac434b869d0d4e 0x1c4c0d980fc8563) (w 0x124006813301ca 0x1a9c18d8047000a 0xade21b869c81fb 0x1a9c158868101fa))) (q (q (w 0xa5e1c382968563 0x183404a80930141 0x2860078005001a 0x28414880210c21) (w 0x3c00680050c6e 0x10f400b82970d4e 0x3c00680050d4e 0x342ac860c8143)) (q (w 0xb1e28d800f000a 0x13405086a3151e 0x1a5c11986a7012a 0x184401080168143) (w 0x20d423d82890d46 0xac431b86a70a9e 0x860078005001a 0x2a3c35183871509)))))))) (q (q (q (q (q (q (q (w 0x1a5c11986a7009a 0x1a2c0fe80210d52 0x8615880a10d2e 0x4cc072879f038d) (w 0x28401088dd062a 0x23402380490d02 0x3c15886a70126 0x1415886370002)) (q (w 0xb1a010c00f001a 0x134023866109a6 0x1a0421f8095011a 0x3400286370002) (w 0x7f2024c6a7001e 0x26c41e9809389a6 0x4340843f0092 0x3415886370042))) (q (q (w 0x134023800f000a 0x19c435340218d4e 0x254356804994c2 0x8434386a70632) (w 0x297c3f8821e8267 0xb3c124800f000a 0x11c35383190496 0x2a8c35341c78096)) (q (w 0x87c26a8a60843f 0x18dc30680010d02 0x3401086870266 0x1a9c04a800f000a) (w 0x4ce530860c8043 0x1a9c18e80950091 0x141c1f840498d5a 0x1a2c14b880f0d46)))) (q (q (q (w 0xb0c29486650bc2 0x18dc01084e907f2 0x9260078005001a 0x92418a879f01c9) (w 0x284161899b0c22 0x8427486a70752 0x1400686370d02 0x10fc1db40a1801e)) (q (w 0xf6c353804d008e 0x282072c02107ae 0x1a1c072869701fa 0x1400680170092) (w 0x1a0415b8681001e 0xdc15640498d4e 0x1aa422f85db0d16 0x1a9c026804b0a06))) (q (q (w 0x1241d4810f0042 0x3c002800d002e 0xa0451986a2806f 0x5c01083df006e) (w 0xde0078005001a 0x1a5c1dc84d30265 0x3c002800d006e 0x1a9c04a804d008e)) (q (w 0xde01083d707b6 0x841eb83df0929 0x10bc34e4021806e 0x8601b86a70042) (w 0x7f201bc82d03f9 0x13040fe4049893e 0x25626381fc8097 0x7f2050c4cb03f9))))) (q (q (q (q (w 0x133c0fe40e58992 0x4ce26b81fc81fb 0x7f2124c4d503f9 0x13340fe424b89a2) (w 0xa2626181fc8503 0x7f214bc4a303f9 0xe8c0fe42b18a2e 0x8a611481fc856f)) (q (w 0x7f2115c22b03f9 0x23440fe422d845a 0xbde49681fc858f 0x7f2180c96f03f9) (w 0x27a40fe4323932e 0xd0e1f481fc8673 0x7f21a9ca3103f9 0x19c40fe435b8a7e))) (q (q (w 0x91612281fc86bb 0x7f21b0cab903f9 0x194c0fe436d9152 0x8c611881fc86ff) (w 0x7f2090c12103f9 0xaa40fe420d841a 0x73e0e781fc8553 0x7f2173c2e703f9)) (q (w 0x24140fe41a18342 0x86e10d81fc8723 0x7f20ecc1d903f9 0x11c13541fd8592) (w 0xa3c010808d009a 0x1344c482ac8593 0x1400786a70c2e 0x10cc13543a1801a)))) (q (q (q (w 0x183c1ce87850792 0x11c187861d0742 0xa3c3538021009a 0x23400086370bde) (w 0x3c00680050c2e 0x1a9c21982c8808f 0x7b412c83f0809b 0xec432f860b0356)) (q (w 0xe1c02c83f91432 0xa3c00b897d0c22 0xf24002800d001e 0x84307839d009a) (w 0xdc007800d000a 0x17bc3538617008e 0x5e002800f001a 0x185a010c05b0aa1))) (q (q (w 0x5c32886a711ce 0x11e007800d000a 0x11c18a80030c39 0x3c00b86510d4e) (w 0x194200bc00d000a 0x18dc10f80478002 0x343538249038e 0x1600b800f000a)) (q (w 0x64402c81df0231 0x12ea006c5cd0afa 0x262007c0490502 0x1430a4017800a) (w 0x16e00285bc809b 0x1722046c0050b85 0x141e14099800a 0x64600286668233)))))) (q (q (q (q (q (w 0xf1a0d5c00510ed 0x141bd41c7800a 0x87e00285e483bf 0x17a20a6c0050299) (w 0x143114249800a 0x9ae002838a84b3 0x1c82092c0050249 0x14316428f800a)) (q (w 0xdee00286468593 0x7a032c00500c9 0x141c0401f800a 0x68600281a08703) (w 0x1a02fc00500bd 0x140654007800a 0x32e16c816e800b 0xbfc0b782db13e1))) (q (q (w 0x8ac00b438b861e 0xe860fb8a86873b 0xd4a1d1c31906b9 0x10fc18e81cf138e) (w 0xa6401b82811576 0x10fc1c843af8092 0x68e0d18528876b 0x41a1dbc0490a61)) (q (w 0x8541124107856e 0xee62a987ba844b 0x1eea1e0c2691301 0x23d2028c3b900a2) (w 0xc3c01b43c394d2 0x37c1c385fe878f 0xf3601b87b48797 0x1b8c2a884e90796)))) (q (q (q (w 0x1e2c1dc845300a2 0xc397830f0d8a 0x1ea2028c7b90f76 0x1ee4028830f01c6) (w 0x25ca028c0030e5e 0x239c3d443b983da 0x1cbc18780510797 0xf2a028c7b90006)) (q (w 0xc39783cb862a 0x1443af80010d8a 0x11ac50440518f72 0xe1c235890c879f) (w 0xc3c29b80930f16 0xf4602880010ebe 0x14dc04984eb0f15 0x13cc1e8838b03ba))) (q (q (w 0x43af8051061e 0x744138815a80a3 0xd24105836f0ab6 0xf32065c30f0196) (w 0x43af830f00a2 0xd6c55d82ac80a3 0x1441e586c482b7 0xd6c55d812080a3)) (q (w 0x17743f383a08243 0x88405041d1901a 0x9c60fb858c8417 0xc39780510f71) (w 0xd6e15b842280a3 0x6121c5c7f510b1 0x23240fc807902da 0x2164387867a80f3))))) (q (q (q (q (w 0x61616787f282db 0x73a1d0c4e90645 0x2821e5c0490502 0x2c1d340a1856e) (w 0xd0a1d3c0150026 0x6ec02843cd8a06 0xf4621780508377 0x1421f4c43d00a1)) (q (w 0x6e402843f188f2 0x6d60da80508373 0x1421f9c40300a1 0x11dc02843fd88ea) (w 0x101e20380508807 0x142202c40500a1 0x10b4028440d8876 0x10762188050882b))) (q (q (w 0x1420e0c1c100a1 0x11bc02844218926 0x10a62388050884f 0x1420d7c1af00a1) (w 0x70c02841a98352 0x6fe0df80508387 0x142216c49d00a1 0x125c028442f892a)) (q (w 0x10e624c80508863 0x1202028c49b00a1 0x1224204443b8912 0x10f624484428813) (w 0x11fa221c48908f9 0x12240e244498912 0x11062448440838b 0x5aa083c435020d)))) (q (q (q (w 0x79c0e6416b89ea 0x79e2798256839b 0xe9a020c28b0081 0x95e2a983fd084e) (w 0x16642a884e913d5 0xf9c229848b0c7a 0x95e12b855307d6 0x1b02145c0931201)) (q (w 0xabc2d543a78002 0xe9e1d3875887cf 0x14e21f5c3e90a71 0x10ba21ac30f07a2) (w 0xe9a217c4310176 0xc394830f062a 0x117c01d89ec874f 0x1e5a12bc2570f42))) (q (q (w 0xe9c12b853907a2 0xd56108835484af 0x14212bc2570f39 0x1c421d3c4070386) (w 0x115e35984558002 0x102c00083130d95 0xc942f580a488b3 0x11643588337014b)) (q (w 0x1adc101827f049e 0x3dc07786510012 0xb5a13fc0f30002 0x114400a422d845a) (w 0x20411681db0a56 0x5661398159010a 0xcdc052c24f0149 0xa0c0b08158845b))))))) (q (q (q (q (q (q (w 0x2435b86b1045a 0x46c36641598002 0xb6c101815882c3 0x3bc07980010ca2) (w 0x5a0acc27f01ee 0x3ec2ab424f84be 0x12443eb88c881f7 0x564157840b0486)) (q (w 0x1adc13f80fb0d9a 0x3dc07786510012 0x1b2a07dc0f30002 0x4120acc00100d6) (w 0x5d406182c10566 0x95c19b81f91192 0xa5c0ed82210612 0x8b406a83370cfe))) (q (q (w 0x13a416d8203066e 0x2435b81590d62 0x407b80ef0ca2 0x19440b080fb01e6) (w 0x115c07780f70002 0x46c31b40c381e6 0x1d9206ac0ef01ee 0x3bc07b863700d6)) (q (w 0x2e412740fb8186 0x240c0b380b9812e 0x25c0a8801507ba 0x128400482030bce) (w 0x41625082db13ce 0xf641cc83810ec9 0x13cc3b089e3020a 0x18dc10180d50ece)))) (q (q (q (w 0x1d7427480ef01ee 0xa1405c828281ab 0x113c29840b982ba 0x18dc16d89e6820b) (w 0xa5c3ae80ef01ee 0x56607780f70c6e 0x22f20b0c2410ecd 0x97c13e8099009a)) (q (w 0x80c0d481b9002e 0x57407780f70c6e 0x2e420c8160809b 0x18dc101804d01a6) (w 0x56406a80ef01ee 0x2e6201875a809b 0x25e04b815102cd 0x57600a83d70871))) (q (q (w 0x542f38085012d 0x56405c815d0012 0x3bc07b8637009a 0x35408d87670482) (w 0x3bc07b863701a6 0x3cc22b80c301f6 0x2162e282ba809b 0x15ba03bc25700ed)) (q (w 0x95c045409784ae 0x2e612b85928117 0x20ca061c2570ad9 0x95c50740d584ae) (w 0x46e12b8a9481f7 0x35a01fc257007d 0x95c05140d784ae 0x2a612b80a88147))))) (q (q (q (q (w 0x47a03ec25700f9 0x95c00e411f84ae 0x3612b800c803b 0x1d6a03cc25700f1) (w 0xb1c154415987fa 0x942a9415d876a 0xfa417641618db2 0x6a64bc877682eb)) (q (w 0xe2c04241b98576 0x7ac15e81b883b7 0xb441e8824683d7 0x20e4031869e8407) (w 0x18e02482110496 0x5a116c08d0ab9 0x154a121c1af0386 0xf142854247884e))) (q (q (w 0xd2c04c895e849f 0xfe40a040998492 0x87c02d836e84af 0x12f20d7c1af0386) (w 0xd60248339006a 0x14212fc2170671 0x664399427387ea 0x10c41ea805084ff)) (q (w 0x80c16882ac8553 0xb061e884228407 0xb1e01b815d063d 0x7d204dc9430135) (w 0xc441aa41f581b6 0xc2642f84a885af 0x1e5218fc3610f9d 0x1240724355858a)))) (q (q (q (w 0x102c30640e58502 0x14da1c0c8530606 0x13cc3a4438b8126 0x196c46243d783e2) (w 0x1ec1d2860c87bb 0x12da1d2c74112ce 0x8a405044238092 0x6c40de40a1852e)) (q (w 0xb84046834f06a2 0x101c02840eb81d6 0x7d400e41b1837e 0x21f400b401d8fea) (w 0x201c3c841bd837e 0x4e406a41bf9076 0xa242ac413d827a 0xb8601c813483eb))) (q (q (w 0x1d52203c4530861 0xe42228c42707fa 0xc7422b445985a2 0x116e38d835d0746) (w 0x118e38d831d06b9 0x1c6c1768a370e19 0x119638e84630dda 0x1c745198715087e)) (q (w 0xb1a234c71b0d66 0x1acc231831b062a 0x11a438c85370e36 0x11a438c82810e36) (w 0xfa414c42c78e36 0x118e38d86b3058e 0xfa423184650e31 0xb1e359871b058e)))))) (q (q (q (q (q (w 0x1c6c16383af1301 0x115622a82c78d66 0xa6438981790e19 0x1c5422d86ed058e) (w 0x5e638d845508b2 0x1c6c0bc83d10e2d 0xc1e3870c82f3 0x29c222ac9810e36)) (q (w 0x115a22dc46101be 0x1156163810f08aa 0x1c3222bc001058d 0x115438e81791486) (w 0x34c5114463858e 0x1f845198ab30e32 0x115438e83b10c16 0xb1c02c817907f2))) (q (q (w 0x1c4438d8463061e 0xdc060446588ae 0x118c18784650752 0x30622b87110e36) (w 0x1c4406081ef0dd9 0x1c72060c71b08ae 0x1c640bc84551466 0x38c38d40c18182)) (q (w 0x118e38b80c10e2a 0x1c5c4c483d70e31 0xc6418786ed0e1a 0x1c44060871508c6) (w 0x5e4163871b08ae 0x6c2060c4550e3a 0x4cc0504179881a 0x1600282fc8143)))) (q (q (q (w 0x6c6024850f0979 0x172c11d833d01ad 0x35e2f085fb0152 0xb1e20681c10269) (w 0x249417c82dd095d 0x5621ebc2330616 0xd341bd4159884e 0xb3222ac37106ea)) (q (w 0xc5c22a801f0696 0xc5e22f8a9c859b 0x11562a687f712e9 0xcb222bc1991489) (w 0x2ec170432d869e 0x2ee1de83d30776 0x137c00085670a75 0xeee233845685c3))) (q (q (w 0x10b21dec3910e4d 0x14a422981bd07ea 0x16641a7854d118a 0x17cc2fb874f0fea) (w 0x1bbc56589751192 0xcd408783bd0ace 0x1cc427985390e72 0xf4c456872287a7)) (q (w 0x154c213872a87a7 0x2af4462442d956e 0xef4216855109d2 0x1c8c5658723066a) (w 0x1cdc29c831b0ace 0xf4e3b9810f07a6 0x10b621b80010d69 0x25222bc0010e45))))) (q (q (q (q (w 0x8f204ac0490502 0x254110839f0352 0x256143805901ca 0xe7c1c183cb001d) (w 0x19742df87770762 0x16411983f9012a 0x19742df818c812b 0x254398805907f2)) (q (w 0x6a627988c4831b 0xfe40d480210e6d 0x860c680950e62 0x8437783a308ad) (w 0xe240a585528043 0x28cc22d87370daa 0x16415e80958182 0x8422b83a30dde))) (q (q (w 0x190c2be88e48297 0x213439b83f91436 0x7bc37782bd0182 0x52c39884570042) (w 0x1c40158006831b 0x2042838409017e 0x253402d834d00be 0x43c158826b06e6)) (q (w 0x1bbc15e80c10752 0xabc0a5873103de 0x115c0c686d50042 0x10cc39640078ab2) (w 0x1cb2003c0070e4e 0x1caa003c00707a2 0x43c29a82890136 0x14421783d50ab2)))) (q (q (q (w 0x157402d80070386 0x252010c4570e5a 0xa6202dc0590772 0x217c02d405f800e) (w 0x1cc41c383b10c16 0xc64377805900be 0xef401083f90a72 0x1cb2003c457000e)) (q (w 0x1c35a83d3086e 0x1c35a831b006e 0x16e14c83d28043 0x1cb202fca9b02b9) (w 0x84391805b085a 0x1e39c80070d6a 0x1b7a010c3d10a69 0x55202dc7a307e2))) (q (q (w 0x58a02dc05b07fa 0x1eca038c2ff04ee 0xc3c12c8095886a 0x4640e384428137) (w 0x259c03880f7017f 0x60c205809b0876 0xc3c1b88375043e 0xbfc10a80be80e3)) (q (w 0x102c0dd896702be 0x10ec21085388137 0x1c618780710136 0x1ac204dc19b0d71) (w 0xe8422a40bf8002 0x43614119866e 0x55600086c68297 0x4ac0afc22f05fd))))))))) (q (q (q (q (q (q (q (q (w 0x60e186874110a6 0xa620c6c25f0181 0x10a402d41ef8406 0x2e42dd81a48407) (w 0x14a4146851e8173 0x97e1fd8552834b 0xb0c35880d70acd 0x13cc2a68a450cf6)) (q (w 0xbaa135c67f0d76 0x47a143c6b90586 0x1f7419e85f30cea 0x1b5c11a833b14fa) (w 0x19fc35d82e101ce 0x10cc36142358332 0xa1c3584235846a 0x1a4211ac6b9046a))) (q (q (w 0x119c11a86bf0076 0x2124060403b8d72 0xa1e20580c0846b 0xa3610c80fd11a9) (w 0x12f410bc2170181 0xa2157c4e909f2 0x14a170c42707fa 0xb842a940538422)) (q (w 0xbae42680c085c3 0x9fe33285fb04fd 0xe262a98ab70891 0x12c0e2855906ad) (w 0xdbc1ba8a0d02fe 0xb8410a82790ca2 0x102c29b84010aa2 0x2b404c417f861e)))) (q (q (q (w 0x1574205817f04b2 0xa3c12f83891302 0x1b3c065830f05c2 0x26618785370502) (w 0xb7a065c2db14f5 0xb642a98ab712a2 0x7161cd82fe82ff 0x15442a984270831)) (q (w 0x97e13e80c084b3 0xfba130c2610181 0x9f6028843107aa 0x3020d0c52d0341) (w 0x2b3c17e425b84b6 0x302147c2dd01da 0x82406042d385a6 0x85610a80c08413))) (q (q (w 0x3021abc5050181 0xa0c0604285850a 0x99613482648507 0x30210ec2690439) (w 0x98c06042cf859e 0x20e04180c084c7 0x30213ac2750181 0x9ec060427984f2)) (q (w 0xe86134850e84f7 0x30213bc2770181 0x204060407f80fe 0xe8e42880c08103) (w 0x3021d4c8810181 0x87c06043bd9262 0xf2e13489d4843f 0x3021e9ca010181))))) (q (q (q (q (w 0x49406042498492 0xf5639280c0824b 0x3021f7c8af0181 0x75406043f195a2) (w 0x2600480c083ab 0x302204c4e10181 0x1b4060440b8a32 0x8e01180c080db)) (q (w 0x37220cc77f0181 0x9a43f740dd84d2 0x83610680c08843 0x3020c2c1850181) (w 0x89406043038606 0xe061c080c0844b 0x3021c2c3850181 0x6bc06040eb81d6))) (q (q (w 0x6c613481b0835f 0x302098c2690261 0x964060407180e2 0x11240b281308183) (w 0x5962a98ab70aa2 0x96618a81570ded 0x9a629c83e902ad 0xbfc16e82150c19)) (q (w 0x1da2216c28705f2 0x25612c8269012a 0x966366863b08b9 0x25418781af0491) (w 0x5560aa8760835f 0xa76151829d04bd 0x156c14f82a504bd 0x4060429d853a)))) (q (q (q (w 0x43ae40c185c2 0x14e41e883e90d86 0xf44361429f835e 0x2682152c3150547) (w 0x1afc47a86490cba 0xa9427982c30722 0x2540ee821702aa 0xc4c35881af0d72)) (q (w 0xa9614f83150d9a 0x9ac488818704e5 0x248c02686af08d6 0x13cc16188c90e9e) (w 0xc4c35881af0d72 0xc54366829f062a 0x1b1a152c2a5053e 0xa7c18a82a50532))) (q (q (w 0xa8e14f83150546 0xa961c383090b89 0x25720fac1f50499 0x1934160859b073e) (w 0x77431b88f50822 0x1341d482fd0046 0x15c40284023835e 0x224c09d83f50b42)) (q (w 0x8c36c846b01be 0x1d7401083d103ea 0x1d5c0aa805909e6 0xc5404a845903de) (w 0x414f83130de6 0xa8c0008767035e 0xa7c18a80c1035e 0xb0c0134021835e)))))) (q (q (q (q (q (w 0x4c00580468047 0x9e0cf87668027 0x287204ac4d911a9 0x117c00780c18706) (w 0x2543ab805907f2 0x67c1758766833f 0x18dc29683130de6 0x26c1d482fd05ba)) (q (w 0x24c3ab419f8042 0x9436c81af92fa 0x25b43ae41f58aa6 0x9436c897d0eae) (w 0x7d60fa80258aa6 0xadc1a9424d8de6 0x28cc3ab875d0126 0x67c0aa824d0ece))) (q (q (w 0x66c17e852d05fe 0x8404d841f0752 0x28cc4b68756833f 0x28cc3ab875d0126) (w 0x67c0cd821702aa 0x7d404d424d8042 0x66c10b81550042 0x1bcc0cf824d0ece)) (q (w 0xc541c0419f883e 0x4ec1ee41f582ae 0x114c27483c90586 0x14e42a98551087e) (w 0xc5442983030cbe 0xd92126c3a90042 0x664288829f94c6 0xfec3578559105e)))) (q (q (q (w 0x154c2a884e90586 0x4010824d0d9a 0x66413541f583ea 0x1afc18086c2849b) (w 0x840fa80011466 0x28cc0fe83c884d7 0xc5442983030547 0x841d481f504d6)) (q (w 0xc54429841a83eb 0x7d4135c41f0d62 0x1aba0fac19f0002 0x9aa01dc6cd0076) (w 0x462135c19f0002 0x8400086cd08be 0x248c3a7826b033e 0x7d40aa821705d6))) (q (q (w 0x8cc41f815a8233 0x67e08c831504d6 0xea442983030c1d 0x7d408c8315033e) (w 0x67e151865e8233 0x15440d9827906e9 0x71c010819f0712 0x288c17c82dd0c1e)) (q (w 0xea418782ff042a 0xb24216419f8232 0xe242a8827903eb 0x8541d481c70042) (w 0xc3c17c82dd05fe 0xc3c0fa426b8232 0x69c0b441f58232 0xbfc0fa8277043e))))) (q (q (q (q (w 0x4641358071061e 0xf24071861680e3 0x84038861112fa 0x67c3288a230c1e) (w 0xb741d483d70bde 0xc3c17f821505f2 0xa1c32f40718232 0x1b8208cc07101da)) (q (w 0x274431c87890d22 0x9543c6419f88be 0x1b1c176843f00aa 0x1560cc845f0002) (w 0x239c176843f033d 0x229c35841f5862a 0x8c0fa824d0d7e 0x66422f80011466))) (q (q (w 0x239c41f819e83eb 0x7d402a803b062a 0x840008071009a 0x239c370403b8a82) (w 0x4357831500ab 0xee038804d0076 0xd8435882c3053d 0x13a42ac882f0a22)) (q (w 0x1abc36685510332 0x4038804d02ae 0x11220cfc03b0042 0xa1c55b8553038e) (w 0x3b407a83150042 0xc5407a811900e2 0x1c4026803b033e 0x14c402580248077)))) (q (q (q (w 0x112c175876105e6 0x11242ac83610de6 0x1da4038804d156e 0xec010809b0aa6) (w 0x940d78536804b 0x1d8436c83610de6 0x26c038804d05d6 0x26c013803b0042)) (q (w 0x1c4010804d0076 0x92403d86ea804b 0x844be88df030e 0xc3c143807101a6) (w 0x23b4317857d004a 0x1b42013c07101a6 0x840138425104a 0x1f92013c025061e))) (q (q (w 0x154201dc5590512 0xc1412c404b8202 0x924063803b0096 0x34c01080270f2a) (w 0x14dc087828700e2 0x9e012830f01c6 0x12e0128125063d 0xc3c29c838b0879)) (q (w 0x1360128021021e 0x114c22f855304b1 0x40402580268203 0xc3c143810f0a6e) (w 0x1340108071004a 0x38c26c87aa804f 0xb141c487c28097 0xec3c6895502a6))))))) (q (q (q (q (q (q (w 0x31c025843d0502 0xa1c03880210492 0xc3c29b8539021e 0x96201dc027004a) (w 0x1bac17584d906aa 0x9c01d807b0f8a 0xa1c03880210a6e 0x9e0878025061e)) (q (w 0x85436380ed0c1d 0xa1c038816f07a6 0xee0138025061e 0x3d409382490c19) (w 0x14e403882dd050e 0xee012830f0076 0xc3c01d80370d8d 0x1b0a01dc027004a))) (q (q (w 0x1b3451986bf01c6 0x9c01d80210132 0xe6a010c025061e 0x9418782870492) (w 0x14e2013c0710042 0x941878027024e 0x12f2010c0710042 0x154a012c21706ae)) (q (w 0x54009402782b2 0x5600086be8027 0x16a01dc0010d99 0x13f454e404b884e) (w 0x16e27980a6809b 0x24078893300d9 0x1c615f81ac80db 0xc6435780010db1)))) (q (q (q (w 0xbaa03dc35d063a 0x1b8204cc1ef03d6 0x1ec15680a79312 0x26452186e8818f) (w 0xe7c03d86d10dba 0xc3c00380c7014e 0x1ec0f780010db2 0xc0437040998d5e)) (q (w 0xc3c00387850dba 0x1b9435780010db2 0x26603d86d10132 0x1ec3688a370dd1) (w 0x15040258552814f 0x31e15581bc8097 0x12c05382990dc9 0x26418a800707d2))) (q (q (w 0x29c0ae86e481db 0x26418a800700f6 0x26403d815c81e3 0x231409f865a8203) (w 0x1b941da86dd103a 0xb0c07680f10202 0xc54003807b0da2 0x26604c831b0db2)) (q (w 0x29c37240ed806e 0x5d2053c54101da 0x3b605380071466 0x842e2885f0771) (w 0x1ec36880a7000e 0x3b435780590d12 0x26429b80930dba 0x29c0038021057a))))) (q (q (q (q (w 0x1c2053c07b0da2 0x1b92038c45f07f2 0x29e04c80a7006e 0x173415e82bb0d5d) (w 0x24c36e89730c9e 0x1b9401081ed0a6e 0x1ec3688099006e 0x3b40b2817481db)) (q (w 0x1ba437580990042 0x15435740a7814e 0x1c04986dd0f0a 0xdc3728537014e) (w 0x15604c807b0da2 0x1ee07a80610269 0x1a405081070355 0x15437340998266))) (q (q (w 0x29e1ed83a080ab 0x1e52076c2db1061 0x1ecc21a89a701c6 0xeaa078c02109f2) (w 0xc7c38582bd0352 0x23143ca41018042 0x166408087c5107e 0xaf427c81cb0cee)) (q (w 0x406010831f0e16 0x4c43a084b30389 0x1f4429b85510712 0x54c18780210202) (w 0x11340c0812c8203 0x874019802d02c6 0x8141d282e303a6 0x259c14881b301e6)))) (q (q (q (w 0xc7c0ba810100aa 0x1e52016c30f0042 0x28941fc80338126 0x114c09d80848203) (w 0x1f4400d85530f2a 0x7b415e85370202 0xc3c1d287c50042 0x1f3c18f870b00aa)) (q (w 0x114c0708794810b 0x38606985530036 0x1f42019c09d0065 0x13d429b803301c2) (w 0x8418f870b03da 0xce04287cf061e 0x1f3c01983c70f89 0x27618780f08067))) (q (q (w 0x1f4429b81fb05fd 0x1e5204ec30f013a 0x7b427a801b0402 0x214019809d0f8a) (w 0x1f3c010831f0e16 0x6c0ab87688037 0x29a41dc401b821e 0xc3c29c82d10f2a)) (q (w 0xaf40f680010ed2 0x1f3c010831f0e16 0xf1c3b4401b8036 0x43c00d87c502ae) (w 0xc54090401b8f9e 0xce3e7801b0d9e 0xc543ca812904d1 0x6c367802d0336)))))) (q (q (q (q (q (w 0x8401987c503da 0x7f418f870b0f9e 0x6e3e7801b0d9e 0xcca016c3fd0709) (w 0xea4491814d04ea 0x6ec02a403385b2 0xb1c32c812e810b 0x39c1f2409d881a)) (q (w 0xfe411b40e188d6 0x152080c45f01e3 0x6c02b41198012 0x47c19e807c8037) (w 0x17d433a823b0536 0x1f60da805480af 0x1c1c01084f90689 0x40ba86b0823f))) (q (q (w 0x2fc37941218e0e 0x49613f801a817f 0x13a427c85510e11 0x4be18780be824f) (w 0x231209dc4350dfd 0x38c37c88f907ce 0x18fc09d845f0dfe 0x151433b86790b32)) (q (w 0x1bf2071c021024e 0x100437e413b884e 0x154c09d813f82ca 0x6c0718709156e) (w 0x2adc09f40e38042 0x1bcc00d81210042 0x7f437c413f81c6 0x153433b8599023e)))) (q (q (q (w 0x1ac409f870908be 0x38c37980010242 0x4ba071c021024e 0x1c1c071c0e3062a) (w 0x486116801a823f 0x6a093c55b0035 0xe5c177412f8aba 0x2a09fc52d096a)) (q (w 0x80a0a6c4290806 0x1c39a415782a6 0x762ec801c82b3 0x30c22f85bb0345) (w 0x15344f784bf10b2 0x5c432d84f9104e 0x742f9835f06ce 0x30e15f867f0d76))) (q (q (w 0x79427288cb04b9 0x2a9404f826f04da 0xd9c32d84f90112 0x175415f801d0be6) (w 0x19fc06d83210b9e 0x19ec2f080e90d76 0x10404b40898186 0x5c432d84f90112)) (q (w 0x742f9835f06ce 0x19fc06d8321057e 0x19ec2f080e90d76 0xc1a00ec6cd0186) (w 0x1d5a020c42707fa 0x43794089802a 0xc9c128813c812f 0x13bc255409f864a))))) (q (q (q (q (w 0x6f420e80648187 0x1b40a6864080cb 0x15400481b501d6 0x26352877d01ae) (w 0x1512036c1b500d9 0x129456680090cf6 0x1d9400d81770a82 0x1e4054867a8013)) (q (w 0x2203cc3370a8a 0x403c874f03a2 0x1df42528765159a 0xdc2004c5410d4a) (w 0xec3b340a9861a 0x3a6158801a81b7 0xe8c16782a104bd 0xf5c0158031027b))) (q (q (w 0x55c02a402b842a 0x53623980548063 0xbec1c180d31565 0xacc06a41578976) (w 0x5a402a40d58236 0x102418182b48237 0x85c052828282bb 0xc3441e8765066e)) (q (w 0x29610b803502ba 0x248c14182630255 0x2943a74165842e 0x29610b803502ca) (w 0x41409582630665 0x23243a782d91246 0x13a41ab80c50f9a 0x20f402482c3014a)))) (q (q (q (w 0x85c0ae830d0eca 0x3160f18284814b 0x1544064c0c90f99 0x29441e81658586) (w 0x57418687650e9e 0xa0c057808c82d3 0x23613183ef04b6 0x114c235806d00a9)) (q (w 0x4ac491406d88be 0x23600d8169011a 0x1d9403684f308a9 0x1f040ae883d061a) (w 0x23d402e40af814a 0x19242bf823f03e6 0x8c055808b0b8e 0x244419e833b00ae))) (q (q (w 0x43c16180af09e6 0x1f0441e86a50efa 0x3ac02a81dd014a 0xc343b2801b0816) (w 0x15443e6806d02ba 0x41c3d7405d811a 0xcdc161832b0f22 0x23616180c88117)) (q (w 0x20f402e81650e9d 0x2940ae830d0eca 0x1d94046883c80bb 0x236052815d061a) (w 0x19dc2fd859911c5 0x20f4161854d0cf6 0x1b402e84e90eca 0x6c3e6808d0e9e)))))))) (q (q (q (q (q (q (q (w 0x154a036c15d061a 0xcc09582630322 0x17420c82d9044a 0x217c147403380da) (w 0x52402a89cd0be6 0x13a422782f70c82 0x2943e0805d0832 0x1d94019874f066e)) (q (w 0x1b4112815d061a 0x58c0458054811b 0x104c13d80d10246 0x1064095864105fa) (w 0xcc3a7883d00ba 0x8940ae830d0eca 0x1f8a045c08d00da 0x3cc02a89cd08c2))) (q (q (w 0xcdc04583a901a6 0xc343b280330e9e 0x4e4451408b82ba 0xfdc2b580d907da) (w 0x274c45f85210a52 0x17ac2d8885f0b32 0x6642f885f30bee 0xcdc16189cd08c2)) (q (w 0x20c14e8016811b 0x1541f083bd028a 0xad41798019011a 0x1df4045852f05e2) (w 0x13a405287c10d4a 0x6c02e8419088a 0xc343b2883d00da 0x91c019874f02ba)))) (q (q (q (w 0xce02e806d0832 0xae408885f306bd 0x1b6464876480bb 0x2ec04c839d005d) (w 0xc4441d823102fa 0xadc099812b00d2 0x2492017c7af0142 0xb3400d4069841e)) (q (w 0x22e2ac801a8107 0x562046c2610659 0x12e449240998006 0x2a5c06a40a18e0e) (w 0x23400d40a589f6 0x2ae2888126811b 0x2962768a530149 0x1f742bd837700ad))) (q (q (w 0x15e23580e70dae 0x14a057c31d07d5 0x84019405389ba 0x2ee024828c8067) (w 0x18a03dc31100f5 0x14bc00240638622 0x3261b081ee800b 0x492068c43306b5)) (q (w 0xd2400d40d5857e 0x3ae1a5801a81cf 0x6a083c34d0035 0xd3c00d412386a2) (w 0x4960a380548037 0x152095c14300a9 0x3bc02a40f381e6 0x4ce0db805481df))))) (q (q (q (q (w 0x15207bc0f700a9 0x69c02a40818102 0x50e21480548273 0x1520a2c40300a9) (w 0x58c02a414782ce 0x3e60a980f880ab 0x1d5a0a4c1530891 0xb740f041538786)) (q (w 0x25431b415d85f2 0xbf4065852d05ba 0x3dc0778636812b 0x576189815c82c7) (w 0x6e43ab82450eb9 0x8437983cb0136 0x73c1cf80c90022 0x8421082810092))) (q (q (w 0x1d720b2c15d03ba 0x13d41e187570602 0x77404d81730ec2 0x840ae86f30796) (w 0xe2c3ab416782ca 0x8643b084f50786 0x59c17882db0c6e 0x57437983cb02ca)) (q (w 0x57604d802103ba 0xf0c3ab80d10eb9 0x26c3b080dd09ea 0x34601086f30796) (w 0x148c1d083f9004d 0x8f411080e50a22 0x184c2df85cd0cba 0xf6c02c839f075a)))) (q (q (q (w 0x1d5c15684e90706 0x254140813f001e 0xb6c1e5863701a2 0xbf4379852f05ba) (w 0x26c010815d1256 0x3e40b083a0804f 0xe441d983530022 0x12414080210336)) (q (w 0x3c01c83db0732 0x3e01382810846 0xf0c3ab82b70eb9 0x26c01083cb09ea) (w 0x47414b820a8023 0xc5c0c985c502c6 0xf043b3403989ea 0x9c04d80210072))) (q (q (w 0x24c22c80110ec2 0x37427a83c30eae 0x1bcc1e5800f0ec2 0x3e1b0809b0042) (w 0x1bcc04983cb02a5 0x8427a83610a6e 0x3c17a81dd0136 0xdc3b04011804e)) (q (w 0x9c00782f50022 0x3c0018722801f 0x144419a8126801f 0x14c4067832e8023) (w 0x7c445a848e804f 0xe60408146806f 0x4d4096841d0219 0x41c0758016812b)))))) (q (q (q (q (q (w 0x33e04283748137 0x49a068c38714d5 0xe8421140dd81d2 0x3ae19b875081cb) (w 0x55207cc12b065d 0x843e0410d81e6 0x3e609180f88257 0xb74307820f05fd)) (q (w 0x4363831105b6 0x1f0a091c359021a 0xfe411188c5103a 0x7f42fb878d0b32) (w 0x1f0418a83eb06be 0xcdc09187030572 0x416c86c70e96 0x43416541238256))) (q (q (w 0x5543e0812306b2 0x17ec0bd410d86b2 0xafc3e181cb0cf6 0xcdc0bf874e8247) (w 0x10fc3c6832b066a 0xc541f5812305da 0x4ac3e082bf021a 0xb7a086c35902aa)) (q (w 0x842a88ab70262 0x4ae21a87aa8247 0xb7417c898b01dd 0x48c3e184f9061e) (w 0x1d8404186c70042 0x262c07b4131821a 0x4c4363860f00d2 0x4343b0808300d6)))) (q (q (q (w 0x8409187c309f2 0x117c078802080d3 0x1ac049878c80d7 0x1a4381830f0a6e) (w 0x4343b081230f86 0x1a608687610256 0x1f02035c1c30b45 0x4cc1b9406980d2)) (q (w 0x23407c821f002e 0x70404e408385b2 0x1be05a806e811b 0x1cc2049c09b025d) (w 0x1542034c0690006 0xcd4093851109b6 0x1f742cc85f512ea 0x10c204ec2c30bba))) (q (q (w 0xe9c04940b587d2 0x50c0a2800a81ef 0x1bfc33184310bde 0x1a1403c86f10232) (w 0x1a451b84f30dea 0x3c1f4807d021e 0x1f420385768017 0x2c03484fd07d2)) (q (w 0x2c51b87068017 0xa54051400b80d2 0x47411f852102e2 0x17cc2e2865b06ce) (w 0x7b427e811100ba 0x1d9438380a38572 0x2c0ac803302ea 0x1d92005c10f00d2))))) (q (q (q (q (w 0xe1c01b40f9801e 0x4360258792806f 0xc42aa80b50f99 0x564086803709d2) (w 0x10c201bc07d0066 0xdc03440b58062 0xdc20680b4806f 0x1c2201bc00b00fa)) (q (w 0xde00580370096 0x244327816b0ed5 0x12c3e640918062 0x10c2025c15902ea) (w 0x244206803100fa 0x2c01b80690096 0xc651b81588017 0x406d86cb0042))) (q (q (w 0x12e034803781f2 0x12c048c00105c1 0x1b32025c00b01f2 0x405140b585c2) (w 0xec07c804b00d2 0xee00580f90122 0x2e01d800b017d 0x22c21880c7025d)) (q (w 0x10445588f48077 0x1ec43d784590f12 0x1a3c2ee87e703e2 0x2c0ac806903e2) (w 0x12e0f8868e8083 0x10603480310081 0x26ca018c03100d1 0x12e02585dd0fce)))) (q (q (q (w 0xec1fe8427071d 0x56420e804b0f26 0x5c084837e8097 0x1074045812f0556) (w 0x2c034804b02f2 0x188200bc0410062 0x192411c81c90772 0x19d42e2865b0baa)) (q (w 0x1340cb81890cf6 0x7b4235802310de 0xcc018c4fd0572 0x5c07c800b00d2) (w 0x148c0de82728083 0x22c09785110556 0x192432e87af083a 0xea025c4f50772))) (q (q (w 0x1e44206803b88a2 0xcc3e682b90096 0x5c0ba806901f2 0xc401b40178082) (w 0x5c00080b505c2 0x5e07c800b00d2 0x19ea008c0110a41 0x1bd4335885901ae)) (q (w 0x38c00380690d0a 0x154c016813a8063 0x1bcc00580310e12 0x2e00b8707002e) (w 0x13f40718271000d 0x1a400580170e0e 0xb41e08708805b 0x1eba005c00b002e))))))) (q (q (q (q (q (w 0x243e64017815e 0xc600b814a805b 0xcc3e6800902b1 0x26034800b015e) (w 0x10bc0a181450051 0x1e402b874f0242 0x1b2c1e8867f0d76 0x56400080b509e6)) (q (w 0xc400086cb0042 0x2407c80690016 0xa6057802c8013 0xa40ac81750f5d) (w 0x1902014c0690016 0x1ec03282b5054e 0x107403e80f30063 0x34c0184037819a))) (q (q (w 0x18a41b188ed030e 0x21bc33d86750bf6 0x33420e803708d6 0x682018c335057e) (w 0x2ac23640378cc6 0x198c05782bf0062 0xc620e803709fa 0xc4017c02f0f21)) (q (w 0x1f3401681591086 0x2c05780f900d2 0x1b2a014c0090052 0x7400086b506c2) (w 0x400580090052 0x5c170400981f2 0x107401d40178002 0x417080af002e)))) (q (q (q (w 0x26005800901f2 0x2e01080330d95 0x20a00bc41501ed 0x114c068401d81ce) (w 0x93c142402989e6 0xe407782f502a2 0x20406780290236 0x1a4083809b043e)) (q (w 0x4bc004801d010a 0x26401087cd0f22 0x26401087af002e 0x5c3d740298012) (w 0x1b0c1e18788805b 0xb4415e84f503da 0x38c0ba84350a72 0x1bc04a4031861e))) (q (q (w 0x2341b88421011e 0x3cc18682ff019e 0xaf411f4037810a 0x7b43c88059054a) (w 0xb403487cd09fa 0xc438380370d96 0xa400480690132 0x7c427980e08053)) (q (w 0x5b2016c15900d2 0xc60ac802d0cd6 0x2401bc8e90f61 0x1e144b840398d9a) (w 0xc438480690072 0x1e22018c1590052 0x18ec05a4039879e 0x14e429b82d10072))))) (q (q (q (w 0x841878175086a 0xa400480690062 0xb601687068063 0x1da01cc0e70151) (w 0xcfc05c856901b2 0x27c0e6834101f6 0x27f406184b1071a 0x16d42ea864900ea)) (q (w 0x19bc33d86750bd6 0x70401c874f0a96 0x2c36581ed09fa 0x1df4004835900d2) (w 0x1e4201cc46b0d4a 0x18a43d788ed002e 0x37c235854b0cea 0xe40048069159a))) (w 0xc438387cd005a 0xc2c04c40178052 0x5c004809b00d6 0x17825e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,532505),(1,53),(2,1031440325292490898),(3,16711581748),(4,15302393952),(5,12147064856),(6,8782464117575845374360839639957508),(7,16711680064),(8,202317387784240),(9,119860458881089),(10,109961363914817),(11,16913301600),(13,12819325103),(14,869297544566767644),(15,106114550341785),(16,16711589932),(17,4612140932571649613856),(18,9335083949869669720108),(19,1017931176282120370),(21,7121280981499722637356),(23,9150611980792123039816),(25,12147957804),(26,129757741351053),(27,1135044008248287356),(30,8560320684479412084900),(31,2804112281281264459785),(33,16980574236),(34,39035750039568),(35,729666712316706881),(36,1876195),(40,118761215754336),(41,8449626711988192583849),(42,720660612707876892),(43,562985691106222086),(45,8389435428),(46,4612140917728041345065),(47,16711983257),(49,1031423831812915353),(51,102262970523693),(52,1867876),(54,9150449820415117713456),(56,563003284634738733),(61,7969808684294551576709),(63,79724056453164),(64,79724055724060),(66,106113677393948),(67,139104865845276),(68,109964048924744),(69,238),(73,1581200),(75,105564390883353),(76,180),(77,12953575568),(78,169891525566505),(80,9150454354803755728936),(82,63144820480372211274722460207109242886),(83,138554371514413),(93,125907571744901),(96,887259709496172552),(98,71333486316264248367480876),(100,136904567070816),(101,125906229420180),(103,869295894964207644),(106,1661881593176104989),(109,138551351246972),(110,1556655),(113,136901345738792),(114,9298203974170936901677),(115,12953575611),(116,1958063),(117,1135009369000779839),(118,125908175724707),(119,99515802738716),(120,4612122918173677035561),(121,99516071190556),(124,1572928),(126,15638241481),(128,563003284634574889),(129,1261061224058265608),(130,124259512238235),(131,12953575583),(133,86871620378770),(136,1878069770868596777),(137,9335119975916029411356),(138,229254684188697),(141,990879888884989980),(142,1333121018059104294),(143,12148080680),(146,102814740275228),(148,3726679192189721223204),(151,190),(153,106113677795356),(156,106113677910044),(158,477901076893251419556918919212),(160,4612172460518827106333),(161,121510732496924),(162,121509792972828),(163,990879889287643164),(164,995415378107310109),(165,14362542145),(166,139103053766684),(167,106115020169379),(171,56496895906931820876679616801593598049),(172,1474612),(173,9187509982985536733337),(175,9150616486041823117458),(187,16644243521),(188,110511187435616),(189,1441205211434975261),(193,1117018614622757017),(194,869299193835233324),(197,14631403698),(198,1062975419631181868),(210,202317387923503),(216,9298190449627622572077),(223,14563876936),(224,106113677860960),(225,106113677795424),(231,1044959371652825253),(234,1031427131152957484),(235,139102852169908),(236,129757741392036),(237,309517653511915493798610968601),(239,108312768168068),(243,235303877779548),(244,3726679192189721288733),(252,563009331210444826),(254,136902688022681),(260,99517145063468),(262,1139536613296480300),(265,8560320675682312167557),(267,125906229436460),(269,139103792046285),(271,106114751643692),(275,70126146975193350909665413),(276,11342766243),(277,11745435815),(279,1117018613817319570),(282,139103590645804),(283,563000536325267497),(288,68726725287956),(289,106114550341728),(290,1031442525658087586),(291,16980336736),(293,15638241449),(297,3579082721601907982368),(299,4612172460518357344285),(303,792727003912568876),(306,95668988559405),(318,972887481413402720),(320,16712016101),(321,1062942981554798636),(324,16040927431),(325,136902688121013),(340,118761014427744),(343,8449626707039047622765),(346,136351590015108),(347,14430052551),(359,106114751733804),(361,106114751537196),(363,1031423831812808851),(371,125907236102308),(372,815249400431583365),(373,16980418604),(401,136905037226148),(404,1414224301640892475),(405,3578997148810740105245),(408,136351589933209),(412,129757741654180),(417,129757741686985),(419,13577258555143807836205),(427,139104127590444),(430,16711614633),(432,16711590057),(438,118211594494102),(444,2670663),(445,106114751733918),(446,109412279795844),(458,1441205211434950685),(464,138554371571757),(468,99516742271020),(471,139104932896921),(474,16711753881),(475,15369650354),(477,4612172460517820334109),(480,16980410413),(481,32644723700687040875364377),(484,900808995714924616),(486,139103590523081),(490,828761849185247276),(497,1139547061073256666),(504,13134874507483502387244),(505,114912724066400),(511,136342931832856),(514,114912723607648),(518,119310501748832),(523,99517815881786),(524,1139547061073166380),(526,119311441272928),(540,120960239009888),(544,1117012018962432097),(547,25502392417),(552,139104865722464),(554,4612172457769041379369),(577,1135028616763637789),(578,1116992224263053340),(691,1121498023382646808),(702,3547417),(716,3481969),(735,3449161),(742,3547433),(746,3547437),(757,3383611),(758,186930198388828),(765,3547457),(771,3252551),(788,3449173),(799,3514721),(800,136350314676356),(804,3449189),(822,292763115857412128),(847,8560320698774136848516),(928,125906430894243),(935,1523770),(938,16644784332),(951,14611406626778482212894),(955,12101501001654193168409),(1006,3449141),(1008,3416405),(1019,3121473),(1025,3514709),(1028,169331569106985),(1054,101716973527080),(1059,1121514518205628585),(1065,101167217713299),(1066,1121506820281933977),(1070,101167217844387),(1073,454916893577682985),(1075,4612172433578443177996),(1076,1441187619047579689),(1079,208915598639149),(1096,16980484301),(1099,1711436584656273453),(1101,102816686710932),(1104,136902688022697),(1113,4612100385331193708576),(1123,102816686710948),(1125,68723839295533),(1151,1031430429688086697),(1152,136904768495797),(1175,208915598770273),(1214,3726679192188110479385),(1221,68726724730905),(1228,186923486519321),(1229,3984933609221654970397),(1262,1333156202632519688),(1285,563009333559328788),(1286,124259512262803),(1305,68726255525961),(1309,101167217672339),(1322,1031430429688012948),(1350,1441205211434917905),(1353,112163609419925),(1369,1531292599292821524),(1371,2072781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2376026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xa6073824703ad 0x91c01084190aa1 0x2400b83c10052 0x5e22885528013) (w 0x1a004c009025d 0x2a3405240038006 0x20243ee85f50cea 0x1f34383877d0d4a)) (q (w 0x1a400480030eca 0xfc137402982b2 0x47411f85d50526 0x171433d818f07ee) (w 0x225c01183bb046e 0x13d422f811100ba 0x7f43c9402383da 0xafc431802301b6))) (q (q (w 0x2a016c0e30042 0xb43e682c30046 0x3e4016870701f2 0x8e03480090052) (w 0x8e011800101f1 0x1a40ac809d1011 0xf0400580f90046 0xa607c80010046)) (q (w 0xb62a881130aa5 0x1c0f483b50df1 0x1ac4034802d01c6 0x1c1c37980090046) (w 0x1e01480970052 0x4011c00b0131 0x103c1b6402981f2 0x215442983c8805b)))) (q (q (q (w 0x61c03980548063 0x7e44598867026e 0xcdc01887cd08be 0x7fc094889b0e9e) (w 0x2417f81dd041e 0x3cc03482bf09ea 0x2640038233107a 0x52a018c02901f2)) (q (w 0x28cc2b38015108e 0x401886cd0d96 0x3e40348009000e 0x99200ac09905ca) (w 0xa200dc3330036 0x19b200ac0150782 0x1a40ac81f70332 0xc600a80290012))) (q (q (w 0xc400388550661 0xd744cd87908073 0x1c18880150012 0xafc03484f50062) (w 0x5da01cc0390052 0xc400380391142 0x1afc06a8346800f 0x1a401c80070002)) (q (w 0x3e400a80290012 0xdd4099809a800f 0x4e41b8401586de 0xb541bd80298136) (w 0x1c08f830b002a 0x28cc01740318132 0x1f3400480690132 0x26408f83c106c2))))) (q (q (q (q (w 0x1f344c586ca805f 0xbc08f84f506c2 0xf0404c80690062 0xf0401b87cc805f) (w 0xa2c3e64031800e 0xde04c80070782 0xf043c983c30d99 0xaf403484f503da)) (q (w 0xc601b8031005e 0x1a401781ed00b5 0xa410f402f8062 0xad200ac01505a6) (w 0x8241ea88c70056 0x1c010811f0616 0x3fc0164029805e 0x37c0ca81170f5e))) (q (q (w 0xac08a85a08057 0x2c021897d0f22 0x8400480690eaa 0xa6014802f156e) (w 0x26c05680b30279 0xc2c0c2837501ce 0x1f32015c209059e 0xbc04c80290042)) (q (w 0x8e01780228053 0x34c1f8832900a9 0x19d42f586490482 0x204279892f0cde) (w 0xcd404d836906d6 0x4bc00e874f002a 0xbc0148099000e 0x2662003c0690012)))) (q (q (q (w 0x1a423381e71006 0x2401180070052 0x121451d80a0800f 0x26383830b10ba) (w 0x114303819d0edd 0x214c0af401586f2 0x44434401d800e 0x8e1c980068023)) (q (w 0x1a014c211000d 0x81c003402d897a 0xc610c8006805f 0x1a01bc4bb000d) (w 0x2954003403991fe 0xfe10980068077 0x1a020c3e3000d 0x75400340438e82))) (q (q (w 0x12e34f8006808b 0x1a026c22f000d 0xb9c00340558686 0x176140800680b7) (w 0x1a032c323000d 0x3f40034069848a 0x1be19c800680d7 0x1a039c21b000d)) (q (w 0x124003403d807a 0x1d60ec80068093 0x1a03bc24b000d 0xf34003407982b6) (w 0x206113800680fb 0x1a041c3af000d 0x634003406380c6 0x23e1758006811b)))))) (q (q (q (q (q (w 0x1a048c2d7000d 0xedc0034035806a 0x25e0d88006812b 0x1a002c005000d) (w 0x2ec003405f80be 0x27e0648006813b 0x1a050c235000d 0x14c00340a3855e)) (q (w 0x2960c1800680a7 0x1a054c217000d 0x83400340ab86ae 0x960128006815b) (w 0x1a057c0ed000d 0x55c00340b38196 0x1e0728006816b 0xa05cc0010ec9))) (q (q (w 0x22440c540bb8042 0x73c03740bf8aae 0x1be024806b056e 0x4b203ac02900e9) (w 0x184220837b0212 0x1ec04e80f50102 0x8a401b801f03be 0x18c04880290456)) (q (w 0x77c02d401f8092 0xec01482dd007e 0x1dc1858039029e 0xee05380368073) (w 0xf201fc37d039d 0x24411481df013a 0xa401b831100c6 0x9a02dc0770092)))) (q (q (q (w 0x1420881250036 0x6e07985310166 0xa0c1d480450189 0x28401a83d91526) (w 0x2ac0548025015a 0x18a455940258092 0x1b2c2a580df0cea 0xdc00f84e90706)) (q (w 0xc2c01480750012 0x12411980770132 0x282a004c7cd08be 0x13a41c182fd01a6) (w 0x2740468037056a 0x7e054804900d6 0x12449780c10145 0xd61fc805908be))) (q (q (w 0xe0c05181a50029 0x18fc08187770762 0x19e42be85bf0b32 0xd433d86750cee) (w 0x7c3c8805907f2 0x5638380490016 0x1a4037802f0075 0x1ebc00fc06b0092)) (q (w 0x2404c87cd002a 0xbc0788790805f 0x243838099002a 0x6a004c7cd08be) (w 0x1bc3d740158092 0x1f3400a83bb09d2 0x1b2c02d87070572 0x243b280010016))))) (q (q (q (q (w 0x6e04c809d056a 0xcdc22387f710d1 0x6c0808790805f 0x16c383802f0e9e) (w 0x436580990016 0x263e680090eca 0x5342a9401b810e 0x2400d8041005f)) (q (w 0xe405c83fe8037 0xd604c82e50466 0xfe400686650a45 0x144400c809d0f22) (w 0x2834057808b0c82 0x13a4020844b01be 0xaf42a885530d96 0x1df4024808f014a))) (q (q (w 0x662258148801b 0x13400285ed006d 0x17cc3f080bf141a 0xae4230804902f6) (w 0x1c1c00680250eca 0x25400c806b006a 0x1f404c809d056a 0x1e42002c01b0012)) (q (w 0x66415c800504a6 0x1c1c0068765004a 0x26400d8461006a 0x1c01540058012) (w 0x124014803707b6 0x52004c07500ee 0x2a4c04b400d85b2 0xaa402880b7026a)))) (q (q (q (w 0x1d5200ac41d04fa 0x3cc00e4019828a 0x10143aa401b861a 0x10e4002812f0136) (w 0x5e4049401d800a 0x33c1798104804b 0x2c405e81470236 0x50c09784390136)) (q (w 0x21400e402b810a 0x6402480050056 0x1404c80490056 0x1fc10f825e8033) (w 0xa24133837d000e 0x1ebc207842b015e 0x39c083809b0216 0x22c097804d01d2))) (q (q (w 0x26402483c5141a 0x90c04d80dc800f 0x1400e802b8386 0x120c1ef8054806b) (w 0xd600c8007006a 0x77405482bd03b5 0xf7c1ec80a3005a 0x1e44015801d0906)) (q (w 0x1b2c00c8007006a 0x2438387cd0092 0x1eba003c0050132 0x2834012804d002a) (w 0xcc0e0830d0092 0x2604c8007000a 0x120c154841d0f5d 0x70400d8009003a))))))) (q (q (q (q (q (w 0x1e0028099000e 0xafc006806d0e9d 0x1f3404c800b09f2 0x1c3b280010d96) (w 0x1a9402b81588013 0x460088706801b 0x19dc03a85fb0b32 0xafc43783a10cf6)) (q (w 0x11ac006800b09f2 0x1d9400083c50012 0x563aa87cd000e 0x1dc01482e90095) (w 0x13c4ee40198092 0xfcc38383bf006e 0x1ac20680530046 0x173415f86cb0092))) (q (q (w 0x34005886f0cf6 0x1d94004846b0002 0x543e68005000e 0xb6400c8010802b) (w 0x17ec15f84f90d96 0x21bc33b85990cf6 0x11ac000800d0016 0x1f3400387650012)) (q (w 0x340058067002a 0x1c3b280010012 0x600280170f9a 0x1616e80ef05f1) (w 0x2d2003c28b0001 0xc4c01488cb082e 0x18a404e805d0092 0x13e422f854d0cea)))) (q (q (q (w 0x9a004c0010042 0x232c19a874f082e 0x2408f801f08aa 0x3c06d845f09f2) (w 0x84024809d000e 0xfa003c0010132 0xf400280290062 0x174024830f0086)) (q (w 0x1c404440058002 0x1c002800f01b6 0x17c00080990042 0x404c809f0002) (w 0x1744808098800b 0xe5400740078002 0x2ec437867b0bf6 0x7f406d800508d6))) (q (q (w 0x2600080070006 0x2e000809f0005 0x36c04484f904ad 0x5041fc81be801b) (w 0x4600780bb09f2 0x1e407582d90031 0x14ec00887930656 0x2c004800d062a)) (q (w 0x3c00180bb057e 0x402e8005000e 0x2bc2258552800b 0x20c00780030026) (w 0x402e800700e6 0x266c0174009800a 0x274032808909d2 0x283400480470062))))) (q (w 0x2c03982bf0026 0x1c00780030176 0x402e80050106 0x92) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h42 h44 h52 h56 h58 h59 h63 h64 h94 h111 h117 h120 h122 h123 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u60 := (R u59 (R u57 (R u27 Z3003 27) 57) 59)
  have u51 := (R u59 (R u57 (R u27 Z3014 27) 57) 59)
  have u43 := (R u59 (R u57 (R u27 Z3015 27) 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2376026 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z894,Z2033,Z3633⟩,⟨Z287,(R Z1126 u94 94),(R Z2378 u106 106),Z3896⟩,⟨(R u27 Z496 27),(R u27 Z1358 27),Z2773,Z3992⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1704 65) 101),Z3352,Z4100⟩⟩,⟨⟨(R u1 Z39 1),Z917,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3689⟩,⟨(R u7 Z338 7),(R u71 Z1167 71),(R u121 Z2523 121),Z3927⟩,⟨Z575,(R Z1443 u91 91),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4018⟩,⟨Z778,(R (R Z1791 u43 43) u51 51),Z3433,Z4128⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z998,(R Z2270 u106 106),Z3763⟩,⟨(R u1 Z392 1),Z1199,Z2621,Z3949⟩,⟨(R Z623 u5 5),(R u27 Z1565 27),Z3158,Z4053⟩,⟨Z803,(R u37 (R Z1888 u5 5) 37),Z3489,(R Z4155 u60 60)⟩⟩,⟨⟨Z181,Z1051,(R u42 Z2342 42),Z3830⟩,⟨Z454,(R u121 Z1280 121),(R u37 Z2703 37),(R Z3972 u43 43)⟩,⟨Z696,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z3263 u111 111) u123 123) u125 125),Z4073⟩,⟨Z866,(R u101 Z1940 101),Z3570,Z866⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z901,(R Z2058 u120 120),Z3651⟩,⟨(R u7 Z305 7),(R u7 Z1132 7),Z2435,Z3902⟩,⟨Z526,(R (R u27 (R Z1362 u25 25) 27) u28 28),Z2799,Z3997⟩,⟨Z761,(R u42 Z1727 42),Z3373,(R Z4106 u43 43)⟩⟩,⟨⟨(R u1 Z45 1),Z947,(R (R Z2221 u111 111) u123 123),Z3710⟩,⟨(R u7 Z342 7),(R u71 Z1174 71),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3936⟩,⟨Z586,(R (R Z1473 u25 25) u61 61),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4023⟩,⟨Z788,Z1818,Z3439,(R Z4140 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1020,(R u37 Z2291 37),Z3778⟩,⟨(R u65 Z418 65),Z1209,(R Z2642 u123 123),(R Z3955 u51 51)⟩,⟨Z632,Z1583,(R (R (R Z3182 u30 30) u61 61) u64 64),Z4058⟩,⟨Z811,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3512,(R Z4160 u51 51)⟩⟩,⟨⟨Z187,Z1076,(R u42 Z2346 42),Z3861⟩,⟨(R u42 Z460 42),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2753,Z3978⟩,⟨(R Z704 u94 94),Z1637,Z3321,(R Z4078 u63 63)⟩,⟨Z873,(R u37 (R u7 Z1971 7) 37),Z3579,Z873⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z905,(R u121 Z2106 121),Z3658⟩,⟨(R u71 Z321 71),(R u7 Z1145 7),(R (R Z2461 u44 44) u64 64),Z3910⟩,⟨Z547,Z1434,Z2806,Z4002⟩,⟨Z769,Z1735,Z3385,(R Z4111 u60 60)⟩⟩,⟨⟨(R u65 Z66 65),(R Z969 u91 91),Z2256,Z3752⟩,⟨(R u71 Z364 71),Z1183,(R (R Z2567 u52 52) u58 58),Z3940⟩,⟨Z596,(R (R Z1497 u94 94) u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4028⟩,⟨Z795,(R (R Z1844 u44 44) u52 52),Z3452,(R Z4145 u43 43)⟩⟩,⟨⟨Z155,Z1025,(R (R Z2325 u111 111) u125 125),Z3801⟩,⟨Z436,Z1220,Z2677,Z3960⟩,⟨(R Z651 u69 69),Z1595,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4063⟩,⟨(R u65 Z843 65),(R u37 Z1913 37),Z3528,(R Z4167 u63 63)⟩⟩,⟨⟨Z191,Z1103,Z2359,Z3874⟩,⟨Z477,Z1316,Z2762,Z3983⟩,⟨(R u7 Z713 7),(R (R Z1655 u94 94) u128 128),Z3327,(R Z4087 u43 43)⟩,⟨Z879,(R u101 (R u71 Z1997 71) 101),Z3614,Z879⟩⟩⟩,⟨⟨⟨Z35,Z910,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3665⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1158 71),(R (R Z2485 u111 111) u128 128),Z3919⟩,⟨(R (R Z570 u28 28) u44 44),Z1438,(R (R Z2853 u117 117) u120 120),Z4011⟩,⟨Z774,(R Z1760 u106 106),Z3405,Z4118⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z992 u28 28) u52 52),Z2266,Z3759⟩,⟨(R u71 Z368 71),Z1193,Z2590,Z3945⟩,⟨Z602,Z1556,(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z4033 u63 63)⟩,⟨Z799,Z1867,Z3471,(R Z4150 u60 60)⟩⟩,⟨⟨Z161,Z1036,(R u42 Z2335 42),Z3826⟩,⟨(R u42 Z447 42),(R u121 Z1268 121),Z2687,Z3965⟩,⟨Z683,Z1606,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4068⟩,⟨(R u65 Z851 65),(R u101 Z1936 101),Z3564,(R u65 Z851 65)⟩⟩,⟨⟨(R Z269 u5 5),Z1115,Z2371,Z3878⟩,⟨(R Z488 u106 106),(R (R Z1337 u94 94) u122 122),(R u56 Z2768 56),Z3987⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1672 1) 37),Z3335,Z4091⟩,⟨Z884,(R u56 Z2028 56),Z3618,Z884⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z895,Z2048,Z3635⟩,⟨Z290,(R Z1127 u94 94),(R Z2380 u106 106),Z3898⟩,⟨(R u27 Z499 27),(R u59 (R u27 Z1359 27) 59),Z2796,Z3993⟩,⟨(R u71 Z745 71),Z1712,Z3353,(R Z4101 u63 63)⟩⟩,⟨⟨(R u1 Z41 1),(R u27 Z919 27),(R (R Z2217 u111 111) u123 123),Z3691⟩,⟨(R u7 Z339 7),(R u71 Z1169 71),(R u121 Z2529 121),Z3928⟩,⟨Z578,Z1447,(R u56 (R Z2882 u52 52) 56),Z4019⟩,⟨Z780,Z1799,Z3434,Z4129⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1014,(R Z2271 u106 106),Z3764⟩,⟨(R u1 Z398 1),(R u56 Z1200 56),Z2626,(R Z3952 u43 43)⟩,⟨Z628,(R Z1577 u63 63),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4054⟩,⟨Z804,(R u101 Z1890 101),Z3508,Z4156⟩⟩,⟨⟨Z183,Z1054,Z2343,Z3831⟩,⟨(R u42 Z455 42),(R Z1282 u91 91),(R u37 Z2710 37),Z3973⟩,⟨(R Z699 u94 94),(R (R Z1630 u30 30) u64 64),Z3317,(R Z4074 u51 51)⟩,⟨Z868,(R u101 Z1941 101),Z3572,Z868⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z902,(R Z2060 u120 120),Z3653⟩,⟨(R u7 (R Z317 u5 5) 7),(R u7 Z1137 7),(R (R Z2456 u44 44) u64 64),Z3904⟩,⟨(R Z540 u91 91),Z1431,(R (R Z2800 u117 117) u120 120),(R Z3998 u63 63)⟩,⟨Z764,Z1728,Z3375,Z4107⟩⟩,⟨⟨(R u65 Z63 65),Z950,(R (R Z2222 u111 111) u123 123),Z3712⟩,⟨(R u7 Z343 7),(R u71 Z1175 71),(R (R (R Z2563 u49 49) u52 52) u58 58),(R Z3937 u63 63)⟩,⟨Z588,Z1490,(R u121 Z2942 121),Z4024⟩,⟨Z790,(R (R Z1839 u44 44) u52 52),Z3443,(R Z4141 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1021,(R u101 Z2307 101),Z3780⟩,⟨(R u65 Z424 65),Z1210,(R Z2644 u123 123),(R Z3957 u60 60)⟩,⟨Z635,Z1588,(R (R (R Z3183 u30 30) u58 58) u61 61),Z4059⟩,⟨(R u1 Z814 1),(R u37 Z1909 37),Z3514,(R (R Z4161 u51 51) u63 63)⟩⟩,⟨⟨Z188,(R Z1098 u30 30),(R u42 Z2348 42),Z3866⟩,⟨Z467,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u56 Z2755 56),(R Z3979 u63 63)⟩,⟨Z705,Z1638,Z3322,Z4079⟩,⟨Z875,(R u37 (R u7 Z1973 7) 37),Z3589,Z875⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z906,(R u121 Z2109 121),Z3660⟩,⟨(R u71 Z327 71),(R u7 Z1146 7),Z2474,Z3913⟩,⟨Z551,Z1435,(R u56 Z2810 56),Z4004⟩,⟨Z770,Z1750,Z3386,Z4112⟩⟩,⟨⟨(R u65 Z67 65),Z970,Z2257,Z3753⟩,⟨(R u71 Z365 71),Z1187,Z2580,Z3941⟩,⟨Z597,(R (R Z1498 u94 94) u125 125),Z3098,(R Z4029 u51 51)⟩,⟨Z796,Z1846,Z3456,(R (R Z4146 u43 43) u63 63)⟩⟩,⟨⟨Z156,Z1027,Z2329,Z3823⟩,⟨Z440,Z1222,Z2681,Z3961⟩,⟨Z652,(R Z1600 u91 91),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R Z4064 u63 63)⟩,⟨(R u65 Z845 65),(R u101 Z1932 101),Z3531,(R u65 Z845 65)⟩⟩,⟨⟨Z247,Z1105,Z2365,Z3875⟩,⟨Z478,Z1317,(R u56 Z2764 56),Z3984⟩,⟨(R u7 Z714 7),(R (R Z1656 u94 94) u128 128),Z3328,(R Z4088 u43 43)⟩,⟨Z880,(R u101 (R u71 Z2000 71) 101),Z3615,Z880⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z911,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3666⟩,⟨Z334,(R u71 Z1161 71),(R (R Z2486 u111 111) u128 128),Z3920⟩,⟨(R (R Z571 u28 28) u44 44),Z1439,(R (R Z2855 u117 117) u120 120),(R Z4014 u60 60)⟩,⟨Z775,(R Z1762 u106 106),Z3408,Z4120⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z994 u28 28) u52 52),Z2267,Z3760⟩,⟨(R u71 Z369 71),Z1194,(R Z2591 u122 122),Z3946⟩,⟨Z605,(R u27 Z1558 27),(R (R Z3102 u122 122) u123 123),Z4050⟩,⟨Z800,Z1868,Z3472,Z4151⟩⟩,⟨⟨Z162,Z1038,Z2339,Z3827⟩,⟨(R u42 Z450 42),(R u121 Z1270 121),Z2688,Z3967⟩,⟨Z685,Z1614,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4069⟩,⟨Z859,(R u101 Z1937 101),Z3566,Z859⟩⟩,⟨⟨(R Z270 u5 5),Z1121,Z2375,Z3879⟩,⟨(R Z490 u106 106),(R Z1338 u122 122),Z2770,Z3988⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1692 65) 101),Z3337,Z4092⟩,⟨Z887,Z2029,Z3619,Z887⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z897,Z2052,Z3644⟩,⟨Z293,(R Z1128 u94 94),(R Z2381 u106 106),Z3899⟩,⟨(R Z515 u43 43),(R u59 (R u27 Z1360 27) 59),Z2797,(R Z3994 u51 51)⟩,⟨(R u71 Z748 71),(R u42 Z1723 42),Z3359,(R Z4102 u63 63)⟩⟩,⟨⟨(R u1 Z42 1),(R u27 Z922 27),(R (R Z2219 u111 111) u123 123),Z3696⟩,⟨(R u7 Z340 7),(R u71 Z1171 71),Z2541,(R Z3933 u60 60)⟩,⟨Z583,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R u56 Z2883 56) u64 64),Z4021⟩,⟨Z783,Z1813,Z3436,(R Z4130 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1017,Z2276,Z3775⟩,⟨(R (R Z410 u25 25) u41 41),(R u56 Z1201 56),Z2639,Z3953⟩,⟨Z629,Z1581,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z4055⟩,⟨Z806,(R u101 Z1891 101),Z3509,(R Z4157 u63 63)⟩⟩,⟨⟨Z184,(R (R Z1072 u69 69) u117 117),Z2344,Z3832⟩,⟨(R u42 Z456 42),Z1288,(R u37 Z2716 37),Z3974⟩,⟨(R Z701 u94 94),(R (R Z1631 u28 28) u64 64),Z3318,(R Z4076 u60 60)⟩,⟨Z869,Z1957,Z3574,Z869⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z903,(R Z2061 u120 120),Z3654⟩,⟨(R u71 Z319 71),(R u7 Z1139 7),(R (R Z2458 u44 44) u64 64),Z3907⟩,⟨(R Z545 u91 91),Z1432,(R (R Z2802 u117 117) u120 120),Z3999⟩,⟨Z765,(R u42 Z1729 42),Z3382,Z4108⟩⟩,⟨⟨(R u65 Z64 65),Z956,Z2254,Z3713⟩,⟨(R u71 Z362 71),Z1177,(R (R (R Z2565 u49 49) u52 52) u58 58),(R Z3938 u63 63)⟩,⟨Z593,(R (R Z1495 u94 94) u125 125),(R u121 Z2943 121),(R Z4026 u43 43)⟩,⟨Z791,(R (R Z1842 u44 44) u52 52),Z3446,(R (R Z4142 u43 43) u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1022,(R u101 Z2311 101),Z3782⟩,⟨(R u65 Z430 65),Z1213,Z2675,Z3958⟩,⟨Z644,Z1589,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4060 u51 51)⟩,⟨(R (R Z833 u25 25) u49 49),(R u37 Z1910 37),Z3515,(R Z4165 u60 60)⟩⟩,⟨⟨Z189,(R Z1100 u30 30),Z2349,Z3868⟩,⟨Z469,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2758,Z3980⟩,⟨(R u7 Z707 7),(R Z1653 u94 94),Z3324,Z4080⟩,⟨Z877,(R u37 (R u7 Z1974 7) 37),Z3610,Z877⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z907,(R Z2112 u106 106),Z3661⟩,⟨(R u71 Z328 71),(R u7 Z1148 7),(R (R Z2482 u111 111) u128 128),Z3914⟩,⟨Z557,Z1436,(R (R Z2832 u51 51) u63 63),Z4005⟩,⟨Z771,Z1754,Z3390,(R Z4113 u63 63)⟩⟩,⟨⟨(R u65 Z68 65),Z982,Z2258,Z3754⟩,⟨(R u71 Z366 71),(R u56 Z1189 56),(R Z2588 u122 122),Z3942⟩,⟨Z598,Z1553,(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4031 u60 60)⟩,⟨Z797,Z1850,Z3458,Z4147⟩⟩,⟨⟨Z158,Z1028,(R u42 Z2330 42),Z3824⟩,⟨(R u42 Z444 42),Z1225,Z2682,Z3962⟩,⟨(R Z675 u30 30),(R Z1604 u91 91),(R (R (R Z3208 u94 94) u125 125) u128 128),Z4066⟩,⟨(R u65 Z847 65),(R u101 Z1933 101),Z3534,(R u65 Z847 65)⟩⟩,⟨⟨Z261,Z1109,Z2369,Z3876⟩,⟨Z480,Z1328,(R u56 Z2766 56),Z3985⟩,⟨(R u7 Z716 7),(R (R Z1658 u94 94) u128 128),Z3331,Z4089⟩,⟨Z881,Z2011,Z3616,Z881⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z913,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3668⟩,⟨(R u7 Z335 7),(R u71 Z1163 71),(R Z2487 u128 128),(R Z3924 u43 43)⟩,⟨(R (R Z572 u28 28) u44 44),Z1440,(R (R Z2856 u117 117) u120 120),Z4015⟩,⟨Z776,(R Z1763 u106 106),Z3427,(R Z4126 u60 60)⟩⟩,⟨⟨Z87,(R (R Z995 u28 28) u52 52),Z2268,Z3761⟩,⟨(R u71 Z370 71),(R u56 Z1195 56),(R Z2592 u122 122),Z3947⟩,⟨Z609,(R u27 Z1559 27),(R (R Z3103 u123 123) u128 128),Z4051⟩,⟨Z801,Z1869,Z3475,(R Z4152 u63 63)⟩⟩,⟨⟨Z163,(R Z1049 u5 5),(R u42 Z2340 42),Z3828⟩,⟨Z452,(R u121 Z1271 121),Z2689,Z3968⟩,⟨Z689,(R (R Z1627 u28 28) u30 30),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z4071 u43 43)⟩,⟨Z864,(R u101 Z1938 101),Z3568,Z864⟩⟩,⟨⟨Z284,(R Z1123 u94 94),(R Z2376 u106 106),Z3881⟩,⟨(R Z491 u106 106),(R (R Z1339 u94 94) u122 122),Z2771,Z3989⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1698 65) 101),Z3339,(R Z4097 u60 60)⟩,⟨Z891,(R u56 Z2030 56),Z3620,Z891⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z899,Z2055,Z3645⟩,⟨(R u7 Z304 7),Z1129,(R (R Z2408 u43 43) u63 63),Z3900⟩,⟨Z523,(R u59 (R u27 Z1361 27) 59),Z2798,(R Z3996 u60 60)⟩,⟨Z758,(R u42 Z1726 42),Z3372,Z4103⟩⟩,⟨⟨(R u1 Z43 1),(R u27 Z928 27),(R Z2220 u123 123),Z3708⟩,⟨(R u7 Z341 7),(R u71 Z1172 71),Z2560,(R Z3934 u60 60)⟩,⟨Z585,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4022⟩,⟨Z787,Z1814,Z3437,(R Z4131 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1018,(R u37 Z2285 37),Z3776⟩,⟨(R u65 Z415 65),(R u56 Z1202 56),(R Z2641 u123 123),Z3954⟩,⟨Z631,Z1582,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),(R Z4057 u43 43)⟩,⟨Z808,(R u101 Z1898 101),Z3510,(R (R Z4159 u51 51) u60 60)⟩⟩,⟨⟨Z185,(R (R Z1075 u69 69) u117 117),Z2345,Z3854⟩,⟨(R u42 Z459 42),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z2722 u49 49) u61 61),(R Z3977 u60 60)⟩,⟨(R Z702 u94 94),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3319,Z4077⟩,⟨Z871,(R u37 (R u7 Z1962 7) 37),Z3578,Z871⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z904,(R u121 Z2102 121),Z3656⟩,⟨(R u71 Z320 71),(R u7 Z1141 7),(R (R Z2460 u44 44) u64 64),Z3908⟩,⟨Z546,Z1433,(R (R Z2803 u117 117) u120 120),Z4001⟩,⟨Z768,(R u42 Z1732 42),Z3384,(R Z4109 u51 51)⟩⟩,⟨⟨(R u65 Z65 65),(R Z964 u91 91),Z2255,Z3715⟩,⟨(R u71 Z363 71),Z1182,(R (R Z2566 u49 49) u58 58),Z3939⟩,⟨Z595,(R (R Z1496 u94 94) u125 125),(R u121 Z2944 121),Z4027⟩,⟨Z794,(R (R Z1843 u44 44) u52 52),Z3449,(R (R Z4144 u43 43) u60 60)⟩⟩,⟨⟨Z141,Z1023,(R u101 Z2320 101),Z3783⟩,⟨(R u65 Z431 65),Z1219,Z2676,(R Z3959 u63 63)⟩,⟨(R Z647 u69 69),Z1594,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4062 u60 60)⟩,⟨(R u65 Z840 65),(R u37 Z1912 37),Z3521,(R (R Z4166 u60 60) u63 63)⟩⟩,⟨⟨Z190,(R Z1102 u30 30),Z2358,Z3873⟩,⟨Z472,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2760,Z3981⟩,⟨(R u7 Z710 7),(R (R Z1654 u94 94) u128 128),Z3325,Z4083⟩,⟨Z878,(R u101 (R u71 Z1988 71) 101),Z3613,Z878⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z908,(R u42 Z2135 42),Z3663⟩,⟨(R u71 Z330 71),(R u7 Z1149 7),(R (R Z2484 u111 111) u128 128),Z3916⟩,⟨(R (R Z569 u28 28) u44 44),Z1437,Z2850,(R Z4009 u43 43)⟩,⟨Z772,Z1757,Z3401,(R Z4116 u43 43)⟩⟩,⟨⟨(R u65 Z69 65),(R Z991 u28 28),Z2259,Z3756⟩,⟨(R u71 Z367 71),(R u56 Z1191 56),(R Z2589 u122 122),Z3944⟩,⟨Z599,(R u27 Z1554 27),(R (R (R Z3100 u122 122) u123 123) u128 128),Z4032⟩,⟨Z798,Z1866,Z3469,(R Z4148 u51 51)⟩⟩,⟨⟨Z160,Z1032,Z2332,Z3825⟩,⟨Z446,(R Z1233 u120 120),Z2683,Z3964⟩,⟨(R Z678 u30 30),(R Z1605 u91 91),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4067⟩,⟨(R u65 Z849 65),(R u101 Z1934 101),Z3563,(R u65 Z849 65)⟩⟩,⟨⟨Z264,Z1114,Z2370,Z3877⟩,⟨Z483,(R (R Z1336 u94 94) u122 122),(R u56 Z2767 56),Z3986⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1666 1) 37),Z3333,Z4090⟩,⟨Z882,(R u56 Z2025 56),Z3617,Z882⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z915,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3670⟩,⟨(R u7 Z336 7),(R u71 Z1165 71),(R u121 Z2516 121),Z3926⟩,⟨Z573,(R Z1441 u91 91),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z4016 u63 63)⟩,⟨Z777,Z1765,Z3432,(R Z4127 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z996 u28 28) u52 52),Z2269,Z3762⟩,⟨Z386,(R u56 Z1197 56),(R Z2593 u122 122),Z3948⟩,⟨(R Z621 u5 5),(R u27 Z1564 27),(R (R Z3104 u122 122) u128 128),Z4052⟩,⟨Z802,Z1870,Z3477,(R Z4153 u51 51)⟩⟩,⟨⟨Z164,Z1050,(R u42 Z2341 42),Z3829⟩,⟨(R u42 Z453 42),(R u121 Z1279 121),Z2693,Z3970⟩,⟨Z691,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z3262 u111 111) u123 123) u128 128),Z4072⟩,⟨Z865,(R u101 Z1939 101),Z3569,Z865⟩⟩,⟨⟨Z285,(R Z1124 u94 94),(R Z2377 u106 106),Z3895⟩,⟨Z493,(R (R Z1340 u94 94) u122 122),Z2772,(R Z3991 u43 43)⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1703 65) 101),Z3351,(R Z4098 u60 60)⟩,⟨Z892,(R u56 Z2031 56),Z3632,Z892⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
