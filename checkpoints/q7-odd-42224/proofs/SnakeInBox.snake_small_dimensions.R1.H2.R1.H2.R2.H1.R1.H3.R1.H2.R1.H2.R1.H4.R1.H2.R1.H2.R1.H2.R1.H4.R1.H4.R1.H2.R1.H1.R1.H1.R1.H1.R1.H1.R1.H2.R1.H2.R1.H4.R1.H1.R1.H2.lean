import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3359083) (lf 548869) (lf 548869)) (lf 2751766563) (lf 117111747289221) (lf 1908905)) (node (node (lf 9961593105864873607174) (lf 15436144742) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 123709085556881) (lf 2056403)) (node (node (lf 30238247673875) (lf 105565330604086) (lf 30238247673875) (lf 30238247673875)) (lf 3959873587) (lf 14564384921) (lf 3227907)) (node (node (lf 990879889489084556) (lf 126458199326806) (lf 990879889489084556) (lf 990879889489084556)) (lf 4362444829) (lf 140202699579551) (lf 3506487))) (node (node (node (lf 4630585349) (lf 3424627) (lf 4630585349) (lf 4630585349)) (lf 56627600613411) (lf 12101532535098593296392) (lf 13429788191944845393964)) (node (node (lf 3288604689) (lf 117657945423896) (lf 3288604689) (lf 3288604689)) (lf 1062946280693907620) (lf 1744981) (lf 15571026104)) (node (node (lf 118209782210711) (lf 116560715481146) (lf 118209782210711) (lf 118209782210711)) (lf 11437512784544503578646) (lf 1810525) (lf 3293455)) (node (lf 12819112095) (lf 69823216705583) (lf 1013431976714764448) (lf 3522881))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (lf 8486285992611741450374) (lf 1679437) (lf 69826438324327)) (node (node (lf 10134659219) (lf 123155772080156) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 990910679573102740) (lf 17114816699)) (node (node (lf 88520954929289) (lf 647235) (lf 88520954929289) (lf 88520954929289)) (lf 106115288719513) (lf 121510733455517) (lf 3326235)) (node (lf 53328528777233) (lf 105015911309471) (lf 15906709669) (lf 3375445))) (node (node (node (lf 92919001325701) (lf 12885426183) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289445) (lf 663631) (lf 13577299093589848621104)) (node (node (lf 5704491029) (lf 138549740404776) (lf 5704491029) (lf 5704491029)) (lf 106114751783085) (lf 999917328870719638) (lf 69826438225983)) (node (node (lf 102814874558611) (lf 14362001487) (lf 102814874558611) (lf 102814874558611)) (lf 138001528610987) (lf 69825498701915) (lf 3457321)) (node (lf 123705863938193) (lf 106115624206496) (lf 128108608413863) (lf 3277151)))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (lf 3020201989) (lf 1630279) (lf 16040960235)) (node (node (lf 1302663) (lf 17046757502) (lf 1302663) (lf 1302663)) (lf 3288703013) (lf 5839167571) (lf 1728691)) (node (node (lf 47832447000599) (lf 13893025846) (lf 47832447000599) (lf 47832447000599)) (lf 12282388643) (lf 1008925627905638552) (lf 3293443)) (node (node (lf 2214846491) (lf 138553498501216) (lf 2214846491) (lf 2214846491)) (lf 11658900736126495326236) (lf 1843297) (lf 3178813))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (lf 56628540137507) (lf 876621) (lf 16980484301)) (node (node (lf 10805715085) (lf 139648178307096) (lf 10805715085) (lf 10805715085)) (lf 3288719399) (lf 12544182333624451366932) (lf 8523849851)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (lf 105015777091751) (lf 53332555767885) (lf 3211543)) (node (lf 14966579355) (lf 96111964126363120197550110) (lf 1859683) (lf 3342663))) (node (node (node (lf 1630343) (lf 10200743943) (lf 1630343) (lf 1630343)) (lf 26940786663461) (lf 7315628109) (lf 140203773485231)) (node (node (lf 12013723795) (lf 94569274638376) (lf 12013723795) (lf 12013723795)) (lf 8781505959783715651750) (lf 103367511405016791359471638) (lf 8389615709)) (node (node (lf 119307817394313) (lf 14362001475) (lf 119307817394313) (lf 119307817394313)) (lf 12416639129) (lf 139103322218701) (lf 3522847)) (node (lf 53330676293657) (lf 9371810785588751483038) (lf 129757540286628) (lf 3490133))) (node (node (node (lf 756688309476966532) (lf 1597575) (lf 756688309476966532) (lf 756688309476966532)) (lf 8560081976655523119240) (lf 1712335) (lf 1007735)) (node (node (lf 117108525670547) (lf 105564659515436) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766673) (lf 48934106603545) (lf 14093884496544365527102)) (node (node (lf 981886983952621714) (lf 15435874383) (lf 981886983952621714) (lf 981886983952621714)) (lf 1126004372998078634) (lf 69825364451415) (lf 3326251)) (node (lf 8264866511433774596240) (lf 581699) (lf 1071984270166999206) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (lf 11611185315) (lf 1035941177349128326) (lf 15772442795)) (node (node (lf 1695919) (lf 100065759117336) (lf 1695919) (lf 1695919)) (lf 97318390292645) (lf 5839151123) (lf 8523800631)) (node (node (lf 84023517438318590189256710) (lf 126456051843126) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 837769598262853778) (lf 14967087323) (lf 3482023)) (node (node (lf 2080595991) (lf 139654889193596) (lf 2080595991) (lf 2080595991)) (lf 35738356211759) (lf 53332689952801) (lf 3244351))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (lf 100616656707747) (lf 1794253) (lf 1135037413930401964)) (node (node (lf 14026940553) (lf 102265050841116) (lf 14026940553) (lf 14026940553)) (lf 7449468967) (lf 121510330785989) (lf 8523833435)) (node (node (lf 48930482233367) (lf 12885549120) (lf 48930482233367) (lf 48930482233367)) (lf 105015642742935) (lf 53332555702301) (lf 3408153)) (node (lf 8191210140627843104918) (lf 106115691405471) (lf 1925347) (lf 3457353))) (node (node (node (lf 1677795333) (lf 11274616839) (lf 1677795333) (lf 1677795333)) (lf 10920688686960707141640) (lf 14832738501) (lf 1144045712696787118)) (node (node (lf 1677893651) (lf 11274838056) (lf 1677893651) (lf 1677893651)) (lf 4362477615) (lf 122610110881991) (lf 16980590828)) (node (node (lf 7969822186296669536392) (lf 15435874371) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416524441) (lf 121510330736797) (lf 3391779)) (node (lf 88521357631641) (lf 4362592289) (lf 56631493189671) (lf 3424599))) (node (node (node (lf 95118293082253) (lf 1695879) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 1712209) (lf 1007715)) (node (node (lf 117108525670533) (lf 13892943916) (lf 117108525670533) (lf 117108525670533)) (lf 864788446912544912) (lf 6510288981) (lf 140204511707358)) (node (node (lf 88521223397525) (lf 17046683727) (lf 88521223397525) (lf 88521223397525)) (lf 9224227823600260169882) (lf 105785658223678075989245982) (lf 3424565)) (node (lf 87650737709102135901454371) (lf 1630403) (lf 1908841) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3506545) (lf 1597603) (lf 1597603)) (lf 11611185285) (lf 12101532535098593296452) (lf 7315742765)) (node (node (lf 5435957261) (lf 13087473688) (lf 5435957261) (lf 5435957261)) (lf 130303739125925) (lf 14698602707) (lf 15638143161)) (node (node (lf 100615985504407) (lf 12482797626) (lf 100615985504407) (lf 100615985504407)) (lf 169328146415636) (lf 16846151899) (lf 3162383)) (node (lf 6375858207) (lf 69823350956063) (lf 12986944728738332016672) (lf 3408193))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 1794243) (lf 7449960495)) (node (node (lf 1204243) (lf 10469629980) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 990910679573217476) (lf 16980599003)) (node (node (lf 10330573011789929414664) (lf 123158187999296) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 828762948696850582) (lf 105181121531399715726917660) (lf 3522841)) (node (lf 53330676293663) (lf 140200686117047) (lf 15772442787) (lf 3195211))) (node (node (node (lf 2751602697) (lf 12214255623) (lf 2751602697) (lf 2751602697)) (lf 10920940892388331913224) (lf 14832738445) (lf 7449747505)) (node (node (lf 46731190542357) (lf 116559507521576) (lf 46731190542357) (lf 46731190542357)) (lf 4362477609) (lf 999917878962176198) (lf 2089087)) (node (node (lf 10404368998033204142098) (lf 17046683715) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178124557991190806554) (lf 8265136760400524181660) (lf 3326247)) (node (lf 88521223381137) (lf 106115288670369) (lf 108203214782563847118569510) (lf 3490139))) (node (node (node (lf 112711552966797) (lf 14362402902) (lf 112711552966797) (lf 112711552966797)) (lf 102815948431523) (lf 794705) (lf 811059)) (node (node (lf 954848892909928580) (lf 126455380754476) (lf 954848892909928580) (lf 954848892909928580)) (lf 450611) (lf 123709622509781) (lf 1148555359906676926)) (node (node (lf 121506572230805) (lf 126458065109076) (lf 121506572230805) (lf 121506572230805)) (lf 1024059) (lf 123710025162911) (lf 3359031)) (node (lf 12013854883) (lf 5704884293) (lf 860201) (lf 3424615))))) (node (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (lf 3020202019) (lf 13758931077) (lf 1925227)) (node (node (lf 1187975) (lf 16912449543) (lf 1187975) (lf 1187975)) (lf 1053944579064422562) (lf 123159329751244) (lf 2056371)) (node (node (lf 47830433718291) (lf 12214362166) (lf 47830433718291) (lf 47830433718291)) (lf 3691405347) (lf 15101272277) (lf 3252619)) (node (node (lf 990878240020267148) (lf 138552827412566) (lf 990878240020267148) (lf 990878240020267148)) (lf 368669) (lf 8265145767599913156766) (lf 3522871))) (node (node (node (lf 4630683653) (lf 3506547) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 12101532535098593280008) (lf 16980484331)) (node (node (lf 5436088337) (lf 123155503644696) (lf 5436088337) (lf 5436088337)) (lf 1062946280693907596) (lf 51132995510293) (lf 15571026104)) (node (node (lf 6715326495144419672198) (lf 117660227125306) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437512780695877238806) (lf 53332555817045) (lf 3326223)) (node (lf 14966595743) (lf 69823216705567) (lf 1013431976714698912) (lf 3547567))) (node (node (node (lf 1122439) (lf 3473791) (lf 1122439) (lf 1122439)) (lf 8486322021408760414342) (lf 6241787981) (lf 110621361574202983892762670)) (node (node (lf 10403094675) (lf 126454307012636) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 1761367) (lf 16846250171)) (node (node (lf 101715631349911) (lf 1695811) (lf 101715631349911) (lf 101715631349911)) (lf 12953526455) (lf 139103053766813) (lf 3375389)) (node (lf 53330676293661) (lf 140200551866551) (lf 129757943185604) (lf 3391829))) (node (node (node (lf 92919001391241) (lf 12886007872) (lf 92919001391241) (lf 92919001391241)) (lf 128104447385737) (lf 647239) (lf 1657385143260282928)) (node (node (lf 5704425477) (lf 139649252048936) (lf 5704425477) (lf 5704425477)) (lf 106114751783081) (lf 1777753) (lf 14093884496544902529118)) (node (node (lf 120409073885339) (lf 14362992726) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 69825498701911) (lf 3506473)) (node (lf 123708011454621) (lf 869299194036617376) (lf 131407143526567) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 10773096719422698307588) (lf 6912925767) (lf 15906726059)) (node (node (lf 1433735) (lf 85772107743256) (lf 1433735) (lf 1433735)) (lf 7315267629) (lf 6107603027) (lf 137454121795762)) (node (node (lf 47832446984211) (lf 116560447045686) (lf 47832446984211) (lf 47832446984211)) (lf 12282388627) (lf 1794139) (lf 3326211)) (node (node (lf 2214846487) (lf 139653010145376) (lf 2214846487) (lf 2214846487)) (lf 1564735) (lf 53332690051153) (lf 3244349))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 12175328519692063703106) (lf 16980484269)) (node (node (lf 14026940557) (lf 92369446043676) (lf 14026940557) (lf 14026940557)) (lf 4228259887) (lf 12544200348022960848916) (lf 8389615723)) (node (node (lf 18143619768341) (lf 139650460008506) (lf 18143619768341) (lf 18143619768341)) (lf 105015777091735) (lf 68725987057749) (lf 3227927)) (node (lf 12819095703) (lf 96114251527134608856825886) (lf 7181492323) (lf 3375433))) (node (node (node (lf 1122313) (lf 10201653272) (lf 1122313) (lf 1122313)) (lf 22542605918217) (lf 14832771277) (lf 140203773452463)) (node (node (lf 14161240211) (lf 100066832859176) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 103367511432038939215052822) (lf 8389501021)) (node (node (lf 6789122479188201341064) (lf 14362894422) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288604825) (lf 123709890863261) (lf 3178785)) (node (lf 53330676293649) (lf 9371810785588483047582) (lf 129757942939812) (lf 3539285))) (node (node (node (lf 1155085) (lf 647175) (lf 1155085) (lf 1155085)) (lf 8560118005452542083208) (lf 1695943) (lf 974947)) (node (node (lf 86321931657349) (lf 11543273516) (lf 86321931657349) (lf 86321931657349)) (lf 106114751733905) (lf 6510288983) (lf 14093884494345342271550)) (node (node (lf 1286173) (lf 15436734566) (lf 1286173) (lf 1286173)) (lf 1126004372998078618) (lf 69825364418591) (lf 3391789)) (node (lf 8265006124671624741008) (lf 680003) (lf 1044962122311188646) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (lf 95119098552453) (lf 5436399685) (lf 9224444023324234498218)) (node (node (lf 927837191354318982) (lf 102264782405656) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318390292621) (lf 14430150867) (lf 7986798679)) (node (node (lf 84023517546408279781031942) (lf 138550679928886) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 417829) (lf 14832853203) (lf 3490053)) (node (lf 6375596059) (lf 35738356211743) (lf 12986944728738600517712) (lf 3277119))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (lf 127004935774371) (lf 1925325) (lf 1957999)) (node (node (lf 11879587985) (lf 105563585773596) (lf 11879587985) (lf 11879587985)) (lf 7449600047) (lf 121510330785941) (lf 8523833403)) (node (node (lf 18143619751945) (lf 13893107776) (lf 18143619751945) (lf 18143619751945)) (lf 7010591510958326464662) (lf 68725987057693) (lf 3424537)) (node (lf 1318945) (lf 140200686117051) (lf 1859747) (lf 3490121))) (node (node (node (lf 2751537157) (lf 11275395112) (lf 2751537157) (lf 2751537157)) (lf 10920940892388331929636) (lf 15906480325) (lf 7449976937)) (node (node (lf 46730922074131) (lf 13087604776) (lf 46730922074131) (lf 46730922074131)) (lf 3288703017) (lf 122610110881943) (lf 16980590812)) (node (node (lf 7969822190145161576584) (lf 15436636262) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 864792845495894168) (lf 139103053717661) (lf 3178789)) (node (lf 106113677910173) (lf 1441187619047604256) (lf 108203214782563847118798918) (lf 3473751))) (node (node (node (lf 112711552868493) (lf 14227767303) (lf 112711552868493) (lf 112711552868493)) (lf 10994736874783114616866) (lf 6510223437) (lf 1007699)) (node (node (lf 702645114753925252) (lf 116559775957036) (lf 702645114753925252) (lf 702645114753925252)) (lf 864788446912512144) (lf 53332287332377) (lf 140204511707326)) (node (node (lf 88521223397517) (lf 17047347326) (lf 88521223397517) (lf 88521223397517)) (lf 532539) (lf 123710025195735) (lf 3473717)) (node (lf 11208532131) (lf 1728707) (lf 860263) (lf 3539297)))) (node (node (node (node (lf 873787397950718084) (lf 3539313) (lf 873787397950718084) (lf 873787397950718084)) (lf 774711505958748292) (lf 12101460473105837752328) (lf 8389501005)) (node (node (lf 2214731785) (lf 10201194520) (lf 2214731785) (lf 2214731785)) (lf 130303739125901) (lf 14430134419) (lf 1900760)) (node (node (lf 118208171548823) (lf 13087752250) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 14967070875) (lf 3211535)) (node (lf 86441664369572614550798358) (lf 34638576148527) (lf 12986944727638820388896) (lf 3440961))) (node (node (node (lf 73735) (lf 3359103) (lf 73735) (lf 73735)) (lf 127005875298467) (lf 1925315) (lf 8523735143)) (node (node (lf 1543675923) (lf 13892812828) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 990910679573217428) (lf 16980598971)) (node (node (lf 10330573015638421454856) (lf 126456722931776) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 855785096552431766) (lf 139103322218715) (lf 3195163)) (node (lf 18143888220177) (lf 140200686117039) (lf 15906709731) (lf 3244363))) (node (node (node (lf 2751668233) (lf 12214919222) (lf 2751668233) (lf 2751668233)) (lf 92919941079177) (lf 15906480269) (lf 7315529777)) (node (node (lf 1677893637) (lf 117659019165736) (lf 1677893637) (lf 1677893637)) (lf 3288670225) (lf 999917878962176150) (lf 69827243663455)) (node (node (lf 10404369013426501156891) (lf 17047249022) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015911276715) (lf 9298154428528259072156) (lf 3375401)) (node (lf 106113677893785) (lf 869299194036617376) (lf 108203214782563297027211302) (lf 3277149))) (node (node (node (lf 385041) (lf 15033171975) (lf 385041) (lf 385041)) (lf 129204227498147) (lf 6510223377) (lf 679987)) (node (node (lf 954848893111279748) (lf 138550008840236) (lf 954848893111279748) (lf 954848893111279748)) (lf 483379) (lf 14564384981) (lf 3162371)) (node (node (lf 121506572181645) (lf 138552693194836) (lf 121506572181645) (lf 121506572181645)) (lf 532525) (lf 140202833862815) (lf 3408183)) (node (lf 12013887651) (lf 5704818693) (lf 1908967) (lf 3457383))))) (node (node (node (node (node (lf 548899) (lf 3457387) (lf 548899) (lf 548899)) (lf 3020234789) (lf 14295801989) (lf 7449960547)) (node (node (lf 1302673) (lf 16912539772) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 114912791199888) (lf 1859795)) (node (node (lf 30238650343447) (lf 13087719478) (lf 30238650343447) (lf 30238650343447)) (lf 3691405331) (lf 14564368537) (lf 3260675)) (node (node (lf 990879889489035404) (lf 139652339056726) (lf 990879889489035404) (lf 990879889489035404)) (lf 1024045) (lf 9371954918371161129118) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (lf 56628003282983) (lf 647245) (lf 15906726061)) (node (node (lf 5436219409) (lf 126454038577176) (lf 5436219409) (lf 5436219409)) (lf 1062944631225090188) (lf 12544200349672429731908) (lf 15571026104)) (node (node (lf 7895918115861830975622) (lf 123157785346106) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437512784544503480342) (lf 68725718605909) (lf 3358995)) (node (lf 10671579287) (lf 69823216672815) (lf 1013431976446263456) (lf 3227973))) (node (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (lf 8486322024707295297670) (lf 7315529805) (lf 140203773485287)) (node (node (lf 14161191059) (lf 138548935098396) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 103367511432038939215151174) (lf 16846119099)) (node (node (lf 119307817394327) (lf 14227767363) (lf 119307817394327) (lf 119307817394327)) (lf 101717107875993) (lf 139103322218709) (lf 3391773)) (node (lf 35736342700049) (lf 140200551866543) (lf 129757943185572) (lf 3424597))) (node (node (node (lf 684626317392527492) (lf 1597447) (lf 684626317392527492) (lf 684626317392527492)) (lf 6789194545579406164104) (lf 778319) (lf 1657385142991847472)) (node (node (lf 86321931657363) (lf 100067101294636) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 53332287348821) (lf 14093884496544902529086)) (node (node (lf 120409073868947) (lf 15033172047) (lf 120409073868947) (lf 120409073868947)) (lf 138001260044443) (lf 53332690001951) (lf 3522857)) (node (lf 106113677861009) (lf 106115221553312) (lf 131407143297191) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (lf 95119098552483) (lf 98531217821735768159698950) (lf 16846282987)) (node (node (lf 1433759) (lf 92369177608216) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 5704933395) (lf 8523800679)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 12550824099) (lf 6376104027) (lf 3350935)) (node (node (lf 4228128799) (lf 138553901154406) (lf 4228128799) (lf 4228128799)) (lf 35738356244535) (lf 53332690051105) (lf 3309885))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (lf 88858040197222780681601030) (lf 1695949) (lf 15906480301)) (node (node (lf 10805715081) (lf 94568469331996) (lf 10805715081) (lf 10805715081)) (lf 7449485359) (lf 12544200349672429617172) (lf 8389615707)) (node (node (lf 13745439023113) (lf 12885450816) (lf 13745439023113) (lf 13745439023113)) (lf 101717107859607) (lf 53332555767837) (lf 3277079)) (node (lf 14966579351) (lf 106115691405495) (lf 6913024035) (lf 3408201))) (node (node (node (lf 1140924421) (lf 10469212167) (lf 1140924421) (lf 1140924421)) (lf 26940786663433) (lf 15906513101) (lf 1144045712696983758)) (node (node (lf 7748434236364146507923) (lf 102265856147496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719405) (lf 103367511432038389123694614) (lf 1711436586065690716)) (node (node (lf 7969714099905612644488) (lf 15033172035) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953526441) (lf 139103322218653) (lf 3211553)) (node (lf 87045020344130017658339344) (lf 1581121) (lf 1892455) (lf 3359063))) (node (node (node (lf 86321394720901) (lf 1695751) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034123400) (lf 1827023) (lf 974931)) (node (node (lf 117108525703317) (lf 13087637548) (lf 117108525703317) (lf 117108525703317)) (lf 864788446912544936) (lf 53332287348761) (lf 115457101795695841518534718)) (node (node (lf 6241394717) (lf 16912449615) (lf 6241394717) (lf 6241394717)) (lf 1126004372998013082) (lf 105784551419033653416149022) (lf 3375413)) (node (lf 1335331) (lf 811075) (lf 1071984270166769830) (lf 3473761)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (lf 11611218085) (lf 4765294601) (lf 1941613)) (node (node (lf 1187857) (lf 105563317338136) (lf 1187857) (lf 1187857)) (lf 130304007577771) (lf 14698586323) (lf 7986798647)) (node (node (lf 100615582834835) (lf 139650191573046) (lf 100615582834835) (lf 100615582834835)) (lf 417813) (lf 16846135515) (lf 3514795)) (node (lf 4228112407) (lf 69823350956087) (lf 106389051217826615441096736) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 1794255) (lf 7449960551)) (node (node (lf 14027071633) (lf 10469531676) (lf 14027071633) (lf 14027071633)) (lf 11879702699) (lf 121510599237829) (lf 17114833147)) (node (node (lf 48930482233353) (lf 116561118134336) (lf 48930482233353) (lf 48930482233353)) (lf 855785096552530086) (lf 68725718556749) (lf 3473689)) (node (lf 35736342749209) (lf 106115691372719) (lf 15772475619) (lf 3539273))) (node (node (node (lf 22541666230281) (lf 11543085063) (lf 22541666230281) (lf 22541666230281)) (lf 10920940888539839889416) (lf 13758931085) (lf 7449976913)) (node (node (lf 5704425491) (lf 11274936360) (lf 5704425491) (lf 5704425491)) (lf 4362477613) (lf 119311441649815) (lf 139105000063196)) (node (node (lf 7969822190145161560200) (lf 16912449603) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1531963) (lf 139103053652125) (lf 3211559)) (node (lf 123705863954589) (lf 106115691389105) (lf 108203214782563847118798886) (lf 3490135))) (node (node (node (lf 95118293049477) (lf 14228185172) (lf 95118293049477) (lf 95118293049477)) (lf 10994736881380318609451) (lf 663629) (lf 1007667)) (node (node (lf 954848893111279762) (lf 117659287601196) (lf 954848893111279762) (lf 954848893111279762)) (lf 864788446778294416) (lf 5973385241) (lf 140204511576254)) (node (node (lf 121506840682651) (lf 117661971955796) (lf 121506840682651) (lf 121506840682651)) (lf 483373) (lf 140202833862875) (lf 3506485)) (node (lf 11476967587) (lf 1859779) (lf 7047274537) (lf 3359079)))) (node (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 12101532530699875680264) (lf 8389500973)) (node (node (lf 3288473609) (lf 13892780056) (lf 3288473609) (lf 3288473609)) (lf 130303739076749) (lf 14698569875) (lf 1900728)) (node (node (lf 118209782161559) (lf 12482895930) (lf 118209782161559) (lf 118209782161559)) (lf 34638307581975) (lf 14698569883) (lf 3244303)) (node (lf 10805829787) (lf 34638576148511) (lf 123710025179297) (lf 3473729))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (lf 127005875364007) (lf 1925339) (lf 7449927727)) (node (node (lf 1812127763) (lf 116558702215196) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 972894631594852500) (lf 17114816747)) (node (node (lf 10330573015638421438472) (lf 138551351017536) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 855784546461073558) (lf 123709890977949) (lf 3244315)) (node (lf 35736342732825) (lf 140200686117023) (lf 15638225093) (lf 3260747))) (node (node (node (lf 84122371432581) (lf 12482723847) (lf 84122371432581) (lf 84122371432581)) (lf 101716705222823) (lf 8707854109071898083468) (lf 1657385143260479568)) (node (node (lf 46730922074117) (lf 123156577386536) (lf 46730922074117) (lf 46730922074117)) (lf 4362477585) (lf 972895731106496662) (lf 69826975227999)) (node (node (lf 10404369013426501148690) (lf 14227767375) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015911276699) (lf 1826911) (lf 3408169)) (node (lf 123705863938201) (lf 106115624272048) (lf 131407277777095) (lf 3162463))) (node (node (node (lf 647185) (lf 15033491552) (lf 647185) (lf 647185)) (lf 129205167038635) (lf 663569) (lf 13651140118577370775602)) (node (node (lf 1237015) (lf 139649520484396) (lf 1237015) (lf 1237015)) (lf 417827) (lf 119311441764505) (lf 3187075)) (node (node (lf 720662262378037388) (lf 139652204838996) (lf 720662262378037388) (lf 720662262378037388)) (lf 532509) (lf 140202699612375) (lf 3424567)) (node (lf 8338730055520019054755) (lf 11953868503918561476612) (lf 15638257833) (lf 3506535))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2751766533) (lf 954875284410613892) (lf 109412288176133265261609002)) (node (node (lf 1433745) (lf 17046683655) (lf 1433745) (lf 1433745)) (lf 3020251173) (lf 1728595) (lf 1859763)) (node (node (lf 47830836387863) (lf 12214460470) (lf 47830836387863) (lf 47830836387863)) (lf 12550856883) (lf 15101272217) (lf 3285391)) (node (node (lf 1302559) (lf 126458870415456) (lf 1302559) (lf 1302559)) (lf 1024029) (lf 9371954918370892693662) (lf 3391803))) (node (node (node (lf 78582687194285503361908741) (lf 3449251) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540153895) (lf 745549) (lf 139104127639725)) (node (node (lf 9731940489) (lf 138548666662936) (lf 9731940489) (lf 9731940489)) (lf 1062946280693858444) (lf 12544200349672429731860) (lf 2056315)) (node (node (lf 7896026205551422750854) (lf 126456320278586) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107957927) (lf 51133398294557) (lf 3522835)) (node (lf 12819095707) (lf 69823216672799) (lf 1013430876934635680) (lf 3342661))) (node (node (node (lf 1368199) (lf 3539327) (lf 1368199) (lf 1368199)) (lf 1384489) (lf 6241755205) (lf 131407411994799)) (node (node (lf 10403111059) (lf 139648446742556) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 103367511432038939215151126) (lf 2072701)) (node (node (lf 119307817394325) (lf 14228676692) (lf 119307817394325) (lf 119307817394325)) (lf 12416639145) (lf 123709890928797) (lf 3473693)) (node (lf 53328528744465) (lf 140200551866527) (lf 127558517031076) (lf 3473749))) (node (node (node (lf 756683911430455428) (lf 1105987) (lf 756683911430455428) (lf 756683911430455428)) (lf 8560118009301034123428) (lf 909391) (lf 1657384043480219696)) (node (node (lf 117108257235091) (lf 102266124582956) (lf 117108257235091) (lf 117108257235091)) (lf 97318390276241) (lf 5973401685) (lf 14093884496544902398014)) (node (node (lf 981871590655615122) (lf 15034081376) (lf 981871590655615122) (lf 981871590655615122)) (lf 855786745484361882) (lf 69825498701855) (lf 3309867)) (node (lf 123708011454617) (lf 565315) (lf 1071984270166999238) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (lf 11342749859) (lf 963883583311200390) (lf 16040943787)) (node (node (lf 1695903) (lf 94568200896536) (lf 1695903) (lf 1695903)) (lf 90673421184014633310388236) (lf 6107619411) (lf 8523800663)) (node (node (lf 84022336846697872777953286) (lf 123157516910646) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550824083) (lf 104576584825608357357961242) (lf 3449251)) (node (node (lf 6375612447) (lf 139653412798566) (lf 6375612447) (lf 6375612447)) (lf 69823350956091) (lf 53332690018337) (lf 3326269))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (lf 88859811084653856798556166) (lf 1679555) (lf 139104127393965)) (node (node (lf 11879456905) (lf 100066027552796) (lf 11879456905) (lf 11879456905)) (lf 4228243495) (lf 119311307530437) (lf 8523833451)) (node (node (lf 18143619768329) (lf 13087801408) (lf 18143619768329) (lf 18143619768329)) (lf 105015642841239) (lf 68725987057741) (lf 3375385)) (node (lf 14966841503) (lf 106115691405487) (lf 1892579) (lf 3424585))) (node (node (node (lf 22541666164741) (lf 10470088732) (lf 22541666164741) (lf 22541666164741)) (lf 57727112224777) (lf 14027432077) (lf 1076488969238724782)) (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (lf 3288719401) (lf 119311441748167) (lf 139105000063196)) (node (node (lf 7969822190145161576596) (lf 15033983072) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12953526425) (lf 139103053717709) (lf 3277089)) (node (lf 87046201075363972919820304) (lf 4362592305) (lf 61029808365639) (lf 3408215))) (node (node (node (lf 95117487743109) (lf 1105999) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034107016) (lf 1958095) (lf 974899)) (node (node (lf 117108257235077) (lf 11543371820) (lf 117108257235077) (lf 117108257235077)) (lf 797232803100295312) (lf 5973401625) (lf 140204578824415)) (node (node (lf 85837127537679366701088780) (lf 16913129596) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1126002723126591642) (lf 105785658228184424664121374) (lf 3391797)) (node (lf 2617548835) (lf 1614019) (lf 1071983720075411622) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (lf 11342749829) (lf 5436383241) (lf 8389501035)) (node (node (lf 2214731789) (lf 10201096216) (lf 2214731789) (lf 2214731789)) (lf 95119232770189) (lf 14295916691) (lf 7986667575)) (node (node (lf 118207768879251) (lf 105565599039546) (lf 118207768879251) (lf 118207768879251)) (lf 303125) (lf 14832853147) (lf 3547567)) (node (lf 6375596055) (lf 69823350956079) (lf 12986944728738600517664) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338443943) (lf 1925327) (lf 8523735147)) (node (node (lf 7674638256168252833928) (lf 13087506460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 119311307415701) (lf 16980599019)) (node (node (lf 10330573015638421454868) (lf 117660629778496) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 855785096552530070) (lf 68725718556701) (lf 3490073)) (node (lf 53328528793625) (lf 106115691372703) (lf 15504007331) (lf 3162443))) (node (node (node (lf 1677860873) (lf 11543830572) (lf 1677860873) (lf 1677860873)) (lf 10920940892388331929608) (lf 15906611405) (lf 7449976881)) (node (node (lf 1946361877) (lf 13892911144) (lf 1946361877) (lf 1946361877)) (lf 3288702993) (lf 122609976631495) (lf 16980476124)) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (lf 8254873627) (lf 9298167940976811344076) (lf 3309863)) (node (lf 106113677910169) (lf 106115691389089) (lf 108203214755541699262988326) (lf 3539287))) (node (node (node (lf 112710479093893) (lf 14362001415) (lf 112710479093893) (lf 112710479093893)) (lf 102816082665643) (lf 6510223437) (lf 811091)) (node (node (lf 954846693886673028) (lf 123156845821996) (lf 954846693886673028) (lf 954846693886673028)) (lf 1466419) (lf 6510288921) (lf 140203706269886)) (node (node (lf 86322065875085) (lf 123159530176596) (lf 86322065875085) (lf 86322065875085)) (lf 483357) (lf 140202833862871) (lf 3522869)) (node (lf 11476983971) (lf 1613893) (lf 7047274537) (lf 3408231)))) (node (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (lf 30239321546787) (lf 12101532535097922191368) (lf 7315497005)) (node (node (lf 5435957257) (lf 116558433779736) (lf 5435957257) (lf 5435957257)) (lf 792728653582860428) (lf 8043744303020015894674) (lf 1769656)) (node (node (lf 118209782145171) (lf 13893058618) (lf 118209782145171) (lf 118209782145171)) (lf 11437512784544503578662) (lf 9224371956933029675162) (lf 3260687)) (node (lf 10805829783) (lf 69823216705591) (lf 1013431976714764496) (lf 3506497))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (lf 6715398561535624495238) (lf 1053962173398220994) (lf 8523735087)) (node (node (lf 82814444134824463330082835) (lf 117658213859356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226795) (lf 990909030104334484) (lf 17114816731)) (node (node (lf 119307280507029) (lf 139650862661696) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719529) (lf 139103053766869) (lf 3277083)) (node (lf 53328528777241) (lf 105015911309487) (lf 15906709701) (lf 3342667))) (node (node (node (lf 92918464454789) (lf 12483354682) (lf 92918464454789) (lf 92918464454789)) (lf 101716168335497) (lf 1695823) (lf 1657385143260479536)) (node (node (lf 5704458261) (lf 126455112319016) (lf 5704458261) (lf 5704458261)) (lf 97318524526761) (lf 999917878962077846) (lf 69826975096895)) (node (node (lf 102815008792731) (lf 14228774996) (lf 102815008792731) (lf 102815008792731)) (lf 105015911211163) (lf 53332690034775) (lf 3424553)) (node (lf 106113677893777) (lf 106115624272032) (lf 131407277777063) (lf 3211615))) (node (node (node (lf 647199) (lf 15435874311) (lf 647199) (lf 647199)) (lf 129205167022243) (lf 6510223377) (lf 2056419)) (node (node (lf 17044108140563) (lf 102266795671606) (lf 17044108140563) (lf 17044108140563)) (lf 417811) (lf 15101272279) (lf 3195139)) (node (node (lf 990879889489084564) (lf 123159664394326) (lf 990879889489084564) (lf 990879889489084564)) (lf 1024065) (lf 140202699612319) (lf 3473719)) (node (lf 1351717) (lf 14295867589) (lf 15638257833) (lf 3539303))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x158c4914b4580e205f25a1c38b07c12d061d983e093b320f44ec455b82d6156a59fca4701260b841f0476186321d841294b3d822e136a59dc6150b952ce624484a6962f2c5c0664b378a26144426c4b3581fa0cea1dac3b7076a024a50dc2eb14352cce183836a966319b42534b2f89121322596c4790ccd2cae2d785e6965303f426d491b90be024a0f0c6c112360782593c60f05012c9610b85c4841b083413c829e9647123c2af84c496431aa43734b1f80e207640c246fb90521bec00347a5904a1e9258ec10102712c6e2db868a9633106426287d18f9a1eaa387c70f0fa12a3e34083f30da61b442898a8e962f05fc0be851308b2155a513c33f144d2c5626e84df09321612589c98f0d2a2452588c9850d2e2452587c4ff09b52c364d5875a8f7f0dfc49f442b8f7e10aa352c34d0d492c2e17c83229613154c25d4b0788f61082510c339066e0b0c5104b058fd6166a581c5f307f62bfc2eb85d304522c0631a89a095ff16ac2d689a095fb14ac2534afb8ce6129a57cc10502021c0a57bc2f906311f0e3e1841f10621eb257ac21d06712bce02d8af188f2108a50ec3190cf6129a3b0ca1d0ec12bbe27f869e95db042434b832095d718042e34ae985d20b840494ae7837e166a399c733104e1fac572c4f715952ad627b8ab48e73209c39947178e2e1ce238dc71b01012b8e1a789ae95c30d444d74adf818605a256ec1a902d12b6e03c82a48e231c443b04ad984720cd256bc1b315ab0e2c1ef475f904e1d7a569c4550b912b4606c8ab4934b09641e989a50ebd2b3e23c81c908460f4c566c9a50f5d2b2e23c859a8f771eec2154ac983922b1e16c805b04b204f4562c761102e1cd24e0c9c10f852b0e2c681369583037c55fc4f3039204da525c5010d41265635a86b70d7624ac4ad8973132a292a55ec34f1577140434f4ab5837e2ad255cc3f709592ade27a8ab580b604f2559c3491563141c34f4aaf83fe0c62556c5fd0b89099606f84a882830504132499592e6256c1bb8375118e23f44ca862f0dad2aae11883348f7b0ffc2e4470788561c1c3de4aa980f20a9a553c22307360c7a39bc7f10e6d2a964d28732954714045044aa184fa0a9254fca87042e09ac2e285c708a600b42034a9d8bf211e42104a9b823a0ce254cc695044e0c7a54bc36906ce1b140d28166952b089c2fb825495271a4c31d85630cca131440787cd907a1f32548c307075a0daa547c4570c1610fa546c51702cd1e4e38f880d0f252a2e300821704d52a260598092950f085c20285c68bcb17941344a858ae6126426c4a838232024a540c9a7105929fe07784bc8f6f02cc15d80928dfb1bf43db842a94fb20ac37f4a7b8c12194416382c106d129e634883950c7617d44cb4a77813a026c1e94a758352146c2c246eb8912131a374c6eb0cd21ba2539c66f0cea1b9a3e2c8270f8929c6348839f064129be532809314db057c1e0836a94cb09dc5324a6b869e1a7a534c63b0cb9299e33f86d48f731ee42154a65877e0da2531c15f0361298647f837511c9297e1e283c7012529762bb86f494b709e41b74a5981da295e2a984930975295635d86c1132128a61d78a2894a7158c3734a51833a28ee1b5836f034228ea527c3c3066d2936076814c94971adc35c843e94930dec1b988e6948f0eec1de809293fb14ac2cd47f593fa1fd2522c3ad066d290e1bf88a694830dec51fc37f11f528f6187830d003528ee15f8092947316bc2e14a378c5617123a2c8310e8928d622984510d9d28ce35a86ce946308c41848338945f1ddc18c4a2d83ce141c0a94a2b87721bca514c3b10125289e11a8a25876a0cea511c2b9144306840494a1f85c608d41364a1d8e221dca50dc2e3012528661d9836a942f125425d470f8e1e1faa50ac48909511cee415873a8ed720c43b549e793ce1f0a509c62b0da1251e4a3801a942321d44af8092941f125c0664a0d9236217c00d4a0b8d6a1bc2504c5fb0d35281e3718a0590761f9a501c9a70eb528060d4816693ff13ec34f49fd907a203a4fdc1370ef31de441e872e93f30204215871b10561ee24fbc685095e171a4fac547097527ce2a986d293e31ad436849ef8a8a12ea4f6c5fb0d3927ae3cf87ef8fe21fba4f4c5050d4120be41789e790621fa24f2c49309b9278e4d9881093c3197c37189df9076203a3fcc8270ff11e0e38b8782907720f441d49dd8ff2209c42049db8d761a2a4ecc7f50ba9275e2d785fd0bd127560d280c70245274e31d865e93a3157437149cf90821df6413877c939b21044e5c8270fa1272624a868a938f185436849c5844e17523bbc7170eed270e24984d8938320c439849bf8e2a1dd240ec81d0cf926f60ff85c493771a542ea8679064526e603882a68e471ea4386c0810e1a1c8a4dbc071012526d60fb82448f930fdc25447158e2a1f220fac2a7054607d414149b3906220ba4d8c349135f141434f49ad893a1a2a4d5c83d0fe926a63cb89a7907a1de24d2c8270f351c0e00380810dfe20ac38d4701800e1c0c38047a18e2e1e824d1c8310f852686003842b0e0220943dd499f8a8a1b3a3b8c70f0ee126760b1836e8edf20c43b7499b86be0a8a0f0c6bd0d7e10fa0eac1e103aa024a4ccc1e307c110ee21d801a932f089c2ea8679063d26562a18555087d264e115863d0ba914c623b85310b35) (q (ReplayFast.packedGroup 6 0x2cc62798589037e2cc25f2c37511e21b5c36986b70d7218a45e1c00f17852f8e31586d697c30dd44744bdf891a129a5eec9950da52f6e00c8017001e20125ecc7650f692f5e5e5813c97ab14a42cd4bd38d22088c31f831f17a3273c3724bb997720dd44474bb9913a2ee25e7cbcd06e624a25e6c37314922ed648f8bb4959f016c16c85f9159d2f2e3a48734976b2f145da4bb9978a2ee25e4c47713f12f1e2ae840909bd2f1636986d70d6e1ae4317800e9787005c00c87dc97830f4c3cd879f0e722efe3d787ef177b13cc02d85f908f22adc2118bbb8946166a582c1bf0a5a13cc5828ad097731b4c36b86b70d7218bc5dbc019002e20325dac6d30dae1adc35c862f1767006400b8a0c976310245d7c05b15392eb600c80170ff52cc606c813d026e013c02a8bad0a5a166c256846107ce2ea4598831e975b25344b2898b17522e5a5d5c05b09ee2a7241ec01910792ea61118ba8974f016c5d34ba9843e2be25d3c1390ef229c25d2c3fb09592e8e02d8138960b11e439c8b0497431d7c409472388c61c8c2064b9f8bf616bc5cec5c70b8a2e6e2298406973302141774b978d220c7a5cac6450bcd2e4e46a88d10e052e460d280c7024d2e3e038829e971b1a0425d433385ce0b7c1994b8b875a0d041ed8ae902322e1a5c4c2e506960f6a5c1c27916ee00625a7c30f16d2005a581c30f169215440b080170d860daa564c6c50a3d29462d8868a94330c3c1868438941f058c3628a90936b0bf417f870092b7255c22c82a308aa12fa4abc45708a612fa427c6c5109e0daa4a9c3070786253e36083689297017c05b49478d822862482c2e105d22412497c30f141d2416514809311db057c1b348d38a2e1b14432c865116f0c341b748998d0212f227ec155029613f409348758d1212fa438c2f9064121a617c831e90cb1b1421c884f061e0dba427c165087120f600b881e90631a24186882b87de12fa414c93304fa003c499827904fa005c40248278d2a2c0a412c4f71591208e0448a5090431a5c5c1401b90fa006a40ac88510292036425880c9013216c404480590c6201240fc875128d200e43c88029003220440047fb909e1fea3f8c8890fe11f8e42987e28fbb215c3ee443f90e210fa3cac0390f290fc602483f0902f011c4da440f88d6103a208c46b0821103623183e9081910fe434843e8033006421f400f801e10fa00bc017087d006e4a7801a902b255c00d480d9132006a404c90500352016497801a9007252c00d480192a6006a3fdc8b700351fc64ad801a8fc7234c00d47dd91da006a3cac865003510e621c801a87e30fc400d43f387e6006a217c42f00350fbe1f7801a87eb0fd400d470b8f2a1c2a3c7c7950f1d1da63ca87688eb31e543ac47418f2a1d02040c7e30101001e3f180068e0b2034382472b904a1caa3dcc82b0f711bfe41586fe8fb320ac40447a390521f720cdc7a3033502fe3d180be8ecb1e8c3b24727904e1c9a3d7c8270f5d1c9641887248e3b20c438e41f1906207c23c3c8310f0d143e3f8850e804f1fc401347d58fe21f523d9c7f10f651c8640b87208f63205c40a4751902e1fea3a4c8170f61181e41e86068e2720f4389467d904619f2393c8210cf91c9640f867c8c0f20043034721900a181a38ec8030c0d143e3ec850e83e31d440f8419b8e92066a05fc727017d1c4e39280be81031c8404047098e3a0202013c713004d001e38480068e0b1c14003470b8e16001a581c3f91605104e2758412947b10e451e4aff85b22d3a564c5f915912be601e8af8958f17e45634a9f801e2a7a537c30714dd0fb61f68afe95a313c45684a7b88de29ea528c08f14a12e0e2748b82970f0c1c19b49938d2a264a550c627154129961838a6494e30c045384a1f867e287a516c34f145908b601f822c821f00f4087422f807e08ba321c4670c8515c623285708adb11942b6456f88ca15ba1fec3e707f91036020840c822700f40894111807a044238fc3c30e3d1ede23787b6880f0fbc20340678086019a032c04300c912162348484890711a42414125808a0492093c045024d048e0228122936b0af44da4241808e0902327c46f0c9d08fe023823e848b011c122458588da161224fc3f3093d1936237864c8ca311bc328458388da160a2c3c46d0b0d103e1f8840e8487011c121441187e21042034c04300d12c9e1608b2694eb11b453a49d5808a27525c2c5770b412e0e2448109098d0db61b6808094fb001c53e87288e3f1b0437c43a98e3e0ea237fc6ff000d2e06113825496ff1974333863705b627e25bec55d0df11e1641e8784944702cc511481d907a20725bdc21d06452de613c836896ef1b0c1b44b7586be0a7a5b9c121066d2dc634186f48a2b145428886f488b3115c22c82a296df0114023833c96db1a0c19a43339236024c1838045008e0cca48dc91f12352dae1838b698d8609f41b44b67815e00da5b2c6c30c121bca5b1c1f90d152d861c3837911612d7e1d986f696bb0b941f24b5b8ad615a44fc47198e320202209c593082613125acc081039a1c6638c88290e952d5e10a85ca96ab18cc3324b5388da11a42d24b51844e18ec2ec4b4f859e0b6c3c9c3ab0e3f1e4c040436d901a1c7a1b3c36d0d060d9a5a6c4570aad2d2e17c8a98947b145c5a4817d00ea28f25a4c5150a2e0daa5a3c9251256) (ReplayFast.packedGroup 6 0x13d41f483eb07ce1f0c1324c7f8e921f1a62dc4e916712ef6279847f038e27f2302c4f500b614ac23c8c7f0d9a0fe44168839106620d441b87170f5e1ec43f78bbd153a199c32e859318b606dc16787230e36122434b855f0f72181440e4c81873e0c045e789cf15d931fe295847918fb1b342118c7b8f5e20ca63cc34307720f7a63bc4f315f90e76180839f1532273c5d9439b873a0e6c3844c7590661f142564c7385d226e2638c18b032e165a637c18b02712d0e1658b42954f0c045534c6d8cee175a635c31d04ad30a63dc8c3d185227e2634c71b04021bfa633c301153131960db81050275318e1ed8b7315d131861dc833698bf14d462ec61b0d99316e16d80a30ccd31661f583e70949315e23084670cb92ae630a86cb1572172262ac8ef10aa23ac4fc4c5389321a2a628c0570279313e18f8ba9064131362d985c8989701d401b4c4984b207bc12b4c4792de00640078017102931162ae86e6907b257c41e4bb78d721adc44e800f176d310e12a8af581fa2bd20ddc055037604f2620c2cb07c130fe16982d911d130f61d383a50e352ede44e86b70d722eda3a5c6670e9611fc38d45399862129c38385388c731bfc380871b0c721eea61dc5230b2d30e601e803b02751e361f983f50d15001e003878c8fb7118423285988e0f129c22384a88a731c1c3ed8538986f0fac1f384a8986b23f4619c62b0da930c6245850d094d30be244848d14fa044a38cc18d031e1b9a0e7c719039d30b623384650dc5302e359856718151d2e333865f08ee1d2a615c6b3074230a631f86e494cf299c2e449d384a2274c4704c2191ae30824e9c9d31199309e2cd8417095930961bb88aa93a7235c36b86d30d6e1ae41ba88c9178a18bc4e94c238c6617a2610c00f13a7006400b87e284a309444e98c208ecf06fc29684790ecd30864898929183a0d0c60fc88512de0dd453088fa983b0dcc49e4c1b84e630661c583da982f17e45964c158c761a343714c13818603da608c5990cb21ba2607c48b0a46129a606c6650b221ba2605c3a30dcd27862fa863b13c130264ef865e97cb1adc31186d4907b003c41e49d384a2274a5e6c34314c30f941ef83b715d1274e5878bcd17c6274c1698a6093a7274c1028a6197ca239a4e9ca610bf617c45f2892716621d7c40986d70da618544e98994980f03f419e4a61980a0dd45308c03122d301647488e518070d0c34e4bdb92662f6a5d6c00f1759300601e803b02712ffe1028b3097df2fbc26e4b358716087459a4bfd8f2e20ec3744bfb8ace044a5fcc39707321c225fbc6090c9d2fd60e481bd11812fce4848019001e005c4044bc185b207245e04bf18f9a1cba5dfc4790cca206c40988190e2e2efa5f7c1210b0a13623b3c7670cc92fae3f7881897cf13cc06c852d094d2f761618240979f1acc1704bb98b5e17ec2e24bb38d6609ca5c2c5e70bd60b143284b0f9772224a4e6c6e3139a1312578c2bb0c9d294e291852908551e8e30a86330cbd1e1e2ae84710b451d9e40c87ef0b351d2e31b87b88adf16bc3a487b10cce199430a86330b86179c1fb840908310b863478a5284e71a3431d86e484a32f3c128897b127a229c49488850602037c139899105c226245c289830d2e04241bb856f06460874113898d0b5e17ec20785ea8adf042424484e90ef61e044d187370faa129c09c81371042143402a818f039e15bc3d1874a85c324a42c488a712f60c043b382e113061a5c0848323044e26342848a088a63042424484f30eda1dd43e687370e2a1e1a170caf107162c3c0ff820511f613cc442896f0bf211e41f082cb05c22ba42c086f50dee1af4319864f0cca14c45d3c7af10252c3e26188831587037c18c87730e22016c54a8ac295e31d9c27980df12da25544418aed1532263402d85f908f217ec2d78ac303fe080410385310b8a1ed43d986150e2e206432e866717d204e41568af89587037c18c87750ee61cdc3d9871109e62fa402d85f9156e095454e81b704461c8a3b3c4f301be1dec3bf87810ede1c443a48737063207fc10082070ecd1e1e4108ac3094d1d9e5f4896d12aa14c44c6805b0bea089c09c8257059e2be2298c5fb0b5e171c1fb805b0bf22bc2139c0df0db209cc1cf86b30d220c0429885a10aba1b9c423878315321cfe504898c8a63138c27f898302122e9a139c989132225b44aa88830a620dd4139453189e60e7c359869106022a6418f898d043a016c2d785fb0bd217ac31984090dca2a743d7884084e7037c180839f0d662f4c27986910ef61e044d3877d0ede1e1c4d187370a62210418c8be90dce1b9410082070ace158431b8beb02b216345ef425197ce24844498bb511ce0be406f820506321dd43b987370e2209cc5da825111cd0d660078bb284a30b4c12884f51745094618e805b04a109ce5da88e7040a0be406f83190eea1ecc39b876d1076269c5ee8a99124e2bb4491869106420c7c07e821d00b613d455b86d30cfe1a0435386e70dca157431984e1161e17a420489250be21644210415981020db43b3873f04e605641ac4bed8ac2159c4fc4be980aa071c09e4b3180b62fa2298c52d037e2f4c27986910e5e1f043f38b310a62165c2cd877d0ac2210437286370ace11fc4fc4beb827a04dc02a8af88e271234080871297d317e412c4b8589fe2e125f3cbe317c9))) (q (q (ReplayFast.packedGroup 6 0x7cc6464ced806a101a5dac40b0ba5149e2ff869c81f7149c48b837d149222c407d8627176933ae3c4866493d71bc4379855d071616644f583d299c31c2c3d34cd588f217e43324cc78d7214fc3694bb5923e2ed43178cf6968f2ed44734b439346129a2e0c1c907a5149e5a185c10a4d2a4e23c866719c2206a2e0cceb0b7617023c4c7f50ba5149e3c48cd51526149c466834d0a121a7a293c9211526224c3c48923168617c466a892510ba246448e85fb19da249c45880d9037e149c55b4a9394d633544928b4308f21e24491834f13da249c2058cf9119a1414490848909c617c45a3862b198e188c47386b905a61b4c549851112561bc437a8cfb8776193a5a3ccd5124a29ac282892119da22c429684790f12248c1a789ed124e1a4c27186d113e21a9c4ca8b470c76281a67cc601168533462e987fd0ff21f5442084c50ce632423c4c789157a224a3c4cb430f12180446640fb923e1b5c36885430aaa334207ac0f5001603ea52bc1df05d60f923c4c78911fe32ac27d892114ae22c4676cced0da61b5c35c8cc699db247c2a18555198e0d6435b86d094af335458289248f131e2406780d701be22c449084fb14ad1e2666a8925168617ec49382270d2a0be42f883cd0d8e217448c891d00b613dc683810119f20c641028201040e239c37d8ced0f122484582838899f30be427b82270d2a016c683876d0eea1dcc4d387370e222a645f48a9504ae080410382ab15f12d0e66a892510ba300c47f82f91686249c34d869d069e0d3444988cd19f6248c27d892119f22b0a67dcb43124e1a741a688cd069e224c34d84e3180623fc48f885f09861a5c0848cfb1242103c02d8d0b019e340467586d30d021ae435b895706b1342e17c8d071a0b08746624cfb85f2335449280df0a6233e418c4b43980623fc17c8cfb19aa249434e834f069a224c466822700b634144918b431242342627d869a96871a741a78893069a233402d8c0311fe089c66a892509ee1a5417c8cfb079a1b1c42e891901be341c0808d090e6e2b4409e81b31a161db43b989a70e222a645a182569a17037c18c82050402081c003c0070711342602d822705f2246448e87810ec62a6412b8a950556080410382db15f1341e19187790271341627b869508160424191877f0f021d2439b87d5084204ec2c884ca9a0714b467f4d018a0a154c44980d7116133fe24484a719fe131267dccfb0be6249a67fc9a30f9d33f61a6869c99f727b41a685f9119933e60ff8205177218ac4734cf78a860d6267ac5fb191533ce1698b3099e3140c34d4cef858e193a670c7651661334635b8358998314b423c84f1038633422e0cceb0b82188c6708cc10da533b66758bb50c4e3302675c6d10dae1adc6604ce983920b6402d84790bf204f439a87390f621e6c3f5866507a61b842cc4ce7898e2fc409b4ce58bea089c31d8323194a1752671c99315f1338648f86b90d6e331c3de83589983247c29f8cc099bf1ad43454cdd837e04da64ec40b1939336e22885ca99b31f543fe4cd7939e09ca66ac91f19aa1ae435b8cc706b2152436b4cd58da61b4429d8cc699a715143694cd18b362fac3334acf89ee2b3a667c7490fd9333616c8b3099970844664c2190875331e48f86230c520d62662c5af0bd5330e34484ba9983153c1ac4cbf8f621e7265ec379122d32ee27d89c299730b0c65bc2c50de532b615e8cac996b32cc40a8b79861a2de2659c30f02c20daa658c3d30f3e1fbc657c4790b3120865768c89104132b60fb828099570d0c34f47878f0e32a630088e0992b0be41ca832098d313fc2bb84d909be1a0424d8aef14ba0d1c0d58122983f0df449e4787995217c444285fb131a104460f87370f661c543ea805b09ea036455b8139036603f43c3898309fe1374243816d094d1e1e27a86930912102c62d8421098a14843c34c1f80b613d42fd88850822263465480d90be21e043b1837d127a31a455b81bb027206cc07e8c95130604244898343183e24a4522c3071489325607e805b12da255444184ff190a137c489857705f22a6454a81011322081c10086ff187931a602d896d12aa220c65582db059e149c4c18c8512261a5411382f906462a540828101040e31a2293c73113461cbc3e6871709ea036434984890816316c50a8707165e149c1fd810307da3252655c7350e921cbc3e6805b09ea25b44aa88831662095c6248207044e08944898c8513061a4c2058b2f084211f464f4b0187da175c2e98221160132a64c4852d037e13cc06c860111c22b2c3f98717156d329e1138a990bb232963a8877e994719d43724a8386820ed419a8337047a2a0a650c30906160fba64fc10702061c0a181c303060a1bfa64ec6950bee327433c8677153232242624c9d8d2a089c2eb87ff0ffa1e0c3ea8a990cf6131264dc577138532663718c9793be1972324c6490de5325620584f500b61ed43eb87ff083e108459785d70ba60fec1fc847d0206041c110863899271ce43f54c918d1e158c3714c8f89e212b460783f913f132362f585e7058a08fa645c4ff0d3527064e08138973717ec5cd4c898faa1e025cdc5af0bd6179c325823f001a07cc5dc8b9b0b8d321e4ef8664990b0d0c5774a07940e164a641c98715de260250ac4e9142918162fc85cd177218543024c7589e614ac63a86cc8f87) (ReplayFast.packedGroup 6 0x26ac2ea863b12562dc449089e501fa2c2a052c0a51ae623fc01182270bee365c491805b0b9a217c20886951aa2245c33c86710b9e11f40f082570eb6269c41d832301fa279426f89210aba2dc46ce41e1923a21746b988ff0046173442f841100b617dc1138d97124619e433880a50b9e11f46a689a30b5a19dc2d486950252247c16d82cf1b320c8c3be88411b36361c4908493138634ec2ae81ad097a048c1ff80c90d1607846cec6e31255361e6b988ff0cf2089c011869506461df4420847d0b5a19c42fb805b1aa2245c42e8919123a13d45b88d071256361c61e82729b3735cc47f8679044e008c34a85cd10be10442fb8d97124619dc2d6847d123a217402d8671014a173c6a689a305b60b3c6cc83230efa21046a889171232279426f89210aba13d45b88d071256361c61e86ec9b33008c6b988ff1232247407e8af913ca248427a80dd07f612a26a6c2270d2a1dec3ae883f06462a6412b80fd020a2bfc4e884de88fb16b433c8d7311fe008c11385f71b2e248c02d869501f624a448c891d09c613ec27f8921124a11e423e877b0eba1eb43f483231532095c12a8423177a0aac0128af888fb03ec4948677004610764d18d98814b35cc47f8023044e17dc6cb892300b6173442f84110d2a354442e891d014a175c2ec86790ce218cc20e82570eb61d8c4d387b306462a6407e838b056618ec4958d4d0de611f4340842109c613726ccc0df18ed10761568d7311fe008c11385f71b2e248c02d8d5101f624a442e891d0cb20b6c31d86571a9a1dec3bf89b30e921b3420e84210a420fdc27184f51a2e24826a6c2270d2a0c8c54c81050f2502966b988ff05f217dc0118d7311fe016c11387ff0eca095412b87fd0f661e0c6cb89230b9a217c208869506462a6407e80a509c613d44f28920814b0aac6b988ff0046016c48c891d083e108401280a51a99365e34a810909de102c6ca84c90cf619dc1918ca50bad365634a87d70fa61e0c3a883230cf2175a6c9c57709b2137c340849b024606ac37a4d9189e614ac2cb4d89844e36241394d8f8e2e211a502c6e7140a165a6c6c49309f632ec4f28d3b035a12ec6c5c5110b0936264e783249b0f034c06e86fe974f199c5d3842298d71c5c3b28c6b027536162bb84ff09bd3026139863b1811360e3d8865e97a31a442f585e7043a18cc5e8886896bb03b426040239126008c466835101f62d744944d818c021a826bfc5af0b6609126bec5ff0d4135ee1a88d6e96bb0dfc1c28b61122e239c0ed8b5c8047224c07d892900460d3c6a547a397721e8c2f44d799346129257ec2d904a5008e44980231576248a4f1c6a90d9a278c5344023848e35cc42f84c3081e008c49385fb0b5e209c2f58c8d0a0a00340f98b9c904f17ec35047d18fa2132a011c69f09c6141c49285051242122407d89290bee35cc47f8697081614ac4138afd019e12941fc8d790fa61fb426480fd0d3a008c23c8a9d13fa012c0d9814a9af3249420585f71ae623fc113869710ba246448e87490ea2175c2ec85ab081611e454e863d00b235dc6a9cd530b2535de2b2855f13f1209e2448925081635cc47f869710ba246448e87c10f8e1f344d5874909922c8c0858479104e10626bac7510f8d2c060cf81a3160135ce07d8929123e217c1bf8b61070a245c4738343179a350e0ef81d3076a350a6b8c3471adf180434e4569868e149a247c48f0ad21a3c31d840b139935b61fb84be9ad717d431e86649ad31aa431d86e29acf18fc31b89f89acb122406f8afc9ac700a4018826a9ac3180410a82669abf11e42f98a689abb0a9c14f860b0505356e2ff85ec9ab312b463fcc7f08452d0e5a187e89aaf1804172821504de31cc2e5802d00c933ae02c847d1aaa2e9c332410f8be6102c31e8cea817702ec0874d558be6102c21044138fde104c252482f8d9a20bc2c94d538e1e13126a8c0fb06fe24a26a5c37f122d35263b9871119992dc634f8cab069a0d3c47f88cd1126037c34d8919123a13d402d8d4b1a920b6c1678b711a9f016c17c8695044e2a5468382071a9b080457c4d4b80b613d406f80fb1252217c3ae876313461cdc09c80fd021217ec491841109ba137c243857718ee24926a4c257044e2dc62fd892696032dc419b402381f624a4490852b0912102c34985f110ba246448e87ab0f5a1f344d589a3165e2c8c57e84a50c0202ec1fc8023160223326a3c30904760cf26a2c34318f20ee40e98d4395d20f726a0c4070c52114469fc6d50cfe171269ec5b30b8e1714314840693f727ec4384d3b89ba13640d680c1024534e669587ea9a6f18cc69ac6e913be3352699c7830fe534c613986710ba534be32c8bc90d5e1b92696c79b0fd6204c42083d30dd20b840dc81cb0c7e18dc35889f90e962f24224859299f31e043be87d5108233e2695c75f0e7204f4694c31704b1349e26f84dd162a1a240d78b729a4b16bc21986231a472ee4676cced0b85346e3158d1a9a430f4c65f86629777072423c82dd00ae0f4c3cd879f0e721ebc3f7813d1776106a643c3970c7e0b4464386e89a3f279c2524d138d5e344a68ec4890989346e10a8bb89a330e5c16883d29a2f124c25c4d158c7609cc37486af17d9344e35889f89a2319dc2e94d0f8b6a1a2a686c6b10dc52f2623f8bc89a03035c55a4cf9898e19cc1704cf78bd6)) (q (ReplayFast.packedGroup 6 0x14e62328538977f17e45df463988ce18e2561c2f9158531b634b8c6c9aaf0d346ab4ceb8bf233aa3b3c4f50ecd11ee27b847a99f710f467d4d6788ce359a5e4c461179135de2328d768e0700fc38149978d2a265a087c693021d33963488ce4993f00f464f4ca78d2a329a4f0c68d13c12d6e2328b5a939b1a3c4e64bed88ca2fb2688c6931a2134f60068d3c891f1ac42474c2f807a30ba5c9c85117252e0e1868b829443371c51044d5868e1352032c33f00c935ae1678d6a9acb13cc6b24713860a1c4a418c30f1061196e362865a9afb0d1c6be4cbd86fe32f2391c0410e45208e0428822972b16d45ca4bc391e22f0a1acc91f06b1314e3618c52882301242084e09830a05fc03a81610fe137ee4b9800f1bf5381e0fb824095fb17d457e4e058ffe380e3b2825295170184545826f056e09126bccd790f5911ee23d81c708422f2c09d4e0184fa0dba6ffc6270da1337608484ed19b9365623c85f3083131b61918d950efe13243a88c6c954b2a9409b4dfd844e17dc6cb4dfb92e6006400b87f09bf31e6c1e9484f80de002c01a802b05220a641b580b708ba05d40b348218ac6208232dc165061e0054005843d109e196c1b74df78be6102c688c7cd135634442644df5847237b26f9c62b054d37c61d683070669325e64b86e89bdf01e40fa4ded8bfa33124e9c6c713a60eb41ef4deb8d6e37a631186d09bcf185432e47c98b5219dc3e485c6943f27643f34065943e08d417180650056099a548c3ad0d762a42691c5af0bce2e1421986091a4501960438065143d37961fb861518e9378e1da8b73012537861838235077e0cd263fcc7f09492a461838a911b560cda6efc5550dad377634484d89bb7185430e8bb9042a23926ecc3dd07be0b8c6854cd18be618ec6684d63801a00a46b1803304de171c15b85af0489135626a86a09baf05840c1470f8e1e132a6eac6a90dc519f626487d50cf9374e3c3897a9ba301146e7c0470675373618581249b9713443784dc980da05f23c4c7890cb906be37986f1035e160a6dfca87080a36fc2d885510a82003a6e3c045008e0ce2178c26704d60bc26e2c267005609b26e1c21511d13706173805f042609ba555c309155536fe54380f10d0a12fa6decc6d099136ee3fa865e95032a04366499d850226726dcc37906ea23ea6d5c0c71b5536de30a86629b6b085c1374659838614b432c4db389ca14ac2b186a910661fac42086cd0b2619546484b438a421b4a32dc2bf050119665a185968caf1aa42b1865b1922196432b882e8cb720fc42289b30fde1b3432d85929b6318ac2e54daf88de11b437844ab87d60f9c2554dad839236726d5c1a5024927be27c89ee9b5315d435f86f49b4f019c0a94da581da03ea6d1c14f0052054a6d0c30907e109ae13380af04d5356e07080d7113d103e024840e983f0e1c60f44d5847217fc6ad85e909aa1a1c19c4bad91762eb268fcd1f0b250dc618385af0bf617ac5c285e704761b0c304860f0d162ee42e18371019600d41f94d9f8ff221043fe87d50d1e131433986e299a3102c34784eb0ac63344338867713992a260ce8a889b3b016c27b813c98a71aec3628c4683fb0afc16181fc95a71afc629445b88b62b4a188c0190621366e24e80c30a3d366600b800f01e50c4600b800f087e0c443c64d4d9a9a0c8a6c3cafb0d9935ce23c85929adb18ec2ea42eb86960bac17183b50126046419d4d5187722db45154d4b8c960eec3794d0b83be074c049409f813a027c3334b0187720f7c1ee8b010f6d33ee288851519f61bc2682c02107f931a604f809b0b31246663684c490bf13ec35040fb892613ec25d402381f624a40118d4a90bb13fc634869b0bfe1042011c023119a18161a68d6e88fb078c1f240a597963552011c0a5124e17ec6b988ff00461814084869709860294493885f10ba246448e8d51124233c449284ed081e016c68580db01a235b42b285f908fa1dfc3c087110e6e04ec0e38703062e0952381c223043e1c0a23ecd7311fe008c30281090d2e11f468283229adb008c6b988ff0c0a1a5c08480a5124e130c42f8d511242103c678892509da016c68580cf08fa3414191877f0f021d243ea87ef098e121c23c85f90b26108c2908d6c9a0b029449386050986217c2078d049aa335cc47f80230c0a042434b84c3014a249c42f84e901be103c02d8d0a9a9b092c09c4ce3835a048a302c0a5124e17ec491860519162492302c9231a12248401184f700b611f405289271ae623fc07d892910ba246448e85f908f22b0c0ff85af0b8e18141fb867318fe09925b8c1ff0b8d07864d389ab0646175c07e840909b902966b988ff0046089c2fb8d971246016c34a80fb1252217448c891d014a078427184fb09fe2484492847908fa2b0c06f8201040e341c5b88bbd19c62be44d582cf101e35aa5b8c7e70fe626ac38b8be919c511f66b982f911fd07866b988ff0046089c2fb8d971246016c2e6885f082207843ad87c104ae095416d82cf16e20be423e4b7181fa137424382011b3111f60118d7311fe17dc02d822703c21d6c12b87e7014a365c49185cd10be104434a8d51122e04a4672832312561dfc5b887511242175424989c30cb234ec2ae85770976249429084f70b2507860528d7311fe008c11385f71b2e248c2e6885f08221a546a88917134e) (ReplayFast.packedGroup 6 0x32ac74b49d388d611b421a8cbb12be3a6c4998abd113a037c5af824709c613fc4b3805b1d1e25ac5a98139027a03f40d984e1090e3a8c423883f0f06268c5a58c77094e24244b785210686274a751c63b08f217e44a1886d0dd209cc2c686af094e31fc3e383f90f623a867198cd496a718ec23c85f9128621b4397873510761d243d886e904e6108c66a86af07f238ca2d1c5a312cd10d621a896712c62d7c2d1ccd108d33a3c4b5443592c63a6c4998e93113a3a8421a890915da04243c087371d3624cc749889d09de016c09d81390366037c5a9850312bd10d674d89331d2610d421b846908da10b41a18ea3123e0de44b785a306ee2eb2751c435086e10b41d68a9112de0e1c5d681e307bd3a861238091011e0bdc17d82f9004624246f883ad06860cdc74fc125002a36be747824096bf3a6c499897316be247c6d786b506f225ba65fccbf0cc93a6e1bf8e9a9d3b314c73f4e8f8bf63a3a74dc96f085a0dcc1bd802311e2314c5094e9989be3a5e24d81229d27141c7494e9583961c3214bc29706dd388e1098e22972f0c045cb4e9383ce2d4a748c5051bfa2272747c46b08de2caa746c34704cd2d7e236846f16bd3a2e2aa85430031168e0f1854d0b453a2630289329d0f155431486d49d07395449b46479d06191a742c54315913a0e7408553041e180469e4e818d761b4a73fc54d0da539f666888f49cf70dec4724dd986f623f2323c6471bb224f2323c96f03fa191a6ecc96f00260d3452bca571452376213fc5b7061a004c00686bb0d1609fc72186450da62a3c469801884ff1aec1868a7b04fd22de27f840e8c8f0dec47d427f8b6e0c3434086d50a26155400c827f116e184c323836902be0f2a73cc195026d39de02d84f504ae2b1409c4e75890602da739c83f0dc939be22c855694b7037c29584f30d9a20e441987770f8a28720fec013001a296c13c81fd1cc137c61a18df08cd719e4335831e9cd71b0c36086509cd31aec3684a9b86922a6a5c1cc5901aa1bfa53ec0e301aa29f405d41fd8026003452d807903fa2e0a733c55108b926de35d89f2841b004c0068a5b04f20c341068503136e1a041b481fd1cc3084472582a49ca70dfc470482586fe2632106ce61061a09e4009800d14b608340768505136e1a041b4836f03fa0cac72582a28657069c51182b9012602bc0a6815506562e42106c013001a296c7338b8316f219fc730827906ce36ac340815f1cd21b0436186a71ca639ac10688251cdd1ef6108862d0f7939be7318e6f06fe2642737ce6f072a39c61bf89129cdf39643cb883b05c2256e1bf8982904b351c731837f1322395c4c1420d9ca639847338b790cfe1b0c360827906ce1a04009800d14b62e0c0af8e691cd601e4165895b041a0a7c06781ff1cda0dfc4124e6d85b22372735c40f126e39542fd8b849cd32ba44ad817107c1399e13c81fd1cce08441524e678026003452d8e4a9ccb1aa41704e6386fe2622730c49309f626da72cce5907a5392e3128e4a9cbf262472ec37f1271396e17c8aec9cb30724521429d8d1629ec2f78493081d07f613c8013001a296c186807900e200645148a5f0b7222dc36181a714de0f2c0fe82c7053a184a72bccd11319391e72389829cab24e449f8cd11275394e009800d14b61aec2a986d51ca318bc31380189c9f0dfc49d4e4d86fe2402725c62d003138f646e88db1c7a237a724c6c30d15391e1bf8936936f09e4009800d14b60c3472382110b6607f472483ff0032189445b82a5034e26da724c5b3042212e42e485510c4a0062723c013001a296c5c1855107fe12e2412c8e1104a229a722c501081d390e35a8e418da2115c3694e3f80b22c1a71eccd111c52e5e1cf8b969c77161404281a300ce053271cc62b0d721b5252dc1630d8a286452d4b3f830201c459f4e3781be129a71ac0d317bd38ce16d82cf17d9195632a863f0b36164c0e38bec9c631ac42b086e30caa164a717c6bb17ca1b543148bf2929f0ecc4a74e2d875e0d9a715c12309b938a620884e09c4f058c0c04e258a5612b2711c075054d0ace37382b30dc538860e380550275387e4d189b31b0d38764d18a1c916f1b0c45b4e1b84ee0a7a70cc6c51c2f058c1b54b778c162dda70ac5430da52cf624d8b3c9c270db439681129c23016c09d4e0d8a0632aa563c20704021c0238fc341066d116e38f898909ea037c22d81ff043208445638cb5102a06cc62981610a9601e40c0445b96d60c1c442896f1c1a384433f8c5308b6152c3168adb15520ad41b281d5030138464b7836b196a058c201800e9c1b383433f8c531c1f18b42e44e0d96d60c1c442896f14de0dac65a807102c6003c2a5862d09021172635cdfd13051c7e2fc82d900b613d40e48bc1177e0e2c319871f12260e541c68c6b1322008c3f986c11c172df4657471f8bf2072416c8bbf0c66016c27a83730046037c6958c2f0fd62644657855d0e3d34be1c5838d0dea1b04011432582761de41924c958d223252611c21d184534b60b181829593058c5644cfb8d0a170a675c4611a5d30a63488c288a7330dc29c4bbb89ea2eea674c2db19d511ee02b847a991f1afc67d4c2f89ee33a24f7c3eb185d13562ff84d48e27034c389465b8022196a17ac49313dd0bb6176808705e9315e2b18d2c985330b46144b7f98ae2dfa255c4ab191d)))) (q (q (q (ReplayFast.packedGroup 6 0x233436e868f121a13ec48580df09fe243c22f88cb0d1a244433686691885247e46686910d1a244422f88cb0bfe1a7434888cd0dba1a3c48684fb1216117c465834d120213fc487837300461aec5a18b70919b1a34466845f1ae2237a466c6dd08be1a3c46684ff0ad2236a466c569011e247c22f868f11b623841bf838706f20e1446788ab119a23241a183071be20eb46e3823d1a16318a48fc56908be237422f86dd0d1e236c27d88d91872247c4674c3988be2dc41b9837b0a4223344648be38d7630ca36ec45f0d1e1a443468be31222243446585ff19161a4436e8be31216037c22f88cb0d1a24443368669121e30e44898c438a5631dc3e288331bb61b3261cc69117c61a34488845f119617fc352890106f6346c4724c0d806600bc0c14be38d1a282422f88df068e1a7a5d8c66f01be22dc33684f51c6d2dc6279866d1c6e1f143f581c915952d7e1be88ae95570df445546dd8d1a1a4422f86dd1222232c2ff869a8dbb1a34348868f08be1b7450488df068e27fa4e0c37311991b7646d89811afa2432235c3770045117e36e846b0d1a24ec22f868f126624da4dec0470bd51b7634686910d1e117c36e834312222434499c5fb1a111b764f689ff1301117e34786910d1a270422f891112f20d0c06f8c8309e6016c2fc86dd137a14844c686d30dae1a0c3158933040a23e222fc45f0d22242c4e0891f868627b222fc5af0bf6247c279845f0db22ec4691445f81be19b4337845e923f17ec36c8d23081e322c34889c10bf6300c48746df86f2008a36ec47900b613cc06f868f0d1a19b471b891f0f821f2c3e387c510761c5c3a487b10fd62fa455b8a9d0b2631c439186df0dba0b3c60649c188d61a3c34686d9127624dc2fd89c1191624e24f1c499159127062fd85af126a037c336866f09e6348c02d8409153a117e3da87ad0eee268c22f49bd8a560de402d891f1287008c07e8a44926719bc18c87750ee61cdc3888c43027122de4df831888db1cac05c811288d70dfc235868f0d1a250c45b8989130626341be88c5126626f406780df08d924ce0ff820511f62ee4312862d188e15cc24c8ac912c522de4a1868f0d1a22dc49989bd040a2f8c47c4933819e037c47848b792661b64347846b116e28224dec66f1a920c624b9c6bb004510b61b9842c916f22dc27f85fb147218ac4b7c37b11ed24ce235866d0cde0fdc50484e312de13fc27d897701be24cc132496f8d1e1b6445bc97f116e140c4b5c5fb1a45259e35d896386e6008a4a1c46b0d1e250c4af84e30a4211ac347868d0cda19bc4b1898712fe13ec4bb80df1c6e24ce3e5837b0eee23dc2d7893292c713fc2a6837d117d257e4c484ff1305250e34689430e7e15343468a0906fa230a4a1c46b0d1a28244c349338bf60c6431589bc923f19b406f84f5138238da484c37d118111ae27b846a91e3260407d897888d711ac18b8c2e9177244c4858553115d11ae66688bb01a2072416c87630ebe1cdc3f7879b0fb60f4c36f859908fe11aa45dc66f06321dd439b8dac913b165c221859890db1aec36a45a392f623142a88541188d11be2a9853f0a9e2eb2236c98301f625ea235c399039230e4347869117f21cac0898e1088d30c1c19c445f84ca0c641fb8b70885b26dc011408f811e259c748893313c625bc216837d06e622ec74e891e811f023c23444378bfe0d444f444298ac633e2047c08f19a22d7a048c3470d41023e047896301220b561a88aba8123258c7488b5f011e11bc74982d509aa0d1c4b5809115de259a048c5f30c76227449989e312de18ac04842d59d26185444e846b08da258c65d895f16be3a44499894310da117c484839505aa138c27f8967039211e4234863b0be6197464b8d21101e20642b382dd05a220ec3f7870d1a2a166c2148a5285ab11ac23685a2812311e40e4808f012210dc47882d5197e0e2c4b9838f1556247c140830706d132fe65f83d29d273a4449989e312de10b41b9891f18a61b42748c605011d25ce4f1896f0d6a1aec4b9838f123d3a262058d948f531c2c3d449e3811e0dfc74448d788f217cc29589e284bb097414f408f811e235a747c40b098936be28084de9a7301d40c14cd799ae2d2a642c61b1c652fae06f8c2e977f072416c85f900b634e465749d3958e1eea2d1c9d309b110d65f58cae811f2d7c74d8933011e227455e89631d26168a047c43516be3a5c0478909177e259c27f8e98977f24241d2805b12121a445df846902120be42718e91044e257c06f8d06977f1a4417c84e3128621b4235845f08da258c65d895f01be2b0c10382011d1e25ac31d82271a0e2be416d81c7177d023e74b84e3086a0e2c5af8e9b126611ac2368343011e258c65d8c8512be300c4b380df0be211e402d8e8f12d636bc19b833501fa087473b82cb07b936be06f846b08da1a0c344830709c2247c07e8379027225bc39a86d10f621854534408f9d3624cc1a18129086a0e2c1238091011e130c74f8309061604946d7833a9d3f091c09484c30122023c19b8e9f06693a5e74d89331956242474b846b08da136474cc9631bfa11a274bc129086a0e2c5af8e9b1266091c235809108de1a143448681195624241cf802313a6258c6fe896b0bde0da45a9c1f7047d274e235808f08da3a6221ace9b126611ac047846d086a2af44e984d909be) (ReplayFast.packedGroup 6 0x192e3168cf884bb19142da827d04ba17a226bce4d1225107673f837f03f50f5e4808695127509ee4578695118507ee4808697126d05e6005834d08be24fc3df837b06fa0dcc47e88c700461aec3698e410da2150c3138dfa8017117c09489e302f20d4c00581f503f60de41c383850046239445686c107661a5434b8cb30de61bd447c88f50c8a192c2c0812304f60f5c140894f1c221774268869a87af1b041868b1a84f723d424984d7173507ee22f81f51226238444188fb1cfe1a5434b820506ea263401186c1076629744c485fb0d362b0c27d897a83eb23f41c28990801705e44f1845f07ae008c1bc83771226238444189911cfe231434a8697131a002c35e86bf188e17ec34d84fb12be25ec3168d23173e05a60ff8ac28017023c4898695131a04a41a9845f132239fc4428d4b1a1610741ea83bd148e01c40058431086607d422b818515be2cfa005c08f00e222146a58d0b025207ec13d800b02d200c46ae416982fa061428b816884f701c4034866f016d07ee04785b704220a7c0fd827b15a60062337c5fb1916120a20ec45f132239fc33786f30dea15f46ed43d7811e04a40bc835308be10743608a550d861b144448915070e37ec46381fd00f2255c1eb83d506c228a4715899892af023c360845f0d2e1a544c786c50d8637ec03c81fd1112221c471868116de0d940b08905053e0a8c4ab87f096df023c4448e9706cd1076047812902f20d4c4f1845f183a10741d983d707aa264444483871452231c03881fd133238ac1af818102fa115c0188c72933310bc0348161016e112c0c0441d983a04a40bc835313c62de44cc86f50aba19bc1c3841d1d2222ac45784c314ba160434a88c11186352c5b7801100121fea5b7c08f09ee016c2fc8ae901260f8404a81b3195e1fcc3f587170f5e34ac6328baf059e1c8a20ec12906a61bd42ae8b790cda32cc5b780450012012442d86950d2e20044018a5d003638444a3894f083a3a4c5a0441d89ee06cc0ba8171195e03ec3f4841d103d38463438689191a1a6426e4b6f811e32cc37a86f316f210cc7088b6f04ee342c5a08e930c9d2dbe047807916dd19be04786f50cde244c47088851cfe1a5452e8581131a26245748d4b07c2024c68580a9118a035c55a87310ede0c640ff862d054d26660478c1d025205e41a989e308be26444448915070e1a5434b88c7131e266474bc2771a160f84749c29505222ee24ccc08f16f232cc3f880791112221c4718369120a0a7c151868912af26640ff803113162b0c4ab897c9c5701e414f84590062061260ec08f025205e41a989e308be15fc1d983b1075e0f5c1ea8991111224541c380930d2a1a5c4638071131e261460e8dfb02c612640c085210a8225f45d881ff0b5e2e3c1ad868a983b09f431282a28aff2de460e86f51c56146c2be85150afe0d9c1b58277061e39fc1c38e91167e002442d869710052cfe0478d0b167d3a464578697117d39fe4898697130538ae04786f316f22d3c6ed83871cfe38ac004885b087e1a5432288009cff22bc5d686950c8a230a715c08f169e1bd45bc8e11001e01d413e8b65120a0a8a708c08f10121a5434b88011006352c2c08d0b15d22d026edc913188e1a54322898c983b023c5bc845f1322222448a83870d2a231c4c78cb30fe201d460e8dfb02c60d9c1b582770d0e342c0be8031006617ec2e34c1d811e117c5bc8cb30fe201d4444827d16df24145b3c219053d05e64f1834308ba05e4240ca41127a0e14474445d804632f460e4179811e278c1a18c4308be1efc18386c10786254c0fe8b6f06d632cc537816302be1e340378c3908ba05e422884570896213c5b389b888bb023c4f18343188607f422f83070f7e0f0c5b786c106d6058c61c8cb30f1a29bc037815f14ca2dac336866f0de61bd46ed8481127a24d406f862d1c220c643ba871518ee117449c4e1183fe2ee432744819bb6116a22ec1d509020614019845c9bb703c407d8d490a06160a6d6c62d1a45116e1bf88e108b625ea6a4c0f108021302691c21919f3100c2e54c43983e23141bf88b28f7f1efc4c849e3811e117c4f189950da639043688cf91886008c1ba8377115a150c3118310988733e422f812913c60d4c4ca86d11c821b4c69183b3011e2d9428a80191885348e22f89950da6148447188fd040a0e0c46389b7176225f267cc45f190726545094c43802e003c21f83f307ea023c37a851517e6003c34a869710020fc44018c8d0b021a647154b49811e2d2400b800f087e1e324f1c6c708be0d0c305837b06fa0dcc4f1802314aa2dc63698e410da239fc29d8bad0c4e22b2305c93f0d6a390c36986d116e22f6c313860b11d2254c61ac37500452dc628a854307862abe23588b293c71b1c22f837b06e6008c52a89e311fa1b4c72086d10786254c28a860b1785278e047845f0d8e0dcc0118a5506fa0dec5328c4307860f0444488c71316024c03889e312fa13cc61a80df08be231c336866f0a422dc42a18e371bf61f2c5508777155d278e463855313c5310e1b98023060e1b1c52a8b6f16f21b1c1bd837d06e6008c52a836913c62d245b88c39164e1bcc47e4c39811e2dac5a7800f0f192dc67218555118d278e3638a550da5247e2a9846f04fa22b2466c57313c51b7625c80330975117e34888cd08be247c489445f8d22)) (q (ReplayFast.packedGroup 6 0x127c51e8b1e9623002c34e83491b3117862f08b1116261a343488910962317ec5884da58a4214ac299890b1b4a22ba588c00b1d222c44280869a96232c44348868f12193a46454869111212a7e2fe8a9e962b17fc20845e18bc23b3c7688ed30a0e2c5449f868f126e047422e8c43090207f40ee814f1b46391e0728804962b17847678ed11da6141c3df845d188612041bf868f03ba07f44c1811d029e368c07288148bc33b3c76885e11da52a6e55d8e908bc31efc22e868d0d1e0c1c3378e470a02047454d86a30bc22c52769c00b14853b460058ecf0692290a767cecf0d3e3b4428089ed1d213b460058ecc9d9f002c1a48ecd912a36661be837b06e6222c447889303fa1aec18386d31c821b442a186271b31290e52188949d233a44346868f13013b2e454868d11493b2632285b50bdd3b1e1e18a5c955f2abc1be837311610bbe35a82ee9247260c1bc89229d8b25ec761c37912413b060088009002622141bf88049d7f24d475ec37f12f53aee1b98a0c9d7324d41b989209d6f150c2aa8bf2978f03f45e34dc58c4617226d0c687047217ac6e28da09d6b34ec25e4eb38a9e3a8a758c3c3060e0cf2757c6291d493ab635f8e930b8d3aae0bf8183033e02a40f54da186163682754c4f91d26345a753c3f714713a9600780170032200a751c017001e006400d4e9f942627c43698e410c46150c21f8017001e006410d83ef0b8d3a66007821a9d2710141ff843f002e00641f74dcf802e006400788009abb153c3148a329a9316cc3454d2787fe18b42e54bb18aa23522580c6b519a5254e06080f28bbf30cc474459d86fe0dcc26b892914aa0c1c345445f808a012426e441d86fe349a177cb011455002e22f800b0d3e10741778e990bbe16745778939130e1a545b7890e8b3b002c34f845f05de3a642ef8d5d083a372c6a183b918f2167437a86f70d063a4a3efc6ff0fbe15c2305c3b90dea134c19b833b061215fe65c824085df3a642c4841d0016117c3058bb11b7e35bc22f800b083a2ec434f895316de002c20e845f1762254c6f1837900460ecc1ef83dd01661b0437982bb05de193c219857e96df0ee463c83dd0166373c3418dc7066a0adc5b74dcf877228ac37a8b0109a6373a4a9c3d708ba179418383c312a60cd437982c11c0d36fe6e58d2706f20e1c0118dbf0d820ecc37a86f307ba0f7c15d81d31d3b193c21e85829763222449f8991131e07d41c38695118e245459fcb3f15bd182e22f841d1d32182c74e845f132a1b4c2908e410da2002c6b78a130c463a7c647883d18422ec45e1460b8c160f5a74fc45f11c625f447e8bb1840a2ec274ec41d00161a7c22f812909f639fc6e58dbf06ee008c5488d429d27371c5804e7f932a27ca2efc98b131e13fc73f441d9d260f34005869f0d3a117c1bf8e9d1322257c2618d270bbe107274ec45f00163a4c1bf837b06e6008c52a89ed1426351457788f69d371b4c313854310793a4e0058d6f00161a7c271869d0be23a6c1e6837f06f6179474988e114262322749c3cd0bca3a4a74dc45f19070dfc1bd8991190623f274cc00b13d93a5e2a1862718413a4e23c81c905b2016c4f58d2b0c66204c66a45df879a0dcc2f28023060e0f0c19a85df0de53a4673f898e9b8317fc44285af042a3a2c2e28b9f080618946e0802d188e28a41378163052a0d9a745c5af042a171a73fc693130939861c5845a9ca30cdc6d5836a9c9b1ad43694e4b83e608fa708cc3f1661378e4c686951225376e02d82569a97153c5ed4d439a86352a6e5c9370d2624ea6e1c9390686243a6dfc8bf0d26230a6ccc017087e003c3c64d5d930e1a4c4bf4d438d2a350a6a5c9110d2e2602693cd271305351647a869311f1350e349890c9a4f1a4c4c64d238aba32ba685c7b10cc512c634284b10b9133e626085bf8b7e1b3a671c6150c3a370c5dc4c77861e006a632cd3b01f5318e67184d8811f023c7454a57811e295a13fc08f04fd286e0478a1a983b023c7284bcd811e392a195c08f06552f160478e6083fb023c0fe420d811e0832544c08f15110bae04782ea9717023c6cc4311811e0c425b7c08f1bc52d3e0478dbe967f023c6a14b15811e349a581c08f1a892ba60478d0a95bf023c5e64a83811e2a0a569c08f18c529860478a60801f023c0074017811e005a547c08f178929be0478b0294bf023c5a74a47811e2ba2199c08f0665241604789048033023c00c4a3b811e2e2a1dac08f0769288e0478a229453023c52f4a21811e28824f1c08f162926660478a8e8f53023c51d425d811e29ba0eac08f1451024e047809282f3023c0ea400b80160d1c1a681790bca0974325c4810c96179472186d30f5224044748695070624ec45985ff0a861a6c5ed86451b962e523d4c6d31c860dec1be88e5115a1a542a188f9178617fc3228b951b961a6a325c64b06f607ea325c8e50d2e23d22f2c6b50d82117212ec00b069a284c22e800b069a0d1c0bc8a1309ae1a5433785ff083a310c336866919161a6c27d825d06fe24e449a80df18ee14ac3e28bb1106607fc36686150b5e171212ec25d0bca084c325440d8f5210322f2c08f03fa266440a425d811e22140fe81291332205403a821304ba311c2be84990dea1bc41e38a5f02460b9c02f85e509c12666187849b0b5e1a2a4abc7c50fd62b2a337ce4f1319) (ReplayFast.packedGroup 6 0xe545a5863b1db21dfa778c5971de2164a723c0eb1c8d3ca618781171a853c9e2048e3f16b13c960d083ca9e4708642034f2185f20e5420585f70c76329a774c1631dd122761d283a70ac6089c20585f71dca1f4c3e687490ea21f9c71f85d916b230f4320889c9913102c5a58c891dc93c7e73486bb0c5e3a6a78ec5630a56104c7324f1b86fe0dcc48980230d761b4c368837b1d6e189c4724f198b5e32342f5800d03e62e7a78acf1512193c5e3158e689e2b3344488429782c203340be8681052d178603a818502fa00dc28b85e09e270e541c788fe9a87126c6a14f119c7e35da703c2771c0d107610c841c961326ac41d85d50ce230520a8c04302a111a60768b088793011402380890116374423483c899f32e3467c4f0f9cfa23e2786c00f080d3c2e2d58b5a9e130e0c4744f05860e097402e878c9a9703b47824d0f8e2a211209fc13f1dad147668784bb0a7e352a24fc51d093d17be1c585ef1e0f18cc3744f038942343c78184ba9ddf057c7774f058aa62e3436a4f0388de22f2773c3071dcd30ee2b08c3a9e03314c3d44efb83de175a09fc13f068a35ba76fc93b1d9f334449b4d0381c2340a739c60104dd37660758dd883a331140e84dd981ca006a0e8c1d1012520ae1f9882a988b018c0ec814a8c9707443254a65890e19cc62284e08db719c436d85d4827f3b3c09f85011d0504fe7678a65131604fc7314a218b5619043928e72827f258c35d830711ba261c2fb850112fe102c2828977069221f4271837d06f6230447b8a2103fa09745ee807101fa045409f863b02fa2cbc0b187d3093e1d4434585a90ba529967678a651bb21efa5eec30708d22f7419b4dd98cde1404668895a94cb3b3c532834912c63b7c6ec8889132a3bd41df830714da024c0fe807104820ce408a813f163e150c2aa8dfb19962a82532cecf14ca3bea77fc50511793bf666888c29df70df446185011df3334445f4ef78a0a25d277ac30706d20cd4779c2bd1c0d29967678a650a0a14044ba8cd112f129961b9802306f63b3c2808ef309420c1c35d8a6d11f20d240fe8a651b8e09040498339022a04fc3c68b1f0a86155424f8a51001d3bce767850106e6008c1bd8cd1060e0d246e384a10d7623d40fe8a6504ba090419c8115027e2c7c2a18555093e29447524ef181462d62777c1d102f930e62a18c389ddb15546fd4ee79dda3b9a5a2c01102c22d140494eed867a07dc1b44eeb86fa22b2774c54302fd3b9e19e8369057a090259cc52d01c22ce244ec597113a148c3dc4ee58ac63472771c03d00822cbc43b40778aaa01dc0c24ee18372165a76fc37d118d3b761be88bc9db70df41bd88ac8cb3236c46c88ab0ac61962767c5051c8a25aa209c489107e21144d187d508253b2e1bd88c89d3f18dc5294e9d8fce164a510c14514413a4607280eb102936fe07280eb100519662448658944307645104d0f8d6e343a2cec5b70b39350e0b080cc8cb3038432c4c798a9e2d721a0c0330b8d0bbe1dc83411ba20bba5aec00f00322d7261cc555001d2e6e30a862b187e199a5b7c0eb00ba07640a64a9b887e30e253fc40514fd0bae11c82ea84db08e4175826c94971afc2be86f88cd31b0465945e188a2155a2bfc40507af08642e441fb83ca075c049400b83f60f5c005834f1561002e0fd83d7069e002c2f08669079a2a6c2808dbf153617841eb8501001619a46a1834f0d6a292c18483b90d6a0d3c6b78c79028a15fc19d4a9b94d60f5a525c3b90e3e28ac19a86f5023a04641628e9c87af002c2f08ecf07ae0d0c3348b6f0016178465583d68cd3292c54d8eca8bc33a4400585fb0b5e27b45048c03069e0d3427185e1111a322c27d88a31736227c2688e9f114e14ac20485af08f217e433487490f6215bc20c82d307ee223c2e385c30432084430a86250c5a0fc432e80170c6628da74fc34f00160d3435a86f51d3e0ecc235888a9d23002c52589ec9bc7264434889129b832644346898c98972644347898294970d3c1a18e90946f1afc2be86f0883b03ac625427b842a28da0fdc41d001609ec0fd8d4305aa0f5e4488695114907ee13d841d001617fc1eb889506a2292c0fd4b5d802e2032325c1d901251786448869711410f5e13d841d0bc20dfc1b980230016192c68d88a718860d4421b8dc084f710745ae83d70bc217941bf837d06f6378c13d8e430da21b4c2a18b87942619b63118bc28cd319b433488350f8e2e1c3664ed98f622c4a51eca3d15913b4e2a08e929b33189c1884b5d8bc210745ae8aa31b313a5e4558e9711913b462fd8cc49b332d746cc8a091a8536666a18e450a0a2e6a5aec00b11220d4c34a89ed11492ace35a86f2949f154c5ae459d847617aa20ec41d0016167455988948b3b10745598ed31566293a20ec5e10016167420e8d991da13b5e1a4869e9b3310745888ed31b32107276aca511d2510766e5841d0d6a0dec5098d449d9f228434988a48b3b002c2ce8ecf1da32c4444a4ecf8b3a36645888ed29b33293c588c349157516762fd859c949f002c6cc459d8b3a002c44a83490d39178e27884eb12e916762f08b111da60d2435089e906921b642f2845d18860dfc1e18307149e221419a836b023216740b185e30b061be25c3c4a50c2a3a9a589c2d919a916761a4831b08ba310c240859d170e32cc12e8145027e))) (q (q (ReplayFast.packedGroup 6 0x352c3a38b8d092a18bc6cc474788d2352c10681b9092a0fcc3178627001d195e09f86590176195c52c837b1e560df45578a59092622b4461872d0e8e039c07787fa8e8f124c39680fb097a3c0c237830f0ff61cfe017803515411cb62db86528caf29645af4653861a276a18ec687169102ee05d872d127a04fc53c89350cb204a429586a912020e941d388cf10c224b449883870e7e24dc2b184e5091236cc32b8b291de21d7c3e289cb10761fa425386eb1baa26cc18b831d0d9a194c129473f8e7e15742b082f90a561aa44308931141224ec208822709be136427880fd090e0c8c672877b134626cc253873d18be038c1f6473f8a56282434d893b0be2089c50f472d817624d4396893714f204fc480839f122e233c1d283a702521cfc49d813f0bc51d162fd85af19ee2e143118bb88e7f13942b186bb10c224b449882270bea2c244078b290a42148c36a8c330c2a30fc3a5472d817629e409f8901073e0e941d38659135a15743708b3d0ac2157449a8917119e2404430892d126213c42fc84790e8a24ec2fd8d1f08121cfc3f687470ee61f1c04c88b30e5a23a461f820519aa2bdc40d881301c603543b287af04a638fc381474589e20be448b8861125a24c42e682270822137c07e83230ef61dfc3c087450ede268c3d887ef19aa026461f88b303fa072c40249ad817624d453c813f12020e7c48b88cf074a0e9c430892d126204a453d893b09e217e44d685210a5a14a4291886d0c2a2dfc40988190f5e1fbc6578f271a3d26b649a88cf09e211e44d689dc94f7089c53d4b298fce1f043b685931de211fc64e8708961318ec5844a7b8bea1aec23c8a1f0a4221b46198b9b11d230fc40d82051c05287e23c84f10c76281c4ee8671143d29e605d8659027e233c480816f141224ea0b7c27f02dd27762788d72935b1fb42fd8d1f08121cfe2fc87490f6210645cd8ea6885310a443840bb86fa02ec39f8e52932f359c68986e48e7f02ec39f88aa8f2b1ba437386b11acd1cfe05d813f06f623244e081fd0372072c3f1473d81aa2f7a0d3c4f1159502ee1be80ba82cf069c0b3415d85b218ec5fe83d28177196405d815d0e7a1e541bf88c484ff09fc39f867515311e562ae8563117e2cf41bd88ad1e56230c3158bb9043208443fd473d82ba02ec1bd88ad06e6008c1bf88c50d7607b446185fb0b5e18ac61985c50b861144791415d82ba1cf405d473f8c7617d4139827f13ba265a39ec37f0cb23cac39f46138d662e5c4e786e68b230c3c4d6415d92c6057405d813f0c26158c4ba8cb11e5616444bc4613817605741ca813f02de25e42f1839502de25e465885918bf63c64396858f86f623ca13fc77d10821dfc3a882270bea1b6c139415d82ba02ec4b1837b0ac604fc13f88f50adf07f40dc81cb100509fe795839506f6196409f8cb105b2157430985fb1a3e09fc3bf89a70f2e0f4c2c8858f0add1cb60fe81cb07e115be2fc856e84ff17ec2d786bb10d22ca410e85e904fe29ec1f885c3006a2ee2309c8f903fa072c400415d92c6057405d45e3881e347a0f6c3950c761ba442388430f061d4453c41b98d760394187816119660dbc13e82771e4a05f40bf80790a86005a0aec1ed0bc61aec094815d186614840dc4587861e058470080168373103c4b58c5710ee06e20f6c129196213c426186bb02ba07f4619852103961e540dc416f82de2d2a0dcc3951a5206e20e5c6bb1866150c2aa807504322a8400741b9872a0b642fc889d08f235cc69a81b90396321c3f387e90c6e0db44d389a30e5a325425580d5022105be31d877d10821ba20aec2d9072a0dec477885511d63cac2fc889d1a6a11e447c81b9039618fc31b85fb0e1a15bc52987ed1ae502ee09f890b115e02ec09f84d70ac6258c0b7890c817713c409f861309ae3c4c1c581290d761cf448680bb0a4238bc6198be502c60dac1b38689061a2b24140808d0b0d02ee2448f1307161aec6598399120621646b987e70fd21f344d186eb094e035407180bb0e521bfc0f6880906f623940ae8c328e7b3c4c0b7c16f1cf5184e26b837b11ca18ac1b980230d761b5475b85b104fa0b640e0cd370c2505be31586bb03fa32c436a880902bb3adc10c80751541026629680e1193a129c39e8709091a07040ae859b013205ba69cc227172d328e651831e96530bdc3448b290641340e0758d389963039479446598a0a19624b3c53f1d65227616c8cb08cb3227432c89091271196644e84e3027e196445985011c8a24dc2b189351a06102c4b34c9d81c22874253848d158d196644e84e3193a140432c4c9d913a04fc64e4f1b89c622bc77f88c5117e0e5478e4c9d86fa391428084e3115e22fc1ca8563193a347c4614e9583723a5244ec50511392dfe23c8b7e99133a4c25f489d827e227449c850112fe391448788dd1e42347c4c3489d9c8a140444e896b1c79259e68f893a913b04fc4b38501120239140948937126a2184496893102d6138c4b5893b113a32224b3ce450a02138c78d896712b63afc1ca837f1912263468fc5fb1e31259e78d8e450a020e54271896712ea158c64e898192d625e24b3c98112ce138c68f4d2988ce0b6469a4d1f92d6315e1ca837b0912158c64e887f12a225a447c8c330a4217e416c847918ae354c68f875f0f8a105469484a693033cac4b589809e57) (ReplayFast.packedGroup 6 0x27668c83d3027a0c7c04e87468c83072427987990e62190453f4a6581be13cc0e489fb01fa0be441088f5020a23bc42a88eb0ede268c18c8c0f14ca1484294886d0c2a162c03d82dd08fe0f4c69087970c7618dc4d38a53063e1d6414e458b9ace265c2c5879494cb23bc42a84f3094e19cc53286e5081218fc31b8bbb09550bc6464885511d607241b980230d7613cc06f831b060e0d1c53683c91bc2024c04a8a7f1346105c0ff82f111f229bc42387a10e2e0f4c09e82cb009639ca537c8ef10aa23ac0e484f314de1484294886d0c2a2aaa178c3470bfe08e41784aab8c763454374858b85a2162c6904a8b9a320f4c4cb8567182129be2538c5b0ce623d413986e514de23e253fc8ef10aa23ac3cc87e9107e29ee68c83d3187630442b3899719d62f5220bc1c909e6037c3b789a30632287442388450e2e1f543f78abf082e04f213fc27f13de129a50ecc0f0632287433a8a730a521b9453cc5671acd29de2aa854316b929be31984d494b31c2c74f4a4f8b6217124eec0bb06fa222c1bd888f06e627740114a1f8aaa18bc36a49dd8d7607f461981cb0aaa150c2c3880c938314a44cb41a18d761b54317862716ba058c774818300e20a6c0f581a106cd26b63b78e1c9303037c613423381be303c0e48e3704fe19cc119464194ee04f2117c6af134e20ec18f86e50c8208ba48fc3950eda1dd43b889a710761cdc3cd831f027a0f4c1548a77132d08ce11986e492331ba429cc6730d5e14e23a3c01f0b9f07bc57c44178cf60bf417f826500421bfc3948417082a16647728bfa87d70fac1f3894504ca225a09fc03d10e62b0442440bb827e02ec3df441387ee07fc59d41c18d021b143618c88837317fc2db81c0827f02ec09f893f06fa0dec1b988c711fa24ac0fe81b90fe2072c4954149801a104a05dc0bb12720524731456f8c7626ac41d8d30829304fc05d893906e6052449244138c020d4454542b38b62371214bc5b10c462c920a4c93906fa0dec0a488c1037223da0a4c37d06f60dcc46088f7124a07f40e5801a817702ec570814883a3334448641498e8e02ec2b78149027e24040b782f9127a14ac3548861126204a427185011c8a24dc2b184891e3a104c6ea82b3183e0e9c3198ef10fce1f3440e8ee50b52173c49d85ff0bcd05262b7813f017605bc1be85011e3639c41bf83950a02138c1a8888513060dcc2148481004603f40fe8e91188a0a5c0a4814b03a20b7c668826f0bfe19ba0a4ce910292018440a830f02c22c5a14bc1fd110a084c40a830f02c20a5c06686810f511d1e3a3850112ea391466889808adf1d1c2b785011c8a24dc4b58e548adf0df405d813f0ade1d1a45dcefd117d1d1e0b780ba8adf258c722856f06f61d1c668896b11851d1e2808e450e8e1d2e300862b042a072c6a085ca8e8f25ac787456f8a0222fc2b7865986f623d2329c1630a86340a28ec5b10c46171214ec1ef045d09fe2b38ee084670f4c2cd82ad19d5083623384650dd107b63d88664838308cc2f5416f86a23602073c2df1c3502ee05d89391cc6039c05d813f0cb224e41bd88f706e60df449287471181039e05d80e71cbd03be1ca80ee81cf02ec09f80e681df09fc0f640e792722374487839506f623dc315816f130e17ec5dc8a390432101c1b9845110da249205dc65914120704467813f120224ec073893d0176196414e8653126e03bc1c5839f122e147453f84bb0902310c1068a6f1009194e14e84b30a3b03b462144b381f6104465d84dd035a362a14ec4931d0503be73289cf1695039e07780e7038204fc48080bb0cb214741cf8917053a1aec3968a7f0b5e2014234c30f0d150a760e080e71dbd07de27585f708162462077c0bb092e1a0434486850382039c09f89010cb2194c1c5839f122e11a407784b3100a3a0c1b486d503ee0a72234c901073e245c1c584950d021a2423484c10daa114c5bb8bda8e7f158c2758d728ca704fc0e080e70a3b233c480816f117624ea234c497092a1a0434485530a9e22cc1c188e91052059a073c0bb038204fc4808659092611a41cf89170a3a039c07786531009147624980fb0a7e153c5ed851d092629fc39f880488d3070432c80bb14b211a407380ef100a2abc24986538b66194a234c1c1119e196405d8a5908d22aba39fc1171c762cf2234c0fb0a7e153c5ed813f14b222cc2498469120116e6528830f100911a628e838308d223a228ec5b90ca511a625e816f12761474187873f100907060e084691885195e10686890d02125424b83f306d22ec413e800e88d3195c05d81c10cb20dfc22e8a41041a03b4442832b097612f42a8854118a6161c234432b910a083407686890d02125424b83f3176201d4007827d06d20dbc19586251335195e05d8659038229044b180ed092612f422f8cb1041a11a653f83ee838304fc0e080bb0cb22aac4e087471d95070632b80bb0cb204fc3a5896308d20dec76d837d072a22fc2b182d903da230c4d6872d038212ec36e80e70ff5070635d846f123e16d431381c0935b1aec3448495092e059c48f827d0daa18bc5d6416786d2059c1b748bb881e1d12234c6bb08d2293c2a984950daa114c3a3837b11751d1e52786bb0aa61b542298469092a1d1c313843e91772f945e1474b8176196409f885b0d8e12841bd88e506fa22bc45d80ed08d2)) (q (ReplayFast.packedGroup 6 0x72427989fb020a0be43ba87710e2a1fbc3cd8c0f046614a448f40038176290c5e08d711ca500060008edd0002000c75c401f821210a2001c00300023c7a001c58f00030004001838b072a0e3c487802306fa0dec460804d11ed000e05d800111460df41bd837311ee008c00187990ef6230435d8a1f10fa01ec48782f901fe06cc0e2801f0a86058c06381a50da9007e35d81fd10fa25344b28ea30b0e007c21d88dd003a313a07fc6bb07a639b400f85431865007e35d81fd10fa3a8c2c3801f042610ea03dc8c10d76287c0fe887d04ba01c403d81b3018e3a8c2c38cc9003d000e00080bb114613d4001401f8d7607f443e8ea30b0e2a8403a843a800b072c21d400393461dbc000837b11ee0df41b980230d7602ec45180df129a2594002890f05f22bdc00188470f421c5c3c18c95063e04040f7801f038a09fc43d894d12ca12b40128c4f01fd007e68c83d3027a0b7400f8af88007037c4d188c10d76287c43e887b129a000c4fd81b3038a06d409f85210daa189c7518163018e069603a829b10c904fe06f84a7095a19cc24586e507f2359a001c0df11821aec50f80fd021225fc13f89a30d7607f425380030ce601d4373801b0aba0c3c2c38d430a86366a002c00106f623dc1be88c106e6008c35d8a1f0176228c06f887d04ba01c400288470f4201ec0d980c71d46189c550886d03fe14844d640c78a86389a03dc3d3059639b410a8df2800b0dec47b837d118221f41b980230d7609740388a1f01be09fc001c9a3135a129c0ff84870ce62a843738ea30aba3a12000c001079e0dec1be8399072a0e2c4ee81c906e6008c35d84f301be02ec00287cf0e621fa4408813f157e04f43ed80fd034a2fe4395800300f622bc1838337068e30bc455400387d2000c772811280f70e2c35d8cb309e6072461d839707320e5403d80c6834b11fc63481a50b35031e27988e5060e0cdc19e8369068e32b4464860300aa31545e48bd4800b00041bd837d072a0e2c4ee8005018e22ba0d2c5210dc236dc36a40c786e6008c35d830706d62fac4558347066e06940638a8d0da50016000839507160dcc011800510b2013442a400593ba0dcc011800107161aec65980bb09e6268c1f5839501be001403e809508fe08bc0fe8a1f009a202400e8075049e07fc5508eb717e6058c1b581810d1207ac0d18ac8849f268c607876f0d7626b418c85210a520bdc33a8679136a1b541b487bb0c2a09c431b871c845f268c35d80df11ca0c1c1b5836902c608bc0e484f3094e166c24387f30d161c5c3088abf195a301a117c5210daa2ddc105c629178500161b9802307161aec659839707320e54002807b83fa01340e58808809b1aec50f81fd060e2dac1b58163153500161b980230d76268c06f86c711de2394386830706d22fac4648647068e3784140860314a612aa000c9dd039213cc06f837d06f6000442688b9116a0014423883f0f421ddc38b87831a320f4c55f813d05ba093c0ff8313003e01342e788ae809b0f4c16c88ab027a012c16583471ce500160e488b51172213427980050f321fa41e98c3b05ba1d2a002c1c906e6008c45a88b9109a13cc06f876f1346303c00288af05f227ec0808af7041601ec16e847f07a61e5c3cd879f134e1ce43f7831f027a2fa42cd81ef009a14a438086ff0f761d54117420b81be13cc0e489fb020a040417c864113521e5c3cd89a70e720c7c09e81ef003e03fe37d8753041500160e484f301be001418d84f301be268c607876f116a22e442681c906e6008c50e80ff115615a4461863b04e61ba433986af0ace1c1c4fc84790be60b4465f400193ba0dcc01182f10002211c41f88450e2e268c3f784168b9f173c18f4417839213cc06f813d0d762602127c0df15ee105a000c9dd01be13cc0e4824f06e6008c1788001000b0b741e9879b0e723142000c0df09e6072400280011371001601e89fb10b100060e484f301be0fa40008003000a0f9c4818c3705f227ec08287c10f961f1c4d387a10eee1c5c3a4831f1a320f4c57b813d043a09245c982cb03fe012c13484790be210624dcc20d039213cc4dc89a314b126a627980df181e08340e48d19138226a252cc4f301be1aec0e48a590f361e7c39c87ef027a260613f898094b31aec13f89a98392346410684f301be129c33986e50dce18dc2b384aa8c83083416c820701fe17044d48c4e849f27740e4837300461aec17884f301be02ec3208a59049e211c41f88450e2e268c3f7813d168626060e484f31301296618381fd0392025416e825d07a600440048dc70f360d1c39c8be90fc5093e106831b039213cc06f824f07d2000c61b87c10f961f143e687a10e2e1fac7728d1907a62afc60885671c25093e10681c909e6093c4dcc7990fd229ea3a5ca8b0e8f14a423b859a849f1dbc4d1824e8c8304fc39c879b07a60b643a58850849f13cc06f837300460c1c18d82f10d7628740ff80ff049e0d1c1e4825d05ce18ac4dc458b8bfe08e4746424f89e6037c35d824f04ff1484619424f894e121c339868b04e616bc46f40ff89e6037c607820d03920b6410382010b821e6c3ce879f0e721ec43f78abf027a09fc12785210a5221b430a858b0cbe03fc52c42f186f623bc47581c906e6008c27980df17d60bc447282f913f619043b78a650632211c3d087170f06) (ReplayFast.packedGroup 6 0x24f429589ad107e1fa43548a5b10c224b449886170c362ef471880c70f7235c461e84d6801b02ec44a80df127213cc49e852b135a20fc3f4875d0d52003452d406b8ace06346c8400d927a24e4430892d0176225430b861b0caa37547198b30800b186c6b34003801a000c05d800112720014557806b02b2233a035caaf03fe0814474862b177224ec2fa8895126a13cc06f806b0a4206ec15983f7095a1f1c3a48af2800b225400288b301fe233c35d81ff07160e0c2ef82330c021aec1c188e904e209ec5bc8451063903fe4598935160a24e2002c6bb071632cc00280ff119d0016431820500d623a40dd81fd0009013e3178bda801b000449a8939009e14b445980030716003408988ce801b000449a80bb1272013c29688b30a4614a429080030d8e225427980df10c224b4498822f122e094435982fb073e0dd41d083a303660c64474876d0eea18ac41d8737001a2fa409b82190422359c3848805192211b2117cbe512720e2c05d889501be218435d886d0c522f6c0b1836b05ee0c1c18c89010a622b0a027c001000602ec49c8935112a037c27989ad0fd2013c467824f02b30e2c089c0ff122e0dd44748215049208ba07fc6010d8e1aec6598647100a0a5c10b81bb01fe1b52027c935112a037c49c84f3135a1cc45f4804f156a22ca027c935112a037c4d6883f0e620e2c4308931009e245c17d839f18560e8c18c87090eea1cac38a8e3518b6044c5d1404f912a037c4d6875d009e1f2c3bb8af712020134708404f8d7632cc44a84ad07ee013c0dd8c331c21013e43182b319963842001c001127202ec00181ff126a013c290852d116601ac4678159122e0dd411788e8801b218c36a86b90d6e2f6c03c8adb15520ad41418015001a03dc0c28a89030508be300862b1a7d056649c804f0a5a22cc29081ff0d8e21b432380fe80d707fc3638247040a23a4619862b17ca38e435d8bdb04a22b6c55482b501660bca027c313127202ec44a84f310c224b4498806b119e08bc48b86b306ea0ddc13f87c10f8a269c3c2883b0fd6302c61586e5009e1b9c31b89010ac22f24538831f0202166c0f781c702b109fe47488cf03fe13cc06f84ad07ee09c63008db0845f02ec44a893900d6233c279822f0f8a1fac12781ff0d8e191c138886d01ff1aec3008623186618a45ed81630cb6201407f8687181a171a07fc6230c522f6c0b186bb18660dbc07f82bf06d509c60ff8249837608ce300851c845f02ec44a893900d6233c18984f301be303c25384ad1c6a19cc33b83f7004a08bc42288430fde08cc124824f916606fc56542498d7624e40dd886d0c2a1ec40ff8861125a24c430085c7186616bc474893b05120a1c101863b0cc61c843858477085508ce1fb81ff056508be27984a70ce609cc372804f034a24ec31989010fce269c18f821d13ad01ae0ff86c709e6037c10288e90c562ee449d863b027e12b403583f706aa0acc53381cb955e06ee2aa854317b504fe31d85f50f821f1c4d5883b0f6209cc37486db04923352035c20509e6037c430892d094e38d43398ac70dca1e2c42283890e6e2ad2001c001126a000c46780bb112a24e406f806b0eda1dd44d3883b0e6e1c543f781a5027e240417c80bb112a21c4082893901be069429688b30a5214842798c0f104224dc0dd891710da1aec430892d17ca18a45ed81630932147c2ae8795038e32ba0ddc861125a1acc37380c70b1a314209fc52d1166148441d86c7125a24c41a3804f0d4e1acc35786d5122e294c18386471bc21e3c09f8388834b13cc6078861125a24c425386730dce1b942b3863f0c6e2f242cd81c7095501ae46780bb112a24e436384f301be0c6457b82f70cea19ec17d8901122e0d1c6f0804f107e268c4d68be70a4222cc436864700d604fe14280ff8d762f94314899d17b501ae17d89170d76177a027c2e10dca09cc49b863309aa24ea001c001126a013c001838306ea22cc0358916818f1b9453c86e680d7000449a804f060e1aec16982850176225449c84f301be02743b589ad0a4221b430a8be50c522f6c0b1865b06d60dbc1df827105020a3c006806b01ee060a04ec75d1661013e05d88951272218448082f910422b0a001c0bb112a24e427980df0006245c17d83190eda1dd441d87370f66302c6158bb3179e2fa43918bae800713cc06f86bb060e000c18c876d0eea20ec38a804f094e121c339868b04e616bc49d404f84fe23a2001c3070d7623a427980df10c6013c12e88b3037e14b400189ad0e6206ea027c6bb06aa23a4363886310c224b404a8003036606fc4598389143e07f4038878b018e26d42c3801d0f19000e35d88e910c224b413f82ff05fa19d427980df135a281439887e9107e15842b3813d0b361b9402784770c71000600180011d7d01ee246881c8007000422e8003072a00041c5807b06fe244c62184811ae2116a03dc0bb1485000e0008e63188602ec0008a4301be0dfc27981c912aa25b42408bc11ca6000c26b82f913f601ec42387a10eee1c5c3c1809d15ed01ee1bf82f91042260c06f81c909e627ec082896d1106255403d8af703fe25b444189550c021a6c07f898d17723a2c4b58b9f0c4a18b41fb84d1099e003c62981630a3e14844ab84ac81ff11e431d85f304e632fc33986af0d620b4416e89f90a52255c383407b81be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15bc0fe83c1077e14e40bc8093092e01c440a804181e2061201dc041007610822c6c56308e915be32b856e827703a4078801a818f031c09d45878306288c5ba456f83fa14e22b6c2d917562b342e0456b8b32333c21045398a8e27d4298c4b90dba03a41f74529962a1a6a291c3530d3d147e27b84ef12fd147642387830569143e31d85f30ba500d601a83ee865712e42de868a83431a0436186c501f73a4c25c40ed8342143c1bf83cd00161b6405d84d706e6008c0f68481188603b42a389f501f60caa287c1a1001602fc1e686d901760dfc0f6897a89af141c26ac00b0175133e24982f519162c5469d428986e6224a0d0c37f114e002c05f889f05120dcc44981ed001602fc44f83cd06f60df4447888b03fa133c0d042898aa60a221b8c9bd06e1133e07480f11019033606684ab8aa21504140449f93060474453449d82c20d7c07b8031171d123e00580be8197032c24f448d801e00643c6422383161c6433a8320832720ec4d3863f0446328a0c8c83b134e064c0c88a73064111fe245850e888b10c4222447781c62e0a23ac4f7177d0f2634883c88293085c0a440ef8d1a03ba236c4e516710836106899688a718dc32a444998b23272222c085109d110e3468d8883ef1a4c0fb426d867e09b2214cdd115a5109e1d28bd282bb3c5c0ae424f8d26093a20bc68d16110fae346856e87930e7c30943a389f636021d0c6931bed0e660fe8e08872f085c6b14381801627ea18ec4571d2d0c4e2d78a9e860717ec69242718d2609c217fc30714d90bde35d836a85e717f474542f18a8638e2170c5b30f790af60058870856b002c434427b8a8a259a128c2bd16a5092616f8092838b0f3422e40bf849207b40e280bf0c02092436c83cd06fe26342d78a411886117410a8e8b1772114c3128b85188e14f4466840e838b09240f680bf04f607141a380bf0c020924738839519160ad20e2c27b017e18041248251038a0ad627a80df025202fc30084a10c7617cc4ad84890816123c2b7872f0f82203c600837b04ca0fac38383f706fe25b447d82150b961f2430a85d30cbe1fe46cf82dd05a221042b58996838b092405f860104a20e544ad81c51ce109ee05f83cd04f60d44521427b849202fc1e6827b14850ace2e28b9d0c5a1894007425189fe1a820e2c0bf068e0e2c1c78023060e094419b415d8d7605740e242978c5e2fca05fc24903da02fa144c37d111507b61b9897306fa0dec5b841c58da21b4c72086230a762eb41c08bc2836b33d42f1415d8a9a3a020a7cdfd131904d618383351dea0d9c3618e07195902fe12486d9094202fc2fd896b1916103a098c161051205fa089c6c5196502fe1248589079a053c1bf88e1110625544b68885131a0b6407785f50c76244c1a48373114e008c06f8a4106fa310c15981130882314c12e8095038a19c43398131044a02fc0da83d3197e1e742228d82826317543ff87f70f421d944d183d304ae04d438340bf85b217d40e286730cea109c06f863b0e361c34384873b0fca056c0f68319040e080456380bf0892110c223865f192e20442b689a3142902fe06f863b052e15b40ae86e9108e20fc05f89a3026238da14bcc5b193e02fc3e541ed8eda1dd441d87150dd214e4274856c838b18ec1398c09108611140f6411386f6037c31d82d9038a1a9c33886af0d62097437e87b9012a201c14b82250e3606d40ae819709ea044a14bc5f50baa18846dd41c586f617d416c82731812211c3d0876507a606d40e28297040e080418982b50e3608946ed42b58fb21bfc310848d14410ace1bf814f11c226340778913079a0d2445383730046310c52084a11cc10a5e2fa82d900b60962147c27705e50a2629e854b0503161c3618016829f394c0a783cd0cde0f3407784d6829f394c1e6866f029e09242c482d90bea18ec1b98023060e0dfc06f84f500b60a040b5837b11f607f45ee80fd1cee04e410e872f0e620cd441d89a3071624641394281879a310a0a7c6d9079a0f24124837f114e141c1b9802305020dec47d837d118a07740fe814f02aa045478288150cfe314c10c802d1c1d0a061408e9103fa2902140c37d1189094619a80fd043a094213fc47516b509ee2838d8084e312242738e8e84a318ec2f9824f89ce102c5978cd90bb1092636c84a1079a0002117c453006d06964d3883b172e308c37240cd82c23aac6eb80cd00f21a0424e858682b3033c57d402f805e101a09fcb2f17e204e2089caa507a5031e39c8df880d70c0c627400d8da61aec5a340038c0218ac5ab4001800202ec44a8939126a000c00680c7071624f40ff845d0902037c03588cf126a24e444a86011ae2044c30a8ce30b8a19fc34286870d360dac2088a7513aa138428441138c0214ac35484f318ea387c1fb88111d16357c49d406b83fe14ac35480df10c224b4498806b0c2a185c30d8bb9127618ec07f87c10f8e20ec3d88ea1182903fe27980df01fd01ae29586a909e621844968c750d9a387c41987310fd220443e28be900d6303c23c85f907f2359c32e40c7927a07fc29586a909e6037c06386150c2e186c08988cf0c02338c2e5893b07ee09cc68784ac822707fc27980df10c224b44988bb9127604fc07fcc0f1c6a274a063c52b0d5213cc3668e1f10661fa441f87c50349003600688cf0176225406f893909e6) (ReplayFast.packedGroup 6 0xc1c581a7132a0dec1b98e430da61b44011851516ca3c5c5e1422f946a18a451c41a786fe069c1b98332834f0dfc06f800b07160f3428f822f07a211741838913034e12240848ce70aba1bd20d3c37f045e0f3422e83071226310c1c5848107a20f3c34486870a3e037c258826907221cc43b78af703fe069a1c8c0df156d09a61e6845d0902310c1bf838b196a238410984a1000608bc183891309620e4c1c883d1079e1a24343851f01be09a40d3c7390fd61cd43d884a108f232bc0d384cf0aba14842f88ac9056509a6470813d130625b4441847900ae1c343f28601056617142858a4b0c2a15c431984350cc508be1bf8885071612841e68c4308ba0dcc2408e1906d20dac65a827d04ee057c623809304d2116c039c07302e208ba134c37f110a0f34621845d07160dac0af848106d209dc0498095196a386413e8c4702ae0f4428f896d1106000c489839107261c2413484548a3f13cc27484b088ab244c06f81370212147a134c91312aa220c06f872f0e621c4c3b78af703fe2b1c22a88e1102e017c134451f9226037c09e804b0a3e1fcc3bb8af703fe016c22a88e1102e09a6173860104d1147e258896d1106025438687e505f2147c65784550ae20c644df8c0e8a3f12c413e82770c9e382a22ac1ff08a90db60e487750fde1c5406f800306d9133e33285990c662df225ac6f30da6145472086d10c121232160c60f0582193a246c43f0919122e24584a6891b005c24644b3918a152c4c444b1930629744c4436d86da1f846078571195d0cce35a86c1125101ce03983470666388c226894a845f01c402f83470666084c1178aa888ff063473c44698bba104222ac62d17710f4e27f8d92878315dc3408e288747118c68e8960871f146c50043718d5a149423f42f7985a1aa44b642b18d72005a119c2b10dc906f63618e0082bb060c0bf807900e23c02077cdd700f20a02017c455005d03b667685c4818f07f447240bd83fa2002048c01100122032026c31f064208ac1148af8803f034405e8136800703b409480ef018e0574001801f09f61b641d183470a52363200fc4fb15de0d1c267400382ba031c02680ef01da0dc44b180910006147c300840f0db206f42d78d1b150e11a400f896e837b000c28f856d06f6007c08488f7037a08545f1823308dd000e32c8003042a2f8c1ff82330a7e3a92048c601081e37d404882f706f60f0217bc003096a2f8a0dec1bd01ae0e02063c0c701de03b409486d9079a057417b838f0966258a1c7c4fb06a6161a17bc4fb1916151468b80fb0b7d057617b80ee818f013407780ed018e258a07dc6810d6e1ae407d40c7818e236c277838f11ba072446d88dd0ac6103c36c8e3d195e17ec2d785e702ba1f9a1c7c68f017e0e3c46c40c7818e16320aec83b1e0d031e0ae80c703922fd42a98be312dd031e29882d90bf2016c28f86bb134a031c1e981ff040a04243cd879d0e721d7c3d8813d0ade035c2b68307078218ac5f184b114a211ba2b6cf15121d14c616c85f900b6252443b897f039211e42b68acf185e269465f802501a2080431d840c8a47188c41e4395917e22bc6fe88c2871f1aec669404d81de03b409486d907160e3c1ca8023009a180429185311916124c2598d8d082216bc3968a8713b60c3c1f84523801602fc2c7852303da243c20786010db23c542d78a8708d1148e09485228b1f35c4485404d81da03bc1c7802302521b641e6804d0b1a13ec259835315de161e41384111b1912ce24984fb0d760c1c4ed85af082212cc2a285868b1b002c2c7404d81da03bc1c78023072a0134465890d06e21634487437183da03ba026c38b0016163c35d8129060e01342ef840f07161b641b886d91c7a242445d80d7185d177e2818545133e1a6c31486230b7633e44e48b8a8b1f02fc78b858e8a631b641e6800b000202fc57783471215148e35d8347060e39421e0cf0f11ed0bde36c83cd001607b4000404d809a0c1c35d855305ee1b541b48dab16ee32b419e43258d86294209ac307026a0cda077c0ed06fe03bc19281c50c021b6429183c11bc602fc2ef43c18ad20f02291c98909ee260c2988913072a007a192c37f01de03b44708325038a04a436c83cd0bfa378c05f897b09f6148a2fec3c10bf6123c2efcd0912f50f0636c8dc1017e25ec27d84b2864b03b41bf80ef038a1b6462589891306158c207805b09ee07240bc898d0bf616bc2f5821d0782244c1ca810906490f064c48371071622720bcccd1130503be1bf80ef038a123c1e0897a81df0dfc247897b0a0603b409483cd11c205e448980ef131a0d4c413417986fe0dcc011848f12f6140c1e6837b02f1117e249845f13ca32ec5f7811f0a22146468b86dd07de32846a444b38926117c18384110966279465d8bef018214443628d170dba1a2c2d983ee8b9f17ec2d785e719ee32342e285c713ee0c342e745d58d8a1a2a2e7c6090d1617063628e928b7b16ac2e9446983722e1440486c308d10dc62d785fb06e1161e2498a8514a23aa2234c49708d1069634881a48adf0b642d785fb00b617e4666825703fe08743d145398016000209acdab0269007e005801e8a63260c4c485691cad0f0628183cd06fa23142a38885090215bc0fe8539092e2054078821300ea161c0c2417991f605e462143bf8a6212ea0bcc547110a)) (q (ReplayFast.packedGroup 6 0x200236dc6db11f23a041c2898c8db71b6c461828506aa0e1c006898c8db703c407480bc85a307f444084ab0aa215044008dcf00ea147a030c0611b6908c611882d08dab01c403a807903aa2004324c64919651b3e57484cf04ee05cc15146b1869e27a2093c12716dd064e1d281928d4300ac05b468f8a9214ec331c6591bd2373a1e0c57707821bd232fc6271b9d196635c86b71b9d195e2968ae6876f0f941ef83b7143504c64c68385070e0de433788f91186249c0f1854703fa010440080e90261010603a80408cab133c0c046498d8a1b0c6e74647979a3132320c385127918fe1c582bc8c6f117424081fd1c8e18da31cc6c517b518de0fe818502fe01d40b0880488ff16bc55642af8016126426c8a850afa02ea14ec51b15b9020608480df05f2002c3e087cb134e1f343bb87171cb60c8c5978319027204dc23f82af0136020420587570539188611385f50bad184e24d811709b9184671f89f90e3611cc37f80530841183e1f283dd03ca0752301cda31b4d07de3bf87810ea21f540fb411186460c7c0ca81108bfb1af432445ef86fe22122efc2d30ec1177602788e8897310fc00c800f002e0fbc1f984b8853b092c14e45db8c7a08942ec405980b216f616d825688b716f42a280fb08b516f62ed85bd08b5176e34d85fb0c02176c26a87451266103a26ac4d5127e24e449d841119a2363449b45db927224fc49d841119a2117c49b45c18c5a18945ed45bf881631b22dec6810cfe1af435f8e9317b6226425c83e908ae17222c7c93f0b1227b449d853913fe3b3a2c6c0d719b9013e313804e895f16bc50484af0d15161e268840e81bb03745d245758bee376a29cc539127d15c636185c08adf0b6c16789f88adb1b041b482c10de50db60e4836c836b17ec5048c030a0606d22a7c1fd00f201c403a81d5105620c470c8a5e898f131c6778da88a6314fc63c45298c6a16f228fc27d120a0a8a267cae904ee38b2263c575141512d63008b56896323a461f8bfe892b000c4be801d1151123637281990dc511a607e89e5126d0fa61f483d108b71b4c3688e410a7e188c5ed44558dae1b4c35c8c1c888f13ec20743e98062310c24080e9042220121e8c6b70d722f6c2a786290dad0e4627d8d16847726ac4d3863b0bea089c4dd40cd8dc61ba41558d12800313b42b185890d1e130c3f987d70f6a1b64207873f08f233446578521127606fc4598391098e042409780cd12020f446be88cf0bf2108c00083f704750e4642386730dc618cc2fd8b2a819b158c3f984ed195e06fc4598cd11276071c0db873f0a4211e4261840f0b121a3c3da8861125a03f4084812f120203341c585af0721033636c80cd1a8e233c2fc800108460fdc25f80f101d220121e8ccd11276158c3f984ed195e071c0db873f0a4211e434788470fae1b64430892d0d0a1a242438681098e03f4084812f12020e441c583370d32179c5c286330c123754367893c8723211c3da86e90f2a18cc22385e70be2108a11dc68f108e1f5c25c84c10d0a121c24b80f1098e201407e8109120208ec2f78d4682a301140a8438d871a319a135c3c3075a2644001893c84d3065c15e414f8d6a09a202fc05f029e09ac36c8e7f079a2abc35a8e690da6189c1be846e84d7007435a8edd0473287c74d86d080bf017c72940cd868e17fc11c8ad90d0e17aa02fc3cd08ba0f3462186c104d6053c1e6812903fa0fa428183d1019a0e44004821300ea039c21a805f001e09f414f82e7145223b4049405f842601d407380090802154402f8875030a208c04940cd861e033221ac5411a590fa60a783e904d5105603a8405006d0f4607883d087d307f436082150c02349c5a7838107a20fa4344849509190fa625e8ed309750f46074839186fe20521c0c625149d09ae00e8ebc849309ac124826686db11e427b8b5513d5053e0a78eda85bb34bc3f78d2285a3083c133426588ae18c212ec67f1d5907be34a87d70fa61e0c3a883230cf2176a0e2c3e907ce36544a841a78aa21504751414f803a29041bd88f3136e2922054c4f919350076001801d190501ce0c180a902fd0076001801d132a0df41bd8073142622b2039ce4300062654369854306f62e1c368401d838a29041be837f118a007472981a7094204a45e0898900e6260c207814f0786116a0a7c9131a3e053a039c6c11d8e0e4200eca41038a0df446280df034e09944c481c909e601cc4898381021200744c14073910a1b041aa83070786097417f8e1916d632d41b58073188d007626181a7000609944c484f30392037c1be88c51106255452081c502520e04082810107a20074109807503de396416582d10c5a388a0f7c7970f321e7c4d3876f13461fbc15a8af7181e32bc0f787de85a3072427980df034e0e04082888312aa25b400182cb05a20b7414f870d15f209f43f2836d188e2bdc28581ef0ae20ad46998cae87a3069c1328989039213cc06f838101fa29040e2837d118a07f444286c1196a2054514830f093601c4173868b093608542d782a7082218b4270857d0501099606f800b110a04a442e8d711306244c24484e902120af43bd878113461cdc3ea826502721054597405f80be084c01b43cf8f56107a1c9cc4904ae089464f4269878609a21c8c6c1191615dc1e984690de1069e00181a7190509a618384b4834f) (ReplayFast.packedGroup 6 0x27211ec23d013908de11b809c8c8b191404e45b78b6e02722fdc5fb013917fe2ff809c8cdf173440b42418b9a0902327c5cd0c9d09162e682448bd317a404e45eb8bd602722f3c5e7013916d62da809c8b5f16bc04e44118b9a1042331c9ed0139149600980110012207c00e8863069a121e2f7885282a3121c0a8448b8186011c04e8dfd0a49011e02480471da1024604886290c5a122c44245ef81860c6c02482471bfa347c440409180260024008809110a617bc40286591af6212a32fc3510d39196600980090022000c02f87f08bdf0244292c60510a5122e1c28856890f140c07c415181ea218c07cc6010d4903d600980110012207c0218045003a212c1a8815302a2077407c4091812203d219ec0130012004400187f10d6a17ba07ac0130022002440280030a4a1fc2048c09101ea0cf442543d380860024022801102a605440ed80f8867b004c0048011008a010c516834f0db210cc218808b13da1a7c3278501035e2654360888506f228320b4c3b30d821bd207ac24701860c6c07a88791bfa22042f185fb07fe28e207ac0f5018604a4048824708660c6c04580490026002400883d309f6006c40f8d1f013a193c05e8a0d060205a454c838b15660cf20b4c0c3044e10cc0458013001200443bf87810e221cdc2ba8ad105960b4c3fd8def0fb902f61d980bc81eb024421980c30116012401c80130012011400881690036282434f809d0c9e37f443c89e509ba207c3408ac30de607fc10283b307aa03d43ee41698186122c43c8dfd14122202048c4330862022c3288659012205a42fd888082d305a432f884a82d32224061808b0112020c02480390026002402280111bfa016c43c85ed09c613ec27f881f0036161423c84e1073a1a14243891b1cd222142958c7f07ee05a42e445ed818637f443c8889044e0124433886f00260024022801113ca137c40f855d09ea037c20b875b0aea01641678d4e8123022c21986510cb210c40248047002617b404e865f01221a6c0618dfd10f2016c044804900260024022801109c613fc00d858508f213843428cfb0b8a0fdc0ff842317b20ce232fc889011201240218013001201140088a2d003616146688daf10f1196602480470be217d42f688808c9b17c402480470bee331444045259c863b0227ec0130022002440281ed1d81122e02480451b09113e292848a881b113c24243d782ea0d9a19cc05b1701030e061840d07ae216c023801300120114008837506ee1f743fd834306721a0c50f86d31bfe150c21f44c78c561f7223eca130fb9103600980090022201406183551d750f5e061833d86f22212098c049008a13ec4f240f585060a82061c85b01160224041804700260024022801112360c1c7588889067a0eb40018804817b1b04379409d826224ec061809d130e220407a898d017a0e141c3837911f2230c49386d51dde0d3c523847c826304c441242d186ce0c3c1c74131813a261c098837b11f2000c4c78e430486197c7344243887a131a098c373124d030e07a898d013a261c4408131070e0de41c2866f1186249c47c81e30daa030c2a5853d1b9e189428f40c3830a030c32a40f5813a261c34786e8813b027445282430cde263405e80f5070e230c0ed8379124e0e1447c86d502fa145c2c48eef03fa058440082d1169a220451d8a4708ae373c13e829f00560d3c27e42d19102291c36a80f50b120b4415182a70aae09dc015844b016e024a164c09b084103de3438a1900660f5a04ec0f501ee230c04e85530aa215044c6866f1b9e0de41c2892711f21894168409d81ee230c04e80f50a4225a44a8887f12f213cc00e80df12760d341a188df1222090c4c686e100b62b0c1008207059220dc32687cb0f8e1c5c3a4813902021032326cc0f095a1cf46c383f90c2e2682164c20709e61ecc38a873d0819090e07b88c301ea150c2aa866281ef0e1c1c18377131a23e478b8926813b03dc4c680f5013a24ec00e837d12f2154c461409d813a230c1c1837711f2249c07b8f171319027607b898d01ea1484440855312f213cc06f824311f20dd44938a5711be0b4c10289ad0139090e07a85550a86373c32c8dfe81ef03d444086c70cde0e1c1bc83851186249c47c86fd02ea133a07ac6e9131a03dc45286db01ea2204337838706f20e14461892711f21bec0fe86d51bae19540c2819d0366077c5748a4703aa09dc36783dd053e18541a6803504860b24304864d129e1b0437a88750aba25e46c880df0a56387c3f446d583fa220436a40f78dce03da38cc34f1be229141d6830714763bcc08a81db152d1b9e07a86e7069e22041c38379070a230c49388f903b62c7c0bf81d502be291c1ed46e79c9e03da36dc0f509e213ac47846498426039a0bbc1fb028a289a07ac0f501ef1ba44c640f58db625e437388a5003a24ec07a888106f20e1449388f901861954038807500f2075432480f6818703d40b880c302be05dc07b8a4700622dd41f0417182e2133a37ec3e507be0ba40ea46fb86862cfa370c979070a23e400e893b09e625a4440887f1aca1b84040898f16062442373c6e70dd31b4c74086d70cb2249c317837511f11b9e4c680bd86f20e141c3892711f2230c07280eb01791036100840d17551b866d987c51ac91b6e36d892706ee0de41ba88c3131a23e407880e908aa))) (q (q (ReplayFast.packedGroup 6 0x8742d785e90c66002c15886a90dc90016460808b03be0ec41d781fd00e21274002817d168a0d7c00d8b8f08b200ac73a4005893a148446081fd05620ecc4c586a9011602541d6890f07161b1c6ec813b114625dc098835b06c200146398615169a1b34289882d107609cc0cbc5af0d15001617c80cf05621aa4348894d10f607fc018831900361db43ba8771018203144d3883b0e2a20cc1908aed16421b94366819712fe157400284db09c630c2098cb8f1cde00c4098449d9182022c03881fd03be061423e8dd90276127231ac0f503860a4c0af847c8c231bec722876a8c1f16dc4e483b68bdf091c02f41ab824606ac0cf83e08bdb022c1b5431f8c4628ca12fc21d04be306418f45bf861a31da178c5af0d1e198c2fd8e4506920d443c78d3d0dd10ac64c482b105e2008c35d8e691e2e390431188f71d46150c2f642f186ea0ddc47b88c10c56284c6ef82f10d6e3a8a158c6d31d02008c35b82b10b7d11567408c348563115454786d70da6006c31782b08bdb0e0c46045cd869a149a2dfc37511ed153e1138a9914062bf2292cae5199e2eaa28fc057160d13f63e689ab1b79133e1ef82b7033e02cc04444078916101c0eb81c2876f005413c81fd02cd08ce11982b4801300241db40f7801203da263c0090e3105de004817682e300240b8448b80121bf2243c0090d9d11f60048654887f002428f443b8012133a21cc0090a9d10be004864a806b002401a44078012183a124c00904910576004815c877f00241df42eb80120baa1fac009147907ee00481fa84db002413643f38012295a1f7c00914350f4e0048ae8876b0024650436580122b7a19ec00919950b7600486e684f700243c641f7801229820eac0091431070e0048a46835f00241f7417580120fd20a8c0090871051e00483f28263002446940f580122412079c009085d031e0048a3a818700241da409d801228a2049c0090f6d024600487a8811700240ea40898012024a041c34f15dd011e2d785fb0b8d0116004844b08ae01d40af8175148e38ac153899b04ee0d941b184450125010e2008e66807323fc06388ae8027002400e881f06fe205409483f307de10e421d80030fe21ad402f8e4d04f61514237855301e612f427d81af1a0218cc76c87348023318c26e4009807218040048cfd0071002601c82470026002400888050cbe196440640398072002400980110262200c0218815008e0114402404987661b7a021c013002200240218805007204c4401804595c6122c406404380260024008809d003611e401c80450fc61934061800305b2010c3f8899513d618cc5898cbf05ba2062022c0130012004404e801b0092011427184eb13ca200a021c0130012004404e801b008601140d981c303921fec40685051499011e1e686c71d8100e60088009002602444068039069e011a01cc039002600440048047900a004c0048011067a0dfc1bd847d102900e600980090022027400d8083011602245088091101a13c43f18043008a011c55d880307a600e40a581db0ff60e1c1bb8383102a008c78b87dc8073030c32682f9044e16fc085810d0816004c0048011013a006c433886f0072033c0a383e507be0b2c1c58761056a329c100877f03ee18f431a87490abe1842048c083011602245088009002600443f180c30122198c34a82270bee037c06182f900b6004c0088009003a201404e801b01ea0b2c12b875b0ec6269c39b82b515ae367207ac3e507ba06cc1c58ab70ef20c7a048c0110012004c041808b0112284424388030fc6027400d80c3063602440248039008a1dac20380f50d32137c4f184dd158615f434281ff040a10fc2e486250fb903d600980090022200c02d8091080e020c04580891422037c04e801b09e6054407a881482a3004c00480110106022c0448a11013a006c061852b098e07fc10281510fb9131e54a89ad0eb90546041808b0112284400980090022027400d852b0122101c02480450b962e741c086150f361a1421f84e108f228dc2ae882f0d521fc207ac0130012004404e801b018600e456181ff040a131c2e5409d80260024008809d09fe140c2838803101a03d42f787e281eb004c0088009013a141c406850309fe200c2928d6e813b004c0048011013a091c0a888050cb203d4570880c82a3054404ec01300220024022804309fa28b440687e301860c6c024864d036a37f44018d930bd9011e023809c8487173412147198b9a1c623cfc5cd15e10f062e683c085831734160479d926602720dac1b5013913562e684d488ff11fc04e44af895e02722b6c5cd0ad91e6e2e68bf6838b17340e2422f845e027209ac5cd02690e562e683948b9f173c04e41a5834a02722c5c58b013906e60dc809c829317340a447998b9a2f723cbc5cd1de91e562e68ee68f1f33dc04e45e38bc602723c2c96b01391dae68f809c85d70bac04e47578b9a372a3aacce301391d4e2e68d448e97368404e460b8b9a182a3a2cec901390bce179809c8b3b167404e426d84da0272189c313013910de21b809c8e7f1734779473b9bda027239ccb9f01391cb62e68c8e8e472f4404e4721970a027238eca3901390c0e181809c8a4f149c04e45698ad2027237dc82701391ba6646809c8dcf2a0c04e46e19772027236dcb9501391b5658d809c8d4b2a8c04e468f9412) (ReplayFast.packedGroup 6 0x1d2409c83230836037c06880db043e33841fe408388c62eaa03fc0010cc501f60008663069e24c403e837f12d901f6000807d00021a3a03ec50505e1017e00085ff0d3a0d4444d8247069a24c4001805f12e10006000807f00fa0004005834f15c6257434f846508c6118427185010a0e2584002852b0912354a03ec00100fa01fe1bf893080fb01f4002889b00021194233846308c2002c30288d509ee17dc02d84210f561f344d5883b017617646ea8677043a089c4b8817f120d01f644d807d00021194231800b09c613fc281896112ba007406f816d126233fc46a8537069a22e41bc83f3004501f644d80010d8e119c231800b00fa32ac48382f900fe020c5778c8b069a17c446a82270bb21fe442082f6810703e444d896102121194233846311aa089c0f78323099a1dfc33b87510c4101fe655890708ce118c4b8869b0d3e17c41a688d5044e329c2ec838b0ffe1e0c19180fd02120f044b0407d9136002c498801d000625744b8805f00fa2584277816c80fb1044054400192da0004271841100fa226c27b84f509de00144ae896109262bbc58082f512e234ec0018343126101f600084e300fa05bc46a407d80fa00044b6807f12ba139c4b08083017d01fe4d7834f03da24c203ec4110002138c23384630016001427884eb12ba25844ff89b1092613741a889070d3603f446a82f9044e17c42ec8ca5064500064b6800112ba01f446a807f11360074302893080ff25b4000895d00fa35ec46a407d928201fc03e886b08ca119c2318461001606944b083a309121f5c3e987cd0eee1d243a887b10fce17dc0b68b190842176405d889b07f6089c110824b0cf2241c18c834901c203542518ab10e0a00143a78595162607320d2c46708c6118400585f7017e2af444d80df00b610843d587b513561ddc38b85d901762adc33c81b30632089c102890706ca23ba05fc5f708ce118c0058931017e00744b8899511362c4448382f9044e329c2ec838b135629744078b130009061e0648ed482db1194231846100b617dc21087ab0f9a26ac2628677017500064b68001000a05b44b885450a06357418f8243097105b62a2850308ca000c4988e811c1a247448383c9044e03e446a400192da002c0b687e7107600040c38e4d12e100060b687ed0f621fac3d787f30e2e1f9c4d587cd12da1194231800b0a42154c45c800112e2069428284fb11362584680858d098a017c48386771262300c2f880ba834b119c23184610d3617c42ec860111aa1994126842080031624232846708c6118400586d9140e00043388673017613142f8896118061ac42088d8c82db05b44b64187985a3a040c3416d88ca11842c987db0a4211942338461001605b445c89f31cfe1b5c35386150be632620c3c6b3123905fe232846306860ee4655833509c61a0c262860b12c102ee23184670ba5013e223869a801b11cc297859a80030004001800b017612541be88c7085a1efa000c00b0176001444a893f0a7200344678d7112020be426a8d7112021a3c27d8937081e0424000873b0f062dea006c005001a163c29c800b0176091c320835311d2013c2fd85af0f3a103c2f387210bd618343128327095e170a027c93f000a1044668893709f6117a006c539001a0dd41c18023136e22ca006c539001a013c35c89f2809f14e42a985dd0dad0036474853911662abc1bb8e69009e14fc006416b81e21a046298551080212fa09dc6e50dc60e945ad4091873e0692002c2b106f224941c388c10caa24e400283210122069c255827d0c4a0cf407a82a08123001419081fd027610e40e0818501220864148401b89de3552002c2b11cba0ac40b5817f124a00144c586c106420ecc5bc8669003601d40c3829105ce09dc1d78c730112057c4a3817d0d0e00cc2e443af82fe2494190800513161b041d98b790cd2006c03a818705ce0a4414a8b4085cf03d414f429183a60f4c0e18e1a830f05fc492800513161b0419083b316f219a410c801a80570a4407a4005856205ac0bf892512ee123c49c832105ce25dc2478939069e228c1588dc3070e23040bf8925000a2374190802b059603d414a8291030e1dcc38886e10363089c2ba418780560c844bb848f12720ac43548dc3070e23040bf892501ea0a440e1815f030e0a541ea82cb075e0d3c45180df05f2001446e842712ca253443d8af7040e080437085f5044e0f6402a82570eb608ec20b80fd0aba06c21ecc48f039e2be411d872f156d00ae1d78977091e24e41a788a301be0ac43548dc3070e230417c800b02fe2494190800511ba25944a683e10716022c24e80950a4200ac57b81ff040e31cc6278615150100ae4bb848f0716370c00288dd0eda269c41d802a875f0c840bf8925056225dc2478387118207f449c83d907a610ec13b816102e62d9c00d42e78916074c1e981c3075e0f7216fc3b907c508d617382df011105060fd82350282289a0b5c3871181001600288c1070e0ac2002c3210caa24e4172816b02fe2494324834d000a0f6a324c32103fa0f4c21d816102e6192400d45bf869a0f920bfc3790561024619081fd0b7e006c0b084ab00e701cc048817e8cab0dfc158464d84fa1894152464b84820cd20f2c1e505b910de0848b7b0bd50c86158838511ed0ad61a8843702631bec722878480570be454c85fb056a)) (q (ReplayFast.packedGroup 6 0x10b2034c069092a165a07bc2e303f501a60348596818316bc2e240698146164a024c04907bd00a63638379070e07d44958029118d011610380db15ed00ae1728601069a085415082670cde1b82014c1fd005210cc21e82810fe201d4312843e805300ac31a804502e200a46fd86c502c611f4038807503aa17b2014c1fd00f206040b0815f0fe200c47158029054e09dc22680b70111011601581fd073210ec0b98161052208643f8402b808a10ec01584571bf6144c288806907ea0f640be40698056115c6fd8a0f122a07b430a8045087615244be853d132214840fe8355019e05ec29d88a900160be42798e1f0a8e1dec398875d0fd207fc5de82e7052a09dc328806911c60d346b0860104be09ba034c54709e6245417c800b12b2221c12382071a9a11bc1288105088e10942ba85448057011421d854912fa14f44c881fd005631cc045811306ce0a4c0be80cf0a7622a403480f71bf501a6639808b02260b9447182cb0a42069427981b10dc2387c2fa8811165900ae022843b03fa07fc01584870716022c1d68071122a0a8c0be835b06c2033c01887f101ca031406088a915ee1db44d38e5b130a065c6fd844b016e085403441978a2213842088196808b058c0228dfa890f00ac24383e0808b07f40b080450fe106c60fe8615059600ac17482e50c6a03d40e1808b11c609f414981d302be14f40be8991019e186c30b86e10bea1cfc6f8891505f2089c3b080f7036214ec45440f78d8a03dc70b41b18a9225f42908dfb036206922a4c5510a8237ea0d8c247003a24fc4ac888703fe31cc04580ff0dc21f2c3b28113059603d439f8df103622452089c1fd15520a9c150807504fa1fc40898dfa8a8f13cc29580df14b619d445b8afa8a8b17ec2d785e88a7f002c585405580aa16f229ec5431dd90a2e332828b0cb914ee07580e50fe111c605484d887d718ec4d58d1107d62cd42ec424b8aba11c4125453994d2277c5d941e9816607a229bc1a709b1147e0f386d28a1f02a434d450986760c241204507834e1bd211cc935000625f475f837b06fa17944798239117901ce362816300e5140e28d82f489ff081416984c596622f645d5449185b611fa200c7a508710a5e31382968743020c34d4359881611e43d987d51aaa1324265805109221594380842c84370d6410d862b1e110d6610d862301f622cc0dd86d285f71a942f1421b81f61b420e5c48909ce129a07dc6bb132a0d64001802301f608543028be08317102c34189ab07422bd42ec40fb81f610040c5899504361b5c35b80030d76072a0c5c6bb0046086c35c86b7031630846ef8c248317086c36b80fb0cfe062c2e1845101d9062e35d802304361b5c1ac81ff132a1ae435b85f10bf6062c27c82fb157a29dc26244f982fe2edc26ac34f099b02ec34f42fb86ee3be42aa8cd11d49062e35d802305f6148406f83190eda1dd43b989a70e6e1c543888d3900b613d455b813904aa129c06e818b044227ba262c3771115020634780a90bc500060008080897300042b740cd800203321c9c0010725128e00089a0809b0004026406b800201aa07fc00101fd12760008e94875300041d4449580022d6204cc0010131123e0008a528907000468a447f80021c0a23ac0010f250e6e000839a839f00040e7446f8002313a233c0011879119600089f888c700043dc442b800210aa230c0010e19117e000871a888f00045d4443980021eea216c0010e1110960008afe87db00041f6441b80022be210dc3590d721adc3148017001e00644ca80fb107a123c402862b0c0a086a1acc41b0c520d6220dc0fb0d721adc33f85c90dae114478643f39dae1a7c1a7890087a311e431d8d5f051619921acc6b90d6e1aec33f80170032003c1ac81af06ea17243158bc2872302345cc40fb932a000c1e886b70d723a4c30283f30bf603ec35d80230d6e1ae4749899506ee11bc1c88cd11d5e1b5a07dc0bf010603ea200c6b90d6e1aec41e89210c52377c1bb88bc87e71ae435b867f0b86171c314862b00323a621ecc07101150f4e447801d11d10b3631e82cd0cc90f26054869e878305fc36b43af834e1bc21a5c0bf0da504ee348813a809b1a540264223831a088a19cc5f70671064e348819283231a440c84141869605021d1c4f70a3d0d962fa85da80b317e402c43278d1a143a16fc34305bd002619f800883d316240f441eb8b1207aa191c5890ab10c862c48556863f162428442f78b12120a17ac5890b090ac62c48582800b1694002424d8b420012125c59f0009090e2d3800483df15cc00241ed8a7a00120f3c53b0009078e0f3800483bb13e400241c18af200120dac57b0009069e2bb8004834b152c002417f8a9200120b6c547000903860ee800481ab153400240bf8a8a001205dc507000902a627f80048107140c002407f83c6001203ec45719b5017e10a847e800300042fd807d113601fc498801d12ba017c46a846519e211d4002407f80fe017c46a807d113600041a1890705f202a44ae80df0b5e17ec0da800501061ed43bb871706322ad46ce81ff040a22e40d986e10b8e1ce44778033005a18ac2f040838002017c46a807d113606d40418004815301fc1a1800101521e744b040a980fa226c02f88d500b6241c17c8941084a21ac232846308c2002c277810909961f5c3e987170f06) (ReplayFast.packedGroup 6 0x1b4a16fc4cf07b9096e2da8e48845b17d45a8420b97561ed43bb80450eca016c2fc84c515ee095416d80d108fd07262d785e70e421e3c30486e0836314ac3b687c1105a2bdc71284131b0d054e27980011ac901ae10588e900d61814464406b8bf2054c02d81b108f213dc0e488fb04b623cc06f852b1ab2054c0e488fb0362082c474822d05b6096c479852b01be0b3c165800b09ee23ac42a83fb07f201ac4d189ad1c3e185c07f406b8362054c47588550ef61cc455b81b3036e0f941f0845f06860e2c03588e484b717e40a9805b048e06c423c84f7041623a40e488fb0252096c3bf874906f22a74211802308120fdc15088f50816198c34783430b9d096e105825b082208b4165815300b606c423c84f7041623a417188f51cfa37f46aa88fd11ca1ebc16f83430fd606cc691828e85c727fc27d84930686137447280fd05bb089c29f425b8016054c34785fb0b5e13ec602804f11ea0be421b422d82a617e402d81b108f2082c474822d165a199430a863304b623cc16e87b50eca2cc412b81ff043a1b84113863b11ca23f41a18d5085bb17e40a9805b036211e427b820b11d204a454e842308120fdc15088f508160aae2fd871c854327fc27d849306863ad212dc5f9036211e40e488fb045a19943198b2d0c36054c27b820b11d223ac42a83790a56008c12d87f308a602f447e425b8362054c0e488fb06f2008c06f85f900b613dc47587170eca2fa409c8b3104ae081c10e84471be22392116c1530bf2016c0d8847909ee082c47481c911f6206c40987650f5e2cc412b842303fe08741fb8047044e23946f8837911cd082e52081c982a6082c474822d1192000c4ca88fd036213dc02d81c9187e17e41b68d2b1025082e302825b041622b446488e50542054c06b81b111d6016c27b8d010e5e1cd44d387110e920aac2d785f908f22a74211840907ee1e3c2e342ab89ee016c17c800b0bee089c5a58a951a0e15d41558201040e015420d42a185f2054c06b800b036223ac42a85f10bf6089c02d84f71a02341c3978735020a04044d3871116962a5402a85750556044a12dc8c9041622b40d88153068632ac33184e308f2016c68087350e92355447a89ff160a23ca105c0fb0da21b4c2a1820a836306c447d825b0da206c447d825b0d6e1ae41e08bc284b706c447d80fb036223ec28f820b8c46082a0d8c1b10d3e06c412d815309c602a404188f511e6198c20582a11192016c6fe88e50d261b1c06f813f01fa29146dc88e68543181412d41b184b6054c1a68343119223940d880a9052223d20d8c69b0be2096c1a188e505f2002c1a688c9079a054c42a805b0bf60a44208822711ea06c447980df09ea341c07e810509be15740d388fd070e1aa420b84270e5e1d6c09e8055039d06c60a9825b06860d3446488e50d360a4447a85fb082204a40d889c313ca124c47e81ef1a7612f40088e9301920e7414ac32500450a4612384c31bfa1a3c04185e284db020c655425b84b623a4001815302520f4c47989950695098641a87b11abd054e0a988e904da0a544ca88fd1c9a390c368837d05ba22b20a9c261111e09b414a88fd052223940a98d7b11922af447a834f05e20a847268e4313e20b762a1866c85431a7c271869d0be223cc456852d0816089c475885504c60fec1fc810b0f8211b214ac153111e000c474834f157a39f4331429184c223cc44783491af6232413681530cc60d2455d88f51dae1a742f884e30ea639f447e8995052209c42ae86f10dea0b1c3cd86d0852311e420588eb10aa1f4c3e687490ea21f9c6ca8e3f06ca14a41fc8d7705de23a42c98599093a123a0a9c88f017609b40a988fd0d3e0d3c4748e4d01aa3baa0a9c88f0176000c148411981fa1ff430181530faa02c408c827084db223c13680bb147e0a4653588e884db223c136834f04b509b613088f304da13c423c85fb0be223ec295888f1af623244758855157623d473e87530912102c47e8d530aba159412d83cd051e2394113826307f60fe408587ab0f821f9c4078e3f08da166c6b58494851f0ee437a86f70d061af432782c5066909b634e88fb111e0d3c1bf88e882171a5c3e689ab09fa2c8c2eb810b07d9098e2fb840b044e1a5c24484a50f821f1c3e689ab09fa1d2459185d70216106420f85ad0b5611cc02984a284c3223c13088fb15c623a40018e7f1db50986447826115c623a2130c6c71481096e52088e8845b000c2f788fc83f70ee451586f70d7e0ac20fac37907b60eb401141778be6102c1f583ce823b1b744a984ba8233157400241158c52188c00b40f7845a1d64215406381763b5a004c34500120474513806303f603da004c25b04c205dc08c83ef022a00240fa80bb05be085c1078141100509861a2869e84b70d1451381fb00c6054c03182610175018e004834504b6018c061833a84c3289c0fd83450296002451381fb04c60b7c1308c0284c70d145228023146207d4131837704bd098e29d8cd11b7d097e77c88c681ef14040a9400981ee00220a0ccd10fe103de07b814084a300cc1da41f585d6162c175834503ea018c131874b05b907d62ff826c8363077424985368087125c0a34037880a01d401b84350c9a003c316804315b62aa4058828e832f0b1c3cd417b8d820394659809d078a0f1c0ec8b4482e315741264113958e)))) (q (q (q (ReplayFast.packedGroup 6 0x72628488ab026e231c00188b3068622bc1ce88b1111613dc1a08dfd00b6104411385f50c760be400588b5109a061c45e80df1586341c103820501fa072434c8269118a1aa417981b1084e0b6c1b641c989ba137c344868109320bc41b583b105e9061e27d84930392270c4f280111a7612ec2b88511030d082e100841a826f231c00188b30686222c10588bd118e142445588b5109a17ec09b84090b06231435483d90a61160e2fd853109fe09a2105c8c7000622cc1a1888b115e0be400588c70a1222ac45a85fb026e0e8420484f717561eac3da89a7032606443bb87170416011410083171a9a2fa420d457f8fea357a284c6050c0222cc00188c70bde197c44541159cd2142408a413d89ee1ccc09e457b8d5227420f2c0c7060e07922bcc385080e2d82239c21108e515de21d88e08a630e8404041658ae20c3c49781651da905460b1817b03fa14c40a843c1914e00744bd43b58bee2ed20bfc17f114d0e66630833b07321a0c65b439987720e62147c0150616192a0fdc28f07820ed40fd457393061aa44c240138032004a28fc6d31c8237ac0f38bda8a2b2b946498d9c89df10243d58a9c8027005c00780128877244c63588a686830e5444540138026203215cc2bf05720282191c6b70a9503be1ce802280e701cc07740c58d0a03141a08146850b147c2e241778d1a13bc0bb41979c9a390c36883230a22145433181970de101ae21d806a805b00b4035415b850a056a14bc29700d505ee0bd806a8adf15fc03540ef81de01aa01bc03700d50e4614283908ab319340354407880e01aa2abc60f00d50ede1db806a846b08d4035405f80be01aa2a6cb6900d5152e6ff806a898f131c0354041808201aa245c48b00d509961428264896b12d403545498b8201aa258c2850961105620a806a81cf039c03544ab895601aa124c24900d50e061c0806a82bb057403541bd837a01aa2a3cf1700d50ace159806a8a7b287c035453b8ca601aa29bc285148114c6681806a85030a04035441d883a01aa240c285090107f60fe806a8a4736b4035451f979a01aa28dcb7900d51116222806a85c30b84035450d978a01aa176c28505d91426142865a8a07358403544fd850a32b219ec33d00d510a6214806a89f320a403544cf971201aa0e1c1c300d503d607a806a88b3116403540c7818e01aa25ec285164d12ce5b5806a89532c7c035407180e201aa037c06f00d50a6e14d806a85270a4c035427d84fa01aa24ec2850c611256313806a890f18940354299853201aa03ac07500d509e613c806a85cb0b9403542a5854a01aa151c2a300d501e603c806a890b18b4035447f8c5e01aa153c2a700d5084e109806a8433086403542e985d201aa163c3ad0f2d034e0698b1c804b0b1c327401f81be19cc35784a90e0e009400f443f8d72385214fc0bb04ef0014126844b090909a621f806a813f197423184651016027c6aa864284af09dc0354199833209a2050c29f00d500a636380290f7d026e24a809b0142095a239c64700d510ee13b843a865f335402c8e33092a1d1a090c1211d9a0b8e1a18662824304841a18ecc824335c444685f5082204820f4c2c50481048634e80fb0d3e35c4446817f08e60b8c6f5843f1c821b4444f831f14ee2d7403586150b76222c289851105a63304270868b112a048419783dd03d20f7a144c0c307b905fe23f88950512121c035847f112a000c4548e691c9a189c0bf448788fe0dec44a447f88fe3a04587447f81aa05fc27c888b1bfe0e0c035417f83ce05fc5ae447d986601aa239c2e31bd614c2156c667055a1972210c4211a0a1062237c4890d52158c27289cc84230844035446d8032003c00b83f088ab13a409f41e18d2a0782229c2d3040a08b41138e04889b2e8466a44478986103c36c84a10f0910fe07d8a12842b085403543e7879a12841c3888b113e22541f388d7005a0e14035443b94c6022221bc0f302a20c8220fc41f02fe12ca20fcc4701aa2eb2164c565031a1662051c0a30591104e2978c5c880316b41108d6c87fb31042ba41f783ee01aa1fac6b3073e34e44e786ec87cf185430e8d5700d50f6629584f7175614943d687af036e26cc3f5881318be1b346b9861708a6158425c8cd485e714ac35485f900b613dc12b875d0ec61d7c4d987ef1026317c366845319a9072627d84931d6904de2fd81c8805b18041a682e505e60854137802d0e7100ae015806a81b306fc06c8657192604da1e9c52b0d990f3e6bd866306920bea1e2cd791b290f061a183b9051e1bbc1da82b1087a193c65c8a25066a032409243b5877202340d683998a1231821b6c2270d2a269c4d589c5137616b420d43618e1e32ba114c40b0f660e8c3498d97021208a4115835884971aa4419881310821b3432e86e30a42092a1adc08503ae06b430143578efe1ec44e38b2c86970f141b4434589ca1292192c0830d3d0c161f3840107f906260c4859a83bb158468641898a1a16620adc15b01f60b8c74386d10a86148a0adc55308aa01aa048c6b30121007e251842b0e261d041ab801f0312056a0b3c6bb0d12126424d899902cd06460db83a7032106a628d81a90561066e24981dd0975064608281910ace066a0eacee901d60752178c1a90a050bbe2d9830d0d150bae35586ad087101ee182807a85cf07fc55c42e381f6) (ReplayFast.packedGroup 6 0x4741bd8116823b1a0c29d853d001d045e08a81db01c206ec740411583b603840ec842f022e24f4033809d070a095c1eb8114822f019c0ec842f013a045c1eb853704ad045e070842f0a6e045603a8257043205441528485001d03d6001802881c310bc0ec80e1005202742fe40e18db2019a063c257171a13041b48035057101ce255807281330dd40118e8101aa0e0c00e408f869e101a035c00b0332088c657406981c20072033c06700d2135c05d811d069e1404250813104d203ec1ba83830da639046f58023003a150c04781151d4a003c0a040698132047403385010016135c1a780bb094200a409880f502f20e1405d850102f214ac31d834f09c6000c094806b108e20fc42288430eca26cc3d987d50fde1ec40e28ee306f20e1c1e98023003a185c0ed80c703a2089c66b83a5074e0cbc03440f5805233442b9406b8c76305464882730aba260c4a4887712460e2c0c38387018e0f6c00e81d105d203d406680fd00d5026603380bb0052047426b834f0a0212840988d6f0231019e0b3811d013200a436384a1000604ec53585fb02620ad43c285af0692103c3208387003a03840e48549056605b415582110432021c01a8067022e03940a641c981c21b1c0f6863682db16bc2fd80290006152415980ed1c9610cc3288544827702640b384110d8e047401480030276139c0e4893702de190476b816d119d072608e813b09ce00a41a781e301f232ac55e88db0392243209dc411027507263548ad519ad04ee53580290d8e04740018641027505b64808387073a00740b689168277000c0b788cf10c224b431d868d0d520fcc17c8387073a007448b816d126e12242058ce9045a1fdc3fc89b30e4a210462f85ab027505b60fe80e1055e184c2a4880501d6086403a82a5030a069427c416780520264354811d000614ac535892d10c211e4278868f0016104431d8cd107e605bc5038937119e157426f80fd0199026653580988233334446d4099813200a4001821a813304742508029000624f41a781310d1a17cc31d809903c62aec65586a301f2260c4898ca90816089c08c40998052000c49e834f023a1284098863b08221a344aa8883025213c423c8cd113060b540b388e101fa127c489822705f20e7411d853f19ca1d0c3ad876d0f821f9c407877d0ce216ac6b5884104e630540ee83a701320cba08ec16d0a0a047457180290006116c49e416d823a00a40018935069e25ec0b681310bf2000c49a8abd12ea002c668840b017632ac485845304d105b6014800302da24d446c8abd069e149c4ba8cd1017603e20b6c02900062b8c57088ce823b00a4001811d0a0a24d405d834f0a023bdc6688130823b1b1c0148003039229ac49a811d02da038431b41c983921a3c0b789b10052000c4d7834f1202233c0018861125a1044668846901990726014800314d624d20cbc1f5070a070a0c3c1db070e00720bbc01d00860efa0b4c0f10829056e07d847c827f0e0c0ad801c826f05b400e4029826e007409f80291321053e169861d182d04fe4ca86d11c8210fc3118dfa826f02f41c38990823f13ac74440bd870609a203fc07f003901261d983de803b012446280bd0d3e0074463811f026e18ec28488ab04d2097c1698cd50a02206c445876517fd047e05e84cd023d046612781190459047e05e8049118a0074463800311660f2409b850911560d041348a911869007609b80bd0d3e04fc19280bb117a222c00e811f116504fe05e869f0a1222ac09b8169117a3bfc4ff813f029e0d020b4c0bd0092231435a84a1032d033631d86a900160be4113823b05ba3394221875b101e20b43be85ab074e016466a8413108238cc066416789ba137c24c835b05e9012605e80490af20472024c049023b1b1c62140498a1222ac4458137017a047434f805b023e04fc4ff88bd01be14ac09e81b3009104fe44580bd0a1222ac0fd8394823f1424455805b09c6002c05e8325015222f445f839501be102c09f83b901fa0e6208ec3cd111604dc05e88c7023a1a7c28488ab00b618ec2fa800b017a22d442684e3010602a445e88bf072a037c2058ce907d604fc0bb872f0eb6041c1fd8ab707260b3c0e7411d918e1aa409b811f117a231c31d888b0016104412f847909ee13ec4e1849313ca157408e8521140d047e09b88c70c761aa428488ab1116002c05e88b5109a13cc1bc852b1162047c457822708f2235c1798a070c2e321208fcdf1075a0c1c522873f026a047c54b4137817a198a077cba104a502f605e834f1166000c46381670d6a03bc28488ab05b20d2445781370bf20dec2a3802306ae0e320b3c0bd069e310a09bc13705f503be05e834f188602f41a788b30006231c35a86c71c9a1b440f3841f06f6125205ec0ef017a0d0c0a7cc43029e2aba05ec0bd01de222c284868f026e22f40b38409003a22cc28488ab0b0e160c0b486df1189059e284876b026f17ec2d7804f0dd21e3c36d85eb008e09740fc84ae817b03bc2848353017a2d8446286b50da639043968deb175902f61d98169017a0b04168856c81df222c28488ab118e000c4598343115e002c17c81370c76089c1a0841100b6072405480ef01be13d468380fd09ba137c3448681093615741c783f511620dac0b3838b118a2a64354877d10823052077c8af0a1222ac45e818701dd)) (q (ReplayFast.packedGroup 6 0x143c040840f060e179c2f58329047a39ac04fc09f0d15032e2448344813f032c1b54061829e05d40b481c880830cdc26981c88003027c020816f00c218046b88115090224f444a88611202054c2d480010a1e24da000c2f909ea037c00584890002042420581cb0d9219f20d3c40b142a35d4193409f843624f40b78601070a307c22e8381013e057c0b182350a922f6c03c82a6813f010410d893d08ba027c49b838508f2018420888950a5613cc06f816f0c02002c0d3863b0d52281c6b881530aba240433f86850d0e13840d8836b01fa269c31f41a7843611740b481a7060e05d41b541a7843611740b48041127a027c49b8c1f070a0184208889509e6037c0b78601120206c44d381530d0a1a1c1b7836b057e0e2c0d38089057a08d403880fd054e13840c5854882a712842e38b9d05660fdc01780330445027e44a88610986054c6b289010f8a0d1c1838db302d205d472840418436010416a893709ca12240b780610c0224f4295840b013e18542e583f70789027e240804105aa24dc49e84e5001614ac030840b091211e46a9855f0aca157466885f306a205bc300892d10c2307c22e8169013e268c4d984a507a60fdc33884b5006e1e242a486870c66058c014836f034e05d43378248813f11e42058cd10be613943fb87ad102214a408f83f9013d05be10a80c184361202030c601043624f43aa85af0942030444a804106a205bc16a852b09e211e472289370bce1224319822d008e1ce41fb8061094a0b2c68587c68183086c060822d89020852060c6010436128406080470e720fdc0178033044612042a44223927a0e1c27a80df08ba058c0c1801d0a4207b40d984ad13ce2b92012c1d5004a0722109c14f08e107f62ae814f04e224da0fdc0eb01ca201204fc2ad013d05f62768358803b05f400e4181830200720c1c1830039035606a801c834b069400e41ed83da00720e9c1d3003901c6038801c80eb01d400e40eb81d60072078c0f10039077e0ef801c83b7076c00e41f58aa60072072c0e5003903a6074801c80f301e400e41eb8aa200720f3c5550039058e0b1801c82bf057c00e417382e600720b0c1610039078e36c82f483b31b6432840298df200a20eac6f10051072637a8028838b1bcc01441bb8dee00a20dac1b50051069e1e38028833b0ef4014419b877600a20c5c57d0051061e2c08028830b0ecc014417b877200a20bac3c3005105b635f802882d71af401441698d8200a20b3c4eb04c50596349818a82bb0c6c1484131807a29f208ac0fb0a3d03d624b816481c31a341fa40098012131a06cc4f301b103761868556800313a400040c7800612c205ac693076902ce3468400815b084414240ab8d2a271204ec68d045902363628590810f0c341db407389ea0372032c00900c9019e2d8813080bb02ac206404186a2133201bc21515d5004e1e785050d1d003e13e8366800703d4007800306fa00741bf837306f60ccc368849508fe004c2a18e4c801f000c1b9837b00461aec2a580f506f60dcc1be801d0006008c0bd800f03fa00dc61c8175028e337a01bce4d00070dfc1e6845d06fa0074020800f06f607f47488037095205740af80890006019c52a8166806f0dfc1bd837d079a11740208037003a003c0fe8e91000600a452a816702f610bc40a80751dde05f4044816300ba311c228841c806f0f3422e837d003a0104007837f06f6153401b826b122500de1e6837b06fa007422e81fd06fe10cc21e8281102a01d413e8041001e06f40af81151ca602740398e910952021c2a6838b06360be41e5823f0a9e00dc190808c813b11740ff8558811b1d14070840e806f07f4219843d05022054748803680e70df400e837b079a1174020800f0a9a0274033404186fa00741bd83cd08ba07f41bf83c1094205b4039881500ea05ac02085a304fa02b4046808502be0bfc1b3817d013a3c92056c37b079a11741bf83c109420df402085a304fa00740fe816d00e6205403a8115006d01061bd837d003a0f3422e81fd06fe0f040b68073102a01d40208183018e02b405a80b303fa05b4039881502d601d421a827d06c60d7c623844502d102ce1be801d06f60f3422e81fd06fe0f040b68073102a010406380b300ea061c05040c783fa0f040b68073102a01d40c18041033a02240c28cc3018d00de10c8036830f0dfc1be801d06f60f3422e81fd078205b40398219102906161e083cd03d6020a039c30f00e505b607880e91029059e12b834a82a3126408e414f834e00a20a0ce19003904ee0c2801c8263121c2b741278a86007208ec3070ba9045e2a0801c81c31af432283ae81af0b941ed40b78b5a3bea03bc0cf01ae04dc0cd404987f2128a007c30f061a003c02480771009012603381db069e012203bc37f001e0c34187881506f6151a036c14f1279003e07580e100ce049c08b830d0d061bcc25e836700da019c34180eb01c2049c379800f022e057c04482bb07c21202036c68300ce03ac07081270dea045c1878307010a0174036811d016e06a40c28abd00ed02de07580e11b9101de55d835105da02dc22582f6801f019c07080eb0d06075403b800f0da22d94093c09d06ba372208bc219022d047603380bb0a0e049a08bc07501c203ac0be8363054a061428b8457090e003a08ac23504260282070c0e1022a) (ReplayFast.packedGroup 6 0x8e427d8937081617cc3ab808308f2141444a84e300c6018431e8d110f56203c08f8bab059a0ab41fb88cf00d3185425a4063836e15941b04061800208e40418505112a17cc27d8937081611ec3ab8479043624f4271892d10c211843d380610f661f543f7817d00361324265867b0ce6018c3fb89b308261082031c001047213ec49b840b0be61d5c10d893d0106141444a84e3125a218429480b71aee00342098133145e20e2030c86108c21e9c01980010472020c27d893719a2102c2f9875708f2086c49e84e3125a1ff440c852906f2245c0b4830702ea018430d865d0c660dac0d4802880c310846bb87d08067000411c808309f624dc668840b0be61d5c23c821b127a141444a84e3125a218448081091b2e08a423d822b0f020af405882bd03321c3c164402583ea1b4a002c4dd035a078a000c0c100c216a40198001119e002c496886104d224f40128895000a14ac278847900c624dc244840b00d2354c1bc89a30aca157c0e580cb0e7a038c18b831507f21c9417586ab0e0212e4087842a80c700cc20880610d0a16a400088cf0bea140458884d91202157417c822703c23a72002c0330822018434285a90002233c05d806312020be400289370426137407e8ce4806b037c4d180ff1359009627a8001119e016c06f8269127a01842d8867f0b5200cc005892d10c2117460f80350a5611e409e81c7013600942ae85930fd2268c4d989ad1c3e303c0398afb0e7a104c10086170945026e23c852b0bea235c31d86a9140e186c30b8e3317da335411289d9101d00d61bc84f50002233c02d80df0066104403086850b52002c4968861013618ec3548035126e02a426e84d901fa157409c8d8f0dc500d631d80ed09ea016c2fa840b1bfa069c05a8ce908aa00d41fd815081370004467805b01be00cc20880610d0a19fc0058213126e102c6fe8455120203f40ba879480d313c4034406184360182034c7cf0f5a09c408f83f90229018600088cf006617d4005892d10c224f4030890105f2089c034852b09e211e404d8b4b05ba0654051809f126e122420581671aa60fe41fd8379022a042c21281530eb60c5c12940a388f213c4295822711ae18ec35484270c36185c5038bed1c66113402c409f898601844808001119e00cc430893d044e01a4278847901360b745a581950a56027c3ae881100b235ac058409f85ba2d2c0ca822705f217d400589a302a61cf41bc80df062e044421287290e56094c23b87910eb616b41d589ab1325026e29585f50ef61dfc3c0838702a61c443d887ef01be35ac2c989fd031e026a034c00100c2240449e8033082212841c28005126e02a403482130792053c340849b09320d4c26f81d5004a15240a182c108660cf414f824d0ab601c415240698002233c0198411127a01844808005126e01a405480a3070a26cc11382f90bea002c49688610c761aa466b8379084e0e9c62f838b122e02ac2d5810d01fa027c26e84df108e211434486810aba1d941b5805902ae0dc4232410d99ae0e2c1d3863b044e002c496886105ba08ec3be875b108201643718c290aba142c26c8ddd0a921a0424d851b06d2201427c821908061722034c00b0ffe1fe43c1884105ba03f404f4005814626cc17c80330002233c005892d10c2122420584e7000a18ec354842719d2273462f8f0b0e49001617c84e7070e000446780331bfa225403485f5044e102c636810d01fa028c4d1800b10c200140fe87d70fa61e0c3b28751169601641b280b186f211d2002c0bb000a0a7c12680b10a42053406781ca814700cc00088cf044e10442fa800b0ef61fdc3e7883f16960b741c580fd013e24dc2058271013a17642ae86330375027e05484df0aba35a40a74061823a018c44a84f50002233c02d80df063624f401985f50016128449688610146268c1c38379089e11740a986c90d96148429a8061126e027c2058a150c7611541fd8ce901da040c1f68035064e0546586839280c313d402d80df063617d400580a900c218ec076824b006a34ac4f081b302e1028e08e8063112a0004467805b09ea037c398813901fa2adc41f87ad0f9e1fdc49e8033082217d400584a1125a21841bc891702a224dc04f840b003609c42948365014609fa0a8c0a900c2137c31d857a823b24f401984110002233c2fa852b09e211e41c2811d1622225406f805b06f2245c0a8854902a61cc43d687e90272108c2c980fd07ee157423985c309be1a643cc41539346387c17389ac823b128449b8cd1013d043e0878769044209d40f84115881617d43fb87ad0a520d94788409f88ba05a41838175013d03b6062872f10761232062c4f500b631bc55b4035859e0b6c1d481cf04e6363c55b4033800203142fd821b183e117424085af0942178c01a808d0d8a058c24c82ef100a086403a804702a600cc44a8183003a140430885110286136a01ac0c5094200042f184c3120204542fd821b183e117424085af119e21842a480ad05660aac07681ff005e00d42288ac302c222540fd8182818b04542fd821b183e1174240893d0b5e12842788479018a152405682b3055603b41fb802f006a11440b08181030606cc06789fd13ce3892062c30708621b140b1811d01da0dbc2898299053609e40628182822b086c22e8001094204520b7c161037904562d785fb0cc6))) (q (q (ReplayFast.packedGroup 6 0x4bc06e85710d8a011c236878e825f008c35980010b9a17ec1d085af0dbe244c470839f025d03760b385cd0bf616bc06e86e907e202342364167880a0864023405f8bf616bc370805f02af013c3c740a7814e02820aac20519e505460b18180829b05ac74940b788ca02dc10f8054825f1c8c04884f700b613ba051c33f075a028a044c1d303be070c045808904ae04bc151401b80360f6a085c90b15c62242084c97b15c6229a004c00903c902563698127021101c60938b5c80630254106402180fe122c00683d5011601c4010810b02760d7c01880a0801b01fc081800d038500a601488e082970b942df406780f2019a05fc913017e244c36b8cc7052d021e3618086818701c4061406798a6019a087ccc304a2345a00dc01b011503d659b8005800a1362065c4f700ae071c5eb83a280530c8c08786b901ea00a461040a39bc22914065819f0145050e044825706cd04e61c883e2826705b40c581c8825f05cc1b3412d95c60002031c8e105ca0d34031411f83a6028a060c169018104761a7811c809b0c041cd804c80c70f741f281df00c5047661a809382d2061406081c907be0f740d18092822b1c2c2474111861e05ba07ac47f01e9043e368831d0da5043619a8dcd0675042e0108c13027504267208310820f061436f410380fe0f82047c08f08d502ee0b480ba81ff0e144bd40f78162244a063c07f0dbe05a406340f5892a308206ac0d50da5000e0b480148003000c00040af86860f22037c18506d10076038806f003a02bc0aa814b0a022e42058c3430161034e0af800e80df01c409d801d02c60584190845900de034a062c4f3018903ae0ed83db0386057c1b38279052600740c080eb01ca10da069c279086d031602d80c51586034c08940ed83b60d3c1f283df033a070a065c2e5067e0f6a006c15f0019031e0c281c907c206d40e14015861a0052039c16300420604045829b06cd012627980df0016203c408883b134626b40ee873d095a01cc1018048818306140e240bb830a072205bc4650946040471040b583d601e409d40b183ee074c0ef81c30511028e0ef8088813f05ec0e2409b829e0722037c06f08ae112c35082a680db05ec1f1406980ea03ac09d406780e201d4045851b102a0c3c0b085ec80c706740cd808880c305ec0e4405189fa12f42f4404386620cb416f40338b6e2d8a014c1e70dad00860388180803701c409d400d83020a4c1b340018436000411c8c1f08ba120400680e901e22014170801a801b086c240845d183e00340008239004200a45ed8e9303d61302014c0670d86021c02185b88043045c50b401b861a00543618638802b09e4043816306dd003610d893d06f2000411c84fb001a141444a8937002a04244808569119e03f448b801b0c2a014401082ab100a12dc07a401b800208e4282889509f624dc00a81091202003448b83070436020c2b488cf0bf2041c23c893d10c2018401982db0752006c32e863300c6211c732817502d200a40d4836a80c7086c49e80010472020c27d800d0a0a225449b8015021224042b488cf0bf211e4430892d020e040c48b806100660b6c00d865d0c6610b4563805b0eca095410e85448037203c41d801a8067000411c8505112a020c27d800d126e005408489010ad2233c02d85f908f2138c5d380331659018600082390a0a225404184fb001a24dc00a8109120215a4467805b0bf211e427182cf00c22e9c019c81b07ee00ca00dc307075239940ba816906d606a40e44015801a000411c801b119e01440108805002a12dc1f4804680a3000411c84fb081e00342fd85af0bd6179c0418505112a24dc2ce81f903e624042e780470b8a27dc48b83ff0c121a2c640816d17b5008600680010472141444a808304361014023821900da2e840634015801a17ec000823909f6103c2d785e70bd60b1410d8015092e1ba4185868b0c1a07640b68e9317b60aac02884848037000411c84fb081e00342fd85af0bd608742f386330042020c23c801b0ad21974480880f134e14fa010c5f9119e086c240802080a301441554061801a17ec000823909f6103c2d785e70c66020c23c821b127a0ab43328755059e233a019c7650065014625f860904c900ce00082390a0a225402d85f9001a09640ff804680430034000823909f6103c0dc85ff0b5e2a1c402821b127a017c2a48379011a245a00dc21b0eaa24f2006c001047213ec49b840b0be61d5c0418479043624f4282889509c624b44308061020e040c01080330746006c230842d00a204bc09687a70e02108400687e70fe626ac3bb82fd016e0c62019c021000208e4282889509f624dc08380330636102c2f98757010611e410d893d09c624b443087ab0f5e1f344d58813164614a403186330ba619742ec86650b5a186c25c80f680c7000411c808308f2141444a821b127a138c2f984fb0eae24dc20587ab135614a43e68b230042041c0198cd1125a2184034846500ae071c031856a80d31ebc3f5852f0b26018e65e855d005305a40ba80288043000411c84fb126e102c2f98757010611e4010863d0f561ebc4d588130bb20aa43324021800208e427d8937081617cc3ab808308f2086c49e8505112a138c08f801b17560fdc010812f119e018c40788190f9a26ac3f78b230a5200341824063859a01a415640618002) (ReplayFast.packedGroup 6 0x25ec06f8007037e14b458287670f0e04f447082cb00960d3410a826e800f004c06f826912260be44aa888309ee17cc23c8cd100160f3400d88e100b60e741138ac31a0e081c1008101000d006e009802b00361854011839f0a7100d600984f70be611e431d800b0d5202341c3809d00ae016c05380450f8614ac46b8a070c2e00d401e803f10b20be46834035802613dc31d8e33006a204466a40458026023405386a909ee17cc4a288731216033417c8427020201e4397875b0eda2fa419c80450415029e00986a909ee17cc23c863b01be2514439890b019a0be42138105016616ac30b857f0155015e00986a909ee11e431d800b1196214446888d901be14ac46b8a070c2e159c2b0846300ae2fb461484670456147202bc1c700ae04f204ec01b0dbd017e2428088803310a402f40058026104425080190686001404e8385027e05e204ec013082200641a1800504d205e46688387013a248c02fc05f0025027613480a31245017e1d68134800b32ec24984fb10be001407a8519021e0caa00cc0190706004c00c8411013a0e140bc802581f6009200cc0130822027400c838704d205e200cc013082202740e882f900be05e43548cd10be622844a4887709ee248c00c801b0232335c21380cd074e040404680790e5e1d6c5f48113067101e600982270c760be44d580790b5602aa046c0130d52104c30d826080f3004c20b800b015a38cc10387608037004c300834d05ca085403c850307b609bc33780a701150066009805f19a205e449188770be61aa431d81d10016033c06d80d1062e006408c83390eb61d744d5883b136602ac0ee841307d900660098601069a0b9410a8079011a006c28183db0702045c1618019048902ce080800b01b604ac056872f0eb61f9c0c480b6815b004c31d89ab107602cc0ee84a2813b124c27d80f518c902460aa88e0811b148c17080b501d203ca040c33b061207a203ec01302f605a43cb403b802617cc3d687e9102220fc009868d0c76077423c8d5f00761994166861f0c320b5c241846517da06346574079842a047c064817301cd01ce0eb813880d7004c31d847905a61992028c2050bbd011e00982270bea26ac11d8417178e027201bc0130bea18ec354800b1206042c486852b1b66158c272848919221f144e587f9108a129c37580b30fde31c4098403380261aa40148cd700460e2c075403180261aa4571800b069e232c46d88d90c760be41bc83851b66122423780230efa1c9c07585d1071619aa017c0130c760d0c1a6891311c2089c10282d30bea094c3af881308f20a2a016c34d01ad00a61ce8012802f06a416083668027000400982690706004c2fd80fb045e00cc1818663068618143b5846d024e1b4a009c0010bf6300c0098383002d004e0098033002e17ec016876b0bc610242878029070e229c4708bab17962b42014c017006625ec44f88d90a6606fc2924017802e17ec6018000802f00cc0008013002e17340404017800200cc2e6876b0812005c1c288a709fe238200bc001005e17ec34d8033063e17343b584d10176008c20484c30016005c018888312aa244c453802901be17e45d580cb0f561ed44d38717154e0312018c5fb0d3600cc18f85cd0ed6134405d86de802f00cc000802f0bf61a6c18f85af12f6005c10c82b3020e04ca00bc0330002005c762402f806600dc0398385114e037c279802f0ed6238420484fe805f244c00085fb00660d340188217072e0c4c02386e1046e00bc201849d023e10f403e813a80630004223898312aa220c019800b0bf616bc39c81ff041e2bdc40a876d0eea126c4d3883b01221c543f7806b0046303c18781610d16096c3538c5300a211041b3838b046600c2039c03301fd00de0198001005a1dac204803700e6229c44685f90a561aa4278847906f2008c00b8219008e1b841fb8615025a1062039c033000200b42f184c30ed6102406f80731106255448988e10bf22eac06587ab0f6a064c38b80c480e7000406f86a906f2008c00b8219008e379437040178bf6005c06e848500f203cc155808902c211440c0403780660004016876b081217ec2d7890b12f6227c46c86a90bf211e427b805b17561eac3da81910eee3b0c022803704321b84159812f0a4201ca01bc03317561ed43b2805b0bf225142fd873901ba07fc40f8255098a02e424840178bf616bc00b830f061a06bc1f88036802f16bc056816f011a005a056c5fb0b5e050c36186c5015a11b40d78037806e1ba20a1c01504f5050618383ad0281035607d80d481cb1a0424d8015028d037601985af01b901a6033806902a204ec072881504f2143204ac0fb1bd60252097c5c70b8a0fdc30a8c7c825b31ec36640dd84222e7203ec07d064100c61c58031011501ce0b180730193077c0e9808b0285004626e80c9002100ce096803280bf07d40ad404f890a121c62340338002017c07d85fb0b5e1814171869b009e1e3c37485eb13ee00ca02fc00105c6017c453812f070a0de4242848700462d7436280dc825f1b842fd800105c616bc2e6815680bf00042fd85af00be1a6c02785cd0f1e179c37485eb0b8a171c4fb860903f23a4c0b686d480bf017c09783850002173430a85fb0742238410282d30bf22a4a097c5fb0b5e1b840ab85cd0001017e2fd80010b5e017c24284870b9a)) (q (ReplayFast.packedGroup 6 0x4c0028cab02f60d0c3028061013e01042698080800f000c1c18007011e000a003c013000e00240018605001702f42bb4007802600240018abd000e356c00585f3001e229c0068890801f004c00480050016000c68083830e5e1cd413489a70e22220c4898b4b05ba089c1bb8195084a15d2006c26905f2089c028400b8006002430280bd11c100261c3800380261814001800901aa002c26a800d070a15da006c01300121354005807f00060014302834302f601b41c8810d056e0a3c120812506120cda005c013001201fc0028411157a02a40a78213015e09dc26f849b010a048a004c003000a0474009800b001a000c007800919560c7c01288a71306102c27f40098026003c005800d0876002404a400f80060014302800f068601f461a400f8016003c45380fb012a3a046f58e4100e1003e009800b08f2000c00682d3000a17cc20884f700b605543b1875f0f66204c21183f7001e05a406080930c660b04330806f0c2a1a1c34480110d32170a007cc350005003630288e101f61b4c6f58e41024e3082005c3850007004c002860504d203b4058800300fe002c2bb80050006031a005c013000a1044054814f042609dc26f849b05d206aa001c013000a02c407682690c0a17cc00583cd0006018c45380f7110625542bb84f700b60be41138dfd000e25ec06f8ac31a0e081c100810502021bfc380878b001a117c16785750eb6269c0268388801b2fa456280548007000c36f8009802600140044003802611e400280b101da17cc0038003113e13c429583790046061406080bb0c6615740c3859303861fb41f087b11bce0222001c00501da02c40038269001a3b14009800501da02c4003818502d2000c06080bb0582061c037836703860c3c1f0881f02e60864050400d802613dc23c800501be14ac1bc802302d2030405d82c10aba01bc2c9868702a61fa2004c1850182005c05d40078026001420884fb1976124c150818b0022053476a4005800e0e0c009800500122c44003834f099a0e1400680fb0029002600383830026001c002834f099a002400780fb1576005666886d31bd639040938ea4801f004c31d8913001a0b5428088e105a6011c4078cd480130e14003c005069e13341348007162200240118379001b05e40094007802600141a784cd04d204a4003800d021205e4441891308f213c429682d50a02238402382270eb61db43e087e7101e01642248d731ad6159c216400d870e001e0098005069e13341348ae30252076c003800d11c204240bc891309e214041ce804700461f04075808b00d20e2c00e852102b2335a006c00d00261aa431d800503b62b8c134834f099a04a400584110066042c01b88591206369427888d70a0211e40468a070c2e157471984df19aa046c40781c31076306a006c005000e0d3c2668269157a00c2003c01303b60d3c571860105ca0854267814904ce2e741618d7e800b0014003800d070a05fa006c013000e18ec002800d0132004c2f9800f048e0554102875b0eba1dbc00a83431956138c4af8c3502ca0b1a00ac013048e244c2bb8af701be01dc4bd400f8c0a2382006c385000f0014006801500260014302800d000e09a4007897b0f0e23842878c030875003e1c3800d8026001403f80b1029600640bf8891111a1aa466b839d0716008c081800d038606940f6815f001e2d7200cc013000a01fc0a580b1000e09a431d800b0822006407b897b0aee238417c822709ea037c054805b1a0e03f426f84dd0aba07040f780e10386013c011806701ca08641534019800a001c00c8013003e006c3548005000e05740148cd700460e2c0108103034a07b40e180d31d49007e00d800500fe001c00f80198dbe02c41aa8021007206940f68bf3090e044413e80191011007e009800501521aa41138cd7008e0e2c3ad83fc8037001403f814b000e0de40118021034a07b46108487010e044413e87e300330cf403a82a4802b0e1c0bf400780260014041800701f209b4134863b08220e1c05f857711c232ec24982a103de15740088e9301c20a52003c07f026e0934121805d0276060407480f1053a05dc0d08014800b004c31d85f3000e0e1400288a70c0a0484446889105a6081411380ef19a9001600380050706004c2f9838519a2006c4c1802f003230d400f809111c21d7c409806a803f378408f83ad060e0f6c5b983ee8037004c07d86d10da637ac7208615024e357c40d87650c0a05546104019802613dc2f983850c76002c441895512f6244c01d80df05f21dbc4d18319181e0f4414381ff040a0a341048203101e206c65487170f92007c303807b022a0122003c0130be611e431d800500160f341348007112e2124453889f0d520234278852b11ae0f9c5038617111a159c2b08e3308c610e466a874d101e204440c89a30fde1cf41c389fd015a2b1c0e6805307f6038c04b8026800f09a423c8005000e0d0c00c897b003603641bb89428037001405880068033004c0028007068633441c3801b005600b406f852b06f2145401181b3060e0eb400c402d870e0d0c13489751d8a0c1c1d68141096610a402f883c8057004c1c380070686334446d88d911ae0de430a802301120c1c1d68b73032d006e1a1860101460b9410a806504620e0408f8283005a030c0504007802609a42f9863b006a) (ReplayFast.packedGroup 3 0x8003000e1354002826d180600240bf838304d2374a002c01300061814002800709aa002400540058026001c26a8005082202a40a7821309be1a0424d809b033a048a003c005000e0d0c0bd800f001a1a0c5b680430e3d00360098005000e05ec1a18605001e0044039800d1956018404f82b1087a193c3cf82c507c6051419d40118006023c007c00f001a001c65584e30012000c05e8013114e260c23c805b014a3402007c00d000a001c0bd80090006181447080fb00c206a4599846a801b001c60183430012000c55e89ff001a03ec6e988a6801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h50 h56 h58 h64 h90 h100 h114 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u26 Z866 26),Z1756,(R u124 (R u114 Z2688 114) 124)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3930,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1072 u69 69),Z2052,(R u121 Z2940 121)⟩,⟨⟨Z496,Z4035,Z496,Z496⟩,(R u57 Z1248 57),(R u124 Z2259 124),Z3321⟩,⟨⟨(R Z702 u94 94),Z4142,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1514 30),Z2427,Z3578⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R u1 Z39 1),(R u1 Z39 1)⟩,Z921,(R u36 Z1843 36),(R Z2778 u50 50)⟩,⟨⟨(R u7 Z342 7),Z3952,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1124 u94 94),Z2117,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z538,Z4056,Z538,Z538⟩,(R Z1364 u28 28),Z2329,Z3388⟩,⟨(R u71 Z739 71),Z1568,(R Z2484 u128 128),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z966,Z1905,Z2817⟩,⟨⟨(R u65 Z415 65),Z3973,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1171 71),(R Z2169 u122 122),(R u121 Z3144 121)⟩,⟨⟨Z577,Z4081,Z577,Z577⟩,Z1426,Z2362,Z3449⟩,⟨Z773,Z1591,(R u114 Z2580 114),Z3707⟩⟩,⟨⟨⟨Z181,Z3909,Z181,Z181⟩,Z1009,(R u37 (R u7 Z1962 7) 37),(R u56 Z2882 56)⟩,⟨⟨(R u26 Z459 26),Z3997,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1210,(R Z2222 u123 123),Z3231⟩,⟨⟨Z631,Z4116,Z631,Z631⟩,Z1488,Z2385,Z3512⟩,⟨Z799,(R (R Z1656 u94 94) u128 128),Z2630,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z881 26),Z1765,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z327 71),Z3938,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u30 Z1087 30),(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨Z503,Z4040,Z503,Z503⟩,(R u121 Z1276 121),(R Z2271 u100 100),Z3325⟩,⟨⟨(R u7 Z707 7),Z4151,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u30 Z1524 30),Z2435,Z3598⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,Z932,(R u37 Z1876 37),(R u114 Z2796 114)⟩,⟨⟨(R u71 Z362 71),Z3959,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1135 7),(R Z2141 u58 58),(R u57 Z3106 57)⟩,⟨⟨Z546,Z4063,Z546,Z546⟩,Z1372,Z2340,Z3424⟩,⟨(R u71 Z746 71),Z1574,Z2488,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3895,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z971,(R u37 Z1913 37),Z2847⟩,⟨⟨(R u65 Z427 65),Z3980,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1177,Z2194,(R u30 Z3168 30)⟩,⟨⟨Z590,Z4087,Z590,Z590⟩,(R u124 Z1430 124),Z2369,Z3467⟩,⟨Z777,Z1603,(R (R u114 Z2592 114) u122 122),Z3713⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3914,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1019,(R u101 (R u71 Z1988 71) 101),(R u57 Z2919 57)⟩,⟨⟨Z473,Z4002,Z473,Z473⟩,Z1222,Z2227,(R Z3235 u64 64)⟩,⟨⟨(R Z651 u69 69),Z4122,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1495 u94 94),Z2394,Z3525⟩,⟨Z806,(R u37 (R u1 Z1672 1) 37),(R Z2642 u123 123),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u114 Z897 114),(R Z1814 u100 100),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z332 71),Z3943,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1103,(R u57 Z2080 57),(R u57 Z3012 57)⟩,⟨⟨Z515,Z4045,Z515,Z515⟩,(R Z1282 u90 90),(R u101 Z2304 101),Z3335⟩,⟨⟨(R u7 Z716 7),Z4167,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1558,Z2444,Z3609⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,Z945,(R u101 Z1891 101),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z367 71),Z3964,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1148 7),Z2148,(R u57 Z3117 57)⟩,⟨⟨Z553,Z4068,Z553,Z553⟩,Z1384,Z2344,Z3433⟩,⟨Z754,Z1582,(R u121 (R u114 Z2519 114) 121),Z3656⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3899,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z991 u28 28),(R u101 Z1936 101),(R Z2856 u120 120)⟩,⟨⟨(R u26 Z443 26),Z3985,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u56 Z1191 56),Z2201,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z596,Z4093,Z596,Z596⟩,(R u124 Z1440 124),Z2373,Z3479⟩,⟨Z785,(R u30 Z1609 30),Z2610,Z3719⟩⟩,⟨⟨⟨Z287,Z3920,Z287,Z287⟩,Z1023,Z2011,(R u57 Z2923 57)⟩,⟨⟨Z484,Z4007,Z484,Z484⟩,(R Z1232 u120 120),(R u36 Z2234 36),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z679,Z4130,Z679,Z679⟩,Z1499,Z2408,Z3566⟩,⟨Z833,(R u101 (R u65 Z1698 65) 101),Z2647,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3831,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u114 Z909 114),(R u36 Z1839 36),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z338 7),Z3947,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1109,(R u121 Z2102 121),(R u124 Z3098 124)⟩,⟨⟨Z525,Z4051,Z525,Z525⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u101 Z2316 101),Z3382⟩,⟨(R u7 Z725 7),Z1563,(R Z2460 u64 64),Z3615⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,Z952,(R u101 Z1898 101),(R u56 Z2810 56)⟩,⟨⟨Z387,Z3969,Z387,Z387⟩,(R u71 Z1163 71),(R Z2164 u122 122),(R u121 Z3137 121)⟩,⟨⟨(R Z570 u28 28),Z4072,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1391 u123 123),Z2353,Z3439⟩,⟨Z768,Z1586,(R u121 Z2532 121),Z3663⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3905,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z996 u28 28),(R u101 Z1940 101),(R u56 Z2869 56)⟩,⟨⟨Z453,Z3990,Z453,Z453⟩,(R u56 Z1200 56),(R Z2217 u123 123),Z3211⟩,⟨⟨(R Z621 u5 5),Z4101,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1473,Z2377,Z3506⟩,⟨Z795,Z1649,Z2619,Z3739⟩⟩,⟨⟨⟨Z293,Z3924,Z293,Z293⟩,Z1054,(R u56 (R u36 Z2028 36) 56),(R u57 Z2927 57)⟩,⟨⟨(R Z491 u90 90),Z4012,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u57 (R u26 Z1239 26) 57),Z2250,(R Z3263 u123 123)⟩,⟨⟨Z685,Z4135,Z685,Z685⟩,(R u30 (R u26 Z1507 26) 30),Z2415,Z3572⟩,⟨(R u65 Z851 65),(R u36 Z1723 36),(R u56 (R u36 Z2666 36) 56),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u26 Z869 26),(R u114 Z1757 114),Z2700⟩,⟨⟨(R u71 Z319 71),Z3935,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1075 u69 69),(R (R Z2058 u100 100) u120 120),(R u121 Z2941 121)⟩,⟨⟨Z497,Z4036,Z497,Z497⟩,(R u57 Z1250 57),(R u124 Z2261 124),Z3322⟩,⟨⟨(R Z703 u94 94),Z4145,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 (R u26 Z1517 26) 30),Z2430,Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,(R u1 Z44 1),(R u1 Z44 1)⟩,Z922,(R u36 Z1844 36),(R u114 Z2784 114)⟩,⟨⟨(R u7 Z343 7),Z3953,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1126 u94 94),Z2135,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨Z540,Z4057,Z540,Z540⟩,(R Z1365 u28 28),Z2330,Z3390⟩,⟨(R u71 Z740 71),Z1569,(R Z2485 u128 128),Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z967,(R u37 Z1907 37),Z2832⟩,⟨⟨(R u65 Z418 65),Z3975,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1172 71),Z2170,(R u121 Z3149 121)⟩,⟨⟨Z578,Z4082,Z578,Z578⟩,(R u124 Z1427 124),Z2365,Z3451⟩,⟨Z774,Z1592,(R (R u114 Z2588 114) u122 122),Z3708⟩⟩,⟨⟨⟨Z184,Z3910,Z184,Z184⟩,Z1012,(R u37 (R u7 Z1971 7) 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u26 Z460 26),Z3998,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1213,Z2223,(R Z3232 u64 64)⟩,⟨⟨Z635,Z4117,Z635,Z635⟩,Z1490,Z2388,Z3514⟩,⟨Z800,(R Z1657 u128 128),Z2633,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z887 u50 50),(R u36 Z1773 36),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z328 71),Z3939,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u30 Z1091 30),(R u57 Z2070 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z509,Z4041,Z509,Z509⟩,(R u121 Z1277 121),Z2276,Z3327⟩,⟨⟨(R u7 Z710 7),Z4152,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1553,Z2437,Z3601⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,Z935,(R u37 (R Z1888 u5 5) 37),(R u114 Z2797 114)⟩,⟨⟨(R u71 Z364 71),Z3960,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1137 7),(R Z2142 u58 58),(R u57 Z3110 57)⟩,⟨⟨Z547,Z4064,Z547,Z547⟩,Z1373,Z2341,Z3425⟩,⟨(R u71 Z748 71),Z1577,(R u57 Z2499 57),Z3652⟩⟩,⟨⟨⟨Z141,Z3896,Z141,Z141⟩,Z973,(R u101 Z1933 101),Z2850⟩,⟨⟨(R u65 Z431 65),Z3982,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1182,Z2195,(R u30 Z3178 30)⟩,⟨⟨Z593,Z4088,Z593,Z593⟩,Z1437,Z2370,Z3469⟩,⟨Z778,Z1604,(R (R u114 Z2593 114) u122 122),Z3715⟩⟩,⟨⟨⟨Z247,Z3917,Z247,Z247⟩,Z1020,(R u101 (R u71 Z1997 71) 101),(R u57 Z2920 57)⟩,⟨⟨Z477,Z4003,Z477,Z477⟩,Z1225,(R u36 Z2228 36),(R Z3236 u64 64)⟩,⟨⟨Z652,Z4123,Z652,Z652⟩,(R Z1496 u94 94),Z2401,Z3528⟩,⟨Z809,(R u37 (R u1 Z1677 1) 37),(R Z2644 u123 123),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,Z902,(R u36 Z1819 36),Z2748⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3944,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1105,(R u121 Z2093 121),(R u57 Z3013 57)⟩,⟨⟨Z519,Z4048,Z519,Z519⟩,(R u30 (R u26 Z1293 26) 30),(R u101 Z2307 101),Z3336⟩,⟨(R u7 Z720 7),Z1559,(R Z2456 u64 64),Z3610⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,Z947,(R u101 Z1892 101),Z2806⟩,⟨⟨(R u71 Z368 71),Z3965,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1149 7),Z2150,(R u57 Z3118 57)⟩,⟨⟨Z557,Z4069,Z557,Z557⟩,Z1388,Z2345,Z3434⟩,⟨Z758,Z1583,(R u121 (R u114 Z2523 114) 121),Z3658⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3900,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z992 u28 28),(R u101 Z1937 101),(R u56 Z2860 56)⟩,⟨⟨Z444,Z3986,Z444,Z444⟩,(R u56 Z1195 56),Z2203,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z597,Z4094,Z597,Z597⟩,(R Z1441 u90 90),Z2374,Z3488⟩,⟨Z787,(R (R Z1631 u28 28) u64 64),Z2615,Z3721⟩⟩,⟨⟨⟨Z289,Z3921,Z289,Z289⟩,(R Z1046 u5 5),(R u36 Z2022 36),(R u57 Z2924 57)⟩,⟨⟨(R Z487 u90 90),Z4008,(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1233 u120 120),Z2236,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z680,Z4131,Z680,Z680⟩,(R u30 (R u26 Z1501 26) 30),Z2409,Z3568⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1703 65) 101),(R u56 (R u36 Z2653 36) 56),Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3832,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z911 u90 90),(R u36 Z1840 36),(R u56 Z2767 56)⟩,⟨⟨(R u7 Z339 7),Z3949,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1112,(R u121 Z2106 121),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z526,Z4052,Z526,Z526⟩,Z1341,(R u101 Z2317 101),Z3384⟩,⟨Z728,Z1564,(R Z2461 u64 64),Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z958,(R u101 Z1899 101),(R u56 Z2811 56)⟩,⟨⟨(R u1 Z389 1),Z3970,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1165 71),(R Z2166 u122 122),(R u121 Z3138 121)⟩,⟨⟨(R Z571 u28 28),Z4074,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1392 u123 123),Z2358,Z3443⟩,⟨Z769,Z1588,(R u114 Z2568 114),Z3665⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3906,(R u36 Z161 36),(R u36 Z161 36)⟩,Z999,(R u101 Z1941 101),(R u56 Z2875 56)⟩,⟨⟨(R u26 Z454 26),Z3991,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u56 Z1201 56),(R Z2219 u123 123),Z3225⟩,⟨⟨(R Z623 u5 5),Z4102,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1484,Z2380,Z3508⟩,⟨Z796,(R Z1653 u94 94),Z2620,Z3746⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3925,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1056,(R u36 Z2029 36),(R u57 Z2928 57)⟩,⟨⟨(R Z492 u90 90),Z4015,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u57 (R u26 Z1242 26) 57),(R u124 Z2252 124),Z3317⟩,⟨⟨Z696,Z4138,Z696,Z696⟩,(R u30 (R u26 Z1511 26) 30),Z2418,Z3574⟩,⟨(R u65 Z854 65),(R u36 Z1727 36),(R u124 (R u114 Z2675 114) 124),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u26 Z875 26),(R u114 Z1758 114),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z320 71),Z3936,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R (R Z2060 u100 100) u120 120),(R u121 Z2942 121)⟩,⟨⟨Z499,Z4037,Z499,Z499⟩,(R u57 Z1251 57),(R u124 Z2265 124),Z3323⟩,⟨⟨(R Z704 u94 94),Z4146,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 (R u26 Z1518 26) 30),Z2432,Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,Z924,(R u37 Z1873 37),(R u114 Z2786 114)⟩,⟨⟨(R u7 Z344 7),Z3955,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1127 u94 94),(R Z2138 u58 58),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨Z541,Z4058,Z541,Z541⟩,(R Z1366 u28 28),Z2335,Z3401⟩,⟨(R u71 Z742 71),Z1571,(R Z2486 u128 128),Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z969,(R u37 Z1908 37),Z2843⟩,⟨⟨(R u65 Z422 65),Z3978,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1174 71),Z2191,(R u121 Z3150 121)⟩,⟨⟨Z579,Z4085,Z579,Z579⟩,Z1428,Z2367,Z3452⟩,⟨Z775,Z1594,(R (R u114 Z2589 114) u122 122),Z3710⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3912,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1017,(R u37 (R u7 Z1973 7) 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z467,Z4000,Z467,Z467⟩,Z1219,Z2224,(R Z3233 u64 64)⟩,⟨⟨Z644,Z4118,Z644,Z644⟩,Z1493,Z2389,Z3515⟩,⟨Z801,(R (R Z1658 u94 94) u128 128),Z2639,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,Z891,Z1791,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z330 71),Z3940,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u30 Z1094 30),(R u57 Z2074 57),(R u57 Z3010 57)⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,(R u121 Z1279 121),(R u37 Z2278 37),Z3328⟩,⟨⟨(R u7 Z713 7),Z4160,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1554,Z2439,Z3603⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,Z938,(R u101 Z1889 101),(R u114 Z2798 114)⟩,⟨⟨(R u71 Z365 71),Z3961,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1139 7),(R Z2143 u58 58),(R u57 Z3111 57)⟩,⟨⟨Z548,Z4065,Z548,Z548⟩,Z1375,Z2342,Z3427⟩,⟨(R u71 Z749 71),Z1580,(R u57 Z2503 57),Z3653⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3897,(R u36 Z154 36),(R u36 Z154 36)⟩,Z976,(R u101 Z1934 101),(R Z2853 u120 120)⟩,⟨⟨Z436,Z3983,Z436,Z436⟩,(R u56 Z1186 56),Z2196,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z594,Z4089,Z594,Z594⟩,(R u124 Z1438 124),Z2371,Z3470⟩,⟨Z779,Z1606,Z2594,Z3716⟩⟩,⟨⟨⟨Z284,Z3918,Z284,Z284⟩,Z1021,(R u101 (R u71 Z1999 71) 101),(R u57 Z2921 57)⟩,⟨⟨Z479,Z4004,Z479,Z479⟩,(R Z1230 u120 120),Z2230,Z3237⟩,⟨⟨(R u30 Z668 30),Z4128,(R u30 Z668 30),(R u30 Z668 30)⟩,(R Z1497 u94 94),Z2404,Z3563⟩,⟨Z811,(R u37 (R u1 Z1678 1) 37),(R Z2645 u123 123),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u114 Z903 114),(R u36 Z1822 36),Z2753⟩,⟨⟨Z334,Z3945,Z334,Z334⟩,Z1106,(R u121 Z2096 121),(R u57 Z3014 57)⟩,⟨⟨Z522,Z4049,Z522,Z522⟩,(R u30 (R u26 Z1294 26) 30),(R u101 Z2310 101),Z3337⟩,⟨(R u7 Z722 7),Z1560,Z2457,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,Z948,(R u101 Z1895 101),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z369 71),Z3966,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1158 71),Z2154,(R u121 Z3132 121)⟩,⟨⟨Z564,Z4070,Z564,Z564⟩,(R Z1389 u123 123),Z2346,Z3436⟩,⟨Z764,Z1584,(R u121 Z2525 121),Z3660⟩⟩,⟨⟨⟨Z158,Z3901,Z158,Z158⟩,(R Z994 u28 28),(R u101 Z1938 101),(R u56 Z2862 56)⟩,⟨⟨(R u26 Z450 26),Z3988,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u56 Z1197 56),Z2205,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z598,Z4099,Z598,Z598⟩,Z1447,Z2375,Z3500⟩,⟨Z788,Z1637,Z2616,Z3722⟩⟩,⟨⟨⟨Z290,Z3922,Z290,Z290⟩,(R Z1047 u5 5),(R u56 (R u36 Z2023 36) 56),(R u57 Z2925 57)⟩,⟨⟨(R Z489 u90 90),Z4009,(R Z489 u90 90),(R Z489 u90 90)⟩,(R Z1234 u120 120),(R u36 Z2238 36),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z682,Z4132,Z682,Z682⟩,(R u30 (R u26 Z1505 26) 30),Z2411,Z3569⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1704 65) 101),(R u56 Z2654 56),Z3784⟩⟩⟩,⟨⟨⟨⟨Z35,Z3833,Z35,Z35⟩,Z917,(R u36 Z1841 36),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z340 7),Z3950,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1121,(R u121 Z2109 121),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z529,Z4054,Z529,Z529⟩,Z1358,(R u101 Z2320 101),Z3385⟩,⟨(R u71 Z733 71),Z1565,Z2468,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z961,(R u101 Z1901 101),(R u56 Z2813 56)⟩,⟨⟨(R u1 Z398 1),Z3971,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1167 71),(R Z2167 u122 122),(R u121 Z3142 121)⟩,⟨⟨(R Z572 u28 28),Z4077,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1393 u123 123),Z2359,Z3445⟩,⟨Z770,Z1589,(R u114 Z2570 114),Z3666⟩⟩,⟨⟨⟨Z178,Z3907,Z178,Z178⟩,Z1001,Z1957,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z455,Z3992,Z455,Z455⟩,(R u56 Z1202 56),(R Z2220 u123 123),Z3228⟩,⟨⟨(R Z625 u5 5),Z4114,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1485,Z2382,Z3509⟩,⟨Z797,(R (R Z1654 u94 94) u128 128),Z2626,Z3750⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3926,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1058,(R u56 (R u36 Z2030 36) 56),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z493,Z4016,Z493,Z493⟩,(R u57 (R u26 Z1244 26) 57),Z2253,Z3318⟩,⟨⟨(R Z699 u94 94),Z4139,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 (R u26 Z1512 26) 30),Z2420,Z3575⟩,⟨Z859,(R Z1737 u50 50),(R u114 Z2677 114),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3810,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u26 Z878 26),(R Z1760 u100 100),Z2722⟩,⟨⟨(R u71 Z321 71),Z3937,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u30 Z1081 30),Z2064,(R u121 Z2943 121)⟩,⟨⟨Z500,Z4039,Z500,Z500⟩,(R u121 Z1274 121),(R u124 Z2268 124),Z3324⟩,⟨⟨Z705,Z4148,Z705,Z705⟩,(R u30 (R u26 Z1519 26) 30),Z2433,Z3591⟩⟩,⟨⟨⟨Z61,Z3861,Z61,Z61⟩,Z926,(R u37 Z1875 37),Z2788⟩,⟨⟨(R u71 Z361 71),Z3958,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1128 u94 94),(R Z2140 u58 58),Z3105⟩,⟨⟨Z545,Z4060,Z545,Z545⟩,Z1369,Z2336,Z3410⟩,⟨(R u71 Z745 71),Z1572,(R Z2487 u128 128),Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3886,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z970,(R u37 Z1910 37),Z2845⟩,⟨⟨(R u65 Z424 65),Z3979,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1175 71),Z2193,Z3158⟩,⟨⟨Z585,Z4086,Z585,Z585⟩,(R u124 Z1429 124),Z2368,Z3455⟩,⟨Z776,Z1595,(R (R u114 Z2591 114) u122 122),Z3712⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3913,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1018,(R u37 (R u7 Z1974 7) 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z470,Z4001,Z470,Z470⟩,Z1220,(R u36 Z2225 36),(R Z3234 u64 64)⟩,⟨⟨(R Z647 u69 69),Z4119,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1494 u94 94),Z2392,Z3524⟩,⟨Z803,(R u37 (R u1 Z1666 1) 37),(R Z2641 u123 123),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u114 Z894 114),(R Z1813 u100 100),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z331 71),Z3941,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1099,(R u57 Z2076 57),(R u57 Z3011 57)⟩,⟨⟨Z514,Z4043,Z514,Z514⟩,(R u121 Z1280 121),Z2299,Z3333⟩,⟨⟨(R u7 Z714 7),Z4161,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1557,Z2442,Z3604⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,Z940,(R u101 Z1890 101),Z2799⟩,⟨⟨(R u71 Z366 71),Z3963,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1146 7),Z2145,(R u57 Z3116 57)⟩,⟨⟨Z551,Z4066,Z551,Z551⟩,Z1379,Z2343,Z3432⟩,⟨(R u71 Z751 71),Z1581,(R u121 (R u114 Z2516 114) 121),Z3654⟩⟩,⟨⟨⟨Z155,Z3898,Z155,Z155⟩,Z986,(R u101 Z1935 101),(R Z2855 u120 120)⟩,⟨⟨Z440,Z3984,Z440,Z440⟩,(R u56 Z1189 56),Z2198,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z595,Z4090,Z595,Z595⟩,(R u124 Z1439 124),Z2372,Z3472⟩,⟨Z782,(R u30 Z1608 30),Z2606,Z3718⟩⟩,⟨⟨⟨Z285,Z3919,Z285,Z285⟩,Z1022,(R u101 (R u71 Z2000 71) 101),(R u57 Z2922 57)⟩,⟨⟨Z481,Z4006,Z481,Z481⟩,(R Z1231 u120 120),(R u36 Z2232 36),Z3251⟩,⟨⟨Z674,Z4129,Z674,Z674⟩,(R Z1498 u94 94),Z2406,Z3564⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1692 65) 101),(R Z2646 u123 123),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u114 Z906 114),(R u36 Z1831 36),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z336 7),Z3946,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1108,(R u121 Z2100 121),(R u57 Z3015 57)⟩,⟨⟨Z523,Z4050,Z523,Z523⟩,(R u30 (R u26 Z1305 26) 30),(R u101 Z2311 101),Z3339⟩,⟨(R u7 Z723 7),Z1562,(R Z2458 u64 64),Z3614⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,Z950,(R u101 Z1896 101),(R u56 Z2808 56)⟩,⟨⟨Z386,Z3967,Z386,Z386⟩,(R u71 Z1161 71),Z2158,(R u121 Z3136 121)⟩,⟨⟨(R Z569 u28 28),Z4071,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1390 u123 123),Z2348,Z3437⟩,⟨Z765,Z1585,(R u121 Z2529 121),Z3661⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3902,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z995 u28 28),(R u101 Z1939 101),(R u56 Z2863 56)⟩,⟨⟨(R u26 Z452 26),Z3989,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u56 Z1198 56),Z2207,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z599,Z4100,Z599,Z599⟩,(R u30 Z1457 30),Z2376,Z3505⟩,⟨Z790,Z1638,Z2618,Z3724⟩⟩,⟨⟨⟨Z291,Z3923,Z291,Z291⟩,Z1051,(R u56 Z2025 56),(R u57 Z2926 57)⟩,⟨⟨(R Z490 u90 90),Z4010,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1235,(R u36 Z2241 36),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z683,Z4133,Z683,Z683⟩,(R u30 (R u26 Z1506 26) 30),Z2414,Z3570⟩,⟨(R u65 Z849 65),Z1712,(R u36 Z2657 36),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,Z919,(R u36 Z1842 36),(R u56 Z2769 56)⟩,⟨⟨(R u7 Z341 7),Z3951,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1123 u94 94),Z2112,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z535,Z4055,Z535,Z535⟩,(R Z1363 u28 28),Z2325,Z3386⟩,⟨(R u71 Z736 71),Z1566,(R Z2482 u128 128),Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z964,(R u101 (R Z1904 u69 69) 101),(R u56 Z2815 56)⟩,⟨⟨Z410,Z3972,Z410,Z410⟩,(R u71 Z1169 71),(R Z2168 u122 122),(R u121 Z3143 121)⟩,⟨⟨Z576,Z4078,Z576,Z576⟩,Z1425,Z2361,Z3446⟩,⟨Z771,Z1590,(R u114 Z2579 114),Z3670⟩⟩,⟨⟨⟨Z179,Z3908,Z179,Z179⟩,Z1004,Z1958,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u26 Z456 26),Z3994,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1209,(R Z2221 u123 123),Z3230⟩,⟨⟨Z628,Z4115,Z628,Z628⟩,Z1487,Z2383,Z3510⟩,⟨Z798,(R (R Z1655 u94 94) u128 128),Z2627,Z3752⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3929,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1067,(R u56 Z2031 56),(R u121 Z2939 121)⟩,⟨⟨Z494,Z4034,Z494,Z494⟩,(R u57 (R u26 Z1245 26) 57),(R u124 Z2255 124),Z3319⟩,⟨⟨(R Z701 u94 94),Z4140,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 (R u26 Z1513 26) 30),Z2424,Z3577⟩,⟨Z864,(R u114 Z1755 114),(R u124 Z2682 124),Z3792⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
