import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2369138 : Store4 := (node (node (node (node (node (lf 155653) (lf 1417261) (lf 1826911) (lf 155653)) (node (lf 29138736029715) (lf 279253416822489110) (lf 974931) (lf 29138736029715)) (node (lf 119309428072601) (lf 1153027620231119024) (lf 9408965512754617893054) (lf 119309428072601)) (node (lf 87046201075363972919820304) (lf 990910679573102740) (lf 3219847) (lf 87046201075363972919820304))) (node (node (lf 13221666949) (lf 7449468967) (lf 53332690051153) (lf 13221666949)) (node (lf 117108257235091) (lf 101717040857240) (lf 974903) (lf 117108257235091)) (node (lf 18143888187405) (lf 4698177544) (lf 3162383) (lf 18143888187405)) (node (lf 1335331) (lf 119311374647448) (lf 117658213859356) (lf 1335331))) (node (node (lf 112710479093893) (lf 11215908654132681342992) (lf 1630375) (lf 112710479093893)) (node (lf 30238247673875) (lf 69823350956063) (lf 8523833435) (lf 30238247673875)) (node (lf 4228112411) (lf 1712209) (lf 3326241) (lf 4228112411)) (node (lf 99517413499043) (lf 53332555817045) (lf 123157382692916) (lf 99517413499043))) (node (node (lf 11879587985) (lf 12148170899) (lf 68726792233005) (lf 11879587985)) (node (lf 819742003801809042) (lf 1144019871287591070) (lf 140754468946140) (lf 819742003801809042)) (node (lf 35736342749213) (lf 1744981) (lf 3293515) (lf 35736342749213)) (node (lf 3288653861) (lf 139103322218715) (lf 139650862661696) (lf 3288653861)))) (node (node (node (lf 1335443) (lf 486415151055323172) (lf 69825498701855) (lf 1335443)) (node (lf 15944596496389) (lf 531458844581478422) (lf 679987) (lf 15944596496389)) (node (lf 7969822186296669536392) (lf 1153027619828400288) (lf 141304224555201) (lf 7969822186296669536392)) (node (lf 123708011454623) (lf 119311441649815) (lf 100065759117336) (lf 123708011454623))) (node (node (lf 1677795333) (lf 16040468655) (lf 53332622835744) (lf 1677795333)) (node (lf 86321931657349) (lf 67074370453530) (lf 2089207) (lf 86321931657349)) (node (lf 121506572181645) (lf 15705260236) (lf 3293455) (lf 121506572181645)) (node (lf 11476983971) (lf 6241869851) (lf 139648446742556) (lf 11476983971))) (node (node (lf 1302673) (lf 1466419) (lf 7449976939) (lf 1302673)) (node (lf 47832447000599) (lf 8523341871) (lf 16980599003) (lf 47832447000599)) (node (lf 3468267126628559306774) (lf 123709085556881) (lf 3309863) (lf 3468267126628559306774)) (node (lf 12148121765) (lf 53332555767885) (lf 105565330604086) (lf 12148121765))) (node (node (lf 1812127763) (lf 3557179428) (lf 139104127639725) (lf 1812127763)) (node (lf 18143619751945) (lf 35738289045536) (lf 572024230805094494) (lf 18143619751945)) (node (lf 18143888220177) (lf 50583239802900) (lf 3178845) (lf 18143888220177)) (node (lf 2550431752) (lf 139103053766813) (lf 138552693194836) (lf 2550431752)))) (node (node (node (lf 2483200005) (lf 1062944631225090188) (lf 123710025195735) (lf 2483200005)) (node (lf 46730922074117) (lf 9076626847213796245654) (lf 2023603) (lf 46730922074117)) (node (lf 10404368998033204142098) (lf 14295867589) (lf 3195139) (lf 10404368998033204142098)) (node (lf 106113677893777) (lf 9076770979996205891734) (lf 123155503644696) (lf 106113677893777))) (node (node (lf 139273) (lf 1450033) (lf 9445746397716005191840) (lf 139273)) (node (lf 117108257235077) (lf 1564735) (lf 2023607) (lf 117108257235077)) (node (lf 990879889489084556) (lf 7315628109) (lf 3227927) (lf 990879889489084556)) (node (lf 3020202019) (lf 14832853147) (lf 117659287601196) (lf 3020202019))) (node (node (lf 2214731785) (lf 3557187603) (lf 7449960491) (lf 2214731785)) (node (lf 10256777044239291965458) (lf 96114251527134608588390430) (lf 68727664902236) (lf 10256777044239291965458)) (node (lf 14966595743) (lf 6107603027) (lf 3309887) (lf 14966595743)) (node (lf 1368103) (lf 53332555702301) (lf 1490998) (lf 1368103))) (node (node (lf 14161191059) (lf 101716973740197) (lf 139104127393965) (lf 14161191059)) (node (lf 17593863929864) (lf 4362469408) (lf 572022031244836926) (lf 17593863929864)) (node (lf 53328528777233) (lf 121510330785989) (lf 3277151) (lf 53328528777233)) (node (lf 3154485291) (lf 139103322218701) (lf 138552827412566) (lf 3154485291)))) (node (node (node (lf 10000343173) (lf 7449485359) (lf 140202699612375) (lf 10000343173)) (node (lf 46732801122309) (lf 101717107974297) (lf 137455463973042) (lf 46732801122309)) (node (lf 119857371898002) (lf 1630279) (lf 3293443) (lf 119857371898002)) (node (lf 123708011454617) (lf 119311441764505) (lf 98966515908636) (lf 123708011454617))) (node (node (lf 9887797112474236461060) (lf 4362477613) (lf 1941701) (lf 9887797112474236461060)) (node (lf 117110136348821) (lf 8523358271) (lf 8389615723) (lf 117110136348821)) (node (lf 2214846487) (lf 14832738501) (lf 3277083) (lf 2214846487)) (node (lf 3020201989) (lf 14698569883) (lf 100067638165556) (lf 3020201989))) (node (node (lf 5436219409) (lf 417827) (lf 16846250155) (lf 5436219409)) (node (lf 118208171548823) (lf 140200686117039) (lf 141304224768221) (lf 118208171548823)) (node (lf 12819095703) (lf 14295916691) (lf 3342663) (lf 12819095703)) (node (lf 100617059360931) (lf 68725718491165) (lf 117660629778496) (lf 100617059360931))) (node (node (lf 14161240211) (lf 828761849185206420) (lf 17114718443) (lf 14161240211)) (node (lf 101715094462601) (lf 141300197695665) (lf 9445881521099734106302) (lf 101715094462601)) (node (lf 53330676293657) (lf 990910679573217476) (lf 3285391) (lf 53330676293657)) (node (lf 96218878664867) (lf 121510330736797) (lf 139653010145376) (lf 96218878664867))))) (node (node (node (node (lf 141839281831940) (lf 59926403964965) (lf 69825498701915) (lf 141839281831940)) (node (lf 46730922074131) (lf 531458844581576742) (lf 974899) (lf 46730922074131)) (node (lf 119309428007049) (lf 1153027620231119008) (lf 141304359002337) (lf 119309428007049)) (node (lf 106113677910173) (lf 1761367) (lf 85772107743256) (lf 106113677910173))) (node (node (lf 13221798021) (lf 7449600047) (lf 53332690051105) (lf 13221798021)) (node (lf 99516339626131) (lf 105565532897432) (lf 8523800663) (lf 99516339626131)) (node (lf 51129505521685) (lf 5369282568) (lf 3211535) (lf 51129505521685)) (node (lf 2617548835) (lf 123159866687640) (lf 123155772080156) (lf 2617548835))) (node (node (lf 112711552966797) (lf 106114751783085) (lf 16040648871) (lf 112711552966797)) (node (lf 47830433718291) (lf 4228309039) (lf 1040507) (lf 47830433718291)) (node (lf 6375596059) (lf 6510223437) (lf 3178789) (lf 6375596059)) (node (lf 11611185315) (lf 68725987057755) (lf 1474612) (lf 11611185315))) (node (node (lf 7674638256168252833928) (lf 12282388643) (lf 1639370194860736556) (lf 7674638256168252833928)) (node (lf 963857191877664914) (lf 1144019320927797406) (lf 139105000063196) (lf 963857191877664914)) (node (lf 35736342749209) (lf 51132995624981) (lf 3342667) (lf 35736342749209)) (node (lf 3288653833) (lf 123709890977949) (lf 117661971955796) (lf 3288653833)))) (node (node (node (lf 10872832132) (lf 95119232770189) (lf 69825364451415) (lf 10872832132)) (node (lf 29139004497941) (lf 7010591510958326464662) (lf 549504032302579762) (lf 29139004497941)) (node (lf 7969822190145161576584) (lf 1613893) (lf 141304291885280) (lf 7969822190145161576584)) (node (lf 88521223381137) (lf 9076798002144061571270) (lf 105563317338136) (lf 88521223381137))) (node (node (lf 1677795333) (lf 11745452199) (lf 53332488618016) (lf 1677795333)) (node (lf 99516339658901) (lf 67074370387994) (lf 17114783959) (lf 99516339658901)) (node (lf 720662262378037388) (lf 5436448837) (lf 3326223) (lf 720662262378037388)) (node (lf 12013887651) (lf 6376087579) (lf 100067101294636) (lf 12013887651))) (node (node (lf 1433745) (lf 3691421747) (lf 7315742819) (lf 1433745)) (node (lf 47832447049751) (lf 8523341855) (lf 17114816747) (lf 47832447049751)) (node (lf 10805829787) (lf 14027423888) (lf 3309867) (lf 10805829787)) (node (lf 11611185285) (lf 68725987057749) (lf 116560447045686) (lf 11611185285))) (node (node (lf 3422740499) (lf 3557179412) (lf 16980484301) (lf 3422740499)) (node (lf 17593863946260) (lf 4362584112) (lf 572024230805094462) (lf 17593863946260)) (node (lf 35736342732825) (lf 46734747664404) (lf 3195229) (lf 35736342732825)) (node (lf 3221536776) (lf 123709890928845) (lf 139652204838996) (lf 3221536776)))) (node (node (node (lf 4630683653) (lf 1062946280693858444) (lf 140202833862875) (lf 4630683653)) (node (lf 46732801155093) (lf 9076653869361651826838) (lf 2056403) (lf 46732801155093)) (node (lf 87421711769747) (lf 13758931077) (lf 3227907) (lf 87421711769747)) (node (lf 123708011454621) (lf 9076798002144061472918) (lf 1245208) (lf 123708011454621))) (node (node (lf 204809) (lf 3288719405) (lf 9445746397716005126304) (lf 204809)) (node (lf 117110136316053) (lf 4362592311) (lf 16577650871) (lf 117110136316053)) (node (lf 990878240020267148) (lf 7315496973) (lf 3277079) (lf 990878240020267148)) (node (lf 3557072931) (lf 14967070931) (lf 123156845821996) (lf 3557072931))) (node (node (lf 5435957257) (lf 450611) (lf 7181459499) (lf 5435957257)) (node (lf 100615582834835) (lf 106115691372719) (lf 8389607532) (lf 100615582834835)) (node (lf 10671579287) (lf 5704933395) (lf 3350935) (lf 10671579287)) (node (lf 3691307043) (lf 68725987057693) (lf 138550679928886) (lf 3691307043))) (node (node (lf 10403111059) (lf 101716973740181) (lf 1957999) (lf 10403111059)) (node (lf 101715094462613) (lf 141300197744825) (lf 141304358985951) (lf 101715094462613)) (node (lf 53330676293661) (lf 121510599237829) (lf 3318163) (lf 53330676293661)) (node (lf 3020251171) (lf 123709890863261) (lf 139652339056726) (lf 3020251171)))) (node (node (node (lf 13221568645) (lf 4228243499) (lf 140202699579551) (lf 13221568645)) (node (lf 83417800140907063963435012) (lf 106115288719513) (lf 2023543) (lf 83417800140907063963435012)) (node (lf 1286173) (lf 21878194247) (lf 3326211) (lf 1286173)) (node (lf 123708011454609) (lf 123709622509721) (lf 100066027552796) (lf 123708011454609))) (node (node (lf 95118293082253) (lf 3288702993) (lf 15906414757) (lf 95118293082253)) (node (lf 117110136283269) (lf 35738356211743) (lf 8389615707) (lf 117110136283269)) (node (lf 4228128799) (lf 13758931085) (lf 3326235) (lf 4228128799)) (node (lf 3557072901) (lf 16846119067) (lf 105565196386356) (lf 3557072901))) (node (node (lf 14026940557) (lf 417811) (lf 1126030764565946538) (lf 14026940557)) (node (lf 118209782161559) (lf 140200686117023) (lf 139105067180253) (lf 118209782161559)) (node (lf 14966579351) (lf 14698602707) (lf 3195211) (lf 14966579351)) (node (lf 12282290339) (lf 105181121531399715726917660) (lf 123158187999296) (lf 12282290339))) (node (node (lf 7748434236364146507923) (lf 99517749035156) (lf 17114718383) (lf 7748434236364146507923)) (node (lf 119309428007063) (lf 141300197695649) (lf 9445881521099733975230) (lf 119309428007063)) (node (lf 53330676293649) (lf 990910679573217428) (lf 3309935) (lf 53330676293649)) (node (lf 129204227498147) (lf 139103053717661) (lf 2064508) (lf 129204227498147))))) (node (node (node (node (lf 1204357) (lf 59926672416805) (lf 69825498701911) (lf 1204357)) (node (lf 29139004465171) (lf 531458844581576726) (lf 1007699) (lf 29139004465171)) (node (lf 6789122479188201341064) (lf 1153027620231053472) (lf 141304359002305) (lf 6789122479188201341064)) (node (lf 106113677910169) (lf 531476438915366934) (lf 94568200896536) (lf 106113677910169))) (node (node (lf 7231862348606289805445) (lf 11879702699) (lf 53332622934096) (lf 7231862348606289805445)) (node (lf 117108525670547) (lf 105565532881048) (lf 8523800631) (lf 117108525670547)) (node (lf 414348759850500116) (lf 5369266184) (lf 3244303) (lf 414348759850500116)) (node (lf 2885984291) (lf 123159866671256) (lf 1277980) (lf 2885984291))) (node (node (lf 385041) (lf 106114751766673) (lf 135255903748262) (lf 385041)) (node (lf 30238650343447) (lf 4228309023) (lf 17114833147) (lf 30238650343447)) (node (lf 4228112407) (lf 6510223377) (lf 3162407) (lf 4228112407)) (node (lf 12148056227) (lf 68725718605909) (lf 138550545711156) (lf 12148056227))) (node (node (lf 1543675923) (lf 12282388627) (lf 16980484331) (lf 1543675923)) (node (lf 1253401) (lf 1581121) (lf 140754468831452) (lf 1253401)) (node (lf 53328528793625) (lf 51132995510293) (lf 3178833) (lf 53328528793625)) (node (lf 26390829498376) (lf 139103053766869) (lf 123159530176596) (lf 26390829498376)))) (node (node (node (lf 1089541) (lf 130303739076749) (lf 69825364418591) (lf 1089541)) (node (lf 46731190542357) (lf 9076653869361651925158) (lf 2056439) (lf 46731190542357)) (node (lf 7969822190145161560200) (lf 5704818693) (lf 141304291655872) (lf 7969822190145161560200)) (node (lf 106113677893785) (lf 8191327264458147414166) (lf 116558433779736) (lf 106113677893785))) (node (node (lf 1677860873) (lf 12819226791) (lf 123710025179297) (lf 1677860873)) (node (lf 117108525703317) (lf 67073565081626) (lf 17114783927) (lf 117108525703317)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 3227925) (lf 8117288054694580748428)) (node (lf 801734203301724323) (lf 14967087323) (lf 105564659515436) (lf 801734203301724323))) (node (node (lf 11678236816) (lf 434227) (lf 7315742763) (lf 11678236816)) (node (lf 10256632915856673923090) (lf 69823216672815) (lf 17114816731) (lf 10256632915856673923090)) (node (lf 10805829783) (lf 1728595) (lf 3309873) (lf 10805829783)) (node (lf 12148056197) (lf 53332555767837) (lf 117659958689846) (lf 12148056197))) (node (node (lf 10134659219) (lf 29140413874196) (lf 16980484269) (lf 10134659219)) (node (lf 13745371906056) (lf 4362584096) (lf 572024230804963390) (lf 13745371906056)) (node (lf 53328528777241) (lf 50583239688212) (lf 3277149) (lf 53328528777241)) (node (lf 3221520392) (lf 139103322218709) (lf 123159664394326) (lf 3221520392)))) (node (node (node (lf 4630814725) (lf 3288719403) (lf 140202833862871) (lf 4630814725)) (node (lf 29139004465157) (lf 9076653868811560468630) (lf 2056371) (lf 29139004465157)) (node (lf 120407060603027) (lf 14295801989) (lf 3252619) (lf 120407060603027)) (node (lf 106113677861009) (lf 9076798001593970114710) (lf 138548666662936) (lf 106113677861009))) (node (node (lf 84122371432581) (lf 35737416622125) (lf 9445746396616225063072) (lf 84122371432581)) (node (lf 99516339626117) (lf 4362592303) (lf 2056315) (lf 99516339626117)) (node (lf 990879889489035404) (lf 14027432133) (lf 3195163) (lf 990879889489035404)) (node (lf 29140078338083) (lf 16846151899) (lf 1409068) (lf 29140078338083))) (node (node (lf 3288604689) (lf 3691405347) (lf 16040960235) (lf 3288604689)) (node (lf 118207768879251) (lf 106115691372703) (lf 8389607516) (lf 118207768879251)) (node (lf 12819095707) (lf 14430150867) (lf 3227973) (lf 12819095707)) (node (lf 3691372583) (lf 68725718556749) (lf 139650191573046) (lf 3691372583))) (node (node (lf 12013723795) (lf 101167217918116) (lf 69826438324271) (lf 12013723795)) (node (lf 119307280507029) (lf 141300197744817) (lf 140204578693311) (lf 119307280507029)) (node (lf 35736342700049) (lf 119311307415701) (lf 3309933) (lf 35736342700049)) (node (lf 7181000739) (lf 139103322218653) (lf 1835104) (lf 7181000739)))) (node (node (node (lf 13221601413) (lf 7449468971) (lf 1144037465621479582) (lf 13221601413)) (node (lf 86321931657363) (lf 106115288703129) (lf 1040503) (lf 86321931657363)) (node (lf 18143888236565) (lf 1753287) (lf 3350935) (lf 18143888236565)) (node (lf 8265006124671624773784) (lf 123709622493337) (lf 105563585773596) (lf 8265006124671624773784))) (node (node (lf 112710479126669) (lf 35737416605713) (lf 15839297700) (lf 112710479126669)) (node (lf 7822122132367603810436) (lf 69823350956087) (lf 1024123) (lf 7822122132367603810436)) (node (lf 6375612447) (lf 15906611405) (lf 3178785) (lf 6375612447)) (node (lf 29140078338053) (lf 9224371956933029675162) (lf 116560312827956) (lf 29140078338053))) (node (node (lf 10805715081) (lf 12282405043) (lf 1941613) (lf 10805715081)) (node (lf 118209782145171) (lf 140200551833775) (lf 1153060609606910172) (lf 118209782145171)) (node (lf 1318945) (lf 14430134419) (lf 3244363) (lf 1318945)) (node (lf 12282355879) (lf 105181121517887267174711324) (lf 1572928) (lf 12282355879))) (node (node (lf 1220629) (lf 101167217803412) (lf 139654017663150) (lf 1220629)) (node (lf 101715631349909) (lf 141300197630113) (lf 9445881521099197104318) (lf 101715631349909)) (node (lf 87045020344130017658339344) (lf 972894631594852500) (lf 3252619) (lf 87045020344130017658339344)) (node (lf 128654538801323) (lf 139103053652125) (lf 2080894) (lf 128654538801323))))) (node (node (node (node (lf 1335429) (lf 216197523944275980) (lf 53332690001951) (lf 1335429)) (node (lf 46732801122323) (lf 531454995955236886) (lf 1007667) (lf 46732801122323)) (node (lf 7969822190145161576596) (lf 9445602264933327044768) (lf 141304358772929) (lf 7969822190145161576596)) (node (lf 123705863954585) (lf 119311441748167) (lf 98966247473176) (lf 123705863954585))) (node (node (lf 1122313) (lf 11879702695) (lf 53332622934048) (lf 1122313)) (node (lf 117110136283283) (lf 67074370453546) (lf 7986667575) (lf 117110136283283)) (node (lf 88521223348365) (lf 181426532859980) (lf 3260687) (lf 88521223348365)) (node (lf 12013838499) (lf 6376104027) (lf 138548935098396) (lf 12013838499))) (node (node (lf 148437157003280) (lf 97318457409680) (lf 1925227) (lf 148437157003280)) (node (lf 47830836387863) (lf 8523341879) (lf 16980599019) (lf 47830836387863)) (node (lf 6375596055) (lf 1513262256791060496) (lf 3211559) (lf 6375596055)) (node (lf 99517413499013) (lf 68725718605853) (lf 139650057355316) (lf 99517413499013))) (node (node (lf 1812111379) (lf 1482805) (lf 15906726061) (lf 1812111379)) (node (lf 13745439023113) (lf 35738356162593) (lf 2089087) (lf 13745439023113)) (node (lf 53330676293663) (lf 50583239802948) (lf 3211601) (lf 53330676293663)) (node (lf 3221536804) (lf 121510733455517) (lf 1736788) (lf 3221536804)))) (node (node (node (lf 1409359877) (lf 1062946280693907620) (lf 12913153249393756520478) (lf 1409359877)) (node (lf 29138736029701) (lf 9076653869361651925142) (lf 2023635) (lf 29138736029701)) (node (lf 1269787) (lf 1459212463857246212) (lf 3162371) (lf 1269787)) (node (lf 123705863938201) (lf 9076798002144061571222) (lf 117657945423896) (lf 123705863938201))) (node (node (lf 1677860873) (lf 8781505959783715651750) (lf 8302034753247350751392) (lf 1677860873)) (node (lf 99516071190661) (lf 549473242755448858) (lf 2023639) (lf 99516071190661)) (node (lf 990879889489084564) (lf 6241755205) (lf 3211543) (lf 990879889489084564)) (node (lf 1351717) (lf 16846135515) (lf 116559775957036) (lf 1351717))) (node (node (lf 1187857) (lf 3557187619) (lf 7449960547) (lf 1187857)) (node (lf 10256777031044749778962) (lf 69823216672799) (lf 2072701) (lf 10256777031044749778962)) (node (lf 12819112095) (lf 5839167571) (lf 3162431) (lf 12819112095)) (node (lf 810742502000967812) (lf 68725987057741) (lf 123157516910646) (lf 810742502000967812))) (node (node (lf 10403094675) (lf 3557064724) (lf 15906480301) (lf 10403094675)) (node (lf 17593863946248) (lf 35738289045536) (lf 572024230268092478) (lf 17593863946248)) (node (lf 35736342732817) (lf 119311307530389) (lf 3211615) (lf 35736342732817)) (node (lf 1400875) (lf 123709890928797) (lf 1753174) (lf 1400875)))) (node (node (node (lf 9463472261) (lf 4228259887) (lf 140202833862815) (lf 9463472261)) (node (lf 46732801187861) (lf 106115288719541) (lf 1728691) (lf 46732801187861)) (node (lf 86871888846994) (lf 116561924366468) (lf 3285391) (lf 86871888846994)) (node (lf 123705863905425) (lf 123709622509781) (lf 94568469331996) (lf 123705863905425))) (node (node (lf 9664798852) (lf 4362477615) (lf 7181459491) (lf 9664798852)) (node (lf 117108525670533) (lf 4362592287) (lf 8523849851) (lf 117108525670533)) (node (lf 2214846491) (lf 14027432077) (lf 3244315) (lf 2214846491)) (node (lf 3557138469) (lf 14967070875) (lf 138550008840236) (lf 3557138469))) (node (node (lf 5436088337) (lf 3691405331) (lf 16040943787) (lf 5436088337)) (node (lf 100615985504407) (lf 140200686117047) (lf 8389492828) (lf 100615985504407)) (node (lf 14966579355) (lf 14698586323) (lf 3211591) (lf 14966579355)) (node (lf 1324087980348203042) (lf 68725718556701) (lf 116561118134336) (lf 1324087980348203042))) (node (node (lf 14161207443) (lf 101167217918100) (lf 201218077835310) (lf 14161207443)) (node (lf 119307817394327) (lf 141300197744801) (lf 9445881521099734106334) (lf 119307817394327)) (node (lf 53328528744465) (lf 121510330671253) (lf 3211631) (lf 53328528744465)) (node (lf 10994736874783114616866) (lf 139103053717709) (lf 138553498501216) (lf 10994736874783114616866)))) (node (node (node (lf 11074183301) (lf 4228243495) (lf 1843297) (lf 11074183301)) (node (lf 99516071190675) (lf 105565532897460) (lf 974935) (lf 99516071190675)) (node (lf 51129505521691) (lf 5369282628) (lf 3326221) (lf 51129505521691)) (node (lf 8265006124671490523280) (lf 123159866687700) (lf 116558702215196) (lf 8265006124671490523280))) (node (node (lf 95118293049477) (lf 4362477585) (lf 1958055) (lf 95118293049477)) (node (lf 1237015) (lf 69823350956079) (lf 8523833451) (lf 1237015)) (node (lf 2080595991) (lf 15906480269) (lf 3211553) (lf 2080595991)) (node (lf 10773132750418740527108) (lf 1810525) (lf 117659824472116) (lf 10773132750418740527108))) (node (node (lf 11879456905) (lf 12148170915) (lf 68726792478765) (lf 11879456905)) (node (lf 118209782210711) (lf 140200551833759) (lf 140754468946156) (lf 118209782210711)) (node (lf 18144022470681) (lf 14698569875) (lf 3260747) (lf 18144022470681)) (node (lf 100067236438178) (lf 123709890978005) (lf 138551351017536) (lf 100067236438178))) (node (node (lf 15944596496403) (lf 1499191) (lf 1007735) (lf 15944596496403)) (node (lf 119309428007061) (lf 869299194036617376) (lf 9445881518900173848766) (lf 119309428007061)) (node (lf 87046200935750735069642768) (lf 990909030104334484) (lf 3187075) (lf 87046200935750735069642768)) (node (lf 128654538793122) (lf 9298167940976811344076) (lf 139654889193596) (lf 128654538793122))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18061c284890509 0xaee06584070576 0x101e1f483fd0651 0x1372301c4bd09a5) (w 0x15f42ae460587da 0x181e00183270a26 0x18261f083f10651 0x182e1f283f70651)) (q (w 0x9a2306c24b04d5 0x1454289460f849a 0x148a28ac0030a27 0xc02385110b02) (w 0x184e0bc82ec8c23 0xdaa30ac24d04d5 0x66c02646178616 0x6dc13441898312))) (q (q (w 0x18661e984268337 0x1476023851d0a55 0x65c026452b8ab2 0x18761eb84d48c37) (w 0x187e050835906f5 0xe2a310c45d09a5 0xfec271462386aa 0x189e132800a8c4b)) (q (w 0x714314c1cd0015 0x18b620284268c57 0x18be0a9807301c1 0x109a318c4af0931) (w 0x1432319c3cd02e6 0x18d620f82e509ce 0xdea31bc3fb09c1 0x564071463987de)))) (q (q (q (w 0x156a0acc28d0522 0x11c19385230b02 0x18f624a84e28c77 0x9da31fc46d09bd) (w 0x190e1308641813e 0xe3a29ac5810a69 0xd3c1b546458956 0x19261ab837a8c8f)) (q (w 0xa2a325c25f04e9 0x53c026464d85a6 0xa4e2488292829f 0x13e2326c64d05a6) (w 0x9b2327c2d7095a 0x110c28046518496 0x195624284d48ca7 0xba232bc4bd09a9))) (q (q (w 0x131426e42e98566 0x196e0e082748cb3 0x13232ec1c104f5 0xca232fc2d905b6) (w 0x13b2330c4c70992 0xd541bd4663880a 0x189a332c0ad07f6 0x12ac27d462784c6)) (q (w 0x19a62818667882a 0xc9a229c453055d 0xefc1bf466b8ab6 0x19be24384d48cdb) (w 0x19c625282c70509 0x19ce241848709d9 0x13ba33ac4c3054d 0xdaa277c4f108fe))))) (q (q (q (q (w 0x14c18f44f18912 0xedc20e46778642 0x1240cf467982ae 0x12dc269419d833a) (w 0x19ee2c08510833f 0x19f603082290099 0xde233fc0b106f9 0x35c026468186ae)) (q (w 0x1a161ab837e8d07 0x1a1e0e581c30015 0x1a12030c0610099 0x36c148468587ca) (w 0x61e0c3861a8d13 0x3b230dc24d0335 0x54c08c468b8066 0x8ac0d481fe8d1b))) (q (q (w 0x754161828283ff 0x1a4602182128d1f 0x145e19385170abd 0x9aa2afc3110879) (w 0x1a56126869380fa 0x10f234bc4c50bf9 0x8c417f46998676 0x43c0f782ac8d37)) (q (w 0x24c136469d8422 0x1a8604b826a8d3f 0x3c2351c0970c29 0x1a9e0b686a58066) (w 0x1a32354c0db051d 0x108c075468d80e6 0x1ab606d83908d57 0xc9a357c16b05d9)))) (q (q (q (w 0x12842ea455d8aba 0x1ac604686a68bab 0x9ea359c23905e1 0x1b413b46b58392) (w 0xbc235bc2970522 0x10c10846b982e6 0x55e0ab81188d77 0x124c21a833506f1)) (q (w 0x1afe05982768d7b 0x132291c523008d 0xa12360c2450486 0x7aa361c0c9094e) (w 0x12241b446c583a2 0x31406086108d8f 0x1b2e12582688d93 0x1b12366c48506d1))) (q (q (w 0xf2c1b446c5804e 0x1b4624b837c8d9f 0xa44147822d029d 0x8b61a28322829f) (w 0xa1a369c3e50779 0x158c19346d58496 0x1b5e04580f08ac7 0x12f436cc3d309a9)) (q (w 0xe041aa83a28db7 0x1b7e1fd86dd86fe 0x1b1e04b86c704d5 0x3b2370c4a90931) (w 0x32407646e38182 0x15562be85548dcb 0x143e2bf850f0005 0xe3a373c4b709d9)))))) (q (q (q (q (q (w 0x9aa374c0bf0802 0x2fc1c746eb8cde 0x1bbe25b84d48ddb 0x1352378c48304d5) (w 0x19bc0cd46f388fe 0x19be33782688deb 0x13f627f848d09f9 0x13fe16e82df0099)) (q (w 0x66a37bc1b704dd 0xb4c02646f98496 0x3541c742d385aa 0x127c25085cc8df7) (w 0x175624e85d48dfb 0x149a37fc45d09a1 0x123c1c945278af2 0x124171438d871a))) (q (q (w 0x15fc29e42e38096 0x11c0be83938a42 0x14f61df865682fb 0x11a2bcc4af0889) (w 0x12bc1c743938726 0x1c0e04b860c8e03 0x934382c09304d5 0x110e22183948e0f)) (q (w 0xeb61d783ad09f5 0x15da1d7c49509f5 0xc9c23b855b0b02 0xc28985368ab7) (w 0x119c19445138222 0xf2c32b453788de 0x1c2e0fd81ac8e13 0xa1a386c0870c21)))) (q (q (q (w 0x444156470f83a2 0x1c4e1eb86c68e23 0x4c2329c6530529 0x92c141469d8d3a) (w 0x13461e584d08e2b 0x126238bc45d0c05 0x144400147198962 0x1c6e1a9848a8a23)) (q (w 0x94412781bb0a29 0xc33d852e8e3b 0x11a38fc0cf0cf7 0x3241c245278a4e) (w 0x10542184721869e 0x1b3426a47238a0e 0x196e12f865a8d9b 0x1972338c2530ce1))) (q (q (w 0xd5c369465d84be 0x1af61f586bc8da7 0xa15dc4a70575 0x1464001451b8a36) (w 0x146629280468007 0x11a290c521008d 0x158419340478a52 0x14962bf8544864f)) (q (w 0x1482294c57f0a9d 0x16042b545218afe 0x14462c085108a8b 0x14b22a7c5810cd5) (w 0x15f4298452d8afa 0xe2b980028a63 0xc9a023c573008d 0x154c28f43278ae6))))) (q (q (q (q (w 0x14ee2a9853a8a3f 0x146a2a0c5530a81 0x1324369451b8aa6 0x158625387208aa7) (w 0xdfa2b5c24b0509 0x12e42ae4573892e 0x135c26983c707b2 0x93c12885148afb)) (q (w 0x1606249837a8aff 0x7c4141847f054d 0xa0a0f8c25303aa 0x14ac18d466b894a) (w 0x74c0d881e88a57 0x75411981ea8da7 0xc341b647218d92 0x1c9e0e986c88e4b))) (q (q (w 0x13ea0f8c2c303e1 0x1b0c2b082b10802 0x1c9e0ea87268e53 0x129412986710506) (w 0x8e4175472b858e 0xc2a581f68e5b 0xca20fbc4510007 0x9da2a5c38f06b6)) (q (w 0x11da397c2610146 0x11442bdc0470af6 0x130c27582af043a 0x1cce159872c8e63) (w 0x7b239ac35306d1 0x5dc07847378066 0x18ea39dc02d0e73 0x198a39ec4030812)))) (q (q (q (w 0xd0c39e44a38946 0x6ec3864663868a 0x158a39ec17b0366 0x2f239fc3c10792) (w 0x128a003c009000e 0xf341b447418986 0x168a3a2c08d0e87 0x3b23a3c17902d6)) (q (w 0x9e4148807d017e 0x7b40f581af03a2 0xae4251474984ba 0x1194194474b8986) (w 0xb0428c474d88d6 0x2fc14a474f857e 0xb54360475183a2 0x1aba3a9c3090606))) (q (q (w 0x119427147558572 0x72413a4757898e 0x1d6e16584ec8eb3 0xbce14882f30529) (w 0xf061a883c106d1 0x13b23aec17905e1 0x71c13e475f8572 0x1d8e20f83a48ec3)) (q (w 0x1d9626184090eb5 0x13b23b3c3930301 0x1d6a3b4c13b027a 0x3423adc4c3028e) (w 0x19ee1a783530cf6 0x14323b5c7070b85 0x1dbe273876d883e 0xd461a883a706d1))))))) (q (q (q (q (q (q (w 0x1dc611f817505dd 0x130c3b4875b01d5 0x1dce08887308eb7 0x138a3bac56f081d) (w 0x14142fe477788da 0xbaa3bdc5dd0ef3 0xbb23bec237056a 0x103a3bfc163056e)) (q (w 0xb1c36184ed06a2 0x113c27447818986 0x122c1e484230a9e 0x1cc23c1c3c106d2) (w 0x3443454731858e 0xd3c1a981110e62 0x14d40b683c10f06 0x130c29385330a46))) (q (q (w 0x14421e0c49d0eb6 0x96412d836b061a 0x1d6c29183c10912 0x122415343c1893a) (w 0x13ac211821d06d2 0x130c1e082c909da 0x17d21e0c6a5093a 0x1cc62ee85098a12)) (q (w 0x1cec39843c18782 0xcbc1ed43c18782 0x103c1a7864706d2 0x148429385690ae2) (w 0x15b41ed456986a2 0x191c1b4832f0a2e 0xcbc1b543db869e 0xd4c3b9432f86d2)))) (q (q (q (w 0x14d42a7832f0912 0x11d41ed840f0ade 0x1abc1a886350ad2 0xae427684eb0ee2) (w 0x1274261875b0782 0xa400a81ec865f 0xd460bc86a4802b 0x114c24543c18ef6)) (q (w 0x103e23685b487b7 0x17d2229c02901e1 0x15a62fe85178a06 0x5d407843c18782) (w 0xcbe19783c08adb 0x9ec13e825d0545 0x15c60e485b48783 0xb9417882390782))) (q (q (w 0x9da357c07d02f2 0x4d2398c25d052e 0x16741e085ad041a 0x1abe357877a8e77) (w 0x1cae398872b0ba1 0x14323b8c03303d1 0x139c048807d0e56 0x11dc22882ae8e57)) (q (w 0x4bc2bb84eb021e 0x17442d28511058e 0x68c13d824904ba 0x130c0f681eb035e) (w 0x138c021866088ef 0x167439d85ad026a 0x13ac1ed855a8aef 0x4bc12982c7021e))))) (q (q (q (q (w 0x15dc39885a50ba2 0x10ac20183630792 0x1f411d80590852 0x5dc23b80450986) (w 0x18d43958045005a 0x1f420f86af093a 0xf260488083011a 0xca2201c2b90e59)) (q (w 0x2c2718115098e 0x197402181c7041a 0x16942da8135025e 0x10c20185dc8087) (w 0xf242b485090782 0x1dac197807d011a 0x28c05a800a8087 0xcbe0b982ec841b))) (q (q (w 0x15b2021c0430b25 0xa5c13a43c9805a 0xb34291447784ba 0x1a5c27042cd859e) (w 0x15de23583288adb 0x15da238c4710651 0x139427084c70992 0xb40b480f08c6b)) (q (w 0x10e02186348d5f 0x13b2395c08b04d5 0x10c2f3473b8802 0x1dce03482ac8087) (w 0xaa2162c2c50509 0x12743ad478384a6 0x10e02185fa8eb7 0x1e160f681a303d5)))) (q (q (q (w 0xccc01c47878a2a 0x6c40f98209040e 0x8260ba85188073 0x1712199c2970605) (w 0xb5c19947898c36 0x1e2e2a181be8667 0x1e3612982c70551 0x1e3e14187270509)) (q (w 0x199a3c8c35b0931 0x1f430b479385ae 0x1e0230bc3c1087a 0x39c0f4478184a6) (w 0x2c051859681cf 0x9d40e681c9038a 0x1e5614b825d0e62 0x12842ea85070b9d))) (q (q (w 0x1e6601983208f2f 0x5960b280c501dd 0x1e6e24e82b909d5 0x159401983470645) (w 0xa9c15b85210a56 0x14861e48483093e 0xcec2b2c4cd0651 0x1224256869d0932)) (q (w 0x185c21e82a3069a 0x2d4005825f04ea 0x16d40e483c10146 0x11243cd85fd0b4a) (w 0x117425e844708be 0x8fc0ba82f08147 0x28c3bf863b02eb 0x13541eb8331078a)))))) (q (q (q (q (q (w 0x28e25e877d09a6 0x111e164847509d5 0x15043ad81810d49 0x96c3b944758ac6) (w 0x80c0dc851b0c2f 0x1543c281ed08c6 0x11d401680f101da 0x11d619385750ac6)) (q (w 0x1742051c0a30bb9 0x1d6c2b787950f02 0x141c2fe854f093a 0x97c005456f8bea) (w 0x1dce13d869d84c2 0x16d409a81c9007e 0x15d423147818b4a 0x15341204327864e))) (q (q (w 0x118e03e87808483 0x1e5c2a6c2c709d5 0x141c3ca85fd0ba2 0x12f422f84490bea) (w 0x118e231856e8aeb 0x43c12c81f30559 0x20c048812f0a36 0x141c2fe847500fa)) (q (w 0xb942d285f50ac6 0xcc41e2857508c6 0x180c26a83d70796 0x1b9a051c4bd0146) (w 0x28c2f344638572 0x6cc28840a38086 0x179a2b7c52308eb 0x9f2051c0a30ed6)))) (q (q (q (w 0x28c2c94575839a 0x8dc15f82ea8147 0x1e561e586ee857f 0x1c423cbc6030085) (w 0x3c2388c48906a6 0xa400a82ab05ce 0x96412d85150222 0x14e4388836b0916)) (q (w 0x148629085190a4e 0x145408882590559 0x14e429080830122 0x1464293844b089a) (w 0xf2c1eb84bd0c76 0x1df43bf83d5078a 0x10c3cb85dd02ea 0x11c2a481d68a43))) (q (q (w 0x24401c85148a73 0x60411986a50106 0x150428f855d0a3a 0x96c28d40398ac6) (w 0xaac154802903e6 0x4e409d813701da 0xa9a28fc5630d4a 0x9640f982ad0282)) (q (w 0x147c04180910a2a 0x148426a451f8aba 0xb42290c043097a 0x122c157849d0942) (w 0x44412c843703ea 0x11c29a85110aa2 0x143c3c541f58a46 0xcce19985fc855f))))) (q (q (q (q (w 0x12842e844378ba2 0x1a2c09c86a48a83 0x94c06282c48a93 0x1e3a2a8c437058b) (w 0x1a3a161c2530586 0xccc2a0468b84a6 0xb441ed4333893a 0x96c1a980c100d2)) (q (w 0x6fc2a185290a1e 0x30400a83248183 0x7b43c282e504ce 0x14940eb40c18666) (w 0xc9400a81bf0a86 0x560f581ed0f0a 0x6fe22382c3086d 0x60210cc2190ab5))) (q (q (w 0x153c352853f0a92 0x4de09b82a88587 0x187200ec01d062d 0x96c38d42d1897a) (w 0xf6e3ad855084b7 0x7d429185350e21 0xab20dfc2e5037e 0x14d421b811104a6)) (q (w 0x6043b3853f088e 0xb940df802901e2 0x3042a680148053 0x3b4078805700aa) (w 0x96c0148045005a 0xc9c224844b089a 0x5619983db04ce 0x80c0dc86170a29)))) (q (q (q (w 0xb43c281ed01da 0x157435282c300aa 0xf141ea801508be 0x180c17284bd0796) (w 0x5625e84d505a2 0x1e1a014c51f0071 0x1574014802d0476 0xf141ea878108be)) (q (w 0xb4417284bd0796 0x1354048808300fa 0x28c2908603002a 0x562f38043097a) (w 0xa615b813705d9 0xe609c8147084d 0x179c3b580150b25 0xf5c36640158b26))) (q (q (w 0x1352051c08d008b 0xf5c37740c18796 0xd7c1308498826f 0x6061638740828f) (w 0x9f4130825f0c51 0x1f436741b984ee 0x7d61e284d4837f 0x1134088853b0ac5)) (q (w 0x1442088c2a70552 0x1842101c25504ae 0x1a0a061c0c70186 0xb4c146828f03ba) (w 0x1ba421340c78536 0x6ec2b7425581d6 0xb0e0b382ec84af 0x138a199c3150015)))))))) (q (q (q (q (q (q (q (w 0x12621afc37f0876 0x100438043d7898e 0x22c35343db817e 0xdf400d8108886f) (w 0x130431d443b8162 0x143e1aa8378888f 0xa52223c4bf088d 0x147e13184b103b6)) (q (w 0x13521d7c3af051d 0x1940664521877e 0x14a604986f08a4b 0x14d6137871d04d5) (w 0x5360a68151075d 0x14442bf808104d5 0x15fa0a8c5230a32 0xebe1378269011e))) (q (q (w 0x14ee03e83bf06f5 0x14fe11f817b05e1 0x78614181e104d1 0x134c19883c30ab9) (w 0x12ec26a454189aa 0xbaa2a8c3c30a87 0x185e12581e183c2 0x14ee135853b09a9)) (q (w 0x18420adc15b01c1 0x1b3a30ec1d503a6 0x134a314c3cb0caa 0x10a225cc4b908be) (w 0x19f2029c05300a2 0x12b41818301029a 0x60c026414d85ae 0x21413546558322)))) (q (q (q (w 0xf361e686c68cfb 0x1a0e23d82d909f1 0x150a063c4b1018d 0x12a434143c7878e) (w 0xf4c04586ea8a87 0x1a0e0db85aa87a7 0x1906130829d0c81 0x1a62325c1c50c95)) (q (w 0x12ac3c8468f867e 0x52c0304699899a 0x127415e84ec80c3 0xa2e149828a8297) (w 0x1632149c4b70db1 0x42a353c0970116 0x42a00cc1070032 0x76c148410b806e))) (q (q (w 0x133427d46cd84c6 0x23c22946cf8826 0x38e0a980e28dd3 0xa9c0d282150c21) (w 0x13b20a9c17b05ce 0x129416685230812 0xb9e053800a842b 0x1cc071471186f6)) (q (w 0xd64036837e80e7 0x38e33c839480db 0xc9233cc021062d 0xd14214471b868a) (w 0xd140bd842a8e3b 0x1d6e23284de868b 0x84a3b5c0b70dbd 0x17401b477f88da))))) (q (q (q (q (w 0x184202ec1070212 0x25404281b3047e 0x4261df8366810b 0xbc415a817b0a31) (w 0x11a4238478185d6 0x11c625986ac88d3 0x7d2356c24d0e55 0x129c30041f58976)) (q (w 0x12ee017822c894f 0x5fa300c0c90635 0xe6c218417f8726 0x6cc28a4393882a) (w 0x14cc06847878376 0xd7437d40d18a4e 0x55408c46fb882a 0xb601680ee8f17))) (q (q (w 0x88c274479182ee 0x71413d422389da 0x1e6e18a85728f2f 0x75a2b6c3f50ad9) (w 0x520ebc5110a8e 0x20c39a454785f6 0x1e7e04983688f3b 0x19aa04ac0950afd)) (q (w 0xc4116466b858e 0x18f631e827a845b 0xcf626f833d09c1 0x157a3d0c4b70945) (w 0x11f22afc1c308de 0x3cc14642298452 0x3ce25881db0a3e 0xa0614484830501)))) (q (q (q (w 0xba2144c2530cd5 0x8f431d42e982d6 0x1e8e05c87308cd7 0x1d723d2c17b0a39) (w 0xacc197475d8472 0x1aa625986a88f4f 0x1ea612e829904ed 0x1eae12e829904f1)) (q (w 0x77a3d6c16d0dad 0xd6400541a98352 0x1ebe1df86ee83bf 0x18fa3d8c08704d5) (w 0x2ac3d447b38a1a 0x25604a826e8f6b 0x5e0958017006d 0xa1a3dbc29d0d7d))) (q (q (w 0xae417647b98c3a 0xfe41f383288f77 0x10a21fcc5e90b4e 0x166a196c427065a) (w 0x10a62e985cb07f6 0x17ea3dec50d09c9 0x5ac36b47bf881e 0xbec17b828e8daf)) (q (w 0x1f0e0ed870a8f83 0xdea1dac3b50931 0xe2a3e2c3790042 0x120c29d415b82b6) (w 0xefc1c047c788fe 0x1f2e0a280ee8f93 0x5420a6c14d0c9d 0xbb411b81b3028a)))))) (q (q (q (q (q (w 0x1ba4178826902ea 0x17e40bc803301de 0x54624e85e10906 0x1a5c2f0c6270931) (w 0x175424d83ed0f8a 0x127c2f9839706aa 0x1f1c2ff46e9893a 0x17cc1aa83970dd2)) (q (w 0x54624e8151093e 0x5442ffc7050bd5 0x1b7a0a8c49d0906 0x22c00585a5062a) (w 0xd44131826500fa 0x126407284a10ba2 0x131424d85ef06aa 0x1dac2ce4351893e))) (q (q (w 0x99400583150d5a 0x17241aa849904c6 0x131424d83510bb2 0xd4607284a1093e) (w 0xc5436b876b0b45 0x126413182650016 0x173c2f6803306aa 0x131424d83510bb6)) (q (w 0x54407284a1093e 0x9ac03e837e86a3 0x1b7e0d7843c8daf 0x10f2374c07d0dd5) (w 0x16dc18a81cb0f7e 0x98c13286b30016 0x14ac19046eb8ba6 0xbb4077830b028a)))) (q (q (q (w 0x8fc11b807d06fe 0x120c01982f104d6 0x5161aa8179093e 0x12643d684cb07f1) (w 0xefc37986eb0066 0x126c2f78355028a 0x5e4250849f06c2 0x9a20a2c1510bba)) (q (w 0xa40ba877d0ade 0x176c135808f0102 0xd4423f8483028a 0x120c38285e6828b) (w 0x76c0ac4145828a 0x5d628185fa82b3 0xd4626283ed09c1 0x5440ba85fb0bce))) (q (q (w 0xe5c3e34151828a 0x127c2f785e706aa 0x516294814502a2 0x1f1a0a8c50306a1) (w 0x1f4378417586aa 0x15be1df86dc86a3 0x18da36ec49d0bf9 0x193a31bc5fb0a0a)) (q (w 0xca42cd86eb88f2 0x13841fb83e50d5a 0x1962378c5050942 0x51232cc3f708d6) (w 0x1cac2d346f18de2 0x51424186370de2 0x15bc26a46378dba 0x98c0058315016e))))) (q (q (q (q (w 0xd5424c85d104ca 0x39423f849b0bde 0xca22b7c4a1093e 0x15bc31b46f18622) (w 0x1bce1e985a48adf 0x15bc37986ad0b45 0x127c2f7456f8c6e 0x1bce29e80148c6f)) (q (w 0x16da2b7c56f0bcd 0x294005855f0c36 0xca41fc837f016e 0x19b205bc6f10236) (w 0x124c30a865700fa 0x1334336c6f107f3 0xfe405b476b8996 0x133437884c50926))) (q (q (w 0x2de36e856f0996 0x1dac2fb84370b4d 0x1b742b780b7098a 0x11743608690816f) (w 0x134c2d781af0306 0x120c30d82690de6 0xca41e9859f08fe 0x133405b85e50bd2)) (q (w 0x1b742b784c50996 0x2de294814501ca 0xb5c23286cf0651 0x178c37e86590c0a) (w 0xfe6283849f0936 0x54433382d70b95 0x54628384a107f2 0x5442e987930be1)))) (q (q (q (w 0x54628384a1093e 0x1bc41cb83eb06f1 0x13342f485f10652 0x54424984c50996) (w 0x11e41944151893e 0x1bf416b864f0d9e 0x5421bcc5070936 0x54624186dd0e0a)) (q (w 0x5121fcc3970d79 0x1ba20a8c0b702a2 0xc543e2837d077e 0x126413282630016) (w 0x175424d8355072e 0x17fc24e849f0be6 0x2dc0a8849d0906 0x15be241872a886f))) (q (q (w 0xe5c24983510c71 0x16a424e849f0be6 0x17aa1a8c49d0ade 0x127421b83510a52) (w 0xd240264351816e 0x4d221ac3eb086a 0xf61b7804d007a 0xb6c07080750931)) (q (w 0x1914283866705ae 0x10d203ac397082a 0xf42d040e18312 0x185403e808b06fe) (w 0x11ec18880e1085a 0x13e41bc85e3082e 0x141c24d866709f6 0xd5403a403d893e))))))) (q (q (q (q (q (q (w 0xf416b86fd0b96 0x14a425080e50936 0xf60a280b706a2 0xf203ac1890029) (w 0x1b5a01ec1510a7a 0x14a42f140e18de2 0x132c249848301c2 0x127c1a8803d099a)) (q (w 0x143a070c1510a7a 0x1d21b7c3970de2 0x132c072836f08f6 0x105427e803d099a) (w 0x2dc1a8850701c2 0x1d60a8853d028a 0x6241a4853d0865 0xb6c16c8329009a))) (q (q (w 0x132c266807509ea 0x5141a88507007a 0x1baa01ec151016e 0xd7424c40758996) (w 0x3862658498816f 0x13da0a2c4650879 0x13ea0a8c4c50a06 0x120c13443498832)) (q (w 0x866224821886a3 0x4320a9c16702a5 0x21c23a4035806a 0x120c13582690022) (w 0x426084877686df 0x1321bcc47f0181 0x2a0c2c195030a 0x72c21e442d8142)))) (q (q (q (w 0xce41ff4435862a 0x17c20d804c87ff 0x1bc221bc30709f6 0xdf61be837b075a) (w 0xc8a1a4c4cd0691 0xc5433f43ad8a56 0x6140ee864c88eb 0xf42c945298536)) (q (w 0x1df41b785228adf 0x175623f84830052 0xc602b80310645 0x13d41be851f0859) (w 0x189c24c84cb09e6 0xd5423a80db071e 0x126c36e85d106fb 0x18dc2f3856f0942))) (q (q (w 0x16d41858108885b 0x66c0d787bf087a 0x133c240848304d2 0x17ea279c6dd098a) (w 0x17d427984f586f2 0x18fc2d8442d885a 0x131424f8351036e 0x13ce21686dd0a06)) (q (w 0x61c1c983f10a95 0xe4a2a5c4150a06 0x11e423d81870c12 0x140c279841509ee) (w 0x15bc36e849b098a 0xb742804393885a 0x17542f342dd88f6 0x124c32984ff009e))))) (q (q (q (q (w 0xdf4322838d092e 0x1b7431b841501b6 0x132c2b2437d8936 0xd9418d832089e7) (w 0x146c26a80270ab2 0x63c03e8087021a 0x172c350859b04d6 0xd440dd81b302ea)) (q (w 0x120c1be829f0ba6 0x18dc24f826708fe 0x12842b78393085a 0x54423c854a831f) (w 0x16c0964151882a 0x9ac217859d00fa 0x5442ef853d0d42 0x61c16f84ff0232))) (q (q (w 0xd6c16e86530bae 0xe3424b849306aa 0x105437d80db0c8a 0x10b40c785d90b92) (w 0x127c241849b0ade 0x1dda08cc6dd0942 0x11b421e83a506e6 0x9a40cd81af0b0a)) (q (w 0x131408c803d0906 0x4242da412d8dba 0x1efc21e830b0bce 0xe64134819b035e) (w 0x4642408483025a 0x1b7426284cf0c6e 0xe6427a85e68213 0x464084856f0c6e)))) (q (q (q (w 0xc7c33b8346825b 0x159c19883650636 0xdbc26984d50aae 0x179c09685f704d6) (w 0x11fc241856f0732 0x42431b8119093e 0x4241cd85928213 0x42601e81190c6e)) (q (w 0x1bf42c7829b0299 0x1414262849f007a 0xca208cc6dd0212 0xb5c03a8349067a) (w 0x128401e849b0b12 0x1b740848505098a 0x1a4c082412d8232 0xa6c0c28437029b))) (q (q (w 0x120c24d82d701b6 0x42428284c50a86 0x18fc34141518dba 0x1414250848304d2) (w 0x54436e84c50212 0xdfa08cc119025a 0x2c03e83150a42 0x1264132826304d6)) (q (w 0x11fc241849b06aa 0x12842c4849f0b1e 0x3042c6412d807a 0x164423f812d02a3) (w 0x4b601e81190b2a 0x11fc0a8876b0db9 0x1654096803d0b22 0x178a096c119007a)))))) (q (q (q (q (q (w 0x1a6c0f540c18182 0x9ac03e8105004e 0xa2c29481d10906 0xb5c14d863701b6) (w 0x9e09681090dba 0x172c37e839902e9 0x9c2e785d306f2 0x9e08c84a1025a)) (q (w 0x11ec0c483f90de5 0xca420a866709fa 0x1d416b858f0b2a 0x66418140758a0e) (w 0x126c36780750536 0x127c01381190a0e 0x42436e82d7007a 0x66429e872280eb))) (q (q (w 0x1bf42c485d30736 0x1b7401384a1007a 0x9e03a81190212 0x2a01ec06702a5) (w 0x1d606d83990876 0x53a084c00902b1 0x101c09741198316 0x53e0438152825b)) (q (w 0xcba0a8c1730d65 0x3dc08c41538572 0x88c2ad84e88233 0x1240aa801682b3) (w 0xa3c08281dd05c2 0x5e25881190522 0x138426f83e90e99 0x12540aac50d0233)))) (q (q (q (w 0xe7c06d801702eb 0x36c00b418786c2 0x1c3200bc361073e 0x343b2817b0366) (w 0x2c3dd860f0c2a 0x98c15f87950b8a 0x5e0c3801704ca 0x137a0c3c30d06cd)) (q (w 0x10409a41898a1a 0x1324263832907fa 0xd6c3a681888083 0x10400541898932) (w 0x10600b810102aa 0xff409a833f0f79 0xf5c03d81150652 0x12c4020826506ba))) (q (q (w 0x4041b0839f01b6 0x1e2c0964041802e 0x45600484c70992 0x111423984c309d5) (w 0xac408a8499070e 0x10413181db0a3e 0xd841cf80db0962 0x185200bc0170202)) (q (w 0x1d943dd860f0e7a 0x5c3ca85c5057e 0x10625886cc802f 0x27405481158016) (w 0xe7c06d801701fe 0x10741ca401786c2 0x5e00b85fc813b 0x185417581bb029d))))) (q (q (q (q (w 0x130c15c87bb0c1e 0x6ec01e40a9849a 0x183c30a82a905d6 0x93426182b90f76) (w 0x4b63a585be807b 0x17c20a7c5bd0732 0x108c37341558e96 0x55437782b90f76)) (q (w 0x63e01e85fc8317 0x5c0c7814f0b8d 0x53e28684e0802f 0x63e1e680a90b51) (w 0x212148c74b0b41 0x1df430a86b9056e 0x16a4042c32f0c1e 0x54c2cc42dd807a))) (q (q (w 0x5e00b82dd0b8e 0x169a04ac09504d1 0xa4c2fd42dd8f2a 0x334035826a85bf) (w 0xb04161406b8a4a 0xbac02a817e819b 0x130c15c87bb0052 0xafc072811b049a)) (q (w 0x94433e42c18bf2 0x2563c3809485c3 0x5860b0816f0a31 0xbc4176823f0e9d) (w 0xb8404a831f82c2 0x17e415f82c10b46 0x5e2ee80170b82 0x88c25b84c107b9)))) (q (q (q (w 0x14bc29985450a4e 0x5c438e406b80d6 0x12dc3d080c082e3 0x27c057800a8183) (w 0x5cc16e859e8447 0x88c3d442c185da 0x1ea2111c2990082 0x5e00b822301ea)) (q (w 0x167a07ac6db0bbd 0x63e0a98599031e 0xbbc19682370ab5 0xae402a82ea8447) (w 0x1eec3be802902fe 0x5fa02ac4c3049a 0x8fc0bf405180a2 0xbb20bfc2eb05da))) (q (q (w 0x182c2cf42378846 0xfec2c0814e85bb 0x55415c80c0865b 0x196c35985b08183) (w 0x5562d0800b02e6 0x25218fc2bf063d 0xc7e18f809585c2 0xd541eb82dd06f5)) (q (w 0x10043af42dd86c2 0x62424984b5071e 0x5d4259801701b6 0xf42de4175831e) (w 0x63e01e85988313 0xcfe00b866502e9 0xd1e3ca80a90b89 0x100401e84630b89))))))))) (q (q (q (q (q (q (q (q (w 0xd1c0c48355071e 0x5c25980db067e 0xcb40548188867f 0x62c19f812d002e) (w 0x1ea40a9818f067e 0x2a615880f2802f 0x2a4079c32f031d 0x2c405086270016)) (q (w 0x2a600b8175015a 0x5c03e86150259 0x2b40c440a98152 0x2a416f8347031e) (w 0x36c08a40a9802e 0x4543a58154822b 0x27c05580af0532 0xcb200bc0170152))) (q (q (w 0x7bc0d640a9815a 0x5e00b85dc822b 0x176c072831f00a9 0x16ca096c0170b82) (w 0x2bc00584030cb6 0x4b414c87a9013e 0x1cea00bc0170bb6 0x1df412b412d8986)) (q (w 0x5e00b85fc82a7 0x38e1ae80e300f5 0x174a0aac62b04f5 0x156a0bac5cb0f2a) (w 0x38c005418983aa 0x11ac3de40e3895e 0xf5c264832907fa 0x12bc07183870932)))) (q (q (q (w 0x8e42d787950b6e 0xe7c07d80ff05d6 0x1ad413d81cd038a 0x1941b440e381fe) (w 0x14441018353050a 0x941d883fe8317 0x9601f81350256 0x52c27784bf0af5)) (q (w 0x5c071829e831f 0x16d431f85fa81c7 0x1e5417582390a1a 0x1ecc0124257892a) (w 0x95c005872d0b5e 0x3fc12f8261092a 0x38c13881030202 0x9615c8017053e))) (q (q (w 0x126408784b50f05 0x12bc0aa835d00f6 0x113c39f40e3858e 0x187410a825b0316) (w 0x111418c822d0a3a 0x13ac0e881d308e6 0xa243458765001a 0x97c00584c3058e)) (q (w 0x3fc25780e304c2 0x175c00b85c901f6 0x5c14f8025073e 0x1ad424a87b2804b) (w 0x9601285f481c7 0x62c2988001019d 0xd1401c85230a32 0xf601e85b88003))))) (q (q (q (q (w 0xf407dc6170b85 0xe40674101802e 0xca41fe87bc8317 0x11b43d984c9098e) (w 0x5f210ac61b0b5a 0x15e42158319045a 0xe422484730cc6 0xf2c26886e709d6)) (q (w 0xe7c10a85df096e 0x7442b585d70236 0x17242dd871503aa 0x40600b80e50202) (w 0x52a0bec0ab0371 0x5f408041b9896e 0x5f615c8101804a 0x5f42e482c70201))) (q (q (w 0x46c02a4101802e 0x16ca02ac0e50bb6 0x97c005872d038e 0x2ac13e872f04ee) (w 0x5f402a85c082fb 0x5c2e782bd004a 0xdfa012c1010bb6 0x1d5c24984c90de2)) (q (w 0xfec080c14f00ab 0x9410ac0ad02fb 0xe14066806a845b 0x88a035c6ef079e) (w 0x3360ea818f02f6 0xe6412bc74b0b99 0x9c61cc85ee84b7 0x12fc26080cd0505)))) (q (q (q (w 0xaec251867309de 0xaee20282bd019b 0x9400b825b04e2 0x9c616387a084b7) (w 0x17242ec822d0bbe 0x941cc801704b6 0x1034345817e84b7 0xaf411685f70dce)) (q (w 0x96c2e785db0bda 0x39408d80250732 0x38c2d54025802e 0x192c005422d802e) (w 0x8b407f809f015e 0x5cc1e685b90d66 0x8b600b85cb0b36 0x8b4079c2bd01e5))) (q (q (w 0xcb615e872c84b7 0x2bc19fc65b0015 0x38c1a3c0ff013e 0x8b419685970693) (w 0x38c12d432d84b6 0xbbc11c85b5068e 0xaf412d832d02e6 0x5d2116c025045a)) (q (w 0x5c11682c1057a 0x59c3d2422d804a 0xb0615e832e84b7 0x130414183430311) (w 0x19cc2778425097e 0x8b42ee418989da 0xc7c1a485c0845b 0x173c15e872d0b66)))))) (q (q (q (q (q (w 0xbba196c5db002e 0x17da0b7c23f02de 0x168c2f28137065a 0x332116c22d004a) (w 0xaec2d040cd880a 0x2cc080432d8b36 0x18642dc83bf0ba6 0x1734202831f084e)) (q (w 0xaf430b434382e6 0x130411184ee868f 0x101415e814b097e 0xcb41a181730bde) (w 0x5c1168399004a 0x8841e8844682e7 0x13bc0c480cb0506 0x5c425384a30ce6))) (q (q (w 0x17640b8c2c7080a 0x5c0b985c90b3a 0x5ce1168399004a 0x32c1418221031d) (w 0xaf4253867309de 0xdcc21e40cb8b9e 0x16cc080846d0392 0xc7c2e082bd0e5a)) (q (w 0xcc410c418f8bb6 0x67c27586ef05d6 0x102c0c785f7096e 0xc7c2e080b30196) (w 0x168c2f682bd02de 0xe640b985cf0bb6 0x9600b8025045a 0x16aa01ec0170079)))) (q (q (q (w 0x5c05580e30e5a 0x5c2cd82b9007a 0x3ea01ec01702ea 0x61a065c03d057a) (w 0x148c14282030912 0xeb2000c3450002 0x1084177823f03c6 0x7540e980010846)) (q (w 0x71c13d40018512 0x5be261814a81f7 0x620482bd0001 0x5be1c180e502de) (w 0x92424b86ed0509 0x5be0b7803c82e7 0x2ac071872d0b5d 0x1ad42d740e3857a))) (q (q (w 0x6e420081730e5a 0x38c2f484af057a 0x2ac01e802502de 0x96c2b140cb8196) (w 0x109421383670656 0xa0c0a78221077e 0x12d424284bf0982 0xaf4276867309de)) (q (w 0x53e248817281c7 0x39407184050001 0x1d2c2f14001807a 0x32c06080cb0002) (w 0x5c2e840018b4a 0x1c02000c0010582 0x177201ec35d01aa 0x2bc3b040018002))))) (q (q (q (q (w 0x32e04387348183 0x33e1a78353019d 0x3ca071c31f0b35 0x5c33280e304ce) (w 0x13b2071c0250002 0x1ebc1bd416f87b6 0xa4c2cd80ad02eb 0xd541a381878ba6)) (q (w 0x1bbc11b814a831f 0x63a0a5c4b7057a 0x5c000802501c6 0x10a4056810081c7) (w 0x133c1b0831f0b36 0x99c10a80f28203 0x3ce00080170202 0xa4c1a6840500d5))) (q (q (w 0x174c0c385cd0a7e 0x3cc1a3836101ca 0x4012801701c6 0xb74096817280d7) (w 0x19942cc80b3095e 0x182c25783d681c7 0x2cc23a837b0d3a 0x38a079c3550b72)) (q (w 0x5c07982bd065e 0x38e000802500d6 0x1714056835502e9 0x1bbc2fd40f38b32) (w 0x2cc1aa837b077e 0x1b9a079c2df01e6 0x3ca080c28507b6 0x38c000806b004a)))) (q (q (q (w 0x38c00b825681c7 0xaf406685be81e7 0x5f41978290819b 0x406680b3057a) (w 0x1ae07980e300d6 0x174c2e682b90f41 0xaec0a585f0819b 0x5c071806b019a)) (q (w 0xb1c125810080d7 0x552066c3550bbe 0x1b9c200803d029e 0x3342dd82c7015a) (w 0x176201ec5df0b92 0x2a42ef803d04e2 0x1ac2e48001004a 0x14bc0c5403d802e))) (q (q (w 0x440d985110ad6 0x92c170826b0d96 0xe0c2ce837b077e 0x92c072869306aa) (w 0x9416380170b92 0xf400b806b0b92 0x53c31840a98002 0x17241aa81890802)) (q (w 0xca426383bf002e 0x2cc1bd83e507ee 0x2a42dd82c706aa 0x1ac00b85c9004a) (w 0x5c42e440018002 0x176401e859d002e 0x1672000c06b0002 0x1ac01e800101ea))))))) (q (q (q (q (q (q (w 0x16421540018bea 0x15d200bc17b05de 0x17f2012c00b015e 0xccc2b940018002) (w 0x16612887b0807b 0x3ba035c1b7064d 0x12e4335405380a6 0x336224855a8153)) (q (w 0x10a071c0010b25 0x184c07140f389b2 0xa52071c5f50572 0x3741c740f58962) (w 0x244229410186ba 0x49e0938212825b 0x38e27382e501c5 0x101c23481fb0421))) (q (q (w 0x5fa094c12907d2 0x4f615f82ed027a 0x1a220a5c1630411 0xefc00a414f8966) (w 0x5c63a880ee82c7 0x13aa09ec13d09d9 0xf541e282b9019a 0x12dc37782bf033e)) (q (w 0x23407540cd8bf6 0x37c026417382d6 0x5d6128826a81bf 0x4020bec22b0351) (w 0x98c08441018966 0x1d61aa80748213 0x2a2084c4b10211 0x19cc14240a9846a)))) (q (q (q (w 0xa120bfc143027e 0x4e609c8769090e 0x11120c3c03301dd 0x3243384189863a) (w 0x4fc03480d08317 0x4f615c813c81a3 0x4fe05781cd04f1 0xb9a088c3310221)) (q (w 0x6c08640bb8176 0xd60588034831f 0xca20d4c0b10015 0xe04058800b0abe) (w 0x2a0dcc3570de2 0x2c41c040238046 0x5bc33841fb862a 0x20429a416f8986))) (q (q (w 0x158a101c3af0f0e 0x8261e1846108be 0x1bbc19883a70431 0x94c361419f833e) (w 0x8663178700842b 0x70600581c10b69 0x5662a7877502b1 0x9a2110c49d01c5)) (q (w 0x88e28a857f036a 0x264115c1bd04dd 0x33211bc223045b 0x12d409e423f893a) (w 0xfd420185b50eee 0x1274110841f0b4a 0x4741b4413d847e 0x19d41558489023e))))) (q (q (q (q (w 0x72410781ef0986 0x1cb4118840f0b6a 0x170c15c82eb05da 0x47611f813d063e) (w 0x1a9200ec33b0039 0xc34190413d82ba 0x10c1fa85a48443 0xae43aa82ed02ba)) (q (w 0x38c1b084cf01ca 0x7cc33a40e3893a 0x38c06641f384b2 0x118426b40cd893a) (w 0x2d407d40e387aa 0x3ee15985d0816b 0x5435a81c9024d 0xd842d280a90b6a))) (q (q (w 0x11740fa823104ba 0x135426983bf07aa 0xbc425e80e505a2 0x3940b184d48153) (w 0x49e0ae84bd06c2 0x2a607d82b70152 0x169211fc0cd0bf9 0x7d4303425785a2)) (q (w 0x1c1c05485c284b3 0x17da12dc5fb0153 0x17d2138c5a707e6 0x4a432e42918cd2) (w 0x2dc2da800b0382 0x16d423480b509c6 0x97425582f10472 0x5ca05ac25d0d32)))) (q (q (q (w 0x2341e4812501a2 0x67402183bf0b4a 0xd8417280e5016a 0x33434b86690152) (w 0xac415a82b30ba2 0x2a40bc82908153 0x170c15880cd0d2e 0x140c2b640a984b6)) (q (w 0x2a605485ee816b 0x1ad2068c3bf0085 0x30c2da81a1041a 0xbc409682390a7e) (w 0x2d412e85f502f2 0xbc410b8187019a 0x2d407d85f502f2 0x115419440b5819a))) (q (q (w 0x1b3c27c833d09be 0x1a5c25685030562 0x1d142d240c3819a 0x1692092c34f0a2e) (w 0x13ec20085f50c66 0x1a5c15880c3024a 0x3ec05a84ad019a 0x1c1c054825b0b86)) (q (w 0x1d1c17640a9847e 0x30e05482ec816b 0x17ec054812705d9 0x140c2b685a481f7) (w 0x462092c0cd01f6 0x145a093c0cd0d2e 0x3ec09380a90c26 0x2a60548125016a)))))) (q (q (q (q (q (w 0x17f4054816b0185 0x20411140a9819a 0xca205ac57f04d6 0x4ec3e540c386ae) (w 0x97414b828c819b 0x65c0c2800081f7 0x49626684988003 0x1bc2093c1c50015)) (q (w 0x4961bf80e1024a 0x49a094c4b90a81 0x8742754127814e 0x13b2096c2c9054e) (w 0x50e16582a90286 0xa0c15381d10229 0x67c175411584a6 0x12dc24e86e709d6))) (q (q (w 0x24439241738572 0x94c16287b8830f 0x676261854c832f 0x7da0d0c2c702dd) (w 0x19d427580650346 0x4416386710512 0x19c00141f7825a 0xaa42758451034a)) (q (w 0xe09680110cea 0x55a00cc0190215 0x7d42ae410b876e 0x962071c4b901c6) (w 0x2040ba412d80b2 0x55e0d9860e8103 0x3820bac44b0915 0x87c02840e18952)))) (q (q (q (w 0xbac0f381ed0276 0x135410484d280a3 0x7d63698720834b 0x5d2104c6850651) (w 0xcc4013812d06c6 0x4b630a824d09aa 0x1a41d4811f0221 0xa417684d309aa)) (q (w 0x94c25082850552 0x13aa014c4bd0566 0x44625b86e7033e 0x3aa079c4cf01e5) (w 0xb208fc0c502be 0x2bc13d402d82d2 0x67e032871e82eb 0x8aa0a9c53f02a5))) (q (q (w 0x2d609480b5011e 0xdea094c24d0559 0xa10ec3550732 0x1b1414540038986) (w 0x8c436080d7020a 0x7da111c29b05fe 0x6cc09641f78986 0x4b625e860f09a6)) (q (w 0x472115c06f0215 0x264096411d8152 0x324355412d84d6 0x5dc029423f8ac2) (w 0x5de24384d080a7 0x3ba12cc3370695 0x12dc05a41238246 0x56e0ad8390816b))))) (q (q (q (q (w 0x27212dc08b0c19 0x12cc23880db0736 0xa3636f826e813b 0x1abc01981f501d9) (w 0xa4625b862083eb 0x2a155c3550c61 0x2be05782ad8c82 0xad617881b700a1)) (q (w 0x182145c0d70515 0x86c1034061844a 0x12c41318498840f 0x3b40b486c88437) (w 0x97409f40f181e2 0x71c0ba413f8532 0x137c232860a82d3 0xa742a3417589c2))) (q (q (w 0x6606b8018838f 0x79206bc6990de1 0xa5c13c41e5843e 0x9c0f0422584ba) (w 0x7bc11741e18496 0x94c14182a703a2 0x4b6126812c83df 0x1bfa117c29d0181)) (q (w 0xc542b9843d077e 0x45616381148577 0x17d20c9c1930be9 0xfb42fa42bd8a0e) (w 0xb261ce85f48583 0x17d2165c3f50be9 0xfc42fa42dd87de 0xb861f985f485bf)))) (q (q (q (w 0x17d2176c3eb0be9 0x104c2fa42ef882a 0xcae20b85f4864f 0x17d2196c3970be9) (w 0xf7c2fa41998332 0xcce1f085f4865f 0x17d219bc3e30be9 0x10c42fa433b8822)) (q (w 0xd0e21985f4867b 0x10721a2c42f0be9 0x107c1d14347883e 0xd2e20f839e8693) (w 0x21a7c41f0a15 0x12940ce40018096 0x5fe252817e833b 0x50a09cc13b0271))) (q (q (w 0x12940b7413b8986 0x5be25281f68287 0x35a083c199020d 0x9f206bc35501c2) (w 0xeec24c40e180fa 0xecc1da43518772 0xd8e0d7860e86a7 0x6bc1bf84db0879)) (q (w 0x124c30a826900fa 0x93426384c90de2 0xca41fb837e86cb 0x13242638493003e) (w 0x49c1b285c286df 0x198424983f706fe 0x131c26486f106de 0x49c2bb843c824f)))))))) (q (q (q (q (q (q (q (w 0x49e26484c70de2 0xbaa1b2c49504e9 0x1cb42d782130462 0x71c34785d70572) (w 0x1a5c093836509ca 0x1984235843d0672 0x10043b6834485d7 0x3fc07e82b909da)) (q (w 0x3f624e80a90b26 0xa6407f81a10b91 0x162c09e80f28343 0x191c07e85d90342) (w 0xd9427281c705d6 0x127426284b50926 0xcd419c807d0616 0x49c330846b087a))) (q (q (w 0xce431e40f38d2e 0x3cc330846b087a 0x1a5c08e85e681e7 0x18409a40fd824e) (w 0x167434886bb0266 0x16b4135807d012e 0x93421e83390c36 0x16ec2eb846b0d1e)) (q (w 0x132426380fd0652 0x532030c12701e6 0x111418e824d01b2 0x8a40ff80370086) (w 0x1b0412282fd05f2 0x133c27282130422 0x49c26284c7091a 0xc4c19c868f00c2)))) (q (q (q (w 0x111209ec46b087a 0x414113834b0712 0xde01b8247021a 0x1aa42bc870f0d05) (w 0x4141a580bf0712 0x10c01b805f021a 0xbf417c82f50452 0x53c220809c806f)) (q (w 0x17c30d85b080bf 0xbfc15882e30946 0x744144405f8092 0x1a0c1c7831d088a) (w 0x17c14d810301f2 0xd1c134804300c6 0x1c142c1405f8092 0x195435380638b3e))) (q (q (w 0x12c23e805f0002 0x1114239819c8003 0x1a0c18e828903a2 0x1a341a3828f071e) (w 0x1a9c03181330306 0x7ba025c07d0ec6 0x1a0c163819d08e6 0xbdc0258185018e)) (q (w 0x67a025c49d05f6 0x19c416381f30e82 0x31c341813b02de 0x4025804301ca) (w 0x14241348011006e 0x124c24a84cf09ca 0x132426384b5091a 0x49c34b849d098a))))) (q (q (q (q (w 0xce419a868f00c2 0x4f4235843d0626 0xca430a824d00fa 0x3cc2e184c9098e) (w 0xde09385e68003 0x314393852b0441 0x190414285930192 0x94c16381e90c56)) (q (w 0x1ada021c49d035e 0x18ac2e8848d092a 0x40d781e903a2 0x8cc00086970086) (w 0x190431540438476 0x2bc2c9404b8b12 0x78c144804b0e62 0x1a5c00081c50066))) (q (q (w 0x1cdc2c940438086 0x6bc021862b0c82 0x7242da80370002 0xd8c00040378002) (w 0x1400481ce8003 0x6040e9871e8013 0x170a021c2890ce2 0x3f42ee80370002)) (q (w 0xde2aa855c8003 0x1bda025c25d0e31 0x12400c405f8116 0x12628e81a48033) (w 0x144a030c3330651 0x4a4153814100ce 0x440d9806b089a 0x18e34b863e8023)))) (q (q (q (w 0xb0a033c00109bd 0x190c012406b856e 0x782012c29d0c96 0xb0426e409d8566) (w 0x31602c8236815f 0x3ce24b826102b5 0x187207cc0270da9 0x1c9c03f80ef02be)) (q (w 0x194203fc1d301e2 0x2da078c1bb011e 0x2840d440b784c2 0x8f411a851881fb) (w 0x18616f80608207 0xefc16586c70b49 0x4642d2412789c2 0x49e09383cd0233))) (q (q (w 0x6d428a81030f01 0x54a081c60f00d6 0xefc065860f00d6 0x4742b485b50eee) (w 0x40a035c001024e 0x15a4035822d00b2 0x1660008127023a 0x16602c812d0bf5)) (q (w 0x582035c0c501c5 0x1bdc04a8121040e 0x8e439686b3036e 0x19bc07e87c8818b) (w 0x1642f381af0386 0x8e406282b481c7 0x3f60e187c2818b 0x192400586f10c4e)))))) (q (q (q (q (q (w 0x2b40fd861f0702 0x10f2081c2c905ba 0x2542be845d01c6 0x2c07e81b8812b) (w 0x13cc24c835906e2 0x25418883150c4e 0x169418f85fd095a 0x174406285b50206)) (q (w 0x179c07282c9013a 0x1ab42c9409580b2 0x52a071c095018b 0x1bdc10180e903ca) (w 0x8e40db82f10e5a 0x17f2074c0950b26 0x99409240fd82e6 0x143a081c0a506b2))) (q (q (w 0x98c084832d01ae 0x10d407485b481af 0x3f408180d70016 0x117404e85d10962) (w 0x179c07185a505ba 0x25413382a500b2 0x4204ac60305ca 0x135436c83310786)) (q (w 0x9ac307809509a6 0x184204ac4bd049a 0x93c128800f043e 0x1bdc0f681e702ce) (w 0x1acc0cd872d036e 0x1692007c2390a7e 0x3c3df8625010a 0x17ec02c85e70002)))) (q (q (q (w 0x43bb400f812a 0x2542fd800f0582 0x186c2da80590bce 0x21616a828a80b3) (w 0x41a04ac3510779 0xf94340409d8592 0x38e14c86be81af 0x5d2074c32d0a1d)) (q (w 0x99424c40fd8a12 0x183c00186148207 0x1262001c24d004e 0xb343c741078002) (w 0x48611881ea8213 0x1e62092c16f0c1d 0x22403f41278632 0xb1434582870ece))) (q (q (w 0x1fe07780ed04a6 0x183a044c4570889 0x19428a809b0346 0x33c1b383690026) (w 0xe428c852d0a62 0x138200bc0a9002e 0xccc31a40658596 0xcb41bd409b8e9a)) (q (w 0x144408440cf86aa 0x19e04d80668213 0x26e2dc81810b7d 0x1a41d581bd0a25) (w 0x7cc276876504d2 0x92c01386710552 0x131c3ad40698986 0x45626181148253))))) (q (q (q (q (w 0xc740ed80890359 0x10f437883150016 0xd541ac83570c56 0x188a044c25d091e) (w 0x15c0774133865a 0xc3a017c02f0646 0xd041a14037806e 0x4ee3a985b480af)) (q (w 0x4f619482df04e1 0x18fa0a0c1dd0099 0x70c2da414b8002 0x384397862a829b) (w 0x4f2070c08d0b4a 0x604284413d866e 0x4e40a4414f8ef2 0x1024167803902fe))) (q (q (w 0x4e616084e28073 0x1be03c806f06fd 0xa120a4c7770b69 0x4200bc283002e) (w 0x4a40304011879e 0x4a6169830080c3 0x1e5a081c1df0205 0x11c120415384be)) (q (w 0x52e0a585b4808f 0x1a2007c00f0b85 0x1642ee4069858e 0x179a0afc5c302b7) (w 0x6fc0aa40a38146 0x65a0aac34d06ba 0xe4420080bf00a6 0x39407981550716)))) (q (q (q (w 0x6c4023405384fe 0x1e3c14382170d92 0x6bc21e845d02ee 0xc2c30e877103d6) (w 0x14c18c83210976 0x1d8c0b2879d030e 0x2a425080e50796 0x11e2f380330952)) (q (w 0x334182861d0241 0xaba029c78f0562 0x91c39b87850402 0x13f4182847b0462) (w 0x1284029804f0cbe 0xaf417782530066 0x1b8a027c0a90bba 0xefc02b40538106))) (q (q (w 0x13c1868187064a 0x11c0c982bd05de 0x14c05485dd04ce 0x179c05185a50066) (w 0x1ca417084f2808f 0x177415e8253067a 0x13e2b084010152 0x5740278791032d)) (q (w 0x32437280ef0122 0x14c02385ef0742 0x128407284a90066 0x11e2f380a30b4a) (w 0x17f4027c7950bcd 0x1bbc2fe4057808e 0x8142694047808e 0x20e019877103d6))))))) (q (q (q (q (q (q (w 0x15c0c98163008d 0x177407280a30b4a 0x1692023c5e70152 0x192c13b820d008a) (w 0x97405485dd052e 0x11403e8730808b 0x16d2022c0a90bba 0x1142e840578eb2)) (q (w 0x41a022c5e7008e 0x11e00f800b00e2 0x11dc39884b1038a 0x2a42ee809184ba) (w 0x53c03084e08147 0x12bc2fe85ef0302 0x9da030c0010952 0x192c3158261008e))) (q (q (w 0x10f40fa840e808f 0x2f4010c00d0042 0x9d410682610b4a 0x384030804704fa) (w 0x2a42ee80e50c96 0x1142fd80a30ba2 0x8400540478bce 0x83424c85a500e2)) (q (w 0x86000807d04e6 0x1b94352831b0061 0x142403240318066 0x1e4430084ba80cb) (w 0xc404685a500ca 0x145428d85190ab2 0xcc02980a90bba 0x18a018c0a30ba2)))) (q (q (q (w 0xa24029c5b50ef6 0xb1401881d30da6 0x1dcc00680330d16 0x28c2e884a10152) (w 0xd6c2f7400d8002 0x10f41b4874d047e 0x1941a6836b0616 0x9cc0108499000e)) (q (w 0x11c072800d00fa 0x28c2e880610002 0x2a42ee80450bf6 0x53c26f40078bce) (w 0x2dc0a385ef0e9a 0x403080070c56 0x28c2e880a90bba 0x1e2f380450bf6))) (q (q (w 0x1742006c51700cd 0x4742fe40218e66 0x179c01285dd001a 0x82006c0070b26) (w 0x8635c85a50f6a 0x8e400680070b26 0x942ee40318b6a 0x1c2c98031008b)) (q (w 0x1904117833e8063 0x3040054047853a 0x1692030c6430cb6 0x1f4055834d0e86) (w 0x2c3b9825f0dc2 0x11b401840638382 0xacc34580168063 0x17740b482490f4e))))) (q (q (q (q (w 0xa642e884a1008e 0x27c35a401780c2 0xefc00b806304c2 0x426f84e30eda) (w 0x8200bc201008e 0x11400b85b50472 0x3400385930062 0xa42e840178bce)) (q (w 0xa601285928043 0x177412b87b50041 0x5c2fd85930052 0x16d2003c5e7000e) (w 0x72c2da4017848a 0x11610785b48063 0x7f2023c46f0b69 0x8040e740618402))) (q (q (w 0xfe01f85b480c7 0x16d2032c4670b69 0x7e42da40678486 0x28e10585b4813f) (w 0x16d201dc03b0b69 0x1b042da40ab8cba 0x30634385b4817b 0x16d2066c55f0b69)) (q (w 0x1ad42da40e18a6e 0x3ce38585b481df 0x2208ec2230b69 0x10d42da40098402) (w 0x53e3bf85b48243 0x5562b8840f0879 0x183a0b0c24b0ba1 0x180c25e86570022)))) (q (q (q (w 0x29c0774011849a 0x7c402440a784c2 0x5ec29c4049897a 0x97c24c416382ce) (w 0x5a62a8801082cf 0x16920b7c509015d 0x27c0d641778326 0xb742d2409f83b2)) (q (w 0x194407380f882f7 0x522073c1b303a6 0x2b42d240f98002 0x526069805c815b) (w 0x16920bfc4a90bf9 0x119422d40b98172 0x9c25285b8830b 0x61e11c85dc804f))) (q (q (w 0x4f20c9c49708e9 0x22c2de413d8236 0xb1c0a1408d811a 0xcec10c83bc8287) (w 0x92c0928614832f 0x31c00d86d0824b 0x2c414d8035021a 0x6540c980c6806b)) (q (w 0x1d340574035806a 0x4361f385a4815f 0x57a09ec13d0b49 0x13240254193800e) (w 0xfa42d2419586ae 0x17606a805c833b 0x40206ac17d08b5 0xd441a9807b06ea)))))) (q (q (q (q (q (w 0x1692080c0dd06aa 0x15c43d5417d8f46 0x4d609a85a4833f 0xd5c164832f06f5) (w 0x12638d80488343 0x64a0d1c2ef0bf9 0xf4c2de41a585ca 0xc9c2fe41a98b1a)) (q (w 0x69407081208363 0x5260508148836b 0x175a0dcc00d0b85 0x16c12c41bd834a) (w 0x21614d808480b7 0x1c420c2c4c70309 0x53404f41bf83be 0x2be00080ae813f))) (q (q (w 0x52202ac05506bd 0x9940804149800a 0x45625281148203 0x17f201cc4a50071) (w 0x12ac2fe41c1895a 0x71e26585fc8387 0x17f20e4c4cd0bf9 0x11ec2fe41cb85ae)) (q (w 0x74e20d85fc839f 0x17f20ecc4190bf9 0xb6c2fe41dd85b2 0x78e23c85fc83c3) (w 0x17f20f2c2bd0bf9 0x13f42fe41e98656 0x7b627c85fc83d7 0x17f20f7c4fb0bf9)))) (q (q (q (w 0x14042fe41f389ee 0x7e6273847c83eb 0x16920fec4e7069d 0xff42d241138226) (w 0x29605285a483ff 0x1692100c3fb0b49 0x6442d2418d831a 0xfe01f85a48323)) (q (w 0x169201dc03b0b49 0xcdc2d241838306 0x81617085a48407 0x1692103c2cb0b49) (w 0x4c42d2412f825e 0x4ae09585a48263 0x4d208bc11b022d 0x68c18e411b80b6))) (q (q (w 0x7ce0f181f3088a 0x18ec01580130e71 0x2b410e4013806e 0xde3ab86f08057) (w 0x4c2105c4f104d9 0x68c38041318076 0x7ba106c355065a 0x1320e0c1c10396)) (q (w 0x4ca026c1e103ba 0x5ea099c1a30386 0xddc33c416b82d6 0x70e05c82768347) (w 0x1420eec0010271 0x192c1564051863e 0x7863c4829b027e 0x7be0e581e5060d))))) (q (q (q (q (w 0x1112107c1c70de1 0x5fc0f181c701aa 0x176402c85be8423 0x85e172815e8427) (w 0x2a40de80bb0f35 0x97c130800b05ca 0x5e40b54219842e 0x5ae17280a9037a)) (q (w 0xcbc36d87a70ba5 0xc540da8155021a 0x984005821904ba 0x2a40de821704be) (w 0x5ac35940a985ca 0x302054c0a90432 0x40e0a681210206 0x4361b883150bc1))) (q (q (w 0x60c0c880bd0251 0x6c40e041298276 0x3de07b85288277 0x7ca0b5c3990285) (w 0x13820bcc17f038e 0xa6c09441b5840e 0x32409186e48253 0xa6c0e583028247)) (q (w 0x7b20f9c1e50332 0x7b60bf81c703c6 0x31c0f484950381 0x85e0bb8304840f) (w 0xec098822b0269 0xcc0b887708263 0xc240c8804c82e3 0x60c18141918602)))) (q (q (q (w 0x64400b80bd009a 0x39c07881088307 0x272073c49d0496 0x50204ec0a101a6) (w 0x170a078c0f50226 0x21c13640f5800e 0x754140408784a2 0x52402080748213)) (q (w 0x10614d839901b6 0x1fa03ac1230ddd 0x83418c80bf005e 0xb403f402f8266) (w 0x1dca016c0330192 0x1fe2b880ef0576 0x118400940db897a 0x180c02485510972))) (q (q (w 0x36c019816503e2 0x4e05c83610ba2 0x1e32024c4b700fd 0x5dc097810f096e) (w 0x1bc203fc17b0172 0x42c158806f03da 0x17bc1a182150362 0x174403f81e500b6)) (w 0x5dc0978135019e 0x4e009817b0172 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2072827),(1,69823149547564),(3,1736885),(4,98967120666669),(6,139102449475680),(7,12080390209),(8,4612122917072823091221),(9,64382421157446101812609049),(10,120960507445400),(11,106114751537196),(12,7969822202790015131801),(14,14228693133),(16,12214837313),(17,108312969625746),(18,12953493657),(19,100067638763639),(20,12953493528),(21,990910129816936476),(22,35666853845342068532289561),(23,4361245465327361894988732801687560),(24,11074052140),(26,7969952812678310469765),(27,1139531666635268293),(28,572010485164466207),(29,79724055724060),(30,8117526757569996161170),(31,77524495597596),(32,968391030826524825),(33,38386973688829249740488708),(34,1062946280492531756),(35,15906480172),(36,7859128208305207353388),(37,137453047832757),(38,106115691053182),(39,116556756394081),(40,314465786596472787677758103576),(41,139096677154860),(42,9335043410327137198228),(43,101167217917996),(44,532533),(46,65289927187888124550340740),(47,29140078272537),(48,128654538793005),(49,810738653508698157),(50,15906725932),(51,106114751782956),(52,4685909874126207950876),(53,68725181423661),(54,990909029164441747),(57,117658147291287),(58,38388006850626309782183944),(64,3556974611),(65,563017026650816537),(66,869295344537821337),(67,46732801245203),(68,1062966624209264821),(70,954862078995406869),(72,139101174423733),(74,75566940523918666772398258),(77,7896026217644439642164),(78,64382421166454402459000928),(79,824256600089059372),(81,94019318292524),(82,117107988783132),(83,117110136266796),(84,12013019161),(85,99516742271020),(86,117108257234972),(87,1153060607459237984),(90,4686035998005518508057),(91,1126035161202729107),(92,117110136283164),(93,117110136389781),(94,106114751643692),(96,11074158636),(97,128657156366540),(98,10200981533),(99,869295345343078544),(101,50583239565331),(102,117111747010604),(103,990910129816895584),(104,954851092134330461),(106,9224444023324234137767),(107,1139531116745236676),(111,968374536876777616),(112,15906586668),(113,959367338092019865),(115,4685720721840467492880),(116,990910129817288800),(120,470472529852430904402491080732),(121,8670771446647633502252),(122,1736756),(123,977387234293719193),(124,16980344876),(125,9076667383459068944550),(126,1139548158973976672),(128,74357018548595010122997907),(129,75566940586965210848600108),(131,139104731414706),(132,34088551833622),(134,9224480043873439621303),(136,572025880072142897),(137,87421577486364),(138,801730904565211191),(139,86871821664285),(140,140754468945948),(141,990906827725242396),(142,58337681383400570317078572),(143,247715023881969684),(144,129756667355180),(146,69822679785516),(147,13355221017),(148,9445602261082954891292),(149,720660612707876892),(150,8389304373),(151,990879889287708700),(152,8228238736763142897692),(154,990879888884989980),(155,69827377668125),(156,1139548160517644384),(157,77380476813767555505176672),(158,1053963817161850908),(159,100617461899397),(161,972895731105914935),(162,139103993102500),(163,1126035161471164563),(165,17181941804),(166,11074297900),(167,1139507473754980396),(168,53330676391965),(169,12148039828),(170,139101375733804),(171,434211),(172,2576168112700570597398611401211934),(173,1572917),(175,1573044),(176,12214247475),(177,29318849445604010991304737),(179,1126035160867184803),(180,563003283292258325),(181,7933059333874726723639),(183,9335178530960543588448),(184,74355948493304294633898009),(185,8523849793),(186,140754468946133),(187,106113677393948),(188,1153050708364214368),(189,121510329843740),(190,959372835784400924),(191,2023550),(192,69825498636343),(193,9445602261630898765852),(194,139104194748586),(195,12885303341),(196,135255903879334),(197,69824827285529),(198,106113677860892),(199,65289263105105319632732293),(201,1736896),(202,1139531116543664309),(203,5071147160726861759037939098255456),(204,106113677860960),(205,3557179437),(206,139103053766684),(207,824258247879983148),(208,986405426651365472),(209,121509726691477),(210,1736769),(212,64079709952057751045308445),(216,122610244370528),(218,1153060609605763100),(220,139102448779316),(222,14228652116),(223,8117540287061851127940),(224,9445858987704877244542),(225,959367887847833628),(227,16846250110),(228,16846119038),(229,106115691372670),(231,16040452222),(233,122609976205438),(235,1992455546986249207812),(236,122610245099646),(238,139104060350560),(239,117112149655684),(240,9298028308493279133741),(241,16040943742),(242,141300197212256),(244,122606217838688),(245,1153052361390276734),(246,140753260494974),(247,58337460022480482365063264),(249,869295343665135712),(250,9224480053219892379774),(251,38387748452091342000267285),(252,131407344418943),(253,990910679572750469),(254,141304156643425),(255,139103053651996),(256,139103053717532),(257,121510732496924),(258,121509792972828),(259,633883637537135594046783209568),(260,9335106460721517985940),(261,382843355278901268),(263,1130523367533224062),(264,1062978717964746878),(265,117660630548566),(267,9445602264932789518364),(269,137453047832739),(274,869295345544495252),(298,4990007617582793082266799927664660),(301,30240126771225),(326,129755525849108),(328,15905841277),(329,69827377766429),(341,137453383622834),(351,8523358255),(352,139103053717600),(356,119311307055200),(358,1765480877145907216),(360,8389304349),(361,106115691372688),(371,959366237305086084),(372,292764215570309145),(374,121510330736736),(377,77682560577619534917451926),(406,119311441764448),(407,121510733455456),(414,9445732885817342558304),(417,9445732885816805687392),(420,119311374155873),(421,119311374647393),(433,1351733),(454,999917878962077846),(480,864790645264547988),(483,8389353501),(486,53332018634781),(489,563003283292266521),(519,16980484140),(545,74357756449884256280567958),(570,972894631594500229),(604,8389484589),(644,141304224292960),(647,990910679707459780),(655,104465886896278),(669,65289853517990025115377714),(670,1810557),(676,2080579604),(679,216061149134924),(680,8389402715),(681,1139532766214004890),(692,141304223744096),(696,12148056108),(697,990909029164671124),(700,130856313733286),(769,1024108),(773,139103926198485),(774,3691421716),(775,434212),(781,434221),(783,990910679572750483),(787,12282388612),(788,68725986992148),(789,12148056210),(790,572010485164728352),(797,3911115109377417396240),(808,30240126828564),(822,9261319487176062246965),(828,116561924366485),(829,25692736069540179337207812),(842,1220661),(847,382835108740366361),(849,5704687645),(850,2147688468),(854,3557007385),(855,15944596488209),(856,53332018438169),(869,3691421732),(876,68727664812061),(877,8389402653),(887,8523849820),(888,128657491927237),(890,68725651185709),(892,3691421741),(896,999917878962176150),(897,46732935602205),(899,5704687641),(900,8389402709),(905,68725181423645),(907,1941629),(909,53330877489160),(923,3221520409),(932,74355727132377060191969288),(934,16980484314),(942,53330676391961),(945,119311239938145),(951,141300130111585),(952,2550431769),(956,141304224292990),(970,69827377766485),(973,990909028023566469),(975,414377900465627161),(982,436878302859436040),(983,14832099453),(987,959372835650158745),(992,77682560577619534917410966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2369138,get4 s2369138 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2369138 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x12405d825f0229 0xcc03a40498ae2 0x1bbc1df80cf0bde 0x18ec064810880b7) (w 0x1abc08f82cd02b2 0xf642a7805b00fa 0x12437784b9078e 0x174436d849d096e)) (q (w 0xb401785ee8093 0x1242e884a10066 0x170c00986db05ca 0xb60e780608027) (w 0xbe2b880b90781 0xba024c75d0bb9 0x842ee402f81ca 0x252009c0130043))) (q (q (w 0x7240d8832f06ae 0x4e00985fa80b7 0x6042df835502d5 0x1be29e837a80c3) (w 0x1d60e481c70651 0x1bc4108844102f1 0xe6402e407f887a 0x170c009802880bb)) (q (w 0xa60b985dc8027 0x1bc2009c0130041 0x17ea010c43d0422 0x99407840138026) (w 0xec169851f0016 0x4bc09a8073007e 0x4ea01dc0cf02ee 0x4a201fc1e50392)))) (q (q (q (w 0x1ce25e81fd0db2 0x27c07981f90889 0xac4088409583b6 0xcc0e8874901f6) (w 0xa5c02b84b10106 0x164c24e84b704ba 0x4c2e1825d0f6e 0x8940d7817080af)) (q (w 0x2fc0b680eb00fa 0x164c14b825d051e 0xbb4036862a8193 0x1bc405d8329044a) (w 0x3240f2803f03da 0xa5c12e828f02fa 0x12c40e580fb03b6 0x4fc069800a807f))) (q (q (w 0x3ec14781db007e 0xa5c25880570396 0x17ec00985c304ba 0xca4023843c807f) (w 0x22424c40478de2 0x16c0238065038e 0x12c42b8802f0db6 0x83c1bf402f84ba)) (q (w 0x97413d40578096 0x71c176832880cb 0x7340ef804b00ae 0xbc024805b00ca) (w 0x164c05d825d0962 0xd5c025402f8052 0x3cc02340578392 0x3a40168188808f))))) (q (q (q (q (w 0x12c419486f105da 0x76c0e281ad00ae 0xaac0c4402d84ba 0x12401681c703c6) (w 0x7140ed80470962 0xbc2c9825d00ae 0x17ec12e80e30052 0x4e00985c3007e)) (q (w 0x164c019871b01cd 0x96c2c940298ba2 0x4942e8402d8ba2 0x5840cd402f8026) (w 0xbe009802f007f 0x4c01681690c19 0xa840c140478ba2 0x56c133802d03ca))) (q (q (w 0xb6009802f008e 0x174401686f90025 0xddc055402d899e 0x405384e30016) (w 0x12bc12a4047881e 0x804045816d0bde 0x164c1df837306e2 0x11c2e1818101f2)) (q (w 0x10f42e8840f0242 0x103c0008139081e 0xcc3d682008093 0x161a02bc5c301f2) (w 0x15c2c4805b8d96 0x4e40248571035e 0x170a024c40f0002 0xbc024803f807e)))) (q (q (q (w 0x1e6c0a2860a80af 0x59c00580bb062a 0x12bc1aa82ab016e 0x17440c080010bde) (w 0x170a02bc02f00ae 0x7c2b9820100be 0x240d380630046 0xaac36585be8013)) (q (w 0x6040d780010012 0x1242e881af00b6 0x2a004c02f00ae 0x71400084af016e) (w 0x17440c085ef039a 0x2601780570012 0x7e1ab832d032d 0x8e00080fd0425))) (q (q (w 0x4074801f006d 0x62c011401f8582 0x7e2c9801f0ba2 0x9e2011c00101f9) (w 0x61c05482e90172 0x1242c982a30bba 0xbc004801f0046 0xb9c02a40498ba2)) (q (w 0x1240e281cd03be 0xbc00482c1003e 0x7e01685fa8013 0x103c090804702a9) (w 0x3e0078052805b 0x3a023c7790295 0x1de40ba400f805a 0x2a40e140498002)))))) (q (q (q (q (q (w 0x170c2ee82a302a2 0x174437c800f0092 0x5d2007c593001e 0x7c000800f0ad2) (w 0x2f402240098012 0x1ec194811308b2 0xd5405280dd0202 0x15e2007c43d0622)) (q (w 0x76c07981f9024e 0xc2c007800b013e 0xaac1e984b1087a 0x4c1b181210c4e) (w 0x254005400f8012 0x189c00fc3630962 0xd64052806e808b 0x3c1a4831d008a))) (q (q (w 0x4c1e980090242 0x17ea007c5fb0e2e 0x1774009800f016a 0x3e2c9801300b2) (w 0x1ab40bd86950075 0x16400780090bba 0x23c0eb400f8026 0x55c39b826f0466)) (q (w 0x9fc0408083036e 0x2400785fb096e 0x41a007c5930026 0x12c40ef800b04ca) (w 0x86a01dc40f0242 0x76c0a680f30186 0x401d80cd04c6 0x11604885c28077)))) (q (q (q (w 0x12e00080890095 0x114025875d0b75 0x14e00485930076 0x11942e181950651) (w 0x24007805308d6 0x41c05485ba80a7 0x1561948357032a 0x77423584650046)) (q (w 0x3c258859300a6 0x3c01d861b0012 0x3cc194400f8012 0x334011c1db029a) (w 0x19b201dc35703be 0xec24c81c70392 0x17ec09084b10c4e 0x117430185fa80a7))) (q (q (w 0x4c004800f00a6 0x15e30d801280a7 0x12c2e1405380a6 0x15202dc00900a6) (w 0x12402d846b08ca 0x3c02985930962 0x1242ee40098012 0x3c029800900b2)) (q (w 0x1cc04e801e8013 0x484009829b0c4e 0xbc0048041063a 0x17ec009861b0522) (w 0x7e059819e801f 0x3c004802f02be 0x79c0b180508083 0x66c178824f057e))))) (q (q (q (q (w 0x4c2ee81b70472 0xbc13f800f0082 0x42007c00901ca 0x1544126826b0db6) (w 0x183c0d7807e805f 0x134c03e845d0342 0x93400484bd04d6 0x3c0af802f03ca)) (q (w 0xbe2fd801304ce 0x3dc36d80ad0239 0xea020c1cb0012 0x93425e853b092e) (w 0x4c0048041006a 0x15c2fd802f001e 0xbc007800903e6 0xbc004801f02be))) (q (q (w 0x1842dc400f80ae 0x103c000816f0012 0x1742009c02d008e 0x934307826b03ee) (w 0x4c0168047004e 0xb40af4013801e 0x10f2009c00f0026 0x407c810d0206)) (q (w 0x3c20780130962 0x66c0a185b88027 0xd541558249004a 0x4c00080090732) (w 0x186c04d401f801e 0x4c004801f004a 0x2bc21c80d6803f 0x7c164850902de)))) (q (q (q (w 0x7e00780010012 0x7e00f8049001d 0x3c000876f02e9 0x36408b4025803e) (w 0x7c0af4027871e 0x2cc0a981be805b 0xb0416481fb005a 0x960078009004a)) (q (w 0xac30f80270aa5 0xd541cc83e503b2 0xae01b850e804f 0xa7c00580a100b9) (w 0x11940f1845b0356 0x7c01583f70652 0xd5423a80010556 0x940bf80270732))) (q (q (w 0x2a00fc009001e 0x11d400f80b702ce 0x4004839906aa 0x7e012817f001e) (w 0x842013c0b10f35 0x59c01e402b88ca 0xd5c1f28147020e 0xbe00480b30002)) (q (w 0xd64315846b0041 0x1bc4059837f0412 0x24015817f005e 0xb418e802b0c16) (w 0x7e012800f003e 0x41c13280270015 0x241ab83e50436 0x170a004c4b10002))))))) (q (q (q (q (q (q (w 0x4e00980218c36 0x3c004874d0095 0x161a004c01f0026 0x172a007c5bd0d62) (w 0x2407a4013824a 0x17ec004804e803f 0x9e00485e6804b 0x164a015c0d90209)) (q (w 0xa2016c1af0d3e 0x10f2014c3bf0196 0x138c014830b005a 0x9c00085c30496) (w 0x2f2014c5d1004a 0x6c17c82fd0056 0xce418b81a3029e 0x138c004843d003a))) (q (q (w 0x10a00dc00109be 0x61200ec6510132 0xe400e402b8146 0x6c1df81af0196) (w 0x1a200ec0e501f2 0x9c2e1801d079a 0xa42e881810bde 0x186c207401d804a)) (q (w 0x1c012801d0b86 0x7600481930012 0x17ec012c709004d 0x1de400081188053) (w 0x11c37c85c2805b 0xb2017c01d0052 0xbc2e585b9079a 0x7600e80090052)))) (q (q (q (w 0x74003c009000d 0xa63588594803b 0x74016c0090325 0x170c0048012803b) (w 0xbe09285c28027 0x4c017812d0ba5 0x1be42e540138b86 0xbc03585fa805f)) (q (w 0x242e18013005f 0x78c06a81788027 0x81407080750652 0x13410b40358406) (w 0x7940f48131017a 0x3fc08d403782ee 0xd401b833d0686 0x5dc0f281830542))) (q (q (w 0xdc19e4035803a 0x4f201cc17703ca 0x1ac2f3403b8a7a 0x240178034807b) (w 0x4e016801f0026 0x7e00482d10b79 0xd6009802f8b8a 0x10600487130bcd)) (q (w 0x17a2021c12d004d 0x10c2e980090e06 0x4e0038013006a 0x2400ac7af0029) (w 0x10e284814a806b 0x6d2024c0090326 0x122000c5090002 0x3400e8013007e))))) (q (q (q (q (w 0x3600e80090026 0x16f4126801104d5 0x6a42f440118bd2 0x17a42a880108027) (w 0x763ca85fa8023 0x4600e80090021 0x4400982930051 0x542e240118012)) (q (w 0x1e7a009c1770012 0x3b400ac67b01a2 0x1a7c0dd81b30a92 0x164c049824d0066) (w 0x5dc00980350bd2 0x44004800d04fe 0x16ec38385928023 0x240d28011037a))) (q (q (w 0x4e09b80268023 0x4400980c50b89 0x124c22182948023 0x7040f580df092a) (w 0x5c01c80370742 0x12c4004821700ce 0xf40f2800d0396 0x940f281ed0076)) (q (w 0x440e580090b86 0x10400f4011801a 0x6cc00a40118022 0x9fc126826d0376) (w 0x15242f485950126 0x1a940ae803301da 0x171400485e90126 0x64c008800d0b2a)))) (q (q (q (w 0x1f408e40118012 0x934001826b0562 0x17ec004803d031a 0xe008800d0b86) (w 0xd2c0e9843f03e9 0x31c0428019092a 0x2417f8017017a 0x72c0c6829b0962)) (q (w 0x1c242e24015801a 0x1bd200cc0090b7a 0x78400ec5e70796 0xc0048019002a) (w 0xc0a00ac011001a 0xc0e5801503ca 0x34008829b031a 0x16f409b85c48007))) (q (q (w 0x1a8c2f440158012 0xc00480150026 0x5c10380bc8027 0x18a40f2819903de) (w 0xa6c00485e7012e 0x5400e81f2802b 0x4c2fd802f0012 0xb4008800d0006)) (q (w 0x24c1b64003800e 0xca40a2830b0b86 0x2e2f3800b0062 0x1f04095843f0055) (w 0x1dc03c807105e6 0xca418b8107028a 0x12c4004800504ca 0x3e40ff819d0296)))))) (q (q (q (w 0x2c1318022800b 0xefc0ce81ff000a 0x2e2c9800901f2 0x1dc4127823303ad) (w 0x6dc043869f0e6e 0x44186820a8023 0x179c0228093036e 0x2c004859304fe)) (q (w 0x16f2005c003001a 0x1104179401180be 0x17bc380838d092e 0x2fc213862d0802) (w 0x5b43b183bf01d6 0x11c021814b01f2 0x3400484b10b26 0xf3400740138006))) (q (q (w 0x3c02f81b8801f 0x23400980090022 0xc2c980090016 0x19e40c7400b805a) (w 0x6c21e834b062e 0x103c006829b0012 0x3e400281ff0182 0x2c001818d0002)) (q (w 0xa32000c021001a 0x9c04b836d0616 0x103c07c83bf0b86 0xb400180010042) (w 0xe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h29 h30 h44 h56 h58 h64 h84 h93 h94 h100 h116 h120 h122 h124 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u36 := (R (R (R Z4110 u56 56) u100 100) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u60 := (R (R (R Z4162 u56 56) u120 120) u124 124)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2369138 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1076,Z2382,(R u1 Z5 1)⟩,⟨Z443,(R (R Z1362 u28 28) u155 155),(R u57 Z2921 57),Z443⟩,⟨Z591,(R Z1654 u94 94),Z3263,Z591⟩,⟨Z782,(R Z2169 u122 122),Z3868,Z782⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1148 7),Z2437,(R u65 Z70 65)⟩,⟨Z470,(R (R Z1444 u84 84) u124 124),(R u60 (R u57 Z3003 57) 60),Z470⟩,⟨Z663,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3382,Z663⟩,⟨Z811,(R (R Z2273 u100 100) u124 124),Z3972,Z811⟩⟩,⟨⟨Z291,(R Z1206 u56 56),(R u116 (R u115 Z2630 115) 116),Z291⟩,⟨Z496,Z1563,(R u57 Z3117 57),Z496⟩,⟨(R u7 Z719 7),Z2011,Z3475,(R u7 Z719 7)⟩,⟨Z895,Z2330,Z4027,Z895⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z1271 121),Z2773,(R u71 Z368 71)⟩,⟨(R Z540 u67 67),(R Z1603 u93 93),(R (R Z3207 u94 94) u122 122),(R Z540 u67 67)⟩,⟨Z761,Z2117,Z3668,Z761⟩,⟨(R u20 Z971 20),Z2358,Z4078,(R u20 Z971 20)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1098 u30 30) u150 150),Z2392,(R u65 Z31 65)⟩,⟨Z451,(R (R Z1366 u28 28) u155 155),(R u57 Z2928 57),Z451⟩,⟨Z596,(R Z1658 u94 94),Z3306,Z596⟩,⟨Z794,Z2205,Z3943,Z794⟩⟩,⟨⟨(R u20 Z155 20),(R u71 Z1165 71),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u20 Z155 20)⟩,⟨Z477,(R (R (R u29 Z1470 29) u30 30) u157 157),(R u121 (R u115 Z3036 115) 121),Z477⟩,⟨Z696,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3388,Z696⟩,⟨(R u65 Z849 65),(R u37 Z2285 37),Z3979,(R u65 Z849 65)⟩⟩,⟨⟨(R u71 Z320 71),Z1235,(R u37 Z2703 37),(R u71 Z320 71)⟩,⟨Z503,(R u29 Z1568 29),(R u121 Z3137 121),Z503⟩,⟨(R Z728 u143 143),Z2052,Z3505,(R Z728 u143 143)⟩,⟨(R u114 Z908 114),Z2340,Z4035,(R u114 Z908 114)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2788,(R u1 Z398 1)⟩,⟨Z557,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z3232 u64 64) u191 191),Z557⟩,⟨Z769,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3742,Z769⟩,⟨(R (R (R (R u20 Z994 20) u28 28) u52 52) u148 148),Z2365,Z4138,(R (R (R (R u20 Z994 20) u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1127 u94 94),Z2409,(R u1 Z43 1)⟩,⟨Z455,Z1391,(R u121 Z2938 121),Z455⟩,⟨(R Z621 u5 5),(R u114 Z1755 114),Z3319,(R Z621 u5 5)⟩,⟨Z798,Z2220,Z3953,Z798⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1182,Z2484,(R u36 (R u20 Z160 20) 36)⟩,⟨Z481,Z1553,(R u121 (R u115 Z3040 115) 121),Z481⟩,⟨(R Z702 u94 94),(R u37 Z1913 37),Z3425,(R Z702 u94 94)⟩,⟨(R u20 Z865 20),(R u101 Z2311 101),Z4009,(R u20 Z865 20)⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1245 57),(R u37 Z2716 37),(R u7 Z339 7)⟩,⟨(R Z519 u3 3),Z1578,(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z519 u3 3)⟩,⟨(R u71 Z740 71),(R u57 Z2070 57),Z3611,(R u71 Z740 71)⟩,⟨Z917,Z2344,(R (R Z4046 u56 56) u120 120),Z917⟩⟩,⟨⟨(R u65 Z422 65),Z1316,Z2799,(R u65 Z422 65)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z3236 u64 64) u191 191),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z773,Z2148,Z3754,Z773⟩,⟨(R u29 Z1025 29),Z2369,Z4145,(R u29 Z1025 29)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1139 7),Z2420,(R u65 Z63 65)⟩,⟨Z460,Z1423,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z460⟩,⟨(R (R Z651 u69 69) u93 93),Z1765,Z3325,(R (R Z651 u69 69) u93 93)⟩,⟨Z803,Z2253,Z3962,Z803⟩⟩,⟨⟨(R Z269 u5 5),(R u20 Z1193 20),(R u116 (R u114 Z2579 114) 116),(R Z269 u5 5)⟩,⟨Z485,(R u29 Z1557 29),(R u57 Z3110 57),Z485⟩,⟨(R u7 Z710 7),(R u101 Z1936 101),Z3446,(R u7 Z710 7)⟩,⟨(R u20 Z876 20),(R u101 Z2320 101),Z4017,(R u20 Z876 20)⟩⟩,⟨⟨(R u7 Z344 7),(R u57 (R u29 Z1253 29) 57),(R u101 Z2746 101),(R u7 Z344 7)⟩,⟨Z526,Z1588,Z3187,Z526⟩,⟨(R u71 Z748 71),(R u121 Z2100 121),Z3651,(R u71 Z748 71)⟩,⟨Z954,Z2349,Z4071,Z954⟩⟩,⟨⟨(R u65 Z431 65),(R Z1338 u122 122),(R u115 Z2843 115),(R u65 Z431 65)⟩,⟨Z580,Z1650,Z3259,Z580⟩,⟨Z777,(R Z2164 u122 122),Z3823,Z777⟩,⟨Z1050,Z2373,Z4152,Z1050⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1083,Z2385,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z444,(R (R Z1363 u28 28) u155 155),(R u57 Z2922 57),Z444⟩,⟨Z592,(R Z1655 u94 94),Z3293,Z592⟩,⟨Z787,Z2170,Z3939,Z787⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1149 7),Z2439,(R u65 Z71 65)⟩,⟨Z472,(R (R Z1445 u84 84) u124 124),(R u57 Z3011 57),Z472⟩,⟨Z665,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3384,Z665⟩,⟨(R u1 Z814 1),(R (R Z2274 u100 100) u124 124),Z3973,(R u1 Z814 1)⟩⟩,⟨⟨Z293,Z1210,(R u115 Z2639 115),Z293⟩,⟨Z497,(R u29 Z1564 29),(R u57 (R u29 Z3118 29) 57),Z497⟩,⟨(R u7 Z720 7),(R u36 Z2022 36),Z3488,(R u7 Z720 7)⟩,⟨(R u114 Z897 114),Z2332,(R (R Z4030 u56 56) u120 120),(R u114 Z897 114)⟩⟩,⟨⟨Z386,(R u121 Z1276 121),(R (R Z2776 u50 50) u56 56),Z386⟩,⟨(R Z541 u67 67),(R Z1605 u93 93),(R (R Z3209 u94 94) u122 122),(R Z541 u67 67)⟩,⟨Z764,Z2124,Z3670,Z764⟩,⟨(R u20 Z976 20),Z2359,Z4132,(R u20 Z976 20)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1108,Z2394,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z452,Z1388,(R (R (R u57 Z2929 57) u58 58) u185 185),Z452⟩,⟨Z597,Z1712,(R (R Z3311 u120 120) u124 124),Z597⟩,⟨Z795,Z2217,Z3945,Z795⟩⟩,⟨⟨(R u36 Z156 36),(R u71 Z1167 71),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u36 Z156 36)⟩,⟨Z478,(R (R (R u29 Z1471 29) u30 30) u157 157),(R u121 Z3037 121),Z478⟩,⟨(R Z699 u94 94),(R u37 Z1906 37),Z3390,(R Z699 u94 94)⟩,⟨(R u65 Z854 65),(R u37 Z2291 37),Z4000,(R u65 Z854 65)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1239 57),(R u37 Z2706 37),(R u71 Z321 71)⟩,⟨Z512,(R u29 Z1569 29),(R u121 Z3142 121),Z512⟩,⟨(R u71 Z733 71),(R (R (R Z2060 u100 100) u103 103) u120 120),Z3524,(R u71 Z733 71)⟩,⟨(R u114 Z909 114),Z2341,Z4041,(R u114 Z909 114)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u114 Z2796 114),(R u1 Z401 1)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z3233 u64 64) u191 191),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z770,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3743,Z770⟩,⟨(R (R (R (R u20 Z995 20) u28 28) u52 52) u148 148),Z2366,Z4139,(R (R (R (R u20 Z995 20) u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1128 u94 94),Z2411,(R u1 Z44 1)⟩,⟨Z456,Z1392,(R u121 Z2940 121),Z456⟩,⟨Z626,(R u114 Z1757 114),Z3321,Z626⟩,⟨Z800,Z2221,(R (R Z3956 u56 56) u120 120),Z800⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u20 Z1183 20),Z2485,(R u36 (R u20 Z161 20) 36)⟩,⟨Z482,(R u29 Z1554 29),(R u121 Z3041 121),Z482⟩,⟨(R Z703 u94 94),(R u37 Z1915 37),Z3427,(R Z703 u94 94)⟩,⟨(R u20 Z866 20),(R u101 Z2313 101),Z4010,(R u20 Z866 20)⟩⟩,⟨⟨(R u7 Z341 7),(R u57 (R u29 Z1248 29) 57),(R u37 Z2719 37),(R u7 Z341 7)⟩,⟨Z522,Z1584,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z522⟩,⟨(R u71 Z742 71),(R u57 Z2074 57),Z3613,(R u71 Z742 71)⟩,⟨(R u20 Z919 20),Z2345,Z4048,(R u20 Z919 20)⟩⟩,⟨⟨(R u65 Z424 65),Z1317,Z2806,(R u65 Z424 65)⟩,⟨Z575,Z1639,Z3240,Z575⟩,⟨Z774,Z2154,Z3756,Z774⟩,⟨(R u29 Z1028 29),Z2370,Z4146,(R u29 Z1028 29)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1143 7),Z2427,(R u65 Z65 65)⟩,⟨Z461,Z1426,Z2999,Z461⟩,⟨Z652,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),Z3327,Z652⟩,⟨Z804,Z2256,Z3963,Z804⟩⟩,⟨⟨Z287,(R u20 Z1194 20),(R u114 Z2586 114),Z287⟩,⟨Z486,Z1559,(R u57 Z3111 57),Z486⟩,⟨(R u7 Z713 7),(R u101 Z1938 101),Z3449,(R u7 Z713 7)⟩,⟨(R u20 Z878 20),(R u101 Z2322 101),Z4019,(R u20 Z878 20)⟩⟩,⟨⟨(R u71 Z364 71),(R u57 (R u29 Z1254 29) 57),(R Z2748 u113 113),(R u71 Z364 71)⟩,⟨Z529,Z1589,Z3192,Z529⟩,⟨(R u71 Z749 71),(R u121 Z2102 121),Z3663,(R u71 Z749 71)⟩,⟨(R u115 Z958 115),Z2353,Z4072,(R u115 Z958 115)⟩⟩,⟨⟨Z436,(R (R Z1339 u94 94) u122 122),(R u115 Z2850 115),Z436⟩,⟨Z582,Z1651,Z3260,Z582⟩,⟨Z778,(R Z2166 u122 122),Z3824,Z778⟩,⟨Z1056,Z2374,(R (R Z4163 u56 56) u120 120),Z1056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1089,Z2388,(R u65 Z21 65)⟩,⟨Z446,(R (R Z1364 u28 28) u155 155),(R u57 Z2924 57),Z446⟩,⟨Z593,(R Z1656 u94 94),Z3294,Z593⟩,⟨Z790,(R (R Z2193 u44 44) u171 171),Z3941,Z790⟩⟩,⟨⟨Z87,(R u71 Z1158 71),(R (R (R Z2456 u44 44) u64 64) u176 176),Z87⟩,⟨Z473,(R (R Z1446 u84 84) u124 124),(R u57 Z3012 57),Z473⟩,⟨(R (R Z675 u30 30) u142 142),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3385,(R (R Z675 u30 30) u142 142)⟩,⟨(R u1 Z817 1),(R (R Z2275 u100 100) u124 124),(R (R Z3976 u56 56) u120 120),(R u1 Z817 1)⟩⟩,⟨⟨(R u7 Z305 7),Z1222,(R u115 (R Z2646 u113 113) 115),(R u7 Z305 7)⟩,⟨Z499,(R u29 Z1565 29),(R u121 Z3132 121),Z499⟩,⟨(R u7 Z722 7),(R u36 Z2029 36),Z3498,(R u7 Z722 7)⟩,⟨(R u114 Z899 114),Z2335,Z4032,(R u114 Z899 114)⟩⟩,⟨⟨(R u1 Z389 1),(R u121 Z1277 121),(R u114 Z2784 114),(R u1 Z389 1)⟩,⟨Z546,Z1606,(R (R Z3210 u94 94) u122 122),Z546⟩,⟨Z765,Z2135,Z3689,Z765⟩,⟨(R (R (R u20 Z991 20) u28 28) u148 148),Z2361,Z4133,(R (R (R u20 Z991 20) u28 28) u148 148)⟩⟩⟩,⟨⟨⟨Z35,Z1121,Z2401,Z35⟩,⟨Z453,Z1389,(R u121 Z2935 121),Z453⟩,⟨Z598,(R u36 Z1727 36),(R (R Z3315 u120 120) u124 124),Z598⟩,⟨Z796,Z2218,Z3951,Z796⟩⟩,⟨⟨(R u20 Z158 20),(R u71 Z1172 71),Z2468,(R u20 Z158 20)⟩,⟨Z479,(R (R (R u29 Z1472 29) u30 30) u157 157),(R u121 Z3038 121),Z479⟩,⟨Z700,(R u37 Z1907 37),Z3415,Z700⟩,⟨(R Z859 u113 113),(R u101 Z2304 101),Z4002,(R Z859 u113 113)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 (R u29 Z1242 29) 57),(R u37 Z2710 37),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z514 u3 3),Z1571,(R u121 Z3143 121),(R Z514 u3 3)⟩,⟨(R u71 Z736 71),Z2064,Z3550,(R u71 Z736 71)⟩,⟨(R u114 Z910 114),Z2342,Z4042,(R u114 Z910 114)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u114 Z2797 114),(R u65 Z415 65)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z3234 u64 64) u191 191),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z771,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3746,Z771⟩,⟨(R (R (R (R u20 Z996 20) u28 28) u52 52) u148 148),Z2367,Z4140,(R (R (R (R u20 Z996 20) u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1132 7),Z2414,(R u1 Z45 1)⟩,⟨Z457,Z1393,(R u121 Z2941 121),Z457⟩,⟨Z632,(R u114 Z1758 114),Z3322,Z632⟩,⟨Z801,Z2222,Z3958,Z801⟩⟩,⟨⟨Z178,Z1184,Z2487,Z178⟩,⟨Z483,(R u29 Z1555 29),Z3105,Z483⟩,⟨(R Z704 u94 94),(R u101 Z1932 101),Z3443,(R Z704 u94 94)⟩,⟨Z869,(R u101 Z2316 101),(R (R Z4013 u56 56) u120 120),Z869⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z1250 57),(R u101 Z2729 101),(R u7 Z342 7)⟩,⟨Z523,Z1585,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z523⟩,⟨(R u71 Z745 71),(R u121 Z2093 121),Z3635,(R u71 Z745 71)⟩,⟨(R u20 Z922 20),Z2346,Z4049,(R u20 Z922 20)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z1336 u94 94) u122 122),Z2821,(R u65 Z427 65)⟩,⟨Z576,Z1641,Z3253,Z576⟩,⟨Z775,Z2158,Z3816,Z775⟩,⟨(R u29 Z1041 29),Z2371,(R (R Z4149 u56 56) u120 120),(R u29 Z1041 29)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u7 Z1145 7),(R Z2432 u103 103),(R u65 Z68 65)⟩,⟨Z467,Z1432,(R u60 (R u57 Z3000 57) 60),Z467⟩,⟨Z653,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3328,Z653⟩,⟨Z807,Z2262,Z3965,Z807⟩⟩,⟨⟨Z288,Z1196,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z288⟩,⟨Z488,Z1560,(R u57 (R u29 Z3112 29) 57),Z488⟩,⟨(R u7 Z714 7),(R u101 Z1939 101),Z3469,(R u7 Z714 7)⟩,⟨Z881,Z2325,Z4025,Z881⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1265 121),Z2753,(R u71 Z365 71)⟩,⟨Z535,Z1597,(R Z3205 u122 122),Z535⟩,⟨Z758,(R u121 Z2106 121),Z3665,Z758⟩,⟨(R u115 Z961 115),Z2354,(R (R Z4075 u56 56) u120 120),(R u115 Z961 115)⟩⟩,⟨⟨Z440,(R (R Z1340 u94 94) u122 122),(R (R Z2856 u103 103) u120 120),Z440⟩,⟨Z584,Z1652,Z3261,Z584⟩,⟨Z779,(R Z2167 u122 122),Z3854,Z779⟩,⟨(R (R Z1073 u69 69) u93 93),Z2375,(R (R Z4164 u56 56) u120 120),(R (R Z1073 u69 69) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1097 u30 30) u150 150),Z2389,(R u65 Z22 65)⟩,⟨Z450,(R (R Z1365 u28 28) u155 155),(R u57 Z2925 57),Z450⟩,⟨Z595,Z1657,Z3300,Z595⟩,⟨Z791,Z2198,Z3942,Z791⟩⟩,⟨⟨Z141,(R u71 Z1161 71),(R (R (R Z2458 u44 44) u64 64) u176 176),Z141⟩,⟨Z476,(R (R (R u29 Z1469 29) u30 30) u157 157),(R u57 Z3015 57),Z476⟩,⟨Z689,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3386,Z689⟩,⟨(R u65 Z845 65),(R u37 Z2278 37),Z3978,(R u65 Z845 65)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1231 u84 84) u120 120),Z2700,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z500,(R u29 Z1566 29),(R u121 Z3136 121),Z500⟩,⟨(R u7 Z723 7),(R (R Z2035 u39 39) u56 56),Z3500,(R u7 Z723 7)⟩,⟨Z907,Z2339,Z4033,Z907⟩⟩,⟨⟨(R u1 Z392 1),Z1288,(R u114 Z2786 114),(R u1 Z392 1)⟩,⟨Z548,Z1614,Z3211,Z548⟩,⟨Z768,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3690,Z768⟩,⟨(R (R (R (R u20 Z992 20) u28 28) u52 52) u148 148),Z2362,(R (R Z4136 u56 56) u120 120),(R (R (R (R u20 Z992 20) u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1124 u94 94),(R Z2404 u39 39),(R u1 Z37 1)⟩,⟨Z454,Z1390,(R u121 Z2937 121),Z454⟩,⟨Z599,(R (R Z1737 u33 33) u50 50),Z3317,Z599⟩,⟨Z797,Z2219,Z3952,Z797⟩⟩,⟨⟨(R u36 Z159 36),Z1177,Z2483,(R u36 Z159 36)⟩,⟨Z480,(R (R u29 Z1473 29) u157 157),(R u121 (R u115 Z3039 115) 121),Z480⟩,⟨(R Z701 u94 94),(R u37 Z1910 37),Z3424,(R Z701 u94 94)⟩,⟨Z864,(R u101 Z2310 101),Z4008,Z864⟩⟩,⟨⟨Z334,(R u57 Z1244 57),(R u37 Z2712 37),Z334⟩,⟨(R Z515 u3 3),Z1572,Z3158,(R Z515 u3 3)⟩,⟨(R u71 Z739 71),(R u57 Z2067 57),Z3606,(R u71 Z739 71)⟩,⟨(R Z911 u84 84),Z2343,Z4043,(R Z911 u84 84)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u114 Z2798 114),(R u65 Z418 65)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z3235 u64 64) u191 191),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z772,Z2147,Z3752,Z772⟩,⟨Z1023,Z2368,(R (R Z4143 u56 56) u120 120),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u7 Z1137 7),Z2418,(R u65 Z62 65)⟩,⟨Z459,Z1421,(R u121 Z2944 121),Z459⟩,⟨(R (R Z646 u69 69) u93 93),(R (R Z1760 u97 97) u100 100),Z3324,(R (R Z646 u69 69) u93 93)⟩,⟨Z802,Z2250,Z3961,Z802⟩⟩,⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R u20 Z1187 20),(R u57 Z2506 57),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨Z484,(R u29 Z1556 29),(R u57 Z3106 57),Z484⟩,⟨(R u7 Z707 7),(R u101 Z1935 101),Z3445,(R u7 Z707 7)⟩,⟨(R u20 Z875 20),(R u101 Z2317 101),Z4015,(R u20 Z875 20)⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z1251 57),(R u101 Z2742 101),(R u7 Z343 7)⟩,⟨Z525,Z1586,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z525⟩,⟨(R u71 Z746 71),(R u121 Z2096 121),Z3644,(R u71 Z746 71)⟩,⟨(R (R Z943 u3 3) u51 51),Z2348,Z4070,(R (R Z943 u3 3) u51 51)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z1337 u94 94) u122 122),(R (R (R Z2829 u39 39) u51 51) u56 56),(R u65 Z428 65)⟩,⟨Z579,Z1642,Z3258,Z579⟩,⟨Z776,Z2161,Z3820,Z776⟩,⟨(R Z1046 u5 5),Z2372,Z4151,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u7 Z1146 7),Z2435,(R u65 Z69 65)⟩,⟨Z469,(R (R Z1442 u84 84) u124 124),(R u60 (R u57 Z3002 57) 60),Z469⟩,⟨Z656,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3380,Z656⟩,⟨Z810,(R (R Z2270 u100 100) u124 124),Z3971,Z810⟩⟩,⟨⟨Z290,(R u20 Z1199 20),(R u116 (R u115 Z2627 115) 116),Z290⟩,⟨Z493,Z1562,(R u57 Z3116 57),Z493⟩,⟨(R u7 Z716 7),(R u101 Z1941 101),Z3470,(R u7 Z716 7)⟩,⟨(R Z889 u50 50),Z2329,Z4026,(R Z889 u50 50)⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1270 121),Z2762,(R u71 Z366 71)⟩,⟨Z538,Z1598,(R (R Z3206 u94 94) u122 122),Z538⟩,⟨Z759,(R u121 Z2109 121),Z3666,Z759⟩,⟨(R (R Z964 u67 67) u84 84),Z2356,Z4077,(R (R Z964 u67 67) u84 84)⟩⟩,⟨⟨Z441,Z1341,(R u57 Z2919 57),Z441⟩,⟨Z588,(R Z1653 u94 94),Z3262,Z588⟩,⟨Z780,(R Z2168 u122 122),Z3866,Z780⟩,⟨(R (R Z1075 u69 69) u93 93),Z2376,Z4167,(R (R Z1075 u69 69) u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
