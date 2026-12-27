import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2327413 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 15101304989) (lf 141839281831940) (lf 141839281831940)) (node (lf 720660063086346376) (lf 7986667575) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1417261) (lf 3342691) (lf 1417261) (lf 1417261)) (lf 17114325175)) (node (node (lf 918828892453707908) (lf 12986944728738332016672) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 14966579351) (lf 2072701) (lf 14966579351) (lf 14966579351)) (node (lf 3557187603) (lf 3383707) (lf 3557187603) (lf 3557187603)) (lf 7315628109)) (node (node (lf 1220629) (lf 15906726059) (lf 1220629) (lf 1220629)) (node (lf 801734203301724323) (lf 140204511576254) (lf 801734203301724323) (lf 801734203301724323)) (lf 12148048020) (lf 120960373522580)) (node (node (lf 118207768879251) (lf 1657385143260282928) (lf 118207768879251) (lf 118207768879251)) (node (lf 1433767) (lf 3350935) (lf 1433767) (lf 1433767)) (lf 1126002723126591642) (lf 6241869907))) (node (node (node (lf 11074084997) (lf 1826911) (lf 11074084997) (lf 11074084997)) (node (lf 32437673631771) (lf 8389615707) (lf 32437673631771) (lf 32437673631771)) (node (lf 16040468655) (lf 3424627) (lf 16040468655) (lf 16040468655)) (lf 1556640)) (node (node (lf 1433759) (lf 1933508) (lf 1433759) (lf 1433759)) (node (lf 53328528777233) (lf 14020088509751603462204) (lf 53328528777233) (lf 53328528777233)) (node (lf 12282388643) (lf 3539327) (lf 12282388643) (lf 12282388643)) (lf 6510223377)) (node (node (lf 10268876947) (lf 8389500973) (lf 10268876947) (lf 10268876947)) (node (lf 11611185315) (lf 3449251) (lf 11611185315) (lf 11611185315)) (lf 93696104730989123407855638) (lf 103367511432038939215052822)) (node (node (lf 118209782145171) (lf 974899) (lf 118209782145171) (lf 118209782145171)) (node (lf 11208532105) (lf 3244363) (lf 11208532105) (lf 11208532105)) (lf 68723570860061) (lf 16846119067))) (node (node (node (lf 13221798021) (lf 140202833862871) (lf 13221798021) (lf 13221798021)) (node (lf 102815008776339) (lf 16980599019) (lf 102815008776339) (lf 102815008776339)) (node (lf 1450033) (lf 3375485) (lf 1450033) (lf 1450033)) (lf 1679557)) (node (node (lf 7674638256168252833928) (lf 15839297700) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 123705863954585) (lf 139105000063196) (lf 123705863954585) (lf 123705863954585)) (node (lf 6863008549520194945170) (lf 1474612) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1794259)) (node (node (lf 10268876933) (lf 16980484269) (lf 10268876933) (lf 10268876933)) (node (lf 1417381) (lf 3375413) (lf 1417381) (lf 1417381)) (lf 104465887019158) (lf 6510288983)) (node (node (lf 963870386419859607) (lf 111830139851395718072385586) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11141415048) (lf 3359063) (lf 11141415048) (lf 11141415048)) (lf 1564735) (lf 53332555702301))) (node (node (node (lf 10268778629) (lf 1144037465621479582) (lf 10268778629) (lf 10268778629)) (node (lf 990878240020267148) (lf 17114816731) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11879686289) (lf 3473789) (lf 11879686289) (lf 11879686289)) (lf 12101460473105837752328)) (node (node (lf 10403094675) (lf 1622182) (lf 10403094675) (lf 10403094675)) (node (lf 10805780625) (lf 14093884496544902529086) (lf 10805780625) (lf 10805780625)) (node (lf 93091568025196665124454420) (lf 1835104) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14832836805)) (node (node (lf 1237015) (lf 17114718443) (lf 1237015) (lf 1237015)) (node (lf 1368103) (lf 3359031) (lf 1368103) (lf 1368103)) (lf 94905178124558541550665770) (lf 14564384921)) (node (node (lf 18143619751945) (lf 16778936498) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816082665643) (lf 3408225) (lf 102816082665643) (lf 102816082665643)) (lf 12819325087) (lf 16980353243)))) (node (node (node (node (lf 1335429) (lf 14832738461) (lf 1335429) (lf 1335429)) (node (lf 972865490711134356) (lf 2056315) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 130304007577741) (lf 3457393) (lf 130304007577741) (lf 130304007577741)) (lf 17114325167)) (node (node (lf 148437157003280) (lf 12986944727638820388896) (lf 148437157003280) (lf 148437157003280)) (node (lf 8191210140627843104918) (lf 14020088513050675347516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 3959873587) (lf 3408255) (lf 3959873587) (lf 3959873587)) (lf 15906480325)) (node (node (lf 29138736029715) (lf 1941613) (lf 29138736029715) (lf 29138736029715)) (node (lf 1351717) (lf 140203706269886) (lf 1351717) (lf 1351717)) (lf 34638307581975) (lf 120960776175764)) (node (node (lf 100615985504407) (lf 974965) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499303) (lf 3547567) (lf 1499303) (lf 1499303)) (lf 68723570860085) (lf 6376087635))) (node (node (node (lf 13221568645) (lf 69825498701911) (lf 13221568645) (lf 13221568645)) (node (lf 50031738724379) (lf 8389615675) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226791) (lf 3252619) (lf 12819226791) (lf 12819226791)) (lf 12752126112)) (node (node (lf 11678236816) (lf 1933476) (lf 11678236816) (lf 11678236816)) (node (lf 53328528744465) (lf 139105000063196) (lf 53328528744465) (lf 53328528744465)) (node (lf 12282388627) (lf 1245208) (lf 12282388627) (lf 12282388627)) (lf 15034097868)) (node (node (lf 10537312403) (lf 16980484331) (lf 10537312403) (lf 10537312403)) (node (lf 12148056227) (lf 3547567) (lf 12148056227) (lf 12148056227)) (lf 93696104703966975552176150) (lf 122610110881943)) (node (node (lf 118209782210711) (lf 1007699) (lf 118209782210711) (lf 118209782210711)) (node (lf 96768164659336) (lf 3293515) (lf 96768164659336) (lf 96768164659336)) (lf 68723570810925) (lf 9224371956933029675162))) (node (node (node (lf 1122313) (lf 140202699612375) (lf 1122313) (lf 1122313)) (node (lf 837756402579759250) (lf 16980599003) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11879702701) (lf 3391869) (lf 11879702701) (lf 11879702701)) (lf 1613957)) (node (node (lf 1204243) (lf 16040648871) (lf 1204243) (lf 1204243)) (node (lf 10805813401) (lf 16980476124) (lf 10805813401) (lf 10805813401)) (node (lf 1482805) (lf 1490998) (lf 1482805) (lf 1482805)) (lf 1728659)) (node (node (lf 12147957909) (lf 15906480301) (lf 12147957909) (lf 12147957909)) (node (lf 12148056197) (lf 3424565) (lf 12148056197) (lf 12148056197)) (lf 100617260679318) (lf 53332287348761)) (node (node (lf 963870386419851410) (lf 2056403) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11812520072) (lf 3424599) (lf 11812520072) (lf 11812520072)) (lf 34638576148511) (lf 68725987057693))) (node (node (node (lf 10268844169) (lf 1843297) (lf 10268844169) (lf 10268844169)) (node (lf 990879889489035404) (lf 17114816699) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1450129) (lf 3506557) (lf 1450129) (lf 1450129)) (lf 181426532859980)) (node (node (lf 12013723795) (lf 15973531814) (lf 12013723795) (lf 12013723795)) (node (lf 15100813465) (lf 14093884496544902398014) (lf 15100813465) (lf 15100813465)) (node (lf 12148162724) (lf 2064508) (lf 12148162724) (lf 12148162724)) (lf 120960776290500)) (node (node (lf 30238650343447) (lf 16040943791) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282290339) (lf 3424567) (lf 12282290339) (lf 12282290339)) (lf 94905178124558541550665754) (lf 123709622509721)) (node (node (lf 84628054252200188107210760) (lf 8389566517) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 102815948431523) (lf 3490145) (lf 102815948431523) (lf 102815948431523)) (lf 17114325179) (lf 14832853149)))) (node (node (node (node (lf 10872832132) (lf 16980353181) (lf 10872832132) (lf 10872832132)) (node (lf 972865490711134344) (lf 8523849851) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 792728653582860428) (lf 3482023) (lf 792728653582860428) (lf 792728653582860428)) (lf 17114325151)) (node (node (lf 1302673) (lf 1013431976714764448) (lf 1302673) (lf 1302673)) (node (lf 1318945) (lf 14020088513050675216444) (lf 1318945) (lf 1318945)) (node (lf 12148170915) (lf 3441023) (lf 12148170915) (lf 12148170915)) (lf 15906611405)) (node (node (lf 29139004497941) (lf 8389501035) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140078338083) (lf 1148555359906676926) (lf 29140078338083) (lf 29140078338083)) (lf 65425170161703) (lf 1761367)) (node (node (lf 118208171548823) (lf 1007733) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282290339) (lf 3424585) (lf 12282290339) (lf 12282290339)) (lf 33539064438813) (lf 14967087323))) (node (node (node (lf 11074183301) (lf 123710025195735) (lf 11074183301) (lf 11074183301)) (node (lf 102814874558611) (lf 8523833403) (lf 102814874558611) (lf 102814874558611)) (node (lf 16040452263) (lf 3449251) (lf 16040452263) (lf 16040452263)) (lf 1441952)) (node (node (lf 9731940489) (lf 1605796) (lf 9731940489) (lf 9731940489)) (node (lf 10805829789) (lf 16980590828) (lf 10805829789) (lf 10805829789)) (node (lf 12550824099) (lf 1277980) (lf 12550824099) (lf 12550824099)) (lf 1522266157846519826)) (node (node (lf 12147925139) (lf 15906726061) (lf 12147925139) (lf 12147925139)) (node (lf 1351843) (lf 3211535) (lf 1351843) (lf 1351843)) (lf 93696104730988573316399126) (lf 999917878962176150)) (node (node (lf 819742003801809042) (lf 1007667) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11812520100) (lf 3227987) (lf 11812520100) (lf 11812520100)) (lf 68723570810909) (lf 68725987057755))) (node (node (node (lf 1677860873) (lf 140202699612319) (lf 1677860873) (lf 1677860873)) (node (lf 1286173) (lf 16980598971) (lf 1286173) (lf 1286173)) (node (lf 1450159) (lf 3416479) (lf 1450159) (lf 1450159)) (lf 1630279)) (node (node (lf 5570224147) (lf 1949894) (lf 5570224147) (lf 5570224147)) (node (lf 10805813393) (lf 2089087) (lf 10805813393) (lf 10805813393)) (node (lf 93091568025198314593337380) (lf 1523770) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14430134419)) (node (node (lf 10537312389) (lf 1135037413930401964) (lf 10537312389) (lf 10537312389)) (node (lf 1482917) (lf 3506485) (lf 1482917) (lf 1482917)) (lf 104465886920854) (lf 6510288921)) (node (node (lf 1253401) (lf 2056371) (lf 1253401) (lf 1253401)) (node (lf 11812503688) (lf 3490135) (lf 11812503688) (lf 11812503688)) (lf 69823216705591) (lf 15101305051))) (node (node (node (lf 83572548509828) (lf 12986944728738600517712) (lf 83572548509828) (lf 83572548509828)) (node (lf 10805829783) (lf 16846250171) (lf 10805829783) (lf 10805829783)) (node (lf 3691421747) (lf 3539325) (lf 3691421747) (lf 3691421747)) (lf 1925339)) (node (node (lf 12013756563) (lf 1925227) (lf 12013756563) (lf 12013756563)) (node (lf 1335331) (lf 140204511707358) (lf 1335331) (lf 1335331)) (node (lf 12148162708) (lf 2080894) (lf 12148162708) (lf 12148162708)) (lf 120960776290452)) (node (node (lf 47832447000599) (lf 17114718383) (lf 47832447000599) (lf 47832447000599)) (node (lf 1368227) (lf 3506487) (lf 1368227) (lf 1368227)) (lf 1126004372998078634) (lf 15101272217)) (node (node (lf 88520954929301) (lf 8523800663) (lf 88520954929301) (lf 88520954929301)) (node (lf 129205167038635) (lf 3514795) (lf 129205167038635) (lf 129205167038635)) (lf 12819292335) (lf 15101305037)))) (node (node (node (node (lf 10000343173) (lf 9298167940976811278492) (lf 10000343173) (lf 10000343173)) (node (lf 972865490711117960) (lf 8389615723) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228243495) (lf 3359091) (lf 4228243495) (lf 4228243495)) (lf 1556656)) (node (node (lf 1433745) (lf 194620672466978) (lf 1433745) (lf 1433745)) (node (lf 53328528777241) (lf 14020088513050138345532) (lf 53328528777241) (lf 53328528777241)) (node (lf 12148170899) (lf 3506559) (lf 12148170899) (lf 12148170899)) (lf 794705)) (node (node (lf 99516071190675) (lf 8389501005) (lf 99516071190675) (lf 99516071190675)) (node (lf 29140078338053) (lf 3326211) (lf 29140078338053) (lf 29140078338053)) (lf 93694038668630720082395158) (lf 103367511432038939215151126)) (node (node (lf 118209782161559) (lf 1007735) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282355879) (lf 3195211) (lf 12282355879) (lf 12282355879)) (lf 68723570860077) (lf 14698569883))) (node (node (node (lf 13221666949) (lf 140202833862875) (lf 13221666949) (lf 13221666949)) (node (lf 120407060603027) (lf 17114833147) (lf 120407060603027) (lf 120407060603027)) (node (lf 16040583343) (lf 3219847) (lf 16040583343) (lf 16040583343)) (lf 1613893)) (node (node (lf 11879456905) (lf 15839297700) (lf 11879456905) (lf 11879456905)) (node (lf 10805829785) (lf 16980590812) (lf 10805829785) (lf 10805829785)) (node (lf 12550824083) (lf 1409068) (lf 12550824083) (lf 12550824083)) (lf 1761491)) (node (node (lf 10537345173) (lf 16980484301) (lf 10537345173) (lf 10537345173)) (node (lf 11611185285) (lf 3490073) (lf 11611185285) (lf 11611185285)) (lf 104465887019174) (lf 999917328870719638)) (node (node (lf 963857191877664914) (lf 679987) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 96768164659336) (lf 3342675) (lf 96768164659336) (lf 96768164659336)) (lf 68723570745373) (lf 68725987057741))) (node (node (node (lf 9731907717) (lf 140202699579551) (lf 9731907717) (lf 9731907717)) (node (lf 990879889489084564) (lf 17114816747) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1450157) (lf 3441021) (lf 1450157) (lf 1450157)) (lf 1753287)) (node (node (lf 10134659219) (lf 1949862) (lf 10134659219) (lf 10134659219)) (node (lf 15100813469) (lf 14093884496544902529118) (lf 15100813469) (lf 15100813469)) (node (lf 93091568025198314593337364) (lf 1753174) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14698569875)) (node (node (lf 12147925125) (lf 1957999) (lf 12147925125) (lf 12147925125)) (node (lf 1351813) (lf 3522869) (lf 1351813) (lf 1351813)) (lf 31339772813337) (lf 15101272279)) (node (node (lf 13745439023113) (lf 1728691) (lf 13745439023113) (lf 13745439023113)) (node (lf 32438747504683) (lf 3318163) (lf 32438747504683) (lf 32438747504683)) (lf 12819325103) (lf 139103322218715))) (node (node (node (lf 95118293049477) (lf 12986944728738600452128) (lf 95118293049477) (lf 95118293049477)) (node (lf 14966595743) (lf 16846119099) (lf 14966595743) (lf 14966595743)) (node (lf 3959857203) (lf 3359103) (lf 3959857203) (lf 3959857203)) (lf 15705260236)) (node (node (lf 7748434236364146507923) (lf 16040960235) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013887651) (lf 140204511707326) (lf 12013887651) (lf 12013887651)) (lf 99517749035156) (lf 118761350267028)) (node (node (lf 87421443301523) (lf 139654017663150) (lf 87421443301523) (lf 87421443301523)) (node (lf 12282355879) (lf 3522875) (lf 12282355879) (lf 12282355879)) (lf 1126004372998078618) (lf 123159866687640)) (node (node (lf 119307817394327) (lf 8523800631) (lf 119307817394327) (lf 119307817394327)) (node (lf 129205167055019) (lf 3309923) (lf 129205167055019) (lf 129205167055019)) (lf 12819292319) (lf 16980386013)))))
set_option maxRecDepth 524288 in
private def p2327413 : Prog := (q (ReplayFast.packedGroup 6 0x2ec0098349065a0ce412e82bf05860a6c19a820903e60294131807306360bec0d3821e803f001c19e801f030a0d140c6401f805e002419581d9000e0cf4017818b00120cac00f80650689007e0c58085068a0dac10b801f04e60732017c007067a0cdc14082fd066500360718062800f0024195827d066e0764004832b04fe0ccc13e833700ce0034003808305fe054c07280490009007e0c582c1005e085c015400b851e002a006c0b902fa01ac00f400b80120cac19e827d04fe0ccc19b806701b600340ec8293003e0734005832480d702e4057807f0056039c0aa401f82a2055417f80e7000e004e05c80af0055003e041808700ca006c015400d838a036c00681d904f206fc02882fe801b036c0c982ba801707fc007824b0375002600981330446002419e818101c6053c13a82ff04ee055400f806b068a01b415f809f0396002c0068011037d01be071814f025608ba00fc01300120cf409982230302038c0aa8075029e04ac03780a100d9004e0098009067a01d416281af003d01b6071818106de0b0200fc06d052e0a6415482ae80270b6c1518339051e0cec0d7801305360a5c14c83350462067c114822d0486068c06180410271004e129828f0676007c19981d504d2098c0d380d1022a0c4418e831706320c6c08882cb05ca0bac17d82d3026a030c116818f00ee08e411b819504ae0664009826080ef063c0d7827906b2036406e8005007601dc12c82330462084c0e74077834e07541348235032a066403c807705ba09bc0a340d184860924067c22b01370344197401f82da058c0b5832d066a0cbc14d817b01820c2408b800500aa033c00f810501fa03e418682030135094e03a825285b70a8c162c075066e0a0419980e30302053c0aa8275025601bc05082c085770bfc13c42af83ae08c40dd406d83ae08440e6834d03020614036803b04f10aa60fe819e801f07fc0d781d704f2003c0dd428f851e0abc18981f9049d080e0fd8203033d0a9e157815d03f2067a151c009067909be0b882c484cf035c076425381c601a4117424b85220a4c118c191033d002613e833704fe0024199422f81ae0d64078400f837a003c17f41b584160b6a0d2c249054503ee07d82ba81830374060417784a608ba0b4c28505e9057615681a5055d04561318267054503fe0bb80ff02b903ce0da836c818304b406480c081bf0a04137407382d20da201fc049007d0096012801b00e6021206dc1af066d005e071823880130ad403a80088017046c00b400981c6036c0348009046e001406b825f001608fc11840db81b6033415b817c804f0a4412582ac801303cc06f8115004e00240764027804e007407940f1856e007407842238662055c199422181ba08da0d4c1a90441029e0ea81a7014e07cc11182f904c9036e09480da84cb0aa413282a68277049409d42f782ea0bda04fc02b0692062c04f82c0864b05fc10c40078106001c04242b781da00bc078426b850a0d9a034c12b00d1035e06b80cd000906de13582b682b705940ad4039836e00e40f54321834e0872031c11b022a05f4015806302a90afe12e8183057d0c3605a80ad00550bb6059818c854b05c40c34287804e00720f6c1ed05120a920d0c2a5054606840f682e8848b091414382a28017002c00880f085bb069c11042db85ba0b6c1768325061906ee0d781ba861f07e40de426f80ba074c08c826f038d0c360e3826b05e907260ca81c8861706bc13c4309825e02340af4305813a01b2181c17d029e0544073835685ff04a40958004857309f410582b68293049c092800480b7048c02d814882e705d415c414982e6052217ec1810311093e127824b033d0bde14682f584fa0d2a0e0c12f025a00120d1c1a50346070201fc12f0366017c048803e85df04740a44139851604e2170c29306410006170800083370bdc0cd41ad861606b2173c30f05cd09c6186827085cb0c3417242ed85fa0bd2175c305060509c61848270844f0bfc11341ad85da06b2163c2ef0359066e175819a80030b1c000413984f604e2190c1b106c50b8e091834e802f005c07542c584120b1216fc2e305bd0c1e19083068603000411382c705c20c021b7c275029d0db603081cc82fb05fc0be802a868b046c1a24031803600c21b5c0e104ba08da07dc05904120732060c0fb01810da6145836783e60a921b2c11d02950d8e0fc81ea86c304741af411980ba0a040a441138232044c01542cd814e088a011c2cd004501a6034815285d30ba40cd40db81b6053a117c191045d0b3e17e82ce85e30c84178435f84f605ac09a435d8172046c0c5435b832206ea1acc0d7032608b21abc06300550d56066822a86a701440df4351850a0a8a09cc11f02c604e41a0c341054509b6134826d05750d3e13f817502910b9e173819a869b0844160417982ee05e21a5c20b05750d260c18185005505e60bc802a868f037c0be815481e7045406f80f2868b0454015413b819604ea18fc1b10379011e09380470279094612882ac862b008c0cd82cd061e0b9a189c28f05590bee17e82fa85f30c4c18a82f885e70c8418f4295852a09e216dc30d05b50b5e192830d05e50b2e16582d6868701240d981bc860f0c1c138434185920c5a19fc31506250b660db827882230c8416c40138026044407742d3823a04da164c2c905a5) (q (ReplayFast.packedGroup 6 0x60a022c09b01d6010c07680f701ba00ba007c2850006013403380d1008a035c04d804902d60d44188831b05e60bec00781f300da0cdc0ec80fd005203cc0f28160801f003c0298123066d01160688067045608b40c8804b02d604141a8819d047e0c6c11082fb005e0114029c00f00d1012e03f80eb054a03b407c80e101ba04a419b404583e60254036817c808708b4073823080070cec001804d0142010c0618333023a0a1408540438006013403383330656010c02282c9062e01d2021c04d00ce02840018333023a0cac0b58285000e09240858351018a031c188831d06360d6411582cb05f608b40218191020a08f411f830104420c1c002804b00a60cd4046812f01bd012e04581a7014a036c03b40038676026c02683330656019c001816d008a0b2418b83510486033a001c0030095018614f807c80a705d40644003800603ac07380528097039c115822d0462064c00280ef011e012c04b8099015a02d4080802b01c6061a029c221013e0a1c0ad404d86620134195804780a60d6402380cb0009013e1ac8117001e063c0cb80dd0471003e0ec804f006e00a4041800f068a01840708266803304dc09581510362006203ac24902de0d42026c07506620d6406a8149027e01340784119845a06440c2411582ca0aca064c1110192046419b405580960152081c11505e902e6086815a80ab01540024025804a0624056818a804b0514081802480ff03ac03f4025830e063405a81408017002c05c802481ff00dc0c4811b00fd00e609b8151036205cc01c809303d5013606e804c80bb016402e8179066d01c60a78071027205440cf813302aa0562038c0ff02f201c40af40b7816e054a0c5c103030d054e0c68189028a040a04ec1530176027208dc11b02810616115810502aa04cc11a819702b303fc0ac4141828a050401541838106017c030802b032e038411d417f826e04cc0cf417d81fa0cda0bcc1af029e03fc0e64117826a013c08b81bc82ef013c07e417382a20c7a093c0ef063d029617982f1000e017410581d3014a071c12b81b6814b0bc4088805d04160294093818080f301e40b04095812a05ca010c0950041024e04a80928133026419640ad815a0cb202ac055065902d605a832c82cb0814196404b80960cb2047c08f06590236046832c82c30ad40b0415b856a097a0acc2bd0679055e160833c82ab096419e4147842a0cf20a2c185067905060c1833c827b084c19e413b84ba0cf209bc299067904ce14b833c825b0a6c19e400d82ca0032064c27f0191049e0a28126821709ec085404582ae0112059c17b0165018e14f80628257050419e412980260764017800e81ff04f419e40f7836204d40a881bc812f025c196409181fe0242077c1fb065902ce127817e815f04e41ad409d82aa02ba03fc2ed065901c604e80ef00fe01c2006c15902b603dc006403781660cb2012c01b006e0092091c2570571013e027832c823f091c0f78264822f04dc196411384f6047c145810a816f02dc196409f813e0cba060c0c1065d039e073832e821f05dc197410382260cba080c103065d00860808020820b040412a40eb822e0cba057c14702bd021e075832e805300a4057800e810b04141974037810a00dc043410b8492048c1af40eb82f60942071c10f021608da064c1af0191036e0f181e1043903260a780da814304cc111832a81170754195408983e60b3203fc1af029e06f203ec12d04f101be09d804d014100d601a805d0359005e00580e300de005c0be80d7056d00660bc81ea8023065c11c400d8116022418a400b81c6003400580eb0032006c17f83028017002c05c80c880170c0c0be8277025604a4008800b001a062c03e807f037d063e0d98004828704d4092834282430d640908004824f03640a181c9047502460978127012200aa0c0c00706c905fe09282aa80d3065c11a4017802e038c034819682f70a441498231049e08a20bcc1e703d209e2052c281014900560ea8014806302e401840ab84fe02aa0b9c21b040d05a610d81de82cf086c0d54161843608620afc225067102c6058833882ab083419c415383ee0ce20a8c1f5067102ee05d8338829f075c19c414783b60ce20a0c20f067104f61088338827307f419c413784020ce209ac1dd067104960ff8338816f02dc19c412382d60d02065c125019604fa03dc12300f502a605c80a8824f05e40af4031823600c2090c0dd04750116022816d05a503ee14580fa822b0c9c17d806c80ff004c03f834681f309ec07c40fd835e07640de40fb82ce0692064c18d031205fc1a240438086032207cc16902da0c8c19f826a81df01f401b830481b705d406d40ab851a05ca03dc28b060d005600a80ab00f5039e126822a81cb0ba414481a081bf0a7407340a580ba074c10581b50232029406f406b80d60392073c24102c1039614a8057825e0012026c057009a001206dc2f302220a3407d82e2805f01240174051832601440e1401180220012069c00705dd032609081368153006c04340a585ae09b2050c13b028204f406981270009027e06480dd01dd01e60d8830e80ef00041634073825e09e2036c20b03a20c82035c12d0529019e13d833a80c704bc16c402f80a2001200fc0a90351002e07181548013064c1a9400780120cac005833b000e0cf400f80b90166) (ReplayFast.packedGroup 5 0x2e000c000806f000e04d400a8001000601bc0038125026a01440a180b3013a065c00240078006001c127801c800f001c001800100220082003c3330012000c127811506620474003822b0452035c118800f047a0cdc005820b03a20cd4146817505ee040c194832703e20b7c17d801f001900260048197033a08e405c801a8013000c0ce8009002500560598015025600640588039006d00460d781d903f204f400c81770686008c1704005833a001409080dd019a0042011c1cd00ca024a010c003000e05ec000835901fe065c0ae8239004208d40b3810d006205540a0802b033e051c0ab401d800605ec15640138002011c0bd830b001e04c40668012801f000402481d9001d004e11080dd0023056c08480ec801f03cc014807880170d640bd800106aa0ac411481f903720014118800b025e0242004c00103b206bc004806a800f021c001c017001e0cec199804d04f6004419a80fb062204440268001000e0474001801b00a604ec06680d7002604a4017819704720364074808100b2017c0a6802b02e20d7200dc001046a08dc110819701c204a2008c00f000604b41ac801100a603340c7805704f1004611a8359044200440cb400f8006003a00cc1b100c601840048004802b04ac0a8815e8023015c185400f80020d6404d80eb008603d407681b1026e006c07080dd04f205040158013000a00f401d81470145000e00b80028003005c000833b02f6009c15340018542003c0008015009a000c061800701420ccc1958361023a017416880710222052c06c8010802b026c007c0010006046405b8359008604dc0d8801902a204ac0e0815703d6051401e809280030ccc02680010136030c08e80a101ae06cc089810b066a0a0c0394001809a0474050800300ce003c045804d00ce001c1ac822b045a06440bf8053020a069c1108235047a00140c78197006609e40e2812f066a044c14580fb018a031c18b831b0602000413882fb01b60b1a007c08b06560284007801502da058c02a80c10669005602081a7000e0b4c16882d50592044416782fb062e02240f6811f048a0154173819b01ca02f40608227066a01ec02d8035002a060406981070045003e007816d0049003e195835901d603440878043014e05fc0d8800f04f2027c05f801d005a0212007c18f026e03bc093800502d2023c09e81ea80070cec001804d00ce0ccc007813501760d64068804f02da0d4418882f3008a012c12b80ab066a014c06680d7005e063c01f80f7015202bc015825b033d014e115822d047e0644082404b86b20884002802f0152)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2327413 : (runProg 5 (evenMask 217) (s2327413,get4 s2327413 0) p2327413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h36 h42 h52 h56 h60 h64 h92 h94 h100 h106 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u56 (R u52 (R u36 Z2653 36) 52) 56)
  have u50 := (R u56 (R u52 (R u36 Z2659 36) 52) 56)
  have u20 := (R u56 (R u52 (R u36 Z2666 36) 52) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u84 := (R (R (R Z3996 u20 20) u60 60) u124 124)
  have u96 := (R (R (R Z4076 u32 32) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u114 := (R (R (R Z4155 u50 50) u60 60) u124 124)
  have u115 := (R (R (R Z4159 u51 51) u60 60) u124 124)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2327413 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u106 Z2368 106),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z593 u92 92),(R u57 Z3015 57),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1076,Z3774,Z1076,Z1076⟩,(R u96 Z1586 96)⟩,⟨⟨(R Z298 u69 69),(R Z2460 u64 64),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z749 71),Z3158,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u57 Z1245 57),Z3881,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u37 Z1913 37)⟩,⟨⟨Z440,(R u101 Z2736 101),Z440,Z440⟩,⟨(R Z859 u113 113),(R (R Z3260 u123 123) u128 128),(R Z859 u113 113),(R Z859 u113 113)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R u106 Z2168 106) u122 122)⟩,⟨⟨Z523,(R (R u56 Z2883 56) u64 64),Z523,Z523⟩,⟨(R u115 (R u84 Z950 84) 115),Z3613,(R u115 (R u84 Z950 84) 115),(R u115 (R u84 Z950 84) 115)⟩,(R Z1498 u94 94),(R u37 Z2281 37)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2382,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z602,(R u57 Z3111 57),Z602,Z602⟩,⟨(R u71 Z1165 71),Z3837,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨⟨(R u71 Z330 71),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z773,(R Z3184 u64 64),Z773,Z773⟩,⟨(R u121 Z1276 121),Z3886,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u36 Z2029 36)⟩,⟨⟨(R u106 Z470 106),(R u56 Z2768 56),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u84 Z891 84),Z3333,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1364,Z2195⟩,⟨⟨Z535,(R u57 Z2922 57),Z535,Z535⟩,⟨(R u84 Z999 84),Z3665,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1510,(R u101 Z2322 101)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2414,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z637,(R u121 Z3136 121),Z637,Z637⟩,⟨Z1182,Z3873,Z1182,Z1182⟩,(R u114 (R u106 Z1755 106) 114)⟩,⟨⟨Z386,(R (R (R u114 Z2593 114) u116 116) u122 122),Z386,Z386⟩,⟨Z791,(R (R Z3209 u94 94) u122 122),Z791,Z791⟩,⟨Z1282,(R (R Z4031 u60 60) u124 124),Z1282,Z1282⟩,(R u121 (R u106 Z2096 106) 121)⟩,⟨⟨(R u106 Z481 106),(R u114 Z2797 114),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u114 (R u84 Z903 84) 114),Z3563,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,(R (R Z1390 u92 92) u123 123),(R u36 Z2228 36)⟩,⟨⟨(R Z544 u67 67),(R u57 Z2929 57),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z3716,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,Z1553,Z2344⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z2432 u103 103),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z703 u94 94),(R u121 Z3143 121),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u96 Z1222 96),Z3877,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u36 Z1840 36)⟩,⟨⟨(R u65 Z418 65),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z801 96),(R Z3233 u64 64),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1313,(R (R Z4150 u60 60) u124 124),Z1313,Z1313⟩,(R u106 Z2154 106)⟩,⟨⟨Z493,(R u115 Z2843 115),Z493,Z493⟩,⟨Z917,Z3572,Z917,Z917⟩,Z1469,(R u106 Z2253 106)⟩,⟨⟨Z557,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z557,Z557⟩,⟨Z1051,Z3759,Z1051,Z1051⟩,(R u96 Z1582 96),(R u106 Z2361 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u106 Z2373 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z595 u92 92),Z3105,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1118,Z3829,Z1118,Z1118⟩,(R u96 Z1588 96)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z2461 u64 64),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z754,(R Z3180 u64 64),Z754,Z754⟩,⟨(R u57 Z1248 57),Z3882,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u101 Z1937 101)⟩,⟨⟨Z443,Z2753,Z443,Z443⟩,⟨Z864,(R (R Z3262 u123 123) u128 128),Z864,Z864⟩,Z1358,(R (R u106 Z2169 106) u122 122)⟩,⟨⟨Z525,(R u57 Z2914 57),Z525,Z525⟩,⟨(R u115 (R u84 Z952 84) 115),Z3620,(R u115 (R u84 Z952 84) 115),(R u115 (R u84 Z952 84) 115)⟩,Z1507,(R u37 Z2287 37)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2388,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z609,(R u57 Z3112 57),Z609,Z609⟩,⟨(R u71 Z1172 71),Z3854,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z776,(R (R Z3205 u122 122) u128 128),Z776,Z776⟩,⟨(R u121 Z1277 121),(R (R Z3957 u60 60) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2058 u100 100) u103 103) u120 120)⟩,⟨⟨(R u106 Z473 106),(R u114 Z2784 114),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z892 84),Z3339,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1365,Z2203⟩,⟨⟨Z538,(R u57 Z2924 57),Z538,Z538⟩,⟨(R (R u84 Z1017 84) u92 92),Z3668,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,Z1518,Z2325⟩⟩,⟨⟨⟨Z141,Z2420,Z141,Z141⟩,⟨(R Z646 u69 69),(R u121 Z3137 121),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u96 Z1210 96),Z3874,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u114 (R u106 Z1758 106) 114)⟩,⟨⟨Z387,(R u115 Z2639 115),Z387,Z387⟩,⟨(R u96 Z796 96),(R (R (R Z3210 u94 94) u122 122) u128 128),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1288,(R (R Z4047 u60 60) u124 124),Z1288,Z1288⟩,(R u121 (R u106 Z2100 106) 121)⟩,⟨⟨(R u106 Z482 106),(R u114 Z2798 114),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u84 Z904 84),Z3566,(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R Z1391 u92 92) u123 123),Z2230⟩,⟨⟨(R Z545 u67 67),(R u121 Z2940 121),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z3719,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,Z1565,Z2345⟩⟩,⟨⟨⟨(R u84 Z184 84),Z2435,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z704 u94 94),(R u121 Z3144 121),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z3878,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,⟨⟨(R u65 Z427 65),(R (R (R u115 Z2645 115) u116 116) u123 123),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z803 96),(R Z3234 u64 64),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z4165 u60 60) u124 124),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R (R u106 Z2164 106) u122 122)⟩,⟨⟨Z499,(R u115 Z2845 115),Z499,Z499⟩,⟨(R u84 Z945 84),Z3575,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1470,Z2256⟩,⟨⟨Z571,(R u57 Z2953 57),Z571,Z571⟩,⟨Z1054,Z3762,Z1054,Z1054⟩,(R u96 Z1583 96),(R u106 Z2362 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u106 Z2374 106),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z597 u92 92),(R u57 Z3106 57),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1123 u94 94),Z3830,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u96 Z1589 96)⟩,⟨⟨(R u71 Z320 71),(R Z2484 u128 128),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z758,(R Z3181 u64 64),Z758,Z758⟩,⟨(R u121 Z1270 121),Z3883,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u101 Z1939 101)⟩,⟨⟨Z452,(R u56 Z2755 56),Z452,Z452⟩,⟨Z869,(R Z3263 u123 123),Z869,Z869⟩,Z1359,Z2170⟩,⟨⟨Z526,(R u57 Z2915 57),Z526,Z526⟩,⟨(R u115 Z958 115),Z3654,(R u115 Z958 115),(R u115 Z958 115)⟩,Z1508,(R u101 Z2304 101)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2409,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z631,(R u57 Z3118 57),Z631,Z631⟩,⟨(R u71 Z1174 71),Z3861,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨⟨(R u71 Z361 71),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z787 96),(R (R (R Z3206 u94 94) u122 122) u128 128),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u121 Z1279 121),(R (R Z3977 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2086 u33 33) u42 42)⟩,⟨⟨(R u106 Z476 106),(R u114 Z2786 114),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u114 (R u84 Z894 84) 114),Z3384,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,Z1367,(R Z2219 u123 123)⟩,⟨⟨(R Z540 u67 67),(R u57 Z2925 57),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z3701,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,Z1519,Z2332⟩⟩,⟨⟨⟨(R u36 Z159 36),Z2424,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z652,(R u121 Z3138 121),Z652,Z652⟩,⟨(R u96 (R u84 Z1213 84) 96),Z3875,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,Z1765⟩,⟨⟨(R u1 Z402 1),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u96 Z798 96),Z3211,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1310,(R (R Z4062 u60 60) u124 124),Z1310,Z1310⟩,(R u121 Z2106 121)⟩,⟨⟨(R u106 Z484 106),(R Z2803 u120 120),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u114 (R u84 Z905 84) 114),Z3569,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,(R (R Z1392 u92 92) u123 123),(R u36 Z2241 36)⟩,⟨⟨Z546,(R u121 Z2941 121),Z546,Z546⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z3722,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,Z1566,(R u106 Z2356 106)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z2456 u64 64),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u71 Z736 71),(R u121 Z3149 121),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u57 Z1239 57),Z3879,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u101 Z1901 101)⟩,⟨⟨(R u65 Z430 65),Z2700,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z811,(R (R Z3258 u123 123) u128 128),Z811,Z811⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z4166 u60 60) u124 124),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R (R u106 Z2166 106) u122 122)⟩,⟨⟨Z503,(R u115 Z2850 115),Z503,Z503⟩,⟨(R u115 (R u84 Z947 84) 115),Z3578,(R u115 (R u84 Z947 84) 115),(R u115 (R u84 Z947 84) 115)⟩,(R Z1495 u94 94),(R u106 Z2262 106)⟩,⟨⟨Z573,(R u57 Z3011 57),Z573,Z573⟩,⟨Z1058,Z3763,Z1058,Z1058⟩,(R u96 Z1584 96),(R u106 Z2366 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z2379,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z598 u92 92),(R u57 Z3110 57),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u7 Z1146 7),Z3833,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z2511 u33 33) u50 50) u51 51),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z771,(R Z3182 u64 64),Z771,Z771⟩,⟨(R u121 Z1271 121),Z3885,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u56 (R u36 Z2028 36) 56)⟩,⟨⟨Z469,(R u56 Z2767 56),Z469,Z469⟩,⟨Z881,Z3327,Z881,Z881⟩,Z1362,Z2193⟩,⟨⟨Z529,(R u57 Z2919 57),Z529,Z529⟩,⟨(R u115 Z961 115),Z3663,(R u115 Z961 115),(R u115 Z961 115)⟩,Z1509,(R u101 Z2320 101)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2411,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z632,(R u121 Z3132 121),Z632,Z632⟩,⟨(R u71 Z1175 71),Z3868,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z1712⟩,⟨⟨(R u71 Z366 71),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z790 96),(R (R (R Z3207 u94 94) u122 122) u128 128),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u121 Z1280 121),(R (R Z4014 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 (R u106 Z2093 106) 121)⟩,⟨⟨(R u106 Z479 106),(R u114 Z2796 114),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u84 Z902 84),Z3437,(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R Z1389 u92 92) u123 123),(R Z2222 u123 123)⟩,⟨⟨(R Z541 u67 67),(R u57 Z2928 57),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R (R u84 Z1019 84) u116 116),Z3706,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z1520,Z2343⟩⟩,⟨⟨⟨(R u84 Z179 84),Z2427,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z701 u94 94),(R u121 Z3142 121),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z3876,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,⟨⟨(R u65 Z415 65),(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z800 96),(R Z3232 u64 64),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1311,(R (R Z4144 u60 60) u124 124),Z1311,Z1311⟩,(R u121 Z2109 121)⟩,⟨⟨(R u106 Z486 106),Z2806,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u114 (R u84 Z906 84) 114),Z3570,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,Z1397,(R u106 Z2250 106)⟩,⟨⟨Z548,(R u121 Z2944 121),Z548,Z548⟩,⟨Z1025,Z3756,Z1025,Z1025⟩,(R u96 Z1581 96),Z2358⟩⟩,⟨⟨⟨Z290,(R Z2459 u64 64),Z290,Z290⟩,⟨(R u71 Z740 71),(R u121 Z3150 121),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u57 Z1242 57),Z3880,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,⟨⟨Z436,(R u101 Z2729 101),Z436,Z436⟩,⟨(R u65 Z854 65),(R (R Z3259 u123 123) u128 128),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1338 u92 92) u122 122),(R (R u106 Z2167 106) u122 122)⟩,⟨⟨Z520,(R (R Z2856 u103 103) u120 120),Z520,Z520⟩,⟨(R u84 Z948 84),Z3596,(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z1496 u94 94),(R (R Z2274 u100 100) u124 124)⟩,⟨⟨Z579,(R u57 Z3012 57),Z579,Z579⟩,⟨Z1064,Z3773,Z1064,Z1064⟩,(R u96 Z1585 96),(R u106 Z2367 106)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2327413 ok2327413)
