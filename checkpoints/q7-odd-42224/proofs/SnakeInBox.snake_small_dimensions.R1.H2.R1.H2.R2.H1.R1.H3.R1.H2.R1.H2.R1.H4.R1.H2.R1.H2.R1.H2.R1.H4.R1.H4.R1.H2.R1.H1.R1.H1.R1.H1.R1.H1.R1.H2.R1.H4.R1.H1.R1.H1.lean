import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2076740 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (lf 8338730055520019054755) (lf 1630279) (lf 8523735147)) (node (node (lf 2214731789) (lf 116560447045686) (lf 2214731789) (lf 2214731789)) (lf 11068532859376786243596) (lf 14698569875) (lf 8255135803)) (node (lf 118207768879251) (lf 169328146415636) (lf 68725987057755) (lf 3482023)) (node (lf 2214846491) (lf 35738356244527) (lf 12986944728738332016672) (lf 3391803))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (lf 56628540153895) (lf 1044953874766020744) (lf 7315529777)) (node (node (lf 1543675923) (lf 123158187999296) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 1761367) (lf 1711436586065690716)) (node (lf 10330320810210796666888) (lf 101717107859607) (lf 123709890978005) (lf 3490065)) (node (lf 12819095703) (lf 96114251522628260181950494) (lf 61029942616103) (lf 3342663))) (node (node (node (lf 22541666230281) (lf 100066027552796) (lf 22541666230281) (lf 22541666230281)) (lf 10920688686960707141640) (lf 6241755149) (lf 2056419)) (node (node (lf 1946329107) (lf 1835104) (lf 1946329107) (lf 1946329107)) (lf 35737416622121) (lf 14564384981) (lf 14093884496544365527102)) (node (lf 7969822186296669536392) (lf 12953526425) (lf 9298167940976811344076) (lf 3326235)) (node (lf 53330676293649) (lf 140200551833759) (lf 1071983720075411622) (lf 3490135))) (node (node (node (lf 9887797112474236461060) (lf 1376296) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 58827831877675) (lf 6510223377) (lf 15638143161)) (node (lf 117108525670533) (lf 97318390276241) (lf 6376104027) (lf 17249050817)) (node (lf 10477894764999764770828) (lf 9224218816401005428890) (lf 140202833862815) (lf 3440941)) (node (lf 123705863905425) (lf 141300197728417) (lf 16040943843) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (lf 3020234789) (lf 15436792007) (lf 69826438324327)) (node (node (lf 3288604689) (lf 126456051843126) (lf 3288604689) (lf 3288604689)) (lf 130303739125925) (lf 12544200349672429731860) (lf 16980598971)) (node (lf 118209782145171) (lf 169328146415636) (lf 53332555767885) (lf 3383707)) (node (lf 2080595991) (lf 35738356211743) (lf 9445746397716005191888) (lf 3277119))) (node (node (node (lf 11074084997) (lf 100065759117336) (lf 11074084997) (lf 11074084997)) (lf 100617059360931) (lf 1794253) (lf 1657385142991847472)) (node (node (lf 10134659219) (lf 139650862661696) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 999917878962176198) (lf 141304224522429)) (node (lf 84122774184073) (lf 855785096552530070) (lf 121510733455517) (lf 3227925)) (node (lf 35736342749213) (lf 140200686117051) (lf 108203214755541699262988326) (lf 3260747))) (node (node (node (lf 92918464454789) (lf 123155772080156) (lf 92918464454789) (lf 92918464454789)) (lf 10920940892388331913224) (lf 15906513101) (lf 1859763)) (node (node (lf 1677893637) (lf 1884262) (lf 1677893637) (lf 1677893637)) (lf 26941055115281) (lf 1777879) (lf 141304358756543)) (node (lf 32437673631771) (lf 34638576050203) (lf 69825498701915) (lf 3522845)) (node (lf 106113677910173) (lf 1581121) (lf 15638257833) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 100067101294636) (lf 95118293082253) (lf 95118293082253)) (lf 10994736881380318601250) (lf 123159329734800) (lf 15571026104)) (node (lf 1237015) (lf 1466419) (lf 8255135771) (lf 3162371)) (node (lf 88521223397517) (lf 139101174472891) (lf 1008928926708973726) (lf 3391797)) (node (lf 8265006124671624773776) (lf 9445602264933595545776) (lf 9224444023324234498218) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (lf 10773096719422698307588) (lf 15638143175) (lf 140203773485231)) (node (node (lf 10805715085) (lf 117660227125306) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488486540) (lf 121510330785941) (lf 16846250171)) (node (lf 963870386419851410) (lf 65425170161703) (lf 53332555702301) (lf 3195149)) (node (lf 6375858207) (lf 34638576148527) (lf 9445746396616225063072) (lf 3440961))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (lf 819750800968704162) (lf 1679437) (lf 974899)) (node (node (lf 12013723795) (lf 126458065109076) (lf 12013723795) (lf 12013723795)) (lf 12819226795) (lf 999917328870719638) (lf 1139548160517701820)) (node (lf 101715631349911) (lf 106115288719529) (lf 123709890928797) (lf 3375385)) (node (lf 35736342732825) (lf 140200686117039) (lf 131407277777063) (lf 3375445))) (node (node (node (lf 92919001391241) (lf 139648446742556) (lf 92919001391241) (lf 92919001391241)) (lf 128104984289417) (lf 15906611405) (lf 8523800663)) (node (node (lf 5704425477) (lf 139653412798566) (lf 5704425477) (lf 5704425477)) (lf 35737416572945) (lf 15101272277) (lf 1153061708313116862)) (node (lf 10404369013426501148690) (lf 11585104749883086422042) (lf 69825364451415) (lf 3227941)) (node (lf 123708011454623) (lf 175926223028256) (lf 7449976939) (lf 3440993))) (node (node (node (lf 918828891648401540) (lf 117659287601196) (lf 918828891648401540) (lf 918828891648401540)) (lf 102815948431523) (lf 5704933395) (lf 8523849851)) (node (lf 30238650343447) (lf 417811) (lf 14832853147) (lf 3252619)) (node (lf 121506840682637) (lf 106115557073053) (lf 53332690051153) (lf 3522869)) (node (lf 6644080675) (lf 9445602263833815416992) (lf 8389501005) (lf 3408241)))) (node (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (lf 94569275629700) (lf 15637979273) (lf 139654017663150)) (node (node (lf 11879587985) (lf 138550948364346) (lf 11879587985) (lf 11879587985)) (lf 3288719399) (lf 990910679573217428) (lf 1711436586065690716)) (node (lf 48929945346069) (lf 11437512780695877238806) (lf 68725718556701) (lf 3211535)) (node (lf 14966595743) (lf 69823216705567) (lf 15504007331) (lf 3547567))) (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 5436448781) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 1753174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 53332287348761) (lf 69826975096895)) (node (lf 101715094446217) (lf 12416639145) (lf 139103053717709) (lf 3522841)) (node (lf 53330676293661) (lf 140200551866551) (lf 1071984270166999238) (lf 3539285))) (node (node (node (lf 1155085) (lf 105564391079976) (lf 1155085) (lf 1155085)) (lf 8560118009301034107016) (lf 1712209) (lf 7986667575)) (node (lf 117108525670547) (lf 97318524526761) (lf 14564368537) (lf 17249067233)) (node (lf 102815008776339) (lf 7010609527555859234970) (lf 123710025195735) (lf 3522857)) (node (lf 106113677893777) (lf 106115691389089) (lf 109412288176133265261609002) (lf 3359079))) (node (node (node (lf 1433745) (lf 138550008840236) (lf 1433745) (lf 1433745)) (lf 1417261) (lf 14698586323) (lf 8523833451)) (node (lf 47832447049751) (lf 12282388643) (lf 14698569883) (lf 3326211)) (node (lf 8117414157133615939724) (lf 864795044787617948) (lf 53332555800657) (lf 3473719)) (node (lf 15235063971) (lf 13758931077) (lf 139104127639725) (lf 3539313))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (lf 1351717) (lf 21878194247) (lf 8523735143)) (node (node (lf 2214731785) (lf 117659958689846) (lf 2214731785) (lf 2214731785)) (lf 97318390292645) (lf 981902380739747986) (lf 17114833147)) (node (lf 100615985504407) (lf 20669939748) (lf 68725718605909) (lf 3490053)) (node (lf 2214846487) (lf 35738356244511) (lf 12986944727638820388896) (lf 3440955))) (node (node (node (lf 4630814725) (lf 85772107743256) (lf 4630814725) (lf 4630814725)) (lf 127004935774371) (lf 1044953874766004360) (lf 1657385143260479568)) (node (node (lf 1812111379) (lf 1572928) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 103367511432038939215151174) (lf 208915598770268)) (node (lf 10330573015638421454868) (lf 105015642841255) (lf 139103322218715) (lf 3358995)) (node (lf 14966579351) (lf 106115691405495) (lf 61029808365607) (lf 3162443))) (node (node (node (lf 1188963496839159812) (lf 102265050841116) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 10920940892388331929636) (lf 7315496973) (lf 2056403)) (node (node (lf 5704425491) (lf 126458870415456) (lf 5704425491) (lf 5704425491)) (lf 3288719401) (lf 119311441764505) (lf 14093884494345342271550)) (node (lf 7969822190145161576584) (lf 12416524441) (lf 8265136760400524181660) (lf 3391773)) (node (lf 87046200935750735069642768) (lf 7084410014100092207262) (lf 1908841) (lf 3277149))) (node (node (node (lf 9887797121270329483268) (lf 126455112319016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 58827831861283) (lf 1513262256791060496) (lf 17181769944)) (node (lf 702645114753925252) (lf 106114751766673) (lf 6241869851) (lf 141304224555201)) (node (lf 10478164982626875818004) (lf 9224227823600260169882) (lf 140202699612375) (lf 3457325)) (node (lf 123708011454617) (lf 141300197695649) (lf 16846282987) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (lf 24741763391493) (lf 14027382981) (lf 69826438291503)) (node (node (lf 5436088337) (lf 138550679928886) (lf 5436088337) (lf 5436088337)) (lf 130303739125901) (lf 12544182333624451366932) (lf 17114816747)) (node (lf 118209782210711) (lf 20669825044) (lf 68725987057749) (lf 3178761)) (node (lf 4228112411) (lf 69823350956087) (lf 8302034753247350751392) (lf 3350935))) (node (node (node (lf 13221568645) (lf 102264782405656) (lf 13221568645) (lf 13221568645)) (lf 127005338427555) (lf 1925325) (lf 1657384043480219696)) (node (node (lf 10403094675) (lf 117661971955796) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 999917878962176150) (lf 1153060609606910172)) (node (lf 101715094462613) (lf 828762948696850582) (lf 139103053766813) (lf 3211543)) (node (lf 35736342749209) (lf 106115691372719) (lf 108203214782563847118569510) (lf 3342667))) (node (node (node (lf 9731907717) (lf 1277980) (lf 9731907717) (lf 9731907717)) (lf 101716705222823) (lf 14832738501) (lf 1728691)) (node (node (lf 5704458261) (lf 2064508) (lf 5704458261) (lf 5704458261)) (lf 3288703017) (lf 14564384921) (lf 1153061709118554334)) (node (lf 32437539397651) (lf 11584834533905444192282) (lf 69825498701911) (lf 3178785)) (node (lf 123705863954589) (lf 35738356162593) (lf 15638257833) (lf 3342687))) (node (node (node (lf 95118293049477) (lf 102266124582956) (lf 95118293049477) (lf 95118293049477)) (lf 96218878664867) (lf 1728595) (lf 140753059381432)) (node (lf 17044108140563) (lf 450611) (lf 14967087323) (lf 3187075)) (node (lf 121506840682651) (lf 103916399599773) (lf 1144037465621479582) (lf 3424565)) (node (lf 8265006124671624741008) (lf 9445602264933595545760) (lf 1941613) (lf 3244399)))) (node (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (lf 95119098552483) (lf 14564253833) (lf 140203773452463)) (node (node (lf 10805715081) (lf 123157785346106) (lf 10805715081) (lf 10805715081)) (lf 8707709974640019669132) (lf 117112149942421) (lf 16846119099)) (node (lf 1253401) (lf 11437260579116744491030) (lf 68725987057693) (lf 3244301)) (node (lf 10805829787) (lf 34638576148511) (lf 7181492323) (lf 3473729))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (lf 1035923583082487970) (lf 5436448837) (lf 1007715)) (node (node (lf 14161207443) (lf 138552693194836) (lf 14161207443) (lf 14161207443)) (lf 16040452267) (lf 1777753) (lf 1153060608667254972)) (node (lf 101715094462601) (lf 106115288719513) (lf 139103322218701) (lf 3408153)) (node (lf 53328528777241) (lf 140200686117023) (lf 128108608413863) (lf 3391829))) (node (node (node (lf 10268844169) (lf 94569274638376) (lf 10268844169) (lf 10268844169)) (lf 6789194545579406164104) (lf 14832738445) (lf 8523800631)) (node (node (lf 83418980732527781374738436) (lf 139654889193596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4362477609) (lf 123709622493337) (lf 1148555359906676926)) (node (lf 102815008792731) (lf 105015911276699) (lf 69825364418591) (lf 3408169)) (node (lf 88521223381137) (lf 1441187619047604256) (lf 7315742763) (lf 3490145))) (node (node (node (lf 385041) (lf 123156845821996) (lf 385041) (lf 385041)) (lf 129205167038635) (lf 6107619411) (lf 8389615723)) (node (lf 47830836387863) (lf 3959873587) (lf 14967070931) (lf 3260675)) (node (lf 6936696433977169445004) (lf 139101174472877) (lf 53332690051105) (lf 3359031)) (node (lf 87650737709102135901454371) (lf 1613893) (lf 8389500973) (lf 3441009)))) (node (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (lf 1368103) (lf 1044953874766020804) (lf 139654017630382)) (node (node (lf 14027071633) (lf 139650460008506) (lf 14027071633) (lf 14027071633)) (lf 4228259887) (lf 972894631594852500) (lf 208915598884972)) (node (lf 18143619768329) (lf 11437512784544503480342) (lf 68725718491165) (lf 3244303)) (node (lf 10671579287) (lf 69823216672815) (lf 15772442787) (lf 3178821))) (node (node (node (lf 13745036271621) (lf 139648178307096) (lf 13745036271621) (lf 13745036271621)) (lf 26940786663461) (lf 6241755205) (lf 811059)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 53332287332377) (lf 14093884496544902529118)) (node (lf 6789122479188201341064) (lf 12416639129) (lf 121510330736797) (lf 3195163)) (node (lf 35736342700049) (lf 140200551866543) (lf 1071984270166999206) (lf 3359063))) (node (node (node (lf 24740957921293) (lf 116559507521576) (lf 24740957921293) (lf 24740957921293)) (lf 1400875) (lf 6510223437) (lf 17248887001)) (node (lf 86321931657349) (lf 106114751783085) (lf 1843417) (lf 17249067201)) (node (lf 981871590655615122) (lf 9224227824150620029098) (lf 140202833862875) (lf 3195179)) (node (lf 123705863938193) (lf 141300197744825) (lf 16040960235) (lf 3408231))) (node (node (node (lf 11678236816) (lf 139649520484396) (lf 11678236816) (lf 11678236816)) (lf 11068262641749675245580) (lf 14295916691) (lf 8523833435)) (node (lf 10256777031044749778962) (lf 12282388627) (lf 9224371956933029675162) (lf 3350935)) (node (lf 8117414155484147122316) (lf 1135011022429847708) (lf 12986944728738600517712) (lf 3506487)) (node (lf 11476983971) (lf 14295801989) (lf 139104127393965) (lf 3359091))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (lf 2751766563) (lf 21878325319) (lf 7449927727)) (node (node (lf 3288473609) (lf 123157516910646) (lf 3288473609) (lf 3288473609)) (lf 97318390292621) (lf 1744981) (lf 16980599019)) (node (lf 118208171548823) (lf 20669939732) (lf 51133398294557) (lf 3514795)) (node (lf 4228128799) (lf 69823350956091) (lf 141302345490641) (lf 3522875))) (node (node (node (lf 78582687194285503361908741) (lf 92369177608216) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 100617059377319) (lf 745549) (lf 1657385143260479536)) (node (node (lf 1812127763) (lf 126456722931776) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 103367511432038939215151126) (lf 141304224768189)) (node (lf 10330573011789929414664) (lf 100617327796375) (lf 123709890977949) (lf 3490067)) (node (lf 14966841503) (lf 106115691405487) (lf 108203214782563847118798918) (lf 3195211))) (node (node (node (lf 1188972292932182020) (lf 116558702215196) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 10920940888539839889416) (lf 14027432133) (lf 2056371)) (node (node (lf 1946361877) (lf 138553498501216) (lf 1946361877) (lf 1946361877)) (lf 4362477615) (lf 15101272279) (lf 141304358887647)) (node (lf 7969822190145161560200) (lf 864792845495894168) (lf 9298167940976811278492) (lf 3440925)) (node (lf 87046201075363972919820304) (lf 9371810785588751483038) (lf 7047274537) (lf 3211615))) (node (node (node (lf 9887797121271134789636) (lf 138549740404776) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10994520702001000833058) (lf 15101206733) (lf 17181769912)) (node (lf 954846693886673028) (lf 106114751733905) (lf 6376087579) (lf 17248821441)) (node (lf 10478164982626875768844) (lf 106115557187757) (lf 140202699612319) (lf 3522861)) (node (lf 123708011454609) (lf 141300197630113) (lf 16040943787) (lf 3391851)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 2751766533) (lf 13356277897) (lf 13503584176538450182190)) (node (node (lf 82209907429036952849055752) (lf 139650191573046) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739076749) (lf 12544200348022960848916) (lf 17114816731)) (node (lf 819742003801809042) (lf 1499191) (lf 53332555767837) (lf 3211529)) (node (lf 6375596059) (lf 69823350956079) (lf 9445746397716005191840) (lf 3375425))) (node (node (node (lf 10000375941) (lf 105563317338136) (lf 10000375941) (lf 10000375941)) (lf 127005875298467) (lf 1925339) (lf 1007735)) (node (node (lf 12013707411) (lf 123159530176596) (lf 12013707411) (lf 12013707411)) (lf 16040468655) (lf 972895731106496662) (lf 1153060609606910140)) (node (lf 119307280507029) (lf 855785096552431766) (lf 123709890928845) (lf 3227927)) (node (lf 53328528793625) (lf 106115691372703) (lf 108203214782563297027211302) (lf 3178833))) (node (node (node (lf 10268778629) (lf 126454307012636) (lf 10268778629) (lf 10268778629)) (lf 128104984289447) (lf 15906480325) (lf 137454121795762)) (node (node (lf 1946329093) (lf 2080894) (lf 1946329093) (lf 1946329093)) (lf 35737416605713) (lf 14564384921) (lf 1153061709118554302)) (node (lf 50031738724379) (lf 11585104751532957909034) (lf 53332690001951) (lf 3457315)) (node (lf 106113677910169) (lf 1441187619047604256) (lf 1908905) (lf 3375457))) (node (node (node (lf 112711552966797) (lf 105564659515436) (lf 112711552966797) (lf 112711552966797)) (lf 102816082665643) (lf 5839167571) (lf 140753059381432)) (node (lf 30238247673875) (lf 483379) (lf 14832853203) (lf 3195139)) (node (lf 121506572230797) (lf 139100906021037) (lf 1144036915530088606) (lf 3473717)) (node (lf 2617548835) (lf 9445602264933595480224) (lf 8389501035) (lf 3285391)))) (node (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (lf 95119098552453) (lf 15637995657) (lf 139654017663206)) (node (node (lf 11879456905) (lf 1523770) (lf 11879456905) (lf 11879456905)) (lf 8707709976289488437388) (lf 121510599237781) (lf 2072701)) (node (lf 18143619768341) (lf 11437512784544503578662) (lf 68725718556749) (lf 3326221)) (node (lf 10805829783) (lf 69823216705591) (lf 6913024035) (lf 3506497))) (node (node (node (lf 13221798021) (lf 1245208) (lf 13221798021) (lf 13221798021)) (lf 1035927981531660455) (lf 6241787981) (lf 1007699)) (node (node (lf 12013756563) (lf 139652204838996) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 53332287348821) (lf 2089087)) (node (lf 119307280507017) (lf 12953526455) (lf 123709890863261) (lf 3424537)) (node (lf 35736342732817) (lf 105015911309487) (lf 131407143526599) (lf 3424597))) (node (node (node (lf 11342651529) (lf 100066832859176) (lf 11342651529) (lf 11342651529)) (lf 8560118009301034123428) (lf 15906480269) (lf 7986798679)) (node (lf 86321931657363) (lf 3288670225) (lf 1777877) (lf 17249067261)) (node (lf 102814874558611) (lf 105015911211163) (lf 12913153249393756520478) (lf 3424553)) (node (lf 106113677893785) (lf 175926222913568) (lf 7449960491) (lf 3514795))) (node (node (node (lf 148437157003280) (lf 1409068) (lf 148437157003280) (lf 148437157003280)) (lf 129205167022243) (lf 6107586579) (lf 8389615707)) (node (lf 47832447000599) (lf 3959840803) (lf 16846151899) (lf 3285391)) (node (lf 8117288054694580748428) (lf 139101174472861) (lf 53332690018385) (lf 3408183)) (node (lf 11208532131) (lf 178125984538628) (lf 68726792233005) (lf 3457393)))) (node (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (lf 30239321546787) (lf 972891882010476680) (lf 7449976937)) (node (node (lf 14027202705) (lf 116561118134336) (lf 14027202705) (lf 14027202705)) (lf 4228243499) (lf 990909030104334484) (lf 208915598884956)) (node (lf 48930482233365) (lf 105015777091751) (lf 105180088500219139439820828) (lf 3260687)) (node (lf 12819095707) (lf 69823216672799) (lf 128658297348258) (lf 3342661))) (node (node (node (lf 22541129293829) (lf 92369446043676) (lf 22541129293829) (lf 22541129293829)) (lf 22542605918217) (lf 5167947789) (lf 679987)) (node (node (lf 15944596496403) (lf 138552827412566) (lf 15944596496403) (lf 15944596496403)) (lf 1450033) (lf 123709622509781) (lf 14093884496544902529086)) (node (lf 7969714099905612644488) (lf 106115288604825) (lf 139103053717661) (lf 3244315)) (node (lf 53328528744465) (lf 140200551866527) (lf 1044962122311188646) (lf 3408215))) (node (node (node (lf 24740957888517) (lf 117659019165736) (lf 24740957888517) (lf 24740957888517)) (lf 32438747504683) (lf 53331750395921) (lf 17248886969)) (node (lf 117108525703317) (lf 106114751783081) (lf 15101272217) (lf 141304358772929)) (node (lf 981886983952621714) (lf 9224227824150620029082) (lf 140202833862871) (lf 3260715)) (node (lf 123708011454621) (lf 141300197744817) (lf 15906726115) (lf 3424615))) (node (node (node (lf 1187857) (lf 102266795671606) (lf 1187857) (lf 1187857)) (lf 11068532859376786292772) (lf 14698602707) (lf 8523833403)) (node (lf 10256777044239291965458) (lf 12550824099) (lf 1810525) (lf 3416479)) (node (lf 8117414157133615890572) (lf 1564735) (lf 12986944728738600517664) (lf 3522871)) (node (lf 15235080355) (lf 117111747289221) (lf 130307833036972) (lf 3424627))))) (node (node (node (node (node (lf 141839281831940) (lf 3219847) (lf 141839281831940) (lf 141839281831940)) (lf 3020202019) (lf 15503909063) (lf 8523735087)) (node (node (lf 5435957257) (lf 1490998) (lf 5435957257) (lf 5435957257)) (lf 103915460059301) (lf 51132995624981) (lf 16980599003)) (node (lf 118209782161559) (lf 169328146415636) (lf 68725718605853) (lf 3547567)) (node (lf 6375612447) (lf 35738356211759) (lf 141302345375905) (lf 3244351))) (node (node (node (lf 10000343173) (lf 94568200896536) (lf 10000343173) (lf 10000343173)) (lf 127005875314855) (lf 181426532859980) (lf 1657385143260282928)) (node (node (lf 82814444134824463330082835) (lf 138551351017536) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702699) (lf 103367511432038939215052822) (lf 141304224653501)) (node (lf 10330573015638421438472) (lf 855785096552530086) (lf 139103053766869) (lf 3178773)) (node (lf 1318945) (lf 106115691405471) (lf 108203214782563847118798886) (lf 3244363))) (node (node (node (lf 84122371432581) (lf 117658213859356) (lf 84122371432581) (lf 84122371432581)) (lf 10920940892388331929608) (lf 14832771277) (lf 1859795)) (node (node (lf 46731190542357) (lf 139653010145376) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605737) (lf 15101272279) (lf 141304358887615)) (node (lf 1269787) (lf 1531963) (lf 1826911) (lf 3490077)) (node (lf 88521357631641) (lf 9371810785588483047582) (lf 1908967) (lf 3277151))) (node (node (node (lf 95117487743109) (lf 139649252048936) (lf 95117487743109) (lf 95117487743109)) (lf 10994736874783114616866) (lf 15101206673) (lf 17181638840)) (node (lf 954848892909928580) (lf 864788446912512144) (lf 6107586587) (lf 1157564759124213952)) (node (lf 88521223397525) (lf 106115557187741) (lf 140202699579551) (lf 3375413)) (node (lf 7084274890716363292816) (lf 7121298999747529801888) (lf 15772442795) (lf 3195245)))) (node (node (node (node (lf 10872832132) (lf 3441021) (lf 10872832132) (lf 10872832132)) (lf 3020201989) (lf 15638077639) (lf 140203773485287)) (node (node (lf 9731940489) (lf 116560715481146) (lf 9731940489) (lf 9731940489)) (lf 6936768500368374268044) (lf 121510330785989) (lf 17114816699)) (node (lf 963857191877664914) (lf 34638307581975) (lf 68725987057741) (lf 3178765)) (node (lf 4228112407) (lf 69823350956063) (lf 9445746397715736690848) (lf 3408193))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (lf 127005875364007) (lf 15705260236) (lf 974931)) (node (node (lf 10403111059) (lf 1736788) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 999917878962077846) (lf 1153060609606779068)) (node (lf 88520954929289) (lf 855784546461073558) (lf 139103322218709) (lf 3277079)) (node (lf 53330676293663) (lf 140200686117047) (lf 131407277777095) (lf 3342673))) (node (node (node (lf 11342520453) (lf 138548935098396) (lf 11342520453) (lf 11342520453)) (lf 128104447385737) (lf 13758931085) (lf 8523800679)) (node (node (lf 5704491029) (lf 138553901154406) (lf 5704491029) (lf 5704491029)) (lf 4362477613) (lf 15101272277) (lf 1153061709118423230)) (node (lf 10404368998033204142098) (lf 11585104751532957909018) (lf 69825498701855) (lf 3178789)) (node (lf 123705863954585) (lf 175926223028272) (lf 1925227) (lf 3408225))) (node (node (node (lf 774704907479523460) (lf 116559775957036) (lf 774704907479523460) (lf 774704907479523460)) (lf 129204361732267) (lf 6107603027) (lf 2056315)) (node (lf 47830433718291) (lf 417827) (lf 16846135515) (lf 3227907)) (node (lf 88521223348365) (lf 139100906021021) (lf 1843297) (lf 3506485)) (node (lf 2885984291) (lf 9445602264933327044768) (lf 68726792478765) (lf 3375473)))) (node (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (lf 94569275629730) (lf 15638077637) (lf 131407344877742)) (node (node (lf 14026940553) (lf 126456320278586) (lf 14026940553) (lf 14026940553)) (lf 1433647) (lf 990910679573217476) (lf 68727732019293)) (node (lf 13745439023113) (lf 11437512784544503578646) (lf 51132995575837) (lf 3162383)) (node (lf 12819112095) (lf 69823216705583) (lf 15772475619) (lf 3522881))) (node (node (node (lf 7231862348606289805445) (lf 126454038577176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1035927981531652258) (lf 7315529805) (lf 1007667)) (node (node (lf 14161240211) (lf 123159664394326) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 48934106603545) (lf 69827243663455)) (node (lf 101715631349909) (lf 101717107875993) (lf 139103322218653) (lf 3490073)) (node (lf 53328528777233) (lf 105015911309471) (lf 131407143526567) (lf 3490133))) (node (node (node (lf 756688309946753156) (lf 102265856147496) (lf 756688309946753156) (lf 756688309946753156)) (lf 8560118009301034123400) (lf 8707854109071898083468) (lf 7986798647)) (node (lf 117108257235091) (lf 4362477585) (lf 14564368537) (lf 141304359002337)) (node (lf 120409073885339) (lf 138001528610971) (lf 12913288357382577635358) (lf 3457321)) (node (lf 123705863938201) (lf 106115691421881) (lf 7181459499) (lf 3539297))) (node (node (node (lf 1302673) (lf 126455380754476) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 14430150867) (lf 8389615675)) (node (lf 47832446984211) (lf 12550856883) (lf 14967070875) (lf 3293443)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 53332689952801) (lf 3424567)) (node (lf 11476967587) (lf 14295867589) (lf 13429788191944845393964) (lf 3482023)))) (node (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (lf 30239724216359) (lf 1044953874094915720) (lf 7449747505)) (node (node (lf 7674638256168252833928) (lf 117660629778496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468971) (lf 990910679573102740) (lf 1711436586065690716)) (node (lf 48930482233353) (lf 105015777091735) (lf 105181121531399715726917660) (lf 3326223)) (node (lf 14966579355) (lf 96114251527134608856825886) (lf 1892455) (lf 3227975))) (node (node (node (lf 22541666164741) (lf 94568469331996) (lf 22541666164741) (lf 22541666164741)) (lf 26940786647049) (lf 7315628109) (lf 13651140118577370775602)) (node (node (lf 1677893651) (lf 139652339056726) (lf 1677893651) (lf 1677893651)) (lf 35737416622125) (lf 14564384981) (lf 14093884496544902398014)) (node (lf 7969822190145161576596) (lf 12953526441) (lf 139103053652125) (lf 3277083)) (node (lf 53330676293657) (lf 140200551833775) (lf 1071984270166769830) (lf 3424599))) (node (node (node (lf 42334217805837) (lf 123156577386536) (lf 42334217805837) (lf 42334217805837)) (lf 32438613270563) (lf 5436448785) (lf 17248755897)) (node (lf 117108257235077) (lf 106114751766697) (lf 1777817) (lf 17249050849)) (node (lf 1286173) (lf 9224227824150619963546) (lf 123710025162911) (lf 3309867)) (node (lf 106113677861009) (lf 141300197744801) (lf 15906726059) (lf 3457383))) (node (node (node (lf 1140957193) (lf 105565330604086) (lf 1140957193) (lf 1140957193)) (lf 11068532859376786292748) (lf 14430134419) (lf 8255266875)) (node (lf 100615582834835) (lf 12550824083) (lf 53332555817045) (lf 3449251)) (node (lf 1302559) (lf 35738356244535) (lf 12986944728738600452128) (lf 3359035)) (node (lf 15235113123) (lf 116561924366468) (lf 1957999) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p2076740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28ce3c88777140528c62e386628e031c043ab48f591ea09223aac8030ea928be36f88c691eb23d43aa47a78f4e109a516c1b107a128ae08384ac945315cc0914a2786720ca2512c0cb144712ec0df8122941702bc5054a218682287e26f8666943b041c1944a1b868213343334a19867613743334a178d06233250ac3370651284e065848a825f04bc1294a118bf61aca105c20b04911ea63e186f5884e1bd43d44a0f80da0a52506c21f07220c52505c19b02b91cde3ea8736941323d439a4a0786da09cc149490f85da24320e7c1cf121d2816083832a93a7171c4e94a038cae088418a4a01859e17cc4ff49918cee0e5432989910d3527fe33b837f0d3627f648083ce92ab18dc318895493f719341b184790336056a4fcc1bf12821a6a3d1c45b08c2109c03087a3100a1c3a4fbc52f09a2127a4fac0cb06151eee40c87ba84330bdc1d1835c842f085c00582188dd701d438b86eb0f5a118a4f9c07507421e2638e87ed0f1127c604c807a8e4f001c06986e9100a1c9a2acc55908fa12a24f7c10300f527b61c583ce922f245c3bf49eb9212276a40bc81710321d9a4f4c8f71011178e2f1864c93cf037c24d49e5809a0fec20f49e38dd61e8c21349e18c06152c36049df85da0c0a4eec8070dd9276e338869a93b30bb418489090d35275e401880e93ab176c30c82b905660d6a4e9c4071302191c2de49d18ca60e2c30185c511b1273e0cf84f70ad51b0e23684a48d831b0c31686c0939b19f41a649cb8c6218dc35f49c9901e1ed640187b48b0f06542c349c78ca60e5418b49c58c6e1a724e1c74700f627060a983b706b91d1e1368746891b11bc281848c937f180c31147a58f4a109a4dec2f306fe0d3a3a3c3b506b51c16382874693771b5435749b987760ef403d49b78dae26d62ae86ce93671c243bf834e936309c41b049af81ba26b629e8477093125c61d289709357152c35f49a9832626261ae8361032e262216cc2d900f5269e1b786ae934b0ee41944997868617344c746ff89ae037409e46fd84f60a042e98268807b00f437e803b104a1bfc1a0899710b11bfe01e803b0dfa209426f86ff107a03a40428083002e005401c814303aa261c42c49a38c8e12624d0c4650b21267e1ba86ae933b1394271857e8dfb03a404380830076005c00a8019132e1bf24c8c6bf126220224acc50b0b051ede37086648dfb25dc41685cd067e25ec4178959060e1dbc38287b713221bf24acc2e905d60bb44ce46fd92b219ac41c86e51066142c37e830a933b20ac414876987460ca237ec7690ede1bf438287cf0f6e160c2bf848d096a151c23584ab1061266e112807a933324542454997810a020c00b8015130d265636a86629327256c1e9499189661324245846d1061263e26f866a931b2454184498b85fe0bf40074989856201ea37fc03d0dfe21823a1c80d0e85261e1ea897992b60c2a494c7690dfa24f237fc5cd0dfd1d16226844b0d551bfe01d897712f202140418017002a1bfc26a866906720f54414878f05d624a237fc03b0106005c00a8019002620bc37f87450a3220cc41c84db0dbe198a336c4dd0cd9261634186aa93071a3c1b14981880e12b24bfc6770d3925f61a189688b0f161c0f449798b9a00ec4bb882d067e00ec4bb882d0026006400a8017010625e4417897b89aa19a24bcc6ff0e8a1464419883909b625624b1c28112c61a6a4bbc34309be25d62e6866892e71b843334971874e01ea4b7c22507560cb24b6c2ab12d7065c03d496989be19a24b3c7010ed91d1628686ff82ca1d1437f876b0f6a0c2431e848c92cb137c4ac47498e0e1d224b1c8110ec71fdc3b1496185ba01ea4afc47909311116210841f088a0ffa4aec46d09151cee403873a8ec31dac401876092b723743c7475b900e1d6a336c6df0cd92566370866c8ebb1cfc3f6875c92af230446688b90aba1a0c36545a38b461af24aac935079d254e49887cc92a3067c0ad494f8982199a4a6c3950d7d252e03a84270e32201c3d24949885a15124a3c3270656068408749458a6212624a1c53d0d5d250648083d48fa71f543e9493f89b219a2405c57d101620343e7493d8f1e0f5249dc477095924e647f87f0926f24c43f749358d7a247e48f88168efb1c1c3be49338a1a06e42be49319032205a3eec7dd10062072497c6890c9924b63018624925706c41ea49298dfa1da418049278a7a1ac2492c81d0eef200c3bb4923903a1efe40187be924311e4326491f90321e323b8c7070ee1247623b84a89237049448cc769101a1cca48bc81910112456483876e9227035c23d84989223146434e490f83c201ea3fdc7fb0c7d1c2e03a80450e2e2014385471f8cae169c31d83188df701d437d871e921b0824181490b837e0f42484c8e1101d241e38287b6920b0bb4182490387a224063c788ff901a202a47ec33b11f7136433347d990321f6247cc78d11ef20643b948f590061e42479c16502c60174478c14b029223be00380750dda201c38c46f1800e1bbe37886ee91db0bac18247978e0e1e5a475c52711d314e421748e78f1e1ece40687b291cb001c21386ef10021e9a471c52f0d55238637f876a91bf19dc34d48dd901a1da21aac36b06aa0a420e5c1db039601ea46dc37103ba0fb246cc2210b4e18ec18a48d781f215341c484a50c7a0c5a46ac2cf079d) (q (ReplayFast.packedGroup 6 0xdfc58b475d904609e41bf82eb02be0ddc57b86df0daa2b2c45a8b030ca619f43c688f70efe24c44e387df139a0d3c35f86bd01da03c410f821d0baa13940a7875d04cd2b2e1bf82eb01960c143b388dd11ee1e3c1e881bf1626231a411c37f05d620bc5658823019e0c1458bc8dd0f1e2c5616983ce95970dfc175837715ee1b5441d867d05a627b43c6878f0efe23741a78305028e2b2a585c4af095a1b1458a4b058b8e2aa62648662912f1b7c36a8893113606fc329838b05a60f4c3c688f70fb224c44e88897160a171c31b89cb0d7a151c55485ff09922c2a58ac6470b712c0e58188ac96270bcc1bf8653062a086c4e380e9140628f445b89d311852c462e385ba961f116c4a5475f8baa001e003875f04cd2c362e185eb0b2211643154b0b880e2c262dc8b078c8e12a2582ca3d062a0c5c5748890960706fc580c2d307a52bfe16383ce95fb101c20e4afb880e049c091803901d2107c4c083f308d6122a543c0c7024e048c01f804115f614342748a8706292bee46384e915cd2be61a2866695ef1abc35986850d0e2bd62fd842e89d3087c2744af3872a194c17988f70efe24c4572834f0d7e0d7c0a687c70aa92bc651e87a506fa151c3674aef85e6194c33e89cd069e1afc12f84e50ddd2bb637086df11412bae12e88ee89d30874527434b949e0e4407680c705e61be4527825d06960d3427486350cfe122428b8426941328240934ae981d2086c4e94ae78ca60c52572c2f3043e097418a862d06992b8e30785b895c3066c057811095bf0dac034828e95bb190c24c4adb858a17b44a54ad98df61f2a567c60f0b2e17a216cc2e105b12ad61d1836506660f9c39c810315ad2766138873d085d270e17f8ab5085d260e17f8aab0a760554217869106b92066233809e901b0bac3f1830511ba1dd2403c69309f5201617b83b913050a2e1458289006d200e17782f10de1200640084530522113c24e480188a2113424e47ff82a60edc1ac47fd85ee0ee43fbc68f06b51fd61b282db05c61fb64b8807b02a60d623f3c2fd06c11f96325849c8fc70bac18b47df85d60c523eac273085d1f261b589c28f8319dc4ec47a58cb22b3a3c5c2b915b11be63c586f88e831e2c3a047158f161c52003c7c9000d1bce3f686f28ea320043a8472d90021cb2394c8010e511e7e400879e8f33201c3d246ed900e1bb23c0c8070fcd1c46403871080eb201403a47598f321d623b2c7990ec91c6e401871a8e2f203438b474d901a1e02381c7d50e0502363ea808c804b1f5401247258faa1f020f9c7f703e51c8e3fb87f48e431fdc3ef45d990321762053c819014d18fe3ff863e8e371ff431f45d98fc6176238bc7e50bb107ce3a681f2814f1c8c05347038e4a029a046c721011901d638b80748def1c6c03a40258e060092003c6f7000d1bce37980068df31be40034ad98d8e176c30c439f85a60e7a550c3371541270e17b89c291af196446b4acf896e2b3a56bc2f7065125961a0896493a713244e949e589ae2792503c5f9140d1d1e17b87468b0f026c2c349c785e6271a53fc2b314fd2b56233807a95a7294c34e46dd8dba15742c64ad1880e16e2567c46d01ea12921afc35f00e9277600389dd0e552abe28c8aae959b0bc4177820d0de11bb63768006959702ec0bb4ac98272027a3c2c7990f091dfe40c877e92db02644b6474f864e04c419746e9800e084437488050e9d1fee40c87fa958f030c4774ac584e20d6a39ec69106b51bbe0a780070dde1cf2561c4ab0c8e16ea560c10b065113be27784eb0d9d259e4b3830488a711442298290957f1a74484830a948f291c34e4abd80aa051255dc2f715730dac55a4ab785ee2ad6348827306b52ace34885db0d99154e2a9855112951d2e03a8717100a1d2a558c60f0d992abe0678a828f13088430185aa8e3b19c434e4645880e12ba1cfc2c305aa0e7c3c4807486bf1fb438e435986be19141ac4aad85d6280a555c4ef09e20d72554c8931136152c4484aa7860e1d5c1214aa5820212aa551c46d09112a8619483270206266a54fc107027d1dae338876a953b068403d4a9b89da13ac2544a998896111c20d4a978c9612aa54ac3ad075601ea549c20910c12a46175890c92c30b944b04a8f877e0f0403d4a8d820e050a545c0bb06092a261b383ea950f18bc2444a858c6218bc5364a838ed60c124ebc0e909551dae3b589d70d392a060748547095529fe2f2827694fb084c138828e94f709c41004a798ce21afa53bc06903a605f24b7c33112dd29d625684af08fa15aa539c8d10cae2232538c8bf0cb22232537c4c7095529b61828915922a1222535c79707a11eae289869c884f1eac2134a698976032c5324a678dce199a532c12714c724641824a6185d60c6252fc2cf14a9297623b84bf093125ae1958329056a25aa4e4ca5713921a7252dc4df0b9a015420f4a598b2616544724a578a16122252ac37f05e60f3447c8a3c948700e45214a538c6a1222528c2eb0605293e07880ed11dd2936175830694970c1c4b3c63d09111d5e4b3875694931a84523c9c90911291626386669487086c1234a418d3628fe49c862a947b03d432c83168e730b8c16d807a8e6b200c39a47078e0e1ce238cc71900e91dce48c81268e131dcc384878d07a128ee1a088fa94730d0c47d4a37837e231a51ac4d90931) (ReplayFast.packedGroup 6 0x226258bc3730879007e00f88ca96270bb45654b0d8c06193c35d4b0981d2048a577c46f09fe12222bbc6290aee1b02563c9370c49007e00f88ae945b256c18142c9870a28b2075c5ff0d99029e06281b115e5007e053801e80bf08244fa876d0ec61dbc164828104fa017c02e80ea946f0a0413e806104c224b64f1870e90db0cd421ec3f107d60eb439c401f906a007c51b80cb15de10cc185876f120e10f415e82cb10da21a419a866707e2136c2648375158d10f641a80cb146e007c577843306161db4391876f0ece2c244838931114624b41ba8887066a199c26d84c91172212c21e88c0958f20fc439843d10e124b62e186af125a19bc50b85c711120cd433383eb09b613241be8ac6925b1acc35785eb125a285a584c88715f6228a581c21b0e0703a419740eb81960bb412f825d04c21e9c21386f10df611c40a580eb0e052bee19a866495df28dc57b83731145255e482838515dd10f623689aa8867082443a401f946e032c169801f160606fc0d581bb112a170c16980cb120a1dbc3b688dd120e1c8c3c783cf070a0e0450b86ab0bd618ac31285ff12ae10f425b846d142610cc37549578942255a00fc2d3146e032c58181bf035606ec0d88afb05a6032c482876f0eda237448387630e461e3c1e783850702285c35786ab0bd6212c1bb8aa9003d2c0e579889495f7224c3d1c4db0cc5007e21e846d0cc6136c439871904120a0438884b7003d10f63d188b6803f284c00f843d00c12bce494890495df256c1e84a37946e2bba085c10b09592bbe37088a2946f1b5436f80cb05a628dc44a4aed8412261a574c38d071e1bda51bc90511ba1e3c1e783d5070a28da572c67d070a1d32563c5c711761d344614a878152043a542c1bf03622122514c46d0976288c25287318f761cc2085c10b0ad612a24d5c4bb018e143424448f1856a08ca44dc67d0e99226633e847490ef16e42de82b70c3121be264866690a313fc2848426904f19f41c287e9879e247c23a47c5838208141068ac68ebb18043cc474d8ca226aa36ec4c90c3b171c33444758c9e180c35e40a7814e232a1cfc6f70f3e10121a5c0f508da12ec3b3876f0f761cdc48387a514521222053c0a711290c0602081bd024d029e179839f106a0d2c1ca889b142e1abc35585eb0c3a22743ae886f06ea082442280c506021d9c3b6876305920b2c1c983910df61bdc179828104fa017c02e834904be098421386f1149e11d4053461d872a226c50b86ab0d5e0df417980cb15961d9c3b7876d0f761f4c3b187230c3a0dcc1ba86dd04121eec2f5839107260e541be82f305960a0413e834904be1d3402d805d11de11c407680a68e9b214436786cd0a8e17fc3d28625108e170c55446dd90f620fc36785470f4a21c44da8873097606cc286857c8c3b0c341a288a90d9e199c2a387a515d90d2e17988991606187450b86af0d560dcc1ba85eb069621bc4228209018a1d3418087750ece1dfc57282cb05e60314180876d0ec61d9c3bf828104fa016c02e825f149e1f8c31688f1069d0d2e50b86ab0d5e0dd41b982f301962b2c3b3876f11ee1cdc483834b0f890b26164805b05010d2e1798acb0ece23dc3bf8ae5041228f43b68763019617ac165828104fa097c1a586dd00b60174478834f0c5a293c40647a389b62c3433146dd9092214436e884686970bcc565876d0ec60824165827d04be0a043b789070e6e1d9c3bf80cb0f46016c02e81b309760d2c09147a389760bcc565876d0ec60824165827d04c20a043b388f70efe2b9450187230ede241c06588270c5e2a1424584ff0a12007c3cc87a30fd21834313482785e623dc51e8847140621344068ae90fbd1f1651e887b10e220fc3e288730dbb131c36e47c5940621dc51e8871097606cc26485c715f5187617986530c3a1d7443782090e9a1dd451e8a03138e1f7c4558ae911611d3646e874d0602209c06288448c3b19f432982f30eba2b2c3b389310d7e23dc3ef821d138e03c407686bd147a1db43b187010ede241c39b877f105618045798375139a0d3c2728a870aaa1f143e3873b0eb60d7c0a782670592010402d8209049218741404a878cfa194c35f82f3069e13944e380f101da1ad4543883f029e2bbc39f803f06be06f45344af38cfa194c1798acb0ece23dc3ef821b138e03c40748a03147a1db43b1876f120e1cdc3bf86b50d6617ac584820905960d3c140814700b205e4425805b15e62a1e25d856f03662a1a584c87113a621da581c89905e60c3444e83450cce2b2c3b388f7147a2bb6264889e916b0b2c124489b8dc21b54454489985e61b8457686d51152194c33e88990eee207435f86bd0a8e152c2ff8603113e229426484070b8e2c2244cca3d1406271c18a889f15d2229244bc5fb112317e4217488f8a12160a415c653043e181c18a89250d79209e1ba86b30d5e19bc3428687069e051c0bc8455085d1d761b98af6873f0e7c45988391132032c1bf8b1712090e7e175875d111e20ac0658897073e21ac56582c704121d9c46e89870f761e3c0df83cf11260df41c5889b142e1b3c4da85470f4a22421cfc2eb15ee0ddc565884311ba06c43c783d107aa0e2c1c4839e8ebb0bac1bf875d104e22d4565890d10dd209e413882395fe1e3c46e890c8ebb0bac411875d116a2b2c42280c506092b2e0658304916b))) (q (ReplayFast.packedGroup 6 0x32c48d8aca98971b64624c5cd0cc52d564988b54988f0bac329867101ea28f440687750eee031447f881d13b61a7453c86bd09c210fc2e8851c988b29e4621c91f1215310616b8adb8be22b6a61fc5010a1e1e6261ec21f043a23ba11ec23d024930ee0d1810c982b0c1460a869c8b5323dc3ec83190b5203a420084ac9617101c58549538d7e254c2be4c3988ee13045c3893b17be068c24c84eb0ad530de281894a817b02f43784ac788ea180c5634c359846205434e4c2385d61e5c3b8877d18460f3a619c0dd093d30c62e48668985f075406e813e985b1404615c6750d3930a62878c278be21a8a612c69d0d3610fc28087a698470c5411d83029843194c33882eb18460c5411d83030ece2384498880f1841308e33887750eee23fc40e8c218d3a15cc53c4c1f8c5628fc52087f90a02143c339879718353076169824298370f3c1ea8b91070e07044a54c1985a207041ea4ba587162e9430182d312a9305e36d88fa8ee71dcc1854c15817613f424c4c1386160c0c064880298231c6437b86ed100602fc1824c0f89aa2e0a51fca3f0d4530362f986a298170ce43ce49158196245440a880f0ee21ed44b349158196271434e8acb0c6a2452604c38d071e252a302c5c50c0a18a2603c339180b17344bd4c018bda3002601c2c515b6252c600c6730d352ffe33886030d752ff65f9849f09320fec5fdc47b001d2fe630386011295272628589c897ef11b40658a569017202c34e4bf589aa12625f9c0d901c2003a5f8c5c90b7d2ee65dc87ce97df13244ba4bed860a2b341854beb8f1e18dc46e830297d30b4c4a04a2b820e28ac257864b0d920ca21e2c4ab06560ad40d283c4823b202440a89310f2e1dc45a38b4f17d60834102811d060a18c440186f715d2061c1e8411d817e04743788be897d70c2c18180c9023a200c5f4cae907a12f9e46e830a97cb276c1c5890297c7180c5bd4be185f208b41974bdf895a12a40d18bdd815204325edcbbd12152f0e5358820958311d431985a48ebb1e443e887f3103a0f4c360874d035e070430386010cf6252c3ae8b0f087e15ea3bdc2eb071603d451e87258ef61ddc392881d178529d625784ad14ea192c0d28ac097b30b5c1ea4bd58cf22f525ebc477092d2f5633d894a97a71fbc3144bd18b2e19325e7c0df093600ac0a04bcd8a4e12625e5c67b0d752f261fd849693cf0fec4f34b0f88c22c3a5e3c0f5097228f431e84a4978b12e4485878d0f7624c45e1c4a50c6a1d32253c401094d2f065318122976b0bac5da479d8b9219921fac3f50df21e725dfc1b9019e0f545dec95b06092eee34385270d5d2bde26a8a3090d72bdc4354bb98f66122250fc33b143d2ede0df83d2976b032c1a58aca97671ecc3de4bb184422a9a5d7c4db146122d63b6870111692eb626886629757256c5654ba991ba2b2a5d3c0cb10192e96169838b146627b2398c4a50e62048a5d1c6df16d52e860d98122973f17fc5cec6d50d992e6e492847497331e441e64b978a5e1b7c3574b958daa199a47ac8f507a924e632584988d3f1a7c49c8626972721f433b888a97230e245c7c1af07a12e360a1814103a6039a534c1bf14d12e2e391879297130f444ad8b12970f130448e4b85856a0adc3664a098192261c1ea8017141109de1578276933303244cc81270e6623743d983070046284a4ccc01700322662562c2fd15892d9e17f815506b91e9651e8b670f4909de0fd827697070cd43334b8185d60e2c18b476985ee1da25a6c20d169926664cc83068317058c0b2818b00c61c4438c4b7f8f3e1e9a5bec7370fa6048c540857c8b5716ac3908778816302c40884ad58b1a16442b08ad493df0ccc54a8327065208bc4f740f385f20bec00740ef81e603bc477494192821a8a49bc6710c06193c35d8623926e188a308c6110d992dee4ed8b79927218925bbc3870e312dd639a87d096e719442a586ba96e31a6c484830296df2c4c5b6c90912fd16e62de85b9056e08c25b5c4c70cc51d061a780a50ba70d341a785d3029e1d042134b698db213125b3c7250ef52d9623684b70a161a6440787b516c7032c2444b61821211fc4c0495d896e2572495c2d312552d7e25b8aa292b312ec23081bd12b12d761ca82f31136249451e4b5b8db619925acc4bb14ad2d5e17983951406249444c439387260e4437b4b558a8e29e25a8c38316a20f425a9c67712212d460c0834e941b0bcc5064b3985e603c459c44c58aba13125a7c2c1071a0f3a5a6c719169708143764b4985e6280a5a3c2d1168b06ec1ea4b438c021af23d4c3e715821ce228ec7a90a3906260c4834e968314542f88698967f06ec57944c5898a1632105c2cf10a500fe01f820a89d30c542748316967b06ec37b4b3b8c6a19fc340843b084d2c0e581824696730e4c18b4b37870a2c5259ac4590b152cce1be86cc9663200c3d34b2f841a1bc45744b2d808206ec09341b7836e160a3aec62b0eba118438c4b2b83720f42594c43b16492c9e27f857c8877122421d848a964b1bd43e1851e964706ac1c183d096430b041c083ce811b06f404649dd93ba03f23cdc0750e321e6c37684710912122c21d83f4830f06140c386be838b1d2c0e2408d80820b54230808c8ebb18ac312845b0eb92c7e33e83970c0e1af200fc01f10c12c76264885c9637032c4ab4b19870a) (q (ReplayFast.packedGroup 6 0x14c42c5409799ea025c63a481999ea0df437fc8a305a609243aa87911629188e1b584d519f60bf4138864306b60a342498d0106c2067468882910bd6343c0fa86470496002c4d8837d15be107422c8449085e176c689841f0b82170c63a807d10321bfc3fe83a31172219c5c588a11152188c45246ff86fa2b8437f89370752345c42f885d10ca216442a882505d6307c0df8c5b1479345e4518b8b85a618ac5c583ce926f233449b88c5117a233c311c54b0c06188a49bc8b9118219c43a6881f0e4626fc464486790be2174432886710c6152c49b4c7588b217ac1be848512e226e464087c9117215bc2988c751146345c169886510ce215462388249a2f218431587f91a2b1e5c58a4d13881e16ec2044d1189aa25b4155807b012a0274249841d884610742e384089a1f0dac26a8cfb0c8e0bf4138864306b60a341258361033a340414782b1040225b43fa807b012a0274687897b0b8e102420e84938926123c0be4d0f863a2b8437f8344849709c417e8c05042629f412582009a1b14c426886d907760ee433381cb02fa03741d483449a172c543c68931119a19c423a4d079a0e342c16988649a171a8c40a87711a130c0c17588869a0f232c1e786a10f1d3416169885e9a0719c43a64d0188ee130467d4cff85d628f2146c271001626c41b582fd00da01a421789711372166c3f38691033a1f241e382b105720a342f44cfd85a60f4c3c6893113c2233256fc00b13620dac344853d112e1ac24a3c27106d60bf400687ff128e0ed40fa8adf00f533ee00589b105fa33c4217859b19f31a443264cf7910e23245d288a299e70aac6794cf590c217144644cf38fea0f1a678c3f70a76125a677c1f503f608ac56f87ec99db0fec070849a99d703140d8898699d303bc0914ce78daa1a0c672c6ad08a21aba43dc6d910f5338e45486d91141223644686d9110933861ca8ae699bf237447f89c5060925262158948819b033440149b186d6055c349898b13611fde1d487f699bb14dc50b86ae99b70d0407249eb93d60c2a4d9c147136533663d98a4a8fcf1a443f34cd78a7614a4217473d8d26055c1ae45df8bbe1cf254ec3f107d60aac04a8a9c954b11fc5524cd586be1cbe39780fc99a72334668c38b110d047641a88cb10c2047434e4ccf85ee11dc49d8b870216273c349892109d60d8c0ff8c9e999b23843c88cc89997143c3514cc985a63152663c20d040a1bc23a5c8ed0ece23dc175880d062a060c10f81c38e96070a53dc2fd0b32084c53d4b818ca62e02662c0570889330e175838b17b5330628680cf08da12d4536480782ae201a65fca17197b149c3554bc58ca22f1265dc50b0ce21a74404893116e612d43dd846d0ca2152c25188130fa61d3415286c3031e15f42bd808b0dee1e7c30184048ebb152c3ae4c0385ae300a5e2c54b1789325e3288c96978f19645e348d98cae236264fc647193d1fb61b387ec93b30bf44ec4605858618125fbc4bb17ed32e619c8c3098ef0d0c63b49a980ee26a260bc341182d2b3e3458ace95c7165c5714cb7879e0f541c081c10ded20660348818996b07ec1194c1d8b8a3072659c4eb0ad932c61218caf8eae0c0a632cc65022132b6139836099570dfc406458780aa05142108587028132a62fc86ac994f03d425c8ba099370c1418180cd16951c2638487de8c432424351461f80ee0144088814285131484296842e850f17cc64d42838c42187a004c067001200d4014828705060a241ae809f08ae05ac0ad4ca5834a13cc2b54ca387460bdc19346238c461b02208c4b1082212aa650c2f7044a0ed41934c9f892e126401980a9001d32760578328993723fc3514c9986d605540bd4c978a961d3431a84a2992b0cac0d0832699271a3c1dc86cc99230bec0874c8f8c5a1a6a646c0af1009322e11283bf064d322612a802904ad321e2f0864c990b17941b1426384c61762641c2070de1066e2f989da815f02bc0cd460b8c9e0e3430586bc990311242344bb9837214345dc4c7f889a0ffa209c89f059e21c2059c8a3059e21d2024c5cd0cd2089c12b84130b7e02cc0244bb38976152c5fb8bb30d8531f61f382bb18c131ee36a866497732ee42be4c798cd2199426d86e6905f20bc41988ad097222aa419c4bb096e22da417c82f106612d44184c778b9a015412c461f961e187c2ec419b8336043a63ac0dd09ae127a639c55b0d1a1b3a638c9e90d3931be09f802702852fc63b788e1120e203c56949f18a322d7a3d5c56d0b15192633885131015178e33887aa81670bec19382b90d8e0cac05986490bc61862324c6490b2e0c9c36386188093089c2e48bf10b7a19242cc832b064e003c0d082b9009201ea350c8dd11fe0c0c31b86a089f718d435d4193832627c2158c2b1056a0802240c481015613ea11ec23d063131b6529869885cb0cf417282dd152a01ec635c103065930ae08384c31275141e2838c2a98d318dc34d4c67866e040c0a14c65828a06540a04c638aba12a2060c0c1060931860ec81c900f5317604380830b01046e08b811b18b9317e260866898bb2ef41e84c5b8eea23dc47f878d18b30f4456dc38915b614042878c0298af19cc2f7869a95b71a74351867515b531560df83d49897131c6254c538db2198a628c33f1809313e37281dd07e1313628584bb1229246e25b80f505d6) (ReplayFast.packedGroup 6 0x1a7440a877103960c2a04cc27106d6002c14681170ffa1ffc12580570256025c21586150272084c1be8ac50c820bf4006820305260b9c63f84510892025404c817d01ca0cec56b8107025a107211accf510c20af4451837d046a0ac40be80bb130e0c2c0c2876d11c21c04407824904861a7460080830542252c28188ae8563064c154874e846b002c00680e5046a069c0be42359146261c0e5c8af019620d2095c36b04e20a3402b81170ffe084c1be8ac50cde10ac3fe86150272092c0fc809705fa0a3c22981f510c20c9c19782bb00f604ac0be8a77034e072c138828f04060a442f58235113a20b445488a0846b09c414885eb05a62504460850b115d04ae005800d02560392109c36b051a09c408b87ff04961ff402b842b03f2185409c88610b76228a09cc3a30271045e02b842b012e0dac0058271051a0bf400681170fea1fdc14884530892185409c897103b2027c0be805301c904e6138836b051a1fd414781f500ae0a442248453012e002c0068c7d05761fb4630809f02fa04e4072411780ae0dac138828d022e08d4158896d0aee084c125829302a615e22bbc11710c10e964ad88ec856329f44304235822e0dac138828d06b2054c11a411786d609c414682fd0562045c4648cf7110e2334347835b06fa2c5447c8aac8563228c44388c9055708841758caf1839015e1b5800b136209c4146842f13b2166c348837d00ae0a4c14885e904061fd415582b1074a186c3fe88a3162a1e3c46e8d08874b015c138836b001626c421787e702a60e9437f42b184e20dac00589b1085e1f9c0a9828d046b092c430405786d60a34138800b136210bc3f381530496015c430411786d6080c14787f51145015e08b88a3001626c41b5827113b20df40fc82fd0fee015c1d188871192233455686711735045e00589b1085e0dac14682710fce054c125886103f2002c4d8842f0bd60dac14682710fce054c12589d906fa166c17e822319ea15dc10082b1046a1ff408b45bb9a16232208bc3c9022e23222bbc57706d60a34138800b136210bc3f381530496088c67a82d303f20f242f589d906fa1a5404b800d02be080c46481170ffa26e403e8d0709fa05f405d80e5022622bc443850b130e195c3a5457786d60a34138800b136210bc3f381530496088c67a81f9079217ac4ec837d0d2a025c4b6828f0406232408b87fd1a0e22bc1dd850b0637072c4604313863618c418942e7851e080415482e684470e9402b859903f20dac138828d05fa088c10182931146221c2f582eb0c4615da111c223074a0dac2dd888705d60c0c4708791162a188e1be8cd30d1e2b122ddc0571145088e11188608aef0a3c10082bd04360f3c3c6878f11ee23fc6478314874b166404b800b13620bf4006822d0aee0e922b6c671126a2c521d2c36b04e21664116828d05221ffc3fe81f90d2a16ea02bc2fd04e20a341b5800b012e1fd41d28057052233bc3fb8599001a1b9462788db068203940b983570c450e9602b809700160034138836b051a1fd44d881f90d2a0e940be80e5052233bc2cc856d0892229440c878b162122961f683f1159225c22b6c00b04e20dac14687f513620a446778599085e176c58843a588a6150202bc36b001609c43fa8223051a025c1488c7f0bd607e40ee81d518c207646408057074a2b14337856d114922a6065850b09761a6440a880f0ee21ed452548a5918222bc41a8b651171219e48c81229033002c006817d19b60f9a2ddc6c7001a171c2dd85bd0bb6101c30c82b918f22f8419d810e8dff09c4146836b0522002c4d8842f13b22b3c67941f9801626c40fc889711951b1e19a8ca28c472754588457988a205e20fcc1f9119515de2e385bb0b7a0ab420384830c9a1a4434786188ae323dc4988b8107ff2a0435f41f986d61a24358836b04e20a3414887f50d120a4c10982fd06b60aac173809d012a07e404b800b1362003429f83ff085e17a435686c70c361934241856d89922bf2249c33b14090f663c887f30aee0f4a146c00b13620dac036828d13b1088e1118a7a84970b6453e4117822e342c45442458d12250a08bc671158e0b4c451409785fa09c400589b106d6340426a8cfb0c8e190c1ad836106fa0a340ce824b1a1e07d46888291048a025c0d3816b02ce127c08b86670cc60f6424984170ada22e42c488c110c2232467e88a2822f0dac17e827109aa33ec32183610c8e0d6c68781f5051a34040ce8d110522091404b824b0bd6080c1be846b15be0f7c31189b9077234340e988c919ea218437f8d171182228c683883505a615e42b888b9079e19543c6878f0f762f9c08b84a48c470bf456f827106d6135467d864306b6191c146824b1a1e07d46808361033a34441488245012e188c1ef86e703ae251c4308cf71199188e1ef84930dce075c0e583b50689124e4dc83b903a60d12122c5c715ee1e2c2dd40978c4600e413882fd06d6135467d864306b60a3468782030c8e092c1be8cf5012e0ea437f8860812f0bf426a8cfb0c8609c41b5835b051a191c125886109aa002c4d882fd15be340467d864304e20dac1ad8361033a0a34323824b1a1e080c68882910926188c04b856d10ce00e41be8819074633d410188cd114a22f445d8671048a11d2452c8cb0ce20914681847511850916410875911920914110888690cf)))) (q (q (ReplayFast.packedGroup 6 0x214a18ec1bf009223843c883d505a6135433185cd10c101264bd86d91182044c18e897b0db21b5436d80490cbe19744d883390c3618c46268881101623840e58304901706fc3c8880f1142316462a461b8c62222c30c88c51166195c56588cf0ede1cdc51280e916150c764bd86db114625ec36c88c1063a26c419c897b0cba197c36d861b11c2221c32c88a7101620543cb86590cae06fc1e8837d06fe22543188305018a044c347884b0166232445c836b080e2c2c23b8b67187612a2405c62d0c62202c60a48a78c5a18c462a878f117223fc23b8c148c3718b43c8880f18aa1a6c34e85f10a02221c5c88c02863b26c419c897b0cba197c36a81131116186432b8659119e11dc242840714f62f7c571856309322a64217410b863a186a024c0490c5e18b467188a70216227230dc865189a216a18ec62d0c6206fc18e82d313f2315454085ed0f1e237447f861b06090c7645982d3063926c64bd86db114621844bd86d9118225ec36a88cb199a18b431883050606032405f82050de20b4c4fc8c550bda1e3c47f8c2492f70124466489f90d21964438487f858a0f3a43bc87f0cb2227a42bc9cf095519964208659108d1866445865911790ff607083fd093d1616555842e88372adc21742458a7a23ac139883e8217032c28584bb148d012e1b7824480930124329804b0ca2132444140498c9e01240258651099222ea024c04b09b6042c024804b0992032c02584b30ca218bc31688b7139222f2085c10b00960ce42e4865112f61612085c049009612cc08586510c5e18b442e885f10ca130442d80cb1391012602584c90ca2012c20d83390b921edc113866512f6161431888b7113e01240df8b1b0642225443882f719420b8464a807a8b0b1324455441b8216012c3288b1c8097194c025888686430b3c18ec9291595012e327804b0216218c19c865117de22ea025c64f0ca6194408589b10836171c0858cb910be012c42d80cb0c9e194c32889b10d6a198c334833510b21b9c0df895710ae1a2417b8407063a191c2cb898109520c8418f89cf0b7e0d8c1598618863b101c17b812b10ee16f42f28321063a0d8c4e786448097194c316863113b213f402585850a5e14c44458a831081161602586530216193c32889b111121ad408985848097193c3298651021626c435a804a9507031454149d98c9e194c328810b13621ad408989d914b92b1e2e4886093b311dc0258889080e2f7a025cac70b8e276462f804b0cc52b1e603886293b3171c35c8c5e9363217445d8cb9110513d627a864c8ed71dac18146b993621ae23e8c3e307be0ca235cc40712760c842de4585880e30e2085c64f1192042c32886531172221c19a86dc8217042c451455988fa201a085c64f1192194445c865302162304443841b8b8e2dac2e384c70cd2012e2638b610836171c025441b898e101c2ac85c70b7e16f42f08599001e10bc1fc84650835012e2038b61045a08bc190800f0c8a157c2c2807b0096108211fc631195e092208ec631018a2ef4495410b847e12ec457811d047e12ec259856f0ca2194c32786b50fa213f435c89d9021611dc45e853d108d2766216852713b1042e5668ac70a7a22f408588ce8d7306fc31880c517b61ae45678305071a0824106876f11c21c143e9879102ca15fc5a3843903152b1e566884d108e042e203810a8fa315bc11f84b3037e044c3e88651101711dc45c47d18ca2193c35a84990176255c44a88c91172260420386dd18720c7c667411d847e12ec25981bf0ade1944329864f0d6a044c08e84fd0fa223843c889d5121622541be8887119222e44578407199d1f4631887d0823b1a5411c862d023908fe0df8651022618c411f82d307aa1e3c46e87d1860a02ec0e58a5d117108fe56781bf0c5e13f4564880b01962d8c3dc87b50f2e1c1c3e881270afa08fc5634ac9959e06fc31880c51591202e0df84fd1016232c4578ad18a7a212a405c62d10161a7435c890295932994182823f15912b3e0df82d315012b3644588810a7a2102564c76f11c21f4c3c8857d158f1ae41e94a818c6228b651683d494f722f446788b3080e2e1a53bc57d086a1602525c6890d6127664598cd7109d17de2fb862493ab0e141e8432b85ee0caa4d8c5990c8e101c25f8981123a042c2758c9e92db17241a1893e8e4b152c3924947837e2f0c4f04937867219a249ac34317dd246636f8a4491b71b841b486ac914b1b7c33348a183822f620dbc461036d20b658484ae903303d45d347ff859e17cc5bd47fd89c631023fbc1ed11dd1fd6035817a8fdf099c1a847ed817624123f3c5f10a37146c351478b83de001a3a7c5f30d35016602c808c819b0334185474b97362ab237fc0db009a0512320ccc70f4d0f6640e83d88c47137c5c1461b984a02fc66346158ce21fbc3f8893111fe1aec270869c8b83171c33245bb959a27d22bcc209061515de58385c085cf0b1c62a42bb83821bea158c2f319c10a36175838b15cd0956163820904f9092e19c8254846b27b448089da84472cb467442138a7e07e6295842e83eb0ce45f7413989b20512096c6d50b9a1992095c5c715a1045e11180568133063c091405783f20dac13881170ffa0a3402b87ff0856185409c812b04260df4562866f06b2092c218809705fa026411a84fd08a20a4c0fa83270676) (q (ReplayFast.packedGroup 6 0x1a342b186d28063077c0e6807a805b00cc016803109be04ac018c04900621954264804900622e0c36240318b8e00c2095c3410ccd00c6095834116b600c2095cb050b8e012457d85b2806300c426480490256199a018c04914f6137c5c18a70805b00cc02486db0dc204ac30d8a830c3229cc43f84cd0dca1b6c0838a75107622543348bef082a050c0a081df039a0f841ef87d107ca02ec03d832d01e60abc0168031051e1f0243fc8d30c9e233a30dc61b00651f0621987c10be621d230dc61b00921b6c09586dc9077041c3b4461b8db6186a418c8c70ca222da30dc8b90ca2233218ec8d30ca222f2095c341066a20ea019c0330256186c02486c5126a0c72362c8290cae20da30dc0330256186c02486dd068620d2318c38710fd186e2e4804912fa16ce41486591061161e1b686ac825700cc30d85b300662b3451285870256228a2c3c4070b8e13342de85bf07f2191c36284a8825716cc0198a25159a1ad41fc862f04360fe4443812b10c10fe62e384cd0cc504ae26685c7132a232c3168b0b01d204ac457850b0d3a202440a88f70f2e1dc418988a117222b9c5bb412b899a171c5858101080e2e1c4f286c5001e166409541f58d062e720f4c53d186500ce2d981e903ea0124318865500661b644cb4033809218c432a89970c62012432a84df0c62012432a83390b9a102449f805514b61084222803307f2161c56b84688c632a0456641e98b6607a43188acd0db20cec52246318b6607a436c80490c62286432a46318b6607a42e384db18a507a62d9896911462724566833b020e133431886690cce28ac20a8141028602ec0d3830511c21e441e8837d06520cb432582f901e612ac11980db0ace01e40f446559062195441b4ae78c620c14181802101862d2a4b4c5c712d12b8e023814495af014c56b4adf80a601ea56bc1d302892b3e5bc869a92d32b3419d8968959b012441a45b38b662b32539ca730c9e194c4444acd919a194c4434a7194e2194c3288882907720ec329882895931334555c5cd126d2a0626f8cb88927041c2498c5e94f720ec32888308b6716cc464864f1199202e46e880a8b6729ec54084df0c39124e23b8c2b179e16cc0798492950329ec54046198c32193c32888ba950720ec32788369503012441d86510dba20c253dc049145f0cec41a49b18186331a4d2c5cf1295267e34186d70d9525ee1138c8901e5250e0ab842e91a30ee417b832e917f0dbc1ae489f88ee12fc67843fd8a760ff243bc2f71349216634782f70c9920b62638c62821b0034086480b88660c0a2e0ca171285042e35785f903f101262e080490216199c26489c88b83012408585c08ccb1984671410b92f61b64460810b0cca313445746198c322342332c049180a26c2330c6e50db6231a317c23f1199186632a88be823b047451788d2847f1b64460411d8daa1b64462410b92f61b5446540498c5e18c4024810b067220b40658acb0ede241c08e8b59047d047608583390092047411fc5cd1016198a08ec631105a2b2c47087910ede241c065810b067e0ce4024897b0c5e12ec4d58a6d09fa173455486190cca1a0c3578377113e131443b410b821612cc3178631023a032c565876f120e08fc52b8660847f08fc405810a8cc30474065810b096618c4565876f120e18bc53684fd022608fc1a28661009225ec4d58aa90c322164332480b8992136c40548598d06267a08ec23f0216198408e80491102196455488aa847f0cd4085811d14f6216442d84db047e217a53dc335114618c44168acb11c21e4408582d318aa225e26d88c0905b047445744c5859e3152085c10b14f6186a085c3351146042c430423f8c622b2c47087910ede1cdc065862f037e12ec5348a2313320f4445083d5031e0a6c385410b8092198c08e897b0b8e08fc34a81130c5a18c44e482d3021623040e5830511c21e4440783d50d3a069c27e84c4847f012433185c70b8604744bd81130c620b4c416823f112e232c0e588af13921a0c18284bb11c223043c8855d136a0df418f83cd095e069c523c40f0b1d20b6024811d12f618c44578acb105a12ec08f88cb11c21e4416983cd06fa1a0c4e489d9936a2302416c63115961dbc39b80cb0092198c2e1811d12f618bc53684fd139220b44ec810b1189276647087910eda1c8c16989d9130920b62ae8b690b12069c207882c93b317ac4ec4897822618bc31884331196072c457868314ca29b40d884fd10960ddc357411d89aa29ec08e861b9192195c443411d823a0cd4451431d912e186a08ec4d50092312426a831d009225ec53d89c908ee291c3c7886105a6047442583d518aa069c4608531098929ee0248a30948f18b431888dd11fe3052512c8870cb222e24e4c8b90caa232244bc6571391186e444865911750c76024831d0c360ce444b8c4893931954441489789821344405c8b70cb2221230dc04912f618c430d830506060314405461b863a01244bd876d11c21c8c3c884d50cc6170c4658683112e06c44e485eb13b20b4c16788530c3620f24ecc683079e18941be8b9e93931aac471853d1509225e34183d507a2341416982cf06fa238c4298c73112d0c761e4804902260c741868345114f1354624431d809225ec318831d060a0c0c062880b0672221a405c84b0866232c30dc68306ee250a219ca930866) (ReplayFast.packedGroup 6 0x22c21dac38b0372289211dc8af071606e41758bbf0c1608ec384431382620cac44083130a92153c1da419d833a056a1dac50d0372033c4ab82d3177e261c1ea82ef05e208343c786f30e861cfc0a88162862714340dc80cf019a1f5c410857f05a611845df898705de0bc459789ca826704cc2bb8637140504c64258b010716137c09883b511660fe453c8d031156151c459838b174a308c45888150e3a15cc1e883130f190fe61c58c2310410ed60988b0107f20ed22bbc6030b8a11d409987dd11b10fe62a58577117a15dc1e386e707f115de1c5889a87f30fe446743b582620ed458044458716308c4108a78876b1b9c1da81c107f22322098c131115d04ce3bb881d0ef21c8411085c50d6e11d2098c13116020e2c09983d9912a19f41e9cc2310421af433e838b05d6208c59b8857105618043c68205041a23dc3bf89c7069e0d3405280068267152c45c868906de151c26f832b07a6101c4b486dd0b8e12a40998647088a002c2dc43d391920f1e169838b155a180c2e2877707b104c65808131112a0e2c33e87d10d7d04c60988b0083830e2c30186c11042207c3be872113a104c626f832b0262070425a88b883831d040e081f98d120dbc06a82ff02aa2d9c1b0827304da0f1c0b9817700da07e20e0c2d305d60e2c45c8117001e00442bb87cd0fae23dc3dd879711ae0f4c0e0875c8af70bfc0aa8cad085d04c63a0838b161604c22bbc68906de15dc27e86b10fea17ec2fc89428aef013403580db06de15f42bd81a708b205f40a2853f0a562b5c2174131822e11fc344836f001e232406d86dd12d204c4035868906de05f40b9853f0a56273c0a9842f0bf209cc2cb82910bd233cc2ff835b0d8224942bb474187161d0443a4b0b955a180c3bb881d0d812c1e587862896030cac4434ad78bf2281c2c380350cba108a53ac47114d9290e11082b0944b033c4ebc3a507a1107e2228035083d0c4e49888f7062515de174864b13ae0c5a189c4070c8a03a41898317043618dc4e586bd0a8e17fc2bb49698c8a26044e7864b12d11fd606d87f488ff035423f499b83722c0249dc0cf11d90aee0d782ba91e3240c38e447f85fe040423f489b8ce2142c61a47c58ce22d045fc43c7832e0f1a3dfc08b03851d7618a831701ee30f230cc38b070a21f223fc47f0c311b0e61f871886570cac46645b396422d322d3c7d91262169c3198b0c876f137c555432b89be0cac19b897486572304451832b11fa0edc373441591962c4442543b7876e21821e2c59714490ede19584df076e0f1419d85c7127d0f1620a8895070a0f1453d88ba882b0cec49f85c3117210542d9460b87a21e343c7893111ba272c18145b39192180c169899b1095105617b868901ba10521e2c7d111350ede19d810708ee24ec5e780d711e20f121dac8cb197622e2195c4df06560cec533432b90c2137c19d861d067619a42e183b70c1622c445d87c5096a11b4169854b112a16cc17b8689109a0dbc4e08a7306fa0ed43ae807b0eaa1efc0e986c301d20cac52181428c170cec3348ad714ea170c3058b07108a180c169899b819a1fe441086250c5227845b98461086e266a583c54b096a11b4540c5b31095182e3448847115606e4067850d05f6182c540887095af29ec44a4a758d120cec1b78a7306fa29d405d80db01aa2c2c593887494eb0cec17b8689082b0dbc4e08a73076a2b5c03d43b7867619a408383b7160e29d444a80bb082a050c0d3895694eb0cec0838a74964f045c0074b1d831e129227cc4f909052c462f180cd10292bb610482c713ca070438c875b15da20540cd4aed80061dc43b28aed06152c2e104897915fd03363b887970199234e242861b11a612624b4cca506b903364b480c1819a0bc40604969969e24d41e8896907a92c262898cde878b041c23b80f3078a0ca2478c2f7020e11dc195800f03fa24ba1dbc2f7020e23c41958329001a002c11483b700f62b7c5c64b07820e2bf40a0804d01e52bf60838141027e024c4b5493b820e24ea576c01b0df924ee49d8477081b12ac24c849b09d610342b5819902792b9e1fd803691a723ac42242d185a21bda0fdc2f703f5182e0dc837d076e0ed41e8807b0f1a1e3c03e89310e8623740b283050616007431b89cb1006182c2a786f68f8b2b9441087970ee227545a788d30f8a277a566c549164d20ee41d89d495630f441e78089057e070a393c0210e4d266e33c867b18110cb64cd832c8d6f18cc35b85a691e30bdc19588f10651161e34485869547247c4ea4a8392ae2252540c36d14e5259e46e87b312cd1d06163874094f71f4458c4a7385ee0d6c19382af855e32d2515cd151041289613985e883f7289419781fb06b52896197835b055e08ca4f2c2c707a9272628680cf154517061bb85c092fb0284393496985a22ba249ac1a9036a1bda066ccc70199234e1c78b8e918f26c448240cd819a0c0a3e2c7c5120921fe34486ac90af2cdc41dc95b13bd1f464108797166d1f060a982f70f9201ec1ab822f064d1d061e7878d0f1e24c446e89cb12191b1610482c7169e0f3c1ea838f03821bdc401830311c2203c0cd465588da16ca17dc2c715d906264ef8894821306243a040b985f611fc08488570171186e3428bd08c33055405c45b3819e2ee21f0c22705c9095e3458ab08093089c17282568067))) (q (ReplayFast.packedGroup 6 0x138c28f402791820b440df8b1b112a092c013836d06de0e341c7838b06fa12ec06580e50f1e1ccc45084c514462ba441f872d01f1039625d80cb11ba259c56589f50a1a0ba41778841107e1314107879118221cd40cc402784960e3c1c5837d05a206fc58d88950976032c01380e50f1e1ccc62a88a114460b4c57480e90e5a03e4420883d05ee289a07cc0f90a1a03f2072c6890976032c46e87b312ce2b2c4fa8aef09fa142417486370c7618f4358835b142617ac12d8023100603943d3402784960e341c7838b06fa0b440df8b1b112a1a2425d80cb16ce009c3c787330f9e315445084c51446049c56682d301d2084c08b800f00221c2a013c2d1037e12ec06588dd0f66259c0138acb0a1213143c88735043a049a109c4bb10d20bdc194832f06b60ce413b88530b9e01044a58b0f111d066625d8a23060203a4513883c804f0b440df8b1b112a092c1be868916ce00bc25d838b01960cac03e8461004e045c151800f002201ac1e98203140e084c2178157117e05e432581eb0332201a1e9c7b315de2374344828d060e13f428482e90c6e18ec40186b106b61e9c2f5825b01cb180438b40278f661a2425d80cb10d20bdc4e0835b03d6009c07284fd0d62177c13b8327067210ca072c1bf097612242c1846b0fae193438385e7144609dc38140278d120bdc45f815706b62d9c3d988dd01960a3418384fd0c7a1abc3588a130bbe32041f9842f04ee1154193817d0cbe1974072802708450cae0df8b1b112a0df41c6838f07160cac66983c58d120a8c17b88bf02ae106a195c1bf163622543448b670f6612ec06588690df60bdc1ad89c104b60cac1e2885306720ca45f7810e878b12ec065820d04890cae3d98aef11ba0a3418384fd0a12214431b863b0d622fe42f5871684970b440df84bb01960f445ed878d0f1e1e4431b863d05d60bbc178893111ba1ecc39a874d0d7e284c4fa8a230a9e008c4ee42278b92089c12542d1805e20d2151c53f053317ec358428d91ba3362122c2050f350116376870d008903f607e813185e204c210fc8030605087631e82ef05e2284c00c83f4811300843f180a1011100be01788cc81130f3c1e887df01120a643fb41f98f2e1dc41ea80c105a1070633882eb155e07e43b3878d1012294447681c10e3a008406185030a2a1ba452c81ed0c7e1df414641f985d60e2c47b89310ff6168c14641c187160f445588183030e24945c041758c061f644988ac0827b19f458c882710420b5c16287970ee21e141e8830516a2033c0e1413388f22f32098c0c314e903e62a584b50ca900be26f802f068625d207bc38b01ed00be01788c081ef04cc0e0402f805e228a047c8f712620ffc3f1402f8656023c42a838b005e219407b8573107903de195808f10aa0e2c017886502621214089815f01f2217468188210ee21df4175830317020a3447681ed01ee1c9a07cc0dd10ca19c4195885509be11dc52e84fd078e025e404869c811f00bc20a802f0262137c195808f01f20df41c58385071e0e3430c888b0ce2025c43481750f1e23fc3a7409781ba0dac04b81e90932126c66b898304e6003c1ac802b15c205ac09e41e9812e0dac325864308f211ec007835b07fa1f520bac86915da1b1207cc08f0262057c01784850656044c07c81750f1a1e3c47b88dd17020a3410e82eb060623b4106897c82eb232c1e78c2107a103e644588831456340a047c32b19a604c406e8a5d09be11dc017832b011e03e40ba88950cfa0f1c3c68b3682eb11dc23f809701f733b400740f985d603e43c6878f078e2374338890d10f103e657f83cf07a2308443c408f89fa222c38e80719a2a2052017c32b005e215409884df01f621742a58855071601c441e81b916561c243c6878f0f2a23dc49888dd0fa62e043a686c101ee03e433c867b0546294447681ed00421bc447787a70a2211742bf407190aa0bac1c580dd03d214f40fc88950cfa2b9441087970efa1e144ea8b81069e069c0748147027a05dc0ba802b011e0ddc227807083f3215417581f910a62354405878e81f726bc206883c805f00bc09884df06562c0407d88950cfa0e2c1e940fb8ae21a24175838b0226208c2d3824503722cac3848c230f1a1e3c10f82210fae208447b88dd170223b405080bb0aee126427e85270a7203ec44883c481f7153c2a580fb19361caa1e2c6bf0d8215fc33c867b0bfe0f1407c8b0e878b10bc1e288ba8aef0db4344864b08f211ec0ce82730c1611e44744245908e152c0e0884d048a15dc30d84991792035c007461b848a15dc475861b05fe279c007424586da1a24325847908f6067412282730c172bd4358419d86b606741b045a785d60e2c411883f10e206e42a584330c1515c6175838b03f2208c43a41f983d2025c0fc83d987f6003a1e3c38b0ae100be19584df0262221c175838b10460f1c206802f07b110361c5847703720f443c6878f11ee23745c088ed01d202ec20684ac805f26bc23b883f109a15dc01780d701be003a017c4770aee297424d88d311d60bfc007802f006a281a2bbc59905fa24ba2b9c1b90a2623c21fcc6030b4d0ed63ba881b0fc61f7c35e80e9043617fc56141318262228a189c7250fc504c60988860847715f453587d68263137c09883130476151c2a583b511560e2c4cd878d11ee2e0455680e90c8a) (q (ReplayFast.packedGroup 6 0x2c6c58981ab03761d9c470877f1262203c1a786bd14f213943e2413d8ade20d409e84dd0686084e61888c88003015c22e834711960b24065800104262324288888711da23843c8880f05a1084e06586710c0611d4410881b0f2e23fc66f83cf04260f42000c56f0d6a0e2c66980010a222322164c67100ae11742b7883509ba0d0c61888c9059211d4410881b0f2e1df447f83cf07a2244416b82c50386060c5c0824b110d0b2602b845d0d6a334c125c4db1555022e1758aca80af022c22e8057086e117c470879102261b7c34a8485071e225458d82c9034e092c41e438f83820e3c243c83d10a610cc1678cea88bf1b7c58989f5112a0e3c21944378116117402b86df104a286442a838b09ba15bc21b8895027a28c443144378dbe286442a81c1107a0bac067830511c21e441c788d510a50e3e344836d0b0e08742fc86af0a4610ba045c45d00ae1b7c26d8a310116108c44a408b88ba015c1c786df09b628c44648695174a022c443442599d6212a211ca7b11910e3e02b845d0dbe136c51886df106a232450c8265974a221a125c537003d08762998a10838314dc1e940f7811e1d9a066c33b0ccd021e0d58b3c80af232c43080570ce2092a02bc86100ae021c41a82d30ce20f3c3c6878f1262237447f86bd14f2066c4888b410d3a300430384fd0a06212c43a84270f4e03dc44a80cd110e048647689b114a1033622e84dd0676033207bc8c710ad033622e81d705ee0dac066807d0f921f04349869102f201b421740cd8ce21bec2a981871172087405d8afc810f0e2c443805708ba28bc1c2889505ee0e3c1c6837d05a615bc1948327045e20d4081807b00fa033404381c30a2a17c44a04087819a19c42b9878f11fe1a7460085031811015e02b808710ca233c16980f711160cec4138839112a022e17b860305a6022c1e789551755022e06586030b8a0b4c1be838d071e048457481c10eda1c8c3128629086e2f5404541c18b762b2a090c1bb168e01043c887350eaa2c0c090408b88ba15bc16985c50c06032c1c6838f01160814106820915d21c643c08cc71006304423887670eda1fec39185930bed022e18588dd0115021e02b845d0ade0f24338808710c6180c0e0811301960d14186800108ea208440d87970ee223fc66f83cf07a22c4c109cb410a060b140d582648003180c3388385071a0e3c00082d715d21bec3e58213188209944ed85151012245449884b70aaa2c32132cc4105ae1c643ad82cf18061e6440488150b2617643b8826505de2b2a109c0cb0a06121c55f4001871e0e3406586030ce2000421285150be2245466f869f096e206c22f8423161900061c7838d0426032c24481bb07aa1e3c3c888ff0552337c39a8c010002282400b85030dea12dc397812089130e3c1c682130c0619c457486fb0f5e121c60485ed18022044391846388c6189a243c0cb0a061a7440a880f0ee21ed4565848d0657008c40141c18ce211742b78825067621541c581c108ea208440d877111fe23b4243869c85a319c45a0838b13da18c41e8869d18020b5c0d58c36843b0f544c3878f041a0872043c67100ae122419d8087106e092e065824b065615b458a89f50c021e3c10688ff16820872125c2d3071a0e3c168408b8ea61fc4124862900821baa043c0870ce215641c7838d05a61714301824b16f5021e16985c50c062dec2f885ed0ce215642bf878f0f2623fc391869d0c52140c60487a70116021c2b888f48af715ec348842e80af015c2d18865119e03dc44545a380ae19c42d1885510c60e2c23a88210f2e1dc43be8a510fc60f444768089830602222d1c057091319c4169848911120e2c1758c23162a15b411a88150f1e18042f8869d11ba140c528830513621e9a244c2d30b8a180c2b68b7b071a0e3c12580f7019a210430185c505a619c422e882909ba075c2bf878d0f1e1e4c49888ff0e462c34244869c8aff0b4c5bd85f10bda033422e856f07aa15cc04580830c521fe43f886150eb21e9c1248571841a331c06182a880af218402b88c8855323fc600821c80af15c41698827112a015c465424b84260834102824a80af171430187ff0ce215fc16982f70d6a212c43a8d0b06d6015c1be838d071e2dec1938abb14e6084c2f582330d26080c1548a0f085d15fe49585779202244209ec2ed070a04f22b9c2d3169e2c541ea838f038515c643088cb119233d422e86b505a6180c413889505ee20d426e8d0b06fa2dec19485f301fe21d4066884b022e003c0eb86fe819b19c406688151221156616987e88a3f01440a2451189b632e2273c5030d391226314854709fa2cd223fc5f317c511be273847102a1117635a84850792009a22ac4c914cd113e49189ca88472b642aa441b9652294a206c7b314a50ffe357868910d50ff6295855887eb17345544027804e228a1e9c689134d009e01388ae865719c43b388e112621e4440786bd07a22d3c5a389db0e3a06ac38c843f0ba2140c3cc4027804e2302168c213040a083412589db102a1e5c3b88b471821092e06585f10bda08743c78b471822252c4708503101e1c7210ec8dd19be0c142818b30842719c406589f5130e23840dd880f0e3a2d046008c36804f009c1688c4d1195009e01388ae833303d4189414f89662aaa07ec2c7041225e41e640f988de11c40a740e58876) (ReplayFast.packedGroup 6 0x218a249c8c100ae0b4c5db878d126222e44f088c883f7015c089837d070a225434482f706ba02bc0fd44878cf62dfa22ac6b514e2217c42e88550972152c3bd443f91862e944424425884610560548235804e0f1c116c4db0a5e2e5c32186850d0e04f624b80df87ee10ba054c8cb0152015c08986b50792037c2118455068a09941e48057022602a406f86b5084611541a2813d10c219c402b822d1182242c3c6878f1262237447f88c9088a00b461286090d7908b623b84c919da227c013837d070a225417b873d085e1a445b3864d0b36003a09ec86101be105446040df878e02a424284c910c200b406f40a9919604f421186b5079202a43738af681532184016800100ae00b467a88b90ce202a4464854b092618ea09ec8cb078e136c016800110c2037e2b780570926205441089db18021c740cd85f110ea04f428e884b09c208d453c40a98ce20b4c46484930c0620544108b7b0d76300438e85f10aa204f428e402780ae044c35a83c901be009c11684c9084a173449b8aa90d4a1aa42888a5d17ae11dc61c80bb07f6101c46081bf15060dbc071800d05fe02ac054864d0956167421685e70ad606941b14425804e08b41e480df0992144421f8057084a22541c2867d12161e344988b19005a1afc2a3891d08bb101c464442580ae0db41b78425090d08b606f805708ba230445c822d110d117622e80df15561354211445d887e009c4308057084a22542ef88b8884b0db41b78424887f037c46044238d6a0f242ac43c58d6a0f121c7c6e715510c7645b856d110909962e384be8453256c4f2420b8d6a22cc18e8000804f1ad406f83c90dce015c21f85cd005a009c26a8af7155224dc465820b112a18642f7808904c9082e22e8cd10111037e26d86010dbe31241e384db0c021b7c5188057071e22541058377084608a406f420b841623221c7c36d06de0e3c212c43305a61092300c8cb078e10fc125805709b615bc04bc887012e15b445c445d99a2117431f836b0c020ed444346019082025c300463f90d215b404b8870887f232c02b863f112a218421f8b368c7f2184249881513b6066c2f88875027a0dac425413d980224ac283878f027a1e9a249c79709262c52105ca7b0416209a2efc3850bbd113e3928a3d089e2f1a2f7c8b71176242c48f8b188a2300b428845df98862b92288c6b5004d037e2688957107602ec06f8432878b20c400088ac84ef0f1417b86890a7a0dbc28886b106b602bc2ef8277065d174628085a78bea17bc213413d91ba1112044c1bf0d6a29c4338813d1216220c3c6878f05d602245f285a3126223fc5ed802103da1af405f86f10ba230922b6c38b0b4d10fe2b6843e8c77208458646019082169c423456d836203144ab443f85da0e1401686710f1a1e3c3bf893111ba23fc1a78a79120a276c4bf818d09ca02fc21f4559805a009a249c7970ee22d1c57484459826331c05f8bec833300b40cc40898716022448543b5836203144eb422f845e1262144c0e102f908d61be8385046a2252132c5a7110904f6016813c846b07a408b8531128a08be5e480d9001d08b61c580f5178908a60d8883c827b152c62240ff8ce200b43b388dd027903de01a800e80af0f2435a883501ee00b40178057119603fc1da886081ff20d41e3802d0d6a0f24017805711961b7c07f81cf95ee232207fc835078e00b435a83c9005e015c46586df11fa099206fc52f0dbe04cc4fb8add0e8a2244471408992b6294202bc835078e00b433880df12da232407f888719a2015c23a88210f2e1dc43be83d114a2022424640ff805a1ad41e4824b005d037e41a83c7005a1ad41e4802f01ee21840e788c9005a1ad41e4802f0ade121416980df110e334c2228593012e27b411a856d102a22e43c785d10be21c742a888dd01fd037e01686b5079200bc2b784850676124c45c80df0ada2c54300878d0f1e24c446e88ff14f2276c38e85510be203fe3d380c10a39037e1be8385112a0bdc1948327020603fc116822f01be003a0e7c8610ce20f2435a80f70b3e33dc19d8cf50846180c2ac88950ffe0df417b8875143a0ca4193810301fe0abc31d84d7001e07f4114864d039e01ec348869308ce0a243d540df839e01ec06f8ae28c77191c32181e913f5186e4ad80c0878f00b400088ae81ef1374016802e812f19c423b80f7078e13f404b40f78ce200b423b8a5d017603da30ac6a30c5613f422c85888c1714ec303c5290aa510fe21f85d28bef06c4495820b07a913e62f381ff0b3902de05b84f88bb318dc18b45c986de0db441f400988520022222c653088915b6016856c8b7712d44e444938676124a2d3c573188d023e016808e878f00b41e3400980ee002225fc4bf0d71012619880488b4700b43844593805a308a1cdc39b10550fe632783f882eb193c0ba457f8ca22eca2bdc02d10190f161b783c48927133424945738cb220622b8c02d195515560168ba685470ddc15144d789ae279a2a9c36b0af5144634488be891b00b43f144898d12236a22fc0c305e20c120adc15b190906d60da83d488bb0b3c4fe819a883718d420d4437868619b202bc38b0ce211d440b88ec8003000422e80570dbe17343d143b586862292168c1c1108d0b262e68ba281ef0e2c07b88ec827b2d541da400180ae117400088950cfa0e1446582ed027a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc39b838100760c341be841503ce12ec00c41e7917205460008a17136e2302042c00106fa032c20a8a1702a21b541fe86cf0a8e021425d81e70b9214344b387cf0af9079e04284bb082a0df40008a170daa0ff41b781510d9e151c190863d15010216000837d082a285c1e48485019600ec0a888c10daa0ff41b6836f0d9e07d4089856f136e31cc2b081ff071e10bc04285330e8a12cc4c289a10892079c049841c810b07d44db86d50d9e15846398113065a10bc42e85330e8a08244c287730892136c01c841c80770f2420a808500020df450b803b112a0e041bf8b1311061dbc4db8737078a06fc00c403b87921054042800106fa285c36a86cf03ea032c0a8803b110626dc2b1888506260dbc1b6884110d214344b3878f0989054636a81b1037e054454288b705060dbc67386ad043b2acc2174151936e0b4201dc3c9082a00ec042c11309662e544ca80758b9a0d1201dc08b11c21e441ea876f0fa600041be8415142e1b543678547007624cc2be84fd0d5e0b3c2e4403b8076022c470879107aa032c1758a65010a0e241c3837d082a07d42ff8001142e1b5436788b70656158c4618257085e0c84673836d03fd00ee04588e10f220f5406582eb14ca02143b787370246241c3828389070e0d1c1be84150daa000450b83c9136e31cc0e088470e321cec0a88321082601d41b68ac5043a00444e1800e8033032c0938123013200b401d8b1305da2bcc3b3876f0642021448387190df6335400c8b3b0eb6001423882670bae1fea01dc00113e60e84450803b0f0e1e3c4018ba8882b01cc465440581161d9c3dd88f705d62ed408e8af0803306fc3b787d3120e1cdc3b380cb00020b4c00c43c591260dfc442431d863a1aba096c339025908ce3678233065d0cb61e2832d0c2d0ff636686af09de0c4a1e3c5e50566185a189cce5062508ce5c2823303fb00340fe864d09e6120a1c5c6d719b90c764db8ce509de150a189c6ad0bb610ba141c56307f900661af87c715de049c2ab85810e16006424586350c720a0a132c50d02c501ce039819180022332039c073189a2302039c0730d1e0e2c44a407380e60c341e384b7122a13f436c8191052e0a6c18981a709b62b520c8c02d019611b425b8191122a140c18e8264832306440c74265800227cc13288e116250f1e1be819911710f1636c8c0a871f17942f080b7900a02dc42c432d80f20ce46458c9106590e3666f878e84cb1e444078264830b203c6014099830a0262039c07307170e041c18b1311c2203c065897f02ea14546008c03167e252a039c07304ee0e241c3808b11c208d63c8880f1802062c0ba823486571bec3d0808b0ede1cdc3b387d905d6032c0168123061e03b419586390b2a2664477432b880616b213bcc4d110901ce44a868f04ee19d433986350c5a18dc2b7837d00020e2c44680cb15960664367876f0eda23844418547120e1c8c40784b716be062c0c786970656278c60187ad00e50e2e1c38389011623843c8880f03160e1633a867304690cae33a8673063a252a13bc277110d05860658815101e1dc43da8acb02c22572189c9150a2a032c189418f830a063c398431d922a145406581bb05ae0c4e50483d505521e3a13bc387071209dc600818b02ea1a6c4a58c41011606ec49442f58196022c25b82c981ea219a13bc8150ee2022a132cc01031608d64a58c03168908b627b895084171454105422384fe09f400e806080e701cc1528462841717d435141ff90e621c443d89b483331b644da418b8a2a309a0bac67509cd058619589f482a3145c21d846f02c501d603a870f06be1cfc0c580630a0a0584052815081730bd412f89cc815332640368552812f009c02bc0d1041e0c2a013c6f11006081c18140018002015c26483c7012e009c0548cc3017603144d6884a815302a400080970592230204bc0010152025c35a83c90b9a0e3a04bc0a900020f1c2648aab012e015a000c0270716000402b88b9011312e40cc40278172221a000c0010112009c11688c0811302e402b817503fe221c35a8a710716022445e80f509720c4a0ffc31d118907ee08b889482eb000402b80b909aa025e2b780971195000635a80b914e2000402b8113110222ac1c580f502ea08d41e2882f0a96113a0bac20b08461ad405c8a71000222ac44080570ade15b205cc0a9067230141258422815321840fd80570226105421286b5015230e42038401087e1ad46698cf505a62edc3c68175119102a621281fb0152135420a802700ae1ad413281ff10be218c0df847700ae044c35a822301722254551889884cb099436e41ff80ae105405481fb084a11dc26a802702261ad411188c1017222541698bb70f1a24c458c88c8817311dc17b892f017214f444f8a4b045e177408b85fc81730bdc34480b90b3a003400581ff01c604cc0ce40b985ee10b42f3819d06c202ac05c422386fa0e1444a868905ee24bc27c835a83f7109426a805702260f240fd83450c3a015c0fd841508aa334424941fb90c2015c13b81bf044607ec2cf82d3176e1e343ca87bb12621f4c45c84b90a96325c3a68a77080a19e42434277882a2302111c057082a1094054811306fa0e1444a827711822a141c682d3117212e442580c519d624ac50482050f221cd411141fb882a02a402b802703f6124c42f885d128e) (q (ReplayFast.packedGroup 6 0x23742468a51032e03c410382cd057e063a0ccc4c5050e1e3a08fc11f032f06fc62a878f11ba23fc52888ed18ae081c10780bf0de21be461286750b4e23942878940823f0e241c382cd15b624240cb4085823e069c35a8019010a22540cc8881111622345c98869110a14c42688bad0be60b3c2c885c308b229020ccc8751402232a042c8cb110e0f24089808502a221ca042c3470332021446a8115074906660dd81ab070e0f2c38c875b032e1db447087630f22203c62b85f30d461a6c1c2844104fe0a040f78268832f2944103818f94a2083c6084085810a235208fc887016f1ad40778161118a21cc2f9802d05d60b3c4a083d509fa1e343c7879311ee237447f872314a223b4600869b040e083c05d80bf0cea297437888e5116e1fac21a80b701ea18ac31383870632168430640ef803222ba048c2c911d9021e1e8808591f2123203ac17b012205da022c6d507e9008e23e8563095500660c880010046031c0d88019090a044c03a808701de20cc022811f142e02140d881e6823f006445e811f118903be01180ef0992143425d80c70362063c3c787950f6626ac2358b7c831f06c400c83d081df01d4460408780ea008c06381b10032021c41982330a1a0f444b3878e810f01d41e4811301de021c36a8196823f16ec473890a81cb151c11d408780ea021c445407581ca12dc45c80750002008c0d88019023e232c50b89b70772066208fc6d90aba03942598c5300ea07f4207858909fa008c06381b1003203e61c683d080eb1b6407284b30cce314c1e4811300e903960b08023036200640008485022603e425080e5031e285c042889510c20b4c08f418f9196008c06381b10032011208fc993162503f606389f081f322e40b080010db2136c3338c530046031c0d8801903fa1574207858909fa01144658a17136e0ee418f889514de11ac00f40e584960582022c51907a20114206878e808b15dc1e8402380461b5406580010046285c00c84850226063c07280f910922a1425d890b03ce1e3c3c887950772021446e87350fa61b3c18e845f13ea049c2a385c9041e081c62e80fd008903e6072818f0002008c50b80f9112a006458988e10f22242c46040f986de0ee41fe40e5831e032c0008023142e121408980e501f213f408f8847010a11b425b801f1085047e0008023142e00644db891907720ce4421883d162608d416988e1034e2e6207cc001142e12141e481130d5e261407c808506f217ec2fc842f0ab631cc4cf83bf175e185a042c3b9010903e64db855d098e2da4547809b0b1103962b7818f019600b40008023142e1a5400c838b03820ddc44a8b1305da1d9c3b7877f120e076c072846d096e2d7c21d826281cb2c4c47087910eda1c043b789070ece1dfc2b780cb00461a5400c83c910e2104c1e681ab03760394259811f114a314c19c85c310ba10cc12440e585da095c1a6834f04ba0d7c39f87c301f2039453641db8a6e26dc0ed8b6884c7095c3fd834d069e175c2718b2484af19fc340841a831f008c00c83c90226095c420808b0ae6238442387911216063c4244257819600640b0825709fa098c41989670f1e242c119c2331109098e1e48113032d095e0b080190792044c1e981ff159623843c8890b110a065c119c573116d07fe17582ed10f9079e00c8199971222520cbc4c907ea2be20b0c3c9022605420a7c1970785008e01188ca810f231400c82eb0aaa046c534402383ce066462680cb010e1e3c46e87b311fe27d4565818b0c7a0aa4106802310be053c5094087989a006458a83d1079e217c0d582c5067200ec043816117de22da0ccc6d9175e079c36c8485022608cc3c788dd1626225434783b903321b34367838f0ac20cb430b81ff05663232119c1e704961b6400c83d1079e069c0d581bb046a08cc25b891509fa140c28a84db134216342ad82c5134a10ba11ac6d9098e2dac2ae8a4703f908ce58a885c83ff12145658b1305d22254347823283fb1b6452284c70aba20b42578643063e06620edc1db151d079e1e4811302a203be00c82770aaa022c07888e10f2203ba0c7c6d9148a312c1a241518db2136c62980750ccd03be3188234816f0b3c2f983cf0f1a1e3c47b88ff18d228f2039c9030d3500ee0c581751805007e1768a6c80330004466837d00021214089802d0196105450b86d503ea1b3c2ff85470032128423684b7031e007c0df8a29016e021444a838116260bb43b3876f11c229b44cc87bb120e1e4427e850909fe128c4c285eb114212dc37d80ef12960e7c59d859504c5007e00c84b708da1284000837d082a285c0658073090a044c01d81a7016e021444a82ed14da13f4096801e810b1b5436781f5010a0ff405781a306da2014087800d14fd02de0008073082a285c00c8405110d00ee2428019096e00041be8415142e1b54367854708da032c01684a10e6203a401d8085112a2c4c176876f14da299448384fd007225744c283f3118207d42ed86d518e610bc22484db0839021636a86cf03ea0bdc43b88d107fa0ce40fe836d046629fc2db80b680770064065846d005a12dc000837d082a285c36a86cf0a8e1cc407a8886803300041be8415142e1b5436781f500e61214089803b010a00640d381b1037e054445b88470ac214dc4c2801f0bb60cb20a8c1bf02a1006604288951626) (ReplayFast.packedGroup 6 0x165c46442a98b3e1022150c593162a20543c7829b8a0e30043f388dd05350a7e33b874e853703043d3428980aa041c131896f00610a1e1bf8b14837719f40dd428387460bdc1ad423b86e632a201dcb91007608ea13fc50b12fd00be016899512ca00ba13bc377124d09d60ea833d00aa132c0a2426987060e04361897e84cf0b4c087426389962a3212bc3f107d60b8c4b8424b8dc228ea092c279068e0db409283fe848f11dc2618498847b30642d9423b9802062c0ba8c1a807f0b2c01f409f8052027a11ac67d129908ce1f883eb075a258210ec34f122e1a6a105c06b0511049637086df03b600ba091c69d0ba21a6a04ccc57041605d43d3401781ea032c175802d0f621ee447b87710e0e33fc18c8307024a048c04c82a1047a005c041870a83ff082416583090ec20a020fec3f107d2077c4b841f18cfa0d3c4e6814902962baa0f7caad03db27a44bf41db8d0626ea0ddc0fb004227341a786bd0baa07bc0518006814303ec0108395138e0ac44e686bd014207b43af41b58d16321c36641b19802141c3f3894b180606d20d5c68b0c2106a60d482f9040106a6323859b0279066616a8246832b0cec0838876830b082412140ab81560d720b0c1b30c91054616a82c3129505063d988ff15a504b610482eb044232c208ec399069e063435f411b85ae0b140e1411986d221fa08ac507079e0f440d48c02821f06e41ea410d900a0abc468410b84ea0d6a07dc397069a0a7c35e40f9885210b42fe40ef8fb223dc30185c504421c7a072c2eb155d02de6328140810f0dfc5a44085832a043a027c47b08f20572025c1e1006200ba022c387057e0f3a011c8610046012c0428c070046012c04286b50daa17040898045079202dc0a8804f112a03bc072821d110d013e442804f010d039654280e5108103be44180ef108d02de36a868306da161c35785f911d5021609680190d061b5404280b7112a211444080ef86fe0ed205bc0190d061b54042884506da161c67386af0bf210bc277837d07720ed4440408586ee0a8c08586ac8047008c430403385ee045c1b58abb045e14ec2c2402381de301c0258279004600cc44a81ff02c2221c1bf80850cee092c05b81ab037606fc06480bf022a22dc24681f10eea23dc1a688dd11fe1e341818c010c621e2a042c8c5010a22f2072c0f5046902de1bf857101ea03c40ed88bc806703bc26a8032809f134400c8849047607f2019c04f004605845428087006603144254033910e23b4470879107a200cc25c884704ae22f2019c033046603d445e40878d6a0664624404f81de1354077804b022e2fcc043821500d6013a043c11717f6045c24d84990896181c0074033837e0bac11988ed14ca238405b811a804703bc35a804b04f20fd436c8023112a07fc01981bf08ee130407c80bb14ba13f407d888b06fe021c074811901ca12aa07dc97f102a1e5c1e8837f110d03e60df830511c21e441e88b2306fe06144454033823a22141e28677036206ac0ed80bb022a297424684fd18e1008e08986b501de0fd436c804b01f62a140cc802301f2232a011c68f08ee130452e849b1292112c1fd85450ac6008c278898b12422e1c0198407077a04342ce40f98176098c48580f90f1e144c46e88ed1081098e425888704af144c66f878f07aa0a6c45088ed07121dbc4708705101e059460086a30a0e110c4a540338d1e095c0194199950a04744428199109103ee23b84c1022e08bc29d860701f5095e32683630b6a09b430b424b86fe06c211ac37f010d08ce43388ec83e3076c06482ed0cee00b43c1877f11c21e3440489df079e1a6c1628c41182211cc0f8871a83b70bb433b890501221d9c470877f0f22203c1a783cf0ffa1a6a0c2c90501222bcc470850f0a0206120d8c2ed0cee0f443c6878f0efe23741a6834f120a277c0f780a301921ba20ccc0c5076a23b41c488e10f22203c1ea85071882146c601404f809e2b9a08fc0c511d902de3c8811e809721840778c07009502464bf89091209012e02583c90226024442a883d036202dc43281db10ba0d140cc8b9483b71b5400c885b0792044c1a2894e816f012c048883d10a606c442a801910b60b3c2f985f70f1e1e4c47f87230d46144c42f86d9175a13442e186250c2a17fc2ae885d01ea08cc0ed868f1665024605b8235012213542e68994847706c40cc4091808a06c400c83c90226220445580c50122054441742358096212a119ca551129087606282eb14c6329a0ccc2eb018a03d42598bc0816f012c05b821d1196144c0cc88690a260bac06283b5060a337c470878f023f203c08f421d909e063c41f40b79096221c0d880b683fb22b426088b683b70f443c6878f11ee23fc64785d90d35012e430804b180e03ba0e0c7a70cea30920c7c5f3059e13144fc878f0c6e19d446e88ff060a03240e0404b809621d2042c1bf031d012e44380850daa076c025889510c21b541fa81fd037e297c45c41fd8792044c0a888c083b7006404286d510b6076c0fe81bf0daa006404380f507ea22aa0fec68306fa0dfc44a81e786de0f4c67286ad0a5608720edc0190792044c0a888ac810b021444341c198ae1a6c35186370a1e1e9c18280bf004d02160428874832f07b4374411f98aa228456d4085810a047c465418f81ea021a08fc11f037e0f443c688f70f1e))) (q (ReplayFast.packedGroup 6 0x143c472406184121d8c0304003858e0f540d78c19079e082438c86f70eb6000c401830311c2203c00083cf07aa06bc15d8c5704d227cc009c1230cea13bc60d400380060054009830b0eda23843b1880f0dfa315c134406184f609f4009844300c1077e32b85a881af13542e68a5b00aa0fdc210846903be187c06b83fa88ff0b2c23f44838a9a2c72205c42517ae112420e891d0816120a253cb1710e9124e285869880670ee4019448b889e11bc2678a8f0d9d107e15e82cb07da0d961b2887487df20744078653072a29e434c854709fa121a197ca87065d0eb62c3887487330eec1ad407180e21a8a16ec33d073200c41d882dd07d10e861b98874873f1024333439987d60fc41d98960870315245e5413d89aa04f21bdc409093d042e34882fd02150d7e219847c83c313dc0cf84a0813b11f4364848a80a7078c211805307d60fc41d783ad152a02740f08cb308f90cde1588cf883ef126456e849f08f607dc1ad43258b8a1e22191c4d507c10bce1808b7512b1005e25d801717ed0b9611084f4856f10245c1429f856e0c9a144c62114a1093e36d8996849b225c1d04227820e130c23b8bcf095603cc50e8a0500960ad40d28ade825f017402d82f3025d0216325847b08ee0214194416189720582112c3ef07d207741bd41f1856217a20a6c5bb019e26320a4c14d0292252a0e6cac911710266211823f0199012604c8049066e015414485cd180a137c154841e826b32ec465412f817207c204cc997025e0264112803100aa31dc633896081330cdc1c0825300a22a5404c8aa0825f0cdc0978a9507ba01440e6412f866e04bc081813512c2073632d8258825f285404cc33700aa02641298259025e0c9419183ef0cb6050a04cc33705ca09345ad8961039a015463388cd05ca093416f82f70092180c44a867d0132206c266842316e622e204cc33711fe0bdc3db809880930e7c113839f066e0124028824f07320d7a024c2d7009102664658895053e21d204bc8ff012e02621bcc27906f1053e36586cf151e26e415c814e83c307842328492815b108c55e40ab815a02aa164c21b061e129c164413980aa04e21e5c665084619aa106c20d01922932123c41b048d056617f83cb02b201ea282c65f093513fe44b82d10836198a27cc4bb0a16032c4548637131a294a27ac02d14c1066602081988097098c083804b12d5025e22f809689e7109435542c19722306437b82c1070e0f3a1b1c64706c513be2d38cca83a3074423184928787173444b866a8297052c0a688e487070e0c5c743c187821154367434b94662c520f2c1d103ca01ea17ac4150cc5091e1b2825707d207944b840758d26055c03a41f783ee03da029c1070666078c0a183c300a62a5450e40b7848e244c05b4063802610e40314047808e00da0e2c4090cc5020e01682ed060a1d9c47b8b39069628f417a891b0722020c0e244e7868213862118666898f103426344dd83ca2a5226dc54b1619134e27984f489a311940f28492899f121c04d84828997105433344c7886e1aca262c4250d5d087633b821c81f719f407d411d8cfa0472097c33d025d0fee19e83fa846b194c11a428986660a22119c3310465012e03c804a897f15bc37341eb8ade07aa25ec56f0a8512de2b7854088d315bc23444a38ade15aa250c56f0ad1124e2c788c08917162c46044878b1a2302241c589118111f62c888c083c3078446041e583ca23020e8c1d1118111ce29288c088e3148c460446f8a4223020f1c1e31181119e25e88c088cb119c46044638abe230222ac5611181113e2ad88c088931574460443f8a5a230221dc535118110de29988c0886b119446044338a6223020ebc1d7118110a626988c0884b14bc460442389ba230220ec6d71181106e37288c0882b131c46041dd83ba2302209c6df1181103637188c08813133c46044078bd6237a202cc7b0f6e0642017c5cd09be10dc01743ff8eae06120fec45d153506460c888a281c70d940fe400d801a002c071429b91fe0a6a1fec8dd11fe117c528817503163004320421f97da331c068821e825f00c4112812f12dd02861768677005a25fc048876b101223dc3bf8931014101d603a898902ed060633b89ff043a01cc0c0811a87f7077c28f43e185a219a20d1c5190d4504460a2813b0346133408843cd880216921e5c97106b9018602180610e221c320c2c2cb03090e0619e83dd18d62582150c4df074107e607a89c683d30cfc1c040c185420e241c380c1102a300428387e70362186c3d340c18ee207e40608934806707a401943c78b9a317a0fec25703fa073439c43c58016003466d419d801a09c408b819c82c3152c0b043c381e6041c1998c6e830f153c0c3857c876b03145d043098a32033c1da83090ede2384483880f18d90ed631b863d14910e962cf83c6821b167c08640ff81fe23221d0ca311191089e11388c8873f0f84464439992f62322024c04911910e5e4b688c8871f2b1c46442af8b3e0aba1c6c64511910e2e2cf8cf4870b1b7446443818f3a23221b1c5b911910d7e4f788c8868f2c14464432d93a62322195c981119108ae11588c8864316c4464431f8c26232218ec60f11910c662cc88c8862716bc46442d78b962322168c5c711910b362cf8616846f167c11b42c98b7e2322161c5bd11910afe2cf859c8563) (q (ReplayFast.packedGroup 6 0x8f611e889484b30dfc18a4253859a212a022c5f30f221fcc08a83d5008a1efc313424f84ce092e14d878e847709b41cc423784b2094c11b82d683e309cc0f8422b8892233208dc6770f1a20241e883cf0d3a237c08d850118810506451823b115e144c0a08bf10f1e24ec1338887076e2182114c24f0095038e07188cd0db60b720edc0c50af106460ed8190844f18d431e8165069a016c12f825d149d088e23c842908de12620bec17d1095087e176802d076a03ec66a41ff88360bd20fdc36506b507e62f989ea80bf0b2c176801f121e017c0ff84410eda1d8c51b41e38ce2075e104827a835714ac42541a18a52212a0a8c3bf0355053e204835e826b11bc227868d0269052644a88b903f2221a0a1c34d069e09740a44135890e133c0a7412b8dee0a74152822308b6189a04bc8dd012d005610485f3059e142c35186a1102a1e3c3b280150a620f3a094c64b09ad041e16c8215051d0416114890c81df221c46588af05a60ff449e40e795260c0a071c6b5009501d6292807481bb104c12640d38682038a030c1d71095012e26f8191009611a2029c3a10152087c1fb86ae809b0d0420d898f05a20f0c43085c303c619c4095888700a611fc071836b112a212c1768aae809723340698341090a25cc46581351172018442580cf0bc6202440a89310ee205442a38aa50096013407388ed110e03cc57e404b909623341a08973119619c401680d301ba012c0838a9681bb03944434061868225cc465850b0ce200b426181d50dfe003c03080bb01de202440a880f10221f6449887710f6a1c8c0a880dd04c623b444340dd8a9e151c02a812910c2050c2ba838d0c060e2c1c080dd137d03be285849312fe17cc0fd40618682130c0ea86ff001e25cc465813f028a09d40748107020a2b7c430888700c203bc404871c80c30b4422e806104560b0a0a8c671161a0f820a1c143027e015405d8a5708d618e419584ad0c060e2c1e6412b8ce21d2c0728b5706fa212c544889481bb18142f8815081a722bc06981910496232a06bc221084102c6570836106b2068405840d389be0644069841b0255034e06980d7119a000447d83411145035e06988cd000204ac44e40d3915e1a5425f80d7068223340698c5f05a2193c1138861110e0884301864f0682317c2e184770ce2037435d854709562e1c07484010b560b9206ec82110361df414d82e5109603a461740d38d2a12fc45c80dd0552034a06ec53701ba144c42540dd868203740ea8145083224fa069c341119a19c4069869885530d0446686710be60aa434e80d3919a202449880d306450aa627e8513109603740ea8c2f06d6082c49c895f15ba05dc0d8819d1415035e1a08bef072e01241a082a901ad14de27e8513093e08be06e884a83632fec11741158f22203c31887e703620e2408a453589de10ba299c36b1095136e19f83c2848f0cfc12344a780d600da222c413084603321d5c43310950cce176867704f507061698c550f1e237447f8445180230a40e0417591fe05d215ac51f193906e60dc82fa83bb0774425421f886e0a62108c51b07d9034e33884da800b084400280d283171074279417588be05d40c58c01043e1e9a11bc2b5046d00c619983a1094e00c41d582db07d10dce110837289c308fc270424785be091a15dc34109be0f82041c0cb0105004e15d80128a630a7412a4135826a2332001c209058e0c0c3b688e10e021e4400182488187142c13f8091102a030c3cb8771047a277a297c0c516110276219831b0139113645c8bb5106908ee45781238246228a054c685047501d603a80a884f311342288496806700cc43a40f984f203e2112c27904490a6614c8874848f091c43a40a9815221d2071c0e310e906760ce887484ef09dc43a42d985b221d221ec43d10e914b655c8874847708ec43a4125824a21d2105c20b10e9095e12b88748a4b182c43a42a3854621d208bc11710e9148e56288748013002443a40b384f202ca290c86d10e9147e3d4887485170a2c43a451d938621d228dc73910e9114e22988748a2f200443a4511956a21d2284ca7d10e9141e55b887489ef1d1c43a406980d221d2033c06710e909be137887484d709ac43a4285850a21d216dc2db10e909ce139887489df17e443a406b80d621d2138c27110e90dde1bb887485bf0b7c43a406f84f201ba149c29310e90a46148887480db01b443a43718bf621d210bc279042d0a5614a887486ab0d5443a436d86da21d210ac21510e90b86170887485c70b8c43a436b86e221d2166c36b10e90ae615c82cc89cf119c224848683f707ec43a44c383aa03542668101027d11a620d84e684db09b443a428f851e21d21ffc67916850dce1b9846907fe21d2234c373121a21d21c1c5cd15f50b164508383196e0b1437b4439952a0fa2210c1850ea62374548406383661cdc38287d3024e05940b1857d0b0601fc031843909ca24b20a8c5ed02a22c1a1fbc471085d0c6608981ca838b106c0e242898002228a13ec8e1101e1d9c3bf88f705d619c41ca897f11be271c287810884f717cc5b842698be60a220d7cb6d13bd048e00c88348027315c00940618632003a00ac2c70f2e0f540d78c19079e1dc44878a9113e5000e00182c718aa30641e7810f04120a7403088110eda315c2bc8303002a0bc417789c50a02) (ReplayFast.packedGroup 6 0x1aba08dc18302ea01ea08bc11b022e10ba09ac1350339002e0058cc484eb07040d586b2837307040dc86b284c711dc233822b0955097e034817884b720543b8811e84b311bc4af42578342257a12ac133032d092e11783ab093d090e1298271013a055c1b0423f82a60d6211dc115026606c2041c9310f7600b407a854b0972020c25285ff09f5020e3dd88f701ea152c044808309e908b626a88ae842f1054257854717fe08aa105c1a905720672104c6650995057e0af84bc80df057c037417382e6212a0bcc179109505ee0bd884a82ef05dc42541f786ee212a0fac43b109507c6239884a838f071c42541c98392212a034c069109505c60b8884a80d701ac42540db81b6212a070c0e11095059e0b3884a82df05bc42541d983b2212a0e9c1d3109507560ea884a83d70dbc42541e786ce212a0e0c3751095035606a884a81b30364425406d80da212a0dfc53b109506e629f884a82af055c425416b82d6212a0b6c16d1095054e0a9884a82d305a4425415582aa212a0dac6b5094506c636988cc83531b2c466419d8d9e23320cbc6cd1199065636888cc832711544664191863a23320c7c5651199062e1dd88cc83130ef44664183876623320bac3b1119905961df88cc82b7159c4664151863e23320a7c3a9119904d61d788cc82670ee446641278db6233208dc68d1199045e34588cc822b1a3c466410d8cee0fba041c3110591006600c8082820b24e40fb4053881a014a075c5c508fd031e28680c681bf193c19240a58d2207c204ec2fd033901d61b28256809701d4025409b89c2012a04cc0990095024e0ca804a8103305c025407586861382019c2eb001a00b41bf867700661e3408d83d116a2060c3c18777062d00ce33b837f05d600b447b877f00660c5c05289bc8027294447087910c62203c3b6876305d6003416788d5050228b41c480810026070a039ca5111c2203c3b3877f11ee0bac016837f0cee06bc4de88df062e138c2f88108806709645008196804324ec4708114800b0bb400687970ee20b1418283030e521d440108004804723740ba400d879200cc0398001119a006445786830316003407c80230472085c2f5841d098a10941638209022610241cf8995068a170c03a876d0e021d8c12182550436096c20581a917fa0de464688d080eb0f240898001119a008c11c80730066107400c88af073e0d1420489950d06062c00680f9084a15e40ed80bb1096127c3a2842f0bb605440fa8417013901ce0df8001119a00cc006802313ca1e3c46e8209003222bc039853d0daa0f4c0c44073800223340118033001a212c06281b8806f09cc1ac4033919601cc4658033000223340118239003222bc08983c9047e00dc06f83c9022600044668023047208fc00c88af073e0d14019807509fa123c219884b018a024444a83b905ee06d203ac001119a08fc1e48113004608e400c88af073e0d140a884090cc600cc20b847d01d60c6c42540378d1a0592019c07500e600dc0198019115e031404884fd06f501d60398033003222bc425843306f501ce00088cd0382008a01bc001119a008c44a8075018a212c08681bf006e13f403982e701260412039c019115e14a429d842f09fa06fc16681170a4a09cc007806b00e60a4414982bd0406315451680938f1e23fc4e240738002233401185eb17d100de0198019115e127403a810d003222bc019818f0002233444a87e50d1e031442582cd0476045c0df8113079211e45fd806b041605ec0c989a903d6024c04d80370406049c2f5828b06b60df44858beb00e5049e1aa84570a5a10ba086c895006600044668023047200644578113021901d644a8033000223340118239003222bc0898075021b233434783c9081208fc1cf849f093604d41a28433087e192c23d83b90782324c0ad842e80eb22540df8001119a008c17d8033003222bc1698cc9130e1e3c3c8820319be14bc39a84fd1096127c1668117096601d4093800f0072129a075c001119a008c125892a8067006445784d5003222bc00088cd00460b4c05d8033047e06fc62a82fb15e61e3c44a8cdf0a5e13f442580e1022e06c2019c001003222bc05d88cd004608e408983c90cc6199c1a28133041203ac48288950d1e324c1dc80330d9e212c495878f19be14bc27e83c113b2125c543847b11a208b4086832081d7006445786630b860b4c3b688e10e461e446648b1512560f541be884b034e10cc0a7849708b2190c075862882670f240898001119a008c11c8019115e199c1a286630b860b4c05d830b19d6261c3b688e11096069c0df87010f22038421981b109ce121c1218b1505f2115410d837d065d029e22788cc801b006445781130d06029c00088cd001a1b5465f400d906a000446680230472029c2938479085a0f240c883770d4e13540e78133172a2f240068345001e03cc15f84d309010596204839f09160d12053c1e702ca225442588350002233401182d3014d079e1b681e7085e13bc1d6800104bb1b5446641e78a720a620b2c277054614d203ac2ff00e9031e06381b302c9048e45782eb0792079c3c788dd0606025c09188cb005e2a4a0f3c8d506fe0df400088cd112a0bac45782cf177e212c0f382cf115e0f541c382eb0712228437b825d11c2203c00988ca84bb015c22f8c830605079e34786d503cd)))) (q (q (ReplayFast.packedGroup 6 0x774290888700ba07941f68341067e146c41a88610032022c45c876708c623dc1a38a4303390176457853303ba14844438011119619dc176837d00ba017c41a81cb0032022c2aa809111721d9c47080ed01e2140c28a84150efe174c086405f80220134465405d86fa14cc0ee8521110e060c28d83f106820cfc41a8861162600642aa8767117203a447b841504562ab41c6402584a600940068001106a0454211805f00ba221c19d82f704aa04cc335835b064e0e94190405f8846018412983ab045e027c24c817d013a01ac5fd405d804a0c3408a800d106a004446588af00be065c0ce85ff0326017411c82d301de0ff401787f107120e1c0e187bf00fa18a403d838b02a1017e00688350022232c1be802f00bb012c430402f962a0ff43c7402584a6228c12381dd10c21484443805d004a00bc20483ab08fa121c22c8547039e11942e28603044225c41fc841f17a501760ee82530d261a44217806d03ea05e41ab8153042100be45782531146077429080750682091c012802f07da148c171851b05b605640a9800f06b201ac139817903e207d4217402f912e00444658671110e0bac41a886106fa25c43a584d1068e151c3d288b8804b053c0ce83ed0326146a008c0111146000412e800d106a009450f8886804b0044451802f004a000412e800d106a0bac02f805d112a0dfc41188611472048a02fc011114600bc01282cf000209740068835021e2efc3c788af11ba28e4073405d8002097450b8175024500be00888a3001a20d42228887004a012c549886105560372012c05d0022228c000800d106a097402f802f115e23f451c888710c2099c3c688f7004a225404382a0804b017402f802f115e0044451800104ba285c1b683ad19ca0092017c0111146000412e800d106a023c0178860811f1434067800d106a099c169878f177e259c17584b300df0334443405f8022228c02e800d106a012c04c8861110e017c457893b0ece23dc0378895010e0372037c0111146000412e8a17001a20d4016836d075a049467284ef07ed017e00888a3001a20d4211809b0002097450b842509e613bc1b8842f0446029c09b848680bb07dc00888a30002285c12e81aa80231b84008403f85fa090a012c4ef177610ba008c011067e009401ecc05115d009600880250706221a012c03d004a00441fa844c807b136c0084031829e065a012c02f0023218401e883500622a4c00885eb004a01744438b83045a2bec2e18b8309660cd406589f50ede1db439b89070e020c04577803f030a086c43786c711722254236805e80bb009443080310596004407c803d106a2a4c054806f011e22bc02e81c081530e2c0e78347089a22ba047c861059620d4549806f115e017456886af0c861a1409e405d83b61db4380805d039d01be1758861106a11340658aa704420d1a012c025110e018e44b8b82804b218401882cb007a2a4c012805385d621840e5824d07162ec201ec03d0c46221a01ec861006202044578a1b11720d0404d8a9305d62a440a687670382075447b83eb06fa2ab415d4031806220d41d0801109de0dc42178bbb039622bc34386af00a606ac27e84ed09e213ac25d89670e660ed40748063110e086409a803d1129018e2268411155100c6018888705d60e8400884ef06e210bc5dd88af0d0e286c02981ab198222e202ec2210309016e0a7819c80230044342842d08561ab435581c100b602041a0815f0135016e244889505da004434286ab09fa1ab40e0842d0856016c457815f038220d4062824d112e2e0c443893b0ede241c5af88b903fe0fd42e1837310c1016e00880a9004b13545c18887039e198c45385c301ae2182008c1a9085e004445785390d56190c09e4011835210bc00880250232225444381b91706225c01ec50d110e2e0c259867d05da033c0168cc1060a04c44b388b90ece1ccc3e7881b14361dfc0db8187043e20d2012c011110e06a421781b9023222541768a170d560a8c21b4011835210bc0dc8119112a004450b8ce50d560e8427e843705da033c660893b11721d9c3b7876d14361dfc39b8705120e20d425d81b3076a031c4d5826500ba016c31c8227061e02f41a4820703e500460dc8119112a0bb433e839500221acc35684c709fa190c15480cf005a330449d88b90ece1dbc50d808f126220d425983ff00c500461d08119112a0e5433e81b905da033c21882a9086e24ec2bd87670ede1dfc4e6834f025e02e4130814b02860044107807d007a01bc01283f3086a115a0d4c275053a0a9444381a903d20e841b48895041622bc154c39505d6330449d88b90ece1dbc50d877f0e0a20d409780c684171a1c65e41e98d0e1ab20d4c6870d5a09d465f88af019e0a9444382eb053a1a1c1d086ab09da13ac105819d035207a41be83d7152615ec202814d01d20c4c25888b8854b1a1c356829d0d0e09d41b4889505da1aac29388af05470cd4660886f11710a7634384710d550a6621e84dd03c902962f580a4852b06fc036817c8517045c21782b10c990a06035800e84f705540b94277887a07240ec851b087107961f483eb05b6079212cc133065107ae08a818b03d506ae35686af19ca13bc0d5842e817b0e441c980bd11e5027e204825880cf019c2288447013e0a520f5c26d06b503ee01680fb023a30420bacad103d6) (q (ReplayFast.packedGroup 6 0x204c05f80c9110e173c3bf89310ee21f4c08e81bb163e0df40378861040a03ec0038461037a0d444ce86ee804b005c00588a30a6600941ef83e503b2072401b807a804b005c00588a30a66009402f81a1037e10bc34882730506221c02e8040804b002c451853305fa09c412186430d261a44217806d037e05e401281530a360f9c148865f04f1010600588a30a660a54020805f004a05dc0858157085d0106451853300160a5400b81a1085e1a44139809d008214740fd83590c96054c0b6851b051e0f9c07b85048083002c4518081106a005c00e801906fa0f6c020808910c2013e1e388b8802f019402788951146005c0ea8835003a002c00c8011119601d444380a116ba140445c827d0fda297203ac533066a09da032c04f112a228c00b81d9039201ec28d8051801614cc00888cb09fa06840df8171035e10bc101826f051d013e451801703b2072403d851b001614cc4b8803784da0d640b5816902ce0a3c26a8104802f005c44a8037106a004446582ed003a002c45185330032148444380a116ba13f428088b904fa2a2c52e40179146005c1d3801d0032002c01281a1036a0df401b883500ea14cc290833f110e21840208089092212545ee84ab1171005e451853307da005c28d8271047d0106451853300160a5400888cb003a19c400c837d004a25c43a58089034201a445c842f02e611dc1a98336803b228c093801c806b038c41a401d914600740ec81c900f60a5c299811b0a360fa40ea88350022232c01a8895001600640168335067e221c43080a900820244482850f0a021d9c3b688e111ee1c044078b391802252c0e78221033101064518533003a076408d81c90a360fa419a88870022232c01a889503aa006419f80a910c2002c03d8297106a02ec02084fd14ba013c0bd806d022e067425084d504ad013e02781e1033a065408b82b30a2d010606480bf005a25fc0d78809102a204c1028cc711ee1dc43898b391822118416a808d147e110c032401d806e20d400888cb006a22544518533003200b4290888700a20fb415e82df0a362184054817f00ee02ec04889050a1e14043b3876f0eda238447b8701101e2834600894b084e01040468715049200740324077914614cc1f682df10c2146c01a8895001600444658295022e065c0ce818f02b6067c21788b902ee064407a84fd03da0b92028c8a30a6614844438011119600d444a867705da0df40c1811b0a3601a41f8833f10c2014405d8091120a13f43b389b304bd014644a800b114614cc00888cb052a05f40b984fd0342013c0ae81ef016a0a2a01bc00b0102228a01ac00b114614cc08a814f0a46005c0ec81c90a3601ec13681eb06b20bfc0b5816902ce003c3f28035051d005e00588a30a660fb402f81a1037e146c2178153006d002e00888cb0032021c457850b114614cc0458051106a072c048889500160f7c1f281d9039201ec136835902d20a3c04782908017014441a88af0a66006400888cb014e002c19a82f70ed2147c074857f1171002e0538019115e014441a84bb0396004446586710a1614cc44382eb002e22e400583e705be146c430817f073601e437b879f0806026c06f83848017004446588af0032014441a8887002e22e417580770976072c338850b067e197432f8861073601e4055839d0dee1e7c201809b01be11740058bdf078a0d8a005c0190022117405c800b005d02e622e81fd153212da03cc4bb05e501de0538019115e014441a84bb0396004446586710a1614cc03e807900ee0b8c1f38335067e197432f888710c20bac00b839b117202ac1ce86f70f3e019c1e2823108062f7419680df01371f843ed87710f660a34106824480cf01a40be817302ae055425b845300ce026a055c67105d60e6c25d850b005a02ac3a580ff041a0c1c27482050eea1ecc3cd40a780a220d445780190022232c1be83db0746221c00b88b9014e2fbc43040ab835a153c4a940a78022232c41a8887002e22e4338874b0709014600888cb003222bc28581d50682014444a8cbb1172133400888cb0122028405d8a9f110d01461a0805103aa14cc1f3851b02a60d64138828502e6027e06d80d5001d01460ea8511068214cc1ee897100d2027c430850900a208dc10a800f01aa09ea04fc37d03aa14444438011119619c43a582ba813709c4007408b8022232c00c8087115e228c65d88b91436022a047c5eb040613e2043c8a30022232c00c88af010e022e6268834810f049c29981d506820fc41f581830a3501be16f833107cd017e017805d81b2038400740258a6625c4012835704bd00ce05580db001d00be129817702fa0554140402580d2097c0be815702aa038404e800e80330064317841b0511006601288950032228c006883500c2108c01783ab049611f420b8662805f003441a84230022232c457806f06fe00ba011cb1500461e3a017c00d0cee0bb40178073030200cc2f880d1120a15c404887670a061dfc0844019912a14cc0ee8521110e00640408409075620d4243854700ba0fb428d819308c608d4492814880bb225400c840903ba0eac243847d0a6614844438011119619dc1be81a50a360fc419f886108ca046c3a584fe803314cc0ee8521110e22bc02f864300ba07941f683410a3620d400c88b9082a0bd423181d1081e12a202fc8af0a66) (ReplayFast.packedGroup 6 0x241c33080e501fa2d4c33788b9112a08ac02d400780060044465808101a622bc44a867701c900164518005001a026441a4005914621840018011119603044434003800a002c00180070022232c0008339114608a441a8c4d007900160058003000e001400088a3003a0774024841b102a20d415b82330ee222bc0f38b131129002e00580051526218400888cb000619c400383350be600740f180eb059607e41998963102a0bbc178889500361d6436386ed04361c341208323063201fc021400b8512000e00588af000e301c001400b8006002c003801111960014016850b012e31343c787bd0fe220d402481cd114611b425a85f301661a8c46a88a10262205424187710eca015c01387130255000e00188a3002622bc0038127181d000e00988af001a20d41178861000a0b1c549800b000e004446584d9067624fc2f982570b860ccc001889505d218dc0498259159e040c2ff84a10475004e0028a9310c2002c00380111196142c62681af106a2254099833b002a228c0ea81e7024e0faa005c00700161984031400b9146003441a8099000f005c00888cb000e19c444380050512002c0098019106a0cfc00e88091262008c3018b73009d008e11c8213071e130404188b88033004c00380810511004e0028887000e005c00582890022232c4578013189a00d200bc007000a006441a800f00460034451841b002d008e00c8835000a001c44382eb115e2b2c470880f003b00440cd88ca803301840038005001e0a2419e80e3002608bc09c4013800e0a240f38895115e221c003839505d6004446580050be60ccc4ed8991043a083c103881509ca06343b8845f0ddd003e443800b85d6004446581e310c1001e4438011119600140038835001a228c0058c4d115e049c4538011119620d462688af10c202a4165800e801720d400688a3000a002c0098661002f0cfc1cf401390c200344518661038a0b2c2e1800f825a073a005c835001a228c33084db000a20d400688a30cc2218454982cb00a5001e44380070102228c00888cb000a17cc00989771525001e0898887000a001c007800b017623b4470880f0f220044465862f0be60b3c46a869b06fa0e2433781970bfe0112007c123110d002e003888700c2004446580050be6004c54983430159001e45788870022232c0028007017623b4470880f0016142c606400b88d2228a003c8af110e228c00888cb000a001c285822900132a4c134400791460d0409381d5000a004421183cb028a04fc2e18039153a079c00383fb04a2046c112400790c22a4c45a8a90800b001c0008007001a20d400c8009034e074c0e3807b0016225400b801d115e08bc26c8257000a2b7449c8a5d0942003c0b2829f0361003e003800d106a08bc49c849f1346244c00888cb110e02dc1bf80730056168c101800f043609ac100401d8022232c00588950cee0bb400481a7000e003441a80190a1609fc0d78809102a080c3bf879716a20f5406182bd18ee2182005c007001a20d400481d3038e01ec0d3801104a604540c5826d03d600fc27b803306b2192c17f800f02d605a40838861146a03ba004c007001a20d4004822f09b2095c0058895002e24fc0a280050832127a002c0111196225433b82ed090a001c00c84fd037e25fc04881af085e202440a85cf0efe1e5c0028b51114208f459082050e32028c3ad87ee802f0044465867705da001c006883500320cec1a1888710c20dfc14382d30b261e344ff881511ee1dfc2f88c2d02121232005c007001a20d400484d9045e095c1298115052a00fc217805f04e6002c09f8017016204cc283401788ee04041ec849a801713f4003800d106a13641178257085e09cc08a803f04a60044465833b0686221c43082eb00160df428e835b0252003a005c34b00e206440524009800e003441a80190022232c457850b0016002444a82ed0cee09fc0488809102a02ec26f877f0f2e05145a8805501862182004c007001a20d408a803f013e045401f82530032001c457800b001a20d40088017005e00940ab815502a605b425b800f0896111c00e82f709ee0d6c03d8009008d007608a802502ae12dc228816d02a60554129801d004601ec15682a703620a4c0148110804b094c0b9835d00d6262a011c25302ae054c25b807b04da114a00ec25300d2019c0b98095028a04ec2668ae0802f094c00388af00320044465837d0312062c011807b10c20b84033400b801a20d400888cb06760d0c443886107fa1e3c160803b102a1dc40904007803a002c4518019002e009444a800703aa00dc02888a307be0f8c02040519146001c0ec81c900f6005c1f28025112a002c2998011119602ec06c80e102de241400788e104d6203c2038290808320d452e88b916ba221c0428bf4806f228c00381d9039201ec00b83e5004a014444a40078022232c012889505da007400588a30a6600640168081106a001c05d80d901c22414048800f0ece1dbc47084fd0a1e14043bf8931101e09f408e8b1f1802221c4a5833505f201f454a806f056a218402c8178800f002c4518081106a009444a801d0a66006414a800702fa05dc52e806900d622e40578b5d110e0cd454a80f30651001e00588a3010220d400888cb004a2254176801d0ce214cc00c802d09fa06844bf8091035e02842178809102a))) (q (ReplayFast.packedGroup 4 0x1c0048835189a303c4574009824e2882003c00510c2004446580030002144c44382eb05361ccc0048007106a02a4062811f194e31343b388e1117222bc40784c108ee0d1c34e82210c66077a004c8870022232c00180010a260022002c0111196000c0008861049e228a000c00b000a000400988a280172184007800b000a00444658003066a106c44b839f0cd622bc1688519009a03ac41a829916de0d9444a400f85120012005c00f0016001444380030096007412d8834801f002c007800480170014144800b0027106c26d400b910e218400282890022232c3388003005a106c072829b000e22bc3ba87db103620d40e782e501be03a407a8401042e22e2002c00b000a0ce431783c28017221c002862f0016136c451400b80060044465800d004220d451c88ae800b001400580030cc20adc45780111196004c54985f3002a0c22009c00b000a198415b88af002622e42368003019e00444658519066a0a641b28895003e00562598b8280270cd41e482088017221c17580050cc22184001801111960a6c3f8800b15262a442f982cb03ae0ccc470866f112a203c01881a30bfe22bc31285c30389002e43080030022232c14d8775110e00143308007106a002c45781cf05ca03a407a82631171002e00880031196047c470880f0ede) (q (ReplayFast.packedGroup 2 0x1600180111196000400385e3102a1d243b8800510c2144c004883502c206cc062811f03b622e40b18091110e13240a38895066a0e8c1b28ca307c20abc1ac4009800600444658001000e178c40489310ce200141a08081057622bc23a8cbb01ca2abc1be88b9110e0ba450e4007800a000400888cb024e) (ReplayFast.packedGroup 1 0xc00888cb000200140038835189a31444574007800608a400240039146003441a80050002004446580030686301445780cf028212d40e68021110d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2076740 : (runProg 6 (evenMask 217) (s2076740,get4 s2076740 0) p2076740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h50 h56 h58 h64 h90 h100 h114 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have good : Claims4 f s2076740 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,Z859,Z1765,(R u56 Z2808 56)⟩,⟨⟨(R u7 Z336 7),Z4041,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1102 u30 30),(R u121 Z2109 121),(R u57 Z3124 57)⟩,⟨Z523,(R (R (R u26 Z1309 26) u28 28) u30 30),Z2332,Z3335⟩,⟨(R u7 Z707 7),Z1555,(R Z2460 u64 64),Z3591⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,Z926,(R u100 Z1869 100),(R u56 Z2875 56)⟩,⟨⟨(R u1 Z389 1),Z4072,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1146 7),Z2170,(R (R Z3183 u30 30) u58 58)⟩,⟨(R Z567 u28 28),Z1375,Z2356,Z3397⟩,⟨(R u71 Z748 71),Z1579,Z2601,Z3651⟩⟩,⟨⟨⟨Z158,Z3963,Z158,Z158⟩,(R Z991 u28 28),(R u37 Z1914 37),(R u121 Z2939 121)⟩,⟨⟨(R u26 Z446 26),(R (R Z4147 u50 50) u114 114),(R u26 Z446 26),(R u26 Z446 26)⟩,Z1187,(R u124 Z2252 124),(R Z3235 u64 64)⟩,⟨Z596,(R u124 Z1439 124),Z2376,Z3449⟩,⟨Z778,Z1598,(R Z2646 u123 123),Z3722⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z3993 u50 50) u114 114),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1032,(R u56 Z2031 56),(R u124 Z3098 124)⟩,⟨Z484,Z1220,(R u37 Z2278 37),(R u124 Z3303 124)⟩,⟨(R Z673 u30 30),Z1498,Z2418,Z3530⟩,⟨Z802,Z1648,(R u101 Z2738 101),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z875 26),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2817⟩,⟨⟨(R u7 Z342 7),Z4045,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1109,(R Z2140 u58 58),(R u121 Z3138 121)⟩,⟨Z535,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2340,Z3341⟩,⟨(R u7 Z716 7),Z1559,Z2482,Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3943,(R u65 Z64 65),(R u65 Z64 65)⟩,Z954,(R u101 Z1891 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4078,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1161 71),(R Z2217 u123 123),Z3200⟩,⟨Z574,(R Z1390 u123 123),Z2362,Z3415⟩,⟨Z761,Z1583,Z2618,Z3666⟩⟩,⟨⟨⟨Z179,Z3973,Z179,Z179⟩,(R Z996 u28 28),(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨(R u26 Z454 26),(R (R Z4153 u50 50) u114 114),(R u26 Z454 26),(R u26 Z454 26)⟩,Z1194,(R u124 (R u100 Z2257 100) 124),Z3247⟩,⟨Z602,Z1461,Z2385,Z3458⟩,⟨Z787,Z1606,(R u124 Z2682 124),Z3756⟩⟩,⟨⟨⟨Z287,Z4000,Z287,Z287⟩,(R Z1049 u5 5),(R (R Z2061 u103 103) u120 120),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z493,Z1235,(R u37 Z2296 37),Z3317⟩,⟨Z680,Z1530,(R Z2430 u103 103),Z3564⟩,⟨Z808,Z1654,Z2748,Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,Z3877,Z35,Z35⟩,(R Z887 u50 50),(R u100 Z1852 100),Z2847⟩,⟨⟨(R u71 Z362 71),Z4057,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1126,Z2150,(R u121 Z3149 121)⟩,⟨(R Z545 u67 67),Z1359,Z2344,Z3373⟩,⟨(R u7 Z725 7),Z1564,Z2487,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3952,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z964 u67 67),Z1905,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z427 65),Z4135,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1169 71),(R Z2222 u123 123),(R Z3209 u122 122)⟩,⟨Z578,Z1425,Z2368,Z3432⟩,⟨Z770,Z1588,Z2627,Z3707⟩⟩,⟨⟨⟨Z184,Z3979,Z184,Z184⟩,Z1015,(R u101 Z1939 101),(R u57 Z3011 57)⟩,⟨⟨(R u26 Z460 26),Z4161,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1199,(R u124 Z2261 124),(R Z3262 u123 123)⟩,⟨(R Z625 u5 5),(R Z1472 u30 30),Z2394,Z3491⟩,⟨Z794,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u37 Z2703 37),Z3760⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4009,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1054,(R u57 Z2074 57),(R u57 Z3106 57)⟩,⟨Z499,(R u57 (R u26 Z1245 26) 57),(R u101 Z2311 101),Z3322⟩,⟨Z693,Z1540,Z2437,Z3570⟩,⟨(R u1 Z821 1),Z1658,(R u56 Z2767 56),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z916 u90 90) u114 114),(R u100 Z1860 100),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R u71 Z368 71),Z4063,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1135 7),(R Z2166 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨Z550,(R Z1365 u28 28),Z2348,Z3384⟩,⟨(R u71 Z740 71),Z1569,(R u121 Z2529 121),Z3620⟩⟩,⟨⟨⟨Z141,Z3958,Z141,Z141⟩,Z970,(R u37 Z1909 37),(R u57 Z2926 57)⟩,⟨⟨Z436,(R (R Z4141 u50 50) u114 114),Z436,Z436⟩,(R u71 Z1175 71),Z2230,Z3230⟩,⟨Z586,(R u124 Z1429 124),Z2372,Z3439⟩,⟨Z774,Z1592,(R Z2641 u123 123),Z3715⟩⟩,⟨⟨⟨Z247,Z3984,Z247,Z247⟩,Z1022,Z2011,(R u57 Z3015 57)⟩,⟨Z473,Z1209,(R u124 Z2265 124),(R u124 Z3296 124)⟩,⟨Z637,Z1494,Z2409,Z3515⟩,⟨Z798,Z1638,Z2722,Z3784⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4015,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1076,(R u121 Z2096 121),(R u57 Z3116 57)⟩,⟨Z512,(R u121 Z1276 121),(R u101 Z2320 101),Z3327⟩,⟨Z702,(R Z1547 u90 90),Z2446,Z3577⟩,⟨(R u65 Z847 65),(R u100 Z1751 100),Z2788,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,Z864,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u56 Z2811 56)⟩,⟨⟨(R u7 Z339 7),Z4042,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1103,(R Z2112 u97 97),(R u121 Z3132 121)⟩,⟨Z525,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2335,Z3336⟩,⟨(R u7 Z710 7),Z1556,(R Z2461 u64 64),Z3593⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3939,(R u1 Z45 1),(R u1 Z45 1)⟩,Z947,(R u100 Z1870 100),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z4073 u50 50) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1148 7),Z2191,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R Z569 u28 28),Z1378,Z2358,Z3401⟩,⟨(R u71 Z749 71),Z1580,Z2607,Z3661⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3964,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,(R Z992 u28 28),(R u37 Z1915 37),(R u121 Z2940 121)⟩,⟨⟨(R u26 Z450 26),Z4148,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u56 Z1189 56),Z2253,(R Z3236 u64 64)⟩,⟨Z597,(R u124 Z1440 124),Z2377,Z3452⟩,⟨Z780,Z1600,Z2647,Z3746⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3994,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1041,(R (R Z2033 u36 36) u39 39),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨(R Z487 u90 90),Z1222,(R u37 Z2285 37),Z3306⟩,⟨(R Z675 u30 30),Z1499,Z2420,Z3531⟩,⟨Z803,Z1651,(R u101 Z2740 101),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,Z876,(R u100 Z1845 100),Z2824⟩,⟨⟨(R u7 Z343 7),Z4048,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1112,(R Z2141 u58 58),(R u121 Z3142 121)⟩,⟨Z538,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2341,Z3351⟩,⟨(R u7 Z719 7),Z1560,Z2483,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3944,(R u65 Z65 65),(R u65 Z65 65)⟩,Z956,(R u101 Z1892 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4132,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1163 71),(R Z2219 u123 123),(R Z3205 u122 122)⟩,⟨Z575,(R Z1391 u123 123),Z2365,Z3424⟩,⟨Z764,Z1584,Z2619,Z3670⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z3974 u50 50) u114 114),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1001,(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨⟨(R u26 Z456 26),(R (R Z4156 u50 50) u114 114),(R u26 Z456 26),(R u26 Z456 26)⟩,(R u56 Z1195 56),(R u100 Z2258 100),(R Z3258 u123 123)⟩,⟨Z605,(R Z1468 u30 30),Z2388,Z3469⟩,⟨Z788,Z1614,(R u100 Z2683 100),Z3757⟩⟩,⟨⟨⟨Z290,Z4001,Z290,Z290⟩,Z1050,Z2064,(R u124 (R Z3103 u123 123) 124)⟩,⟨Z494,(R u57 (R u26 Z1239 26) 57),(R u101 Z2304 101),Z3318⟩,⟨Z682,Z1534,(R Z2432 u103 103),Z3566⟩,⟨Z809,Z1655,Z2753,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,Z891,(R u100 Z1853 100),Z2850⟩,⟨⟨(R u71 Z365 71),Z4058,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1127,Z2152,(R u121 Z3150 121)⟩,⟨Z546,(R Z1362 u28 28),Z2345,Z3375⟩,⟨(R u71 Z733 71),Z1565,(R u57 Z2499 57),Z3617⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3953,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z966 u67 67),(R u37 Z1906 37),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z428 65),Z4138,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1171 71),Z2223,(R Z3210 u122 122)⟩,⟨Z580,Z1426,Z2369,Z3433⟩,⟨Z771,Z1589,Z2630,Z3708⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3980,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1017,(R u101 Z1940 101),(R u57 Z3012 57)⟩,⟨⟨Z462,Z4167,Z462,Z462⟩,(R u56 Z1200 56),Z2262,(R Z3263 u123 123)⟩,⟨Z628,Z1485,Z2401,Z3509⟩,⟨Z795,(R (R Z1631 u28 28) u64 64),(R u37 Z2710 37),Z3762⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4010,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1058,(R u57 Z2076 57),(R u57 Z3110 57)⟩,⟨Z500,(R u57 Z1248 57),(R u101 Z2313 101),Z3323⟩,⟨Z699,Z1541,Z2439,Z3572⟩,⟨Z833,Z1712,(R u56 Z2768 56),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,Z917,(R u100 Z1865 100),(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R u71 Z369 71),Z4064,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1137 7),(R Z2167 u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z551,(R Z1366 u28 28),Z2349,Z3385⟩,⟨(R u71 Z742 71),Z1571,(R u121 Z2532 121),Z3632⟩⟩,⟨⟨⟨Z152,Z3959,Z152,Z152⟩,Z971,(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨⟨Z440,Z4142,Z440,Z440⟩,Z1177,Z2236,(R Z3232 u64 64)⟩,⟨Z593,(R u124 Z1430 124),Z2373,Z3443⟩,⟨Z775,Z1594,(R Z2642 u123 123),Z3716⟩⟩,⟨⟨⟨Z261,Z3990,Z261,Z261⟩,Z1023,(R u56 Z2025 56),(R u124 Z3095 124)⟩,⟨Z477,Z1210,(R u124 (R u100 Z2266 100) 124),(R u124 Z3297 124)⟩,⟨(R Z647 u69 69),Z1495,Z2411,Z3519⟩,⟨Z799,Z1639,(R u101 Z2729 101),Z3786⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4016,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1097 u30 30),(R u121 Z2100 121),(R u57 Z3117 57)⟩,⟨(R Z515 u3 3),(R u121 Z1277 121),Z2325,Z3328⟩,⟨Z703,(R Z1551 u90 90),(R Z2456 u64 64),Z3578⟩,⟨(R u65 Z849 65),(R u100 Z1753 100),Z2799,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u26 Z866 26),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z340 7),Z4043,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1105,Z2117,(R u121 Z3136 121)⟩,⟨Z526,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2336,Z3337⟩,⟨(R u7 Z713 7),Z1557,Z2469,Z3596⟩⟩,⟨⟨⟨Z61,Z3940,Z61,Z61⟩,Z948,(R u37 Z1875 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4074,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1149 7),Z2193,Z3188⟩,⟨(R Z570 u28 28),Z1381,Z2359,Z3408⟩,⟨(R u71 Z751 71),Z1581,Z2615,Z3663⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3971,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,(R Z994 u28 28),(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨⟨(R u26 Z452 26),Z4151,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u56 Z1191 56),(R u100 Z2254 100),Z3245⟩,⟨Z598,(R Z1441 u90 90),Z2379,Z3454⟩,⟨Z782,Z1603,(R u56 Z2654 56),Z3752⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3997,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1044 u5 5),(R u100 Z2048 100),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨(R Z490 u90 90),Z1225,(R u37 Z2291 37),(R u124 Z3309 124)⟩,⟨(R Z678 u30 30),Z1528,Z2424,Z3534⟩,⟨Z804,Z1652,(R u101 Z2742 101),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z878 26),(R u100 Z1848 100),(R Z2832 u39 39)⟩,⟨⟨Z360,Z4049,Z360,Z360⟩,Z1121,(R Z2142 u58 58),(R u121 Z3143 121)⟩,⟨(R Z540 u67 67),Z1341,Z2342,Z3352⟩,⟨(R u7 Z720 7),Z1562,Z2484,Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3945,(R u65 Z66 65),(R u65 Z66 65)⟩,Z958,(R u101 Z1901 101),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z421 65),Z4133,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1165 71),(R Z2220 u123 123),(R Z3206 u122 122)⟩,⟨Z576,(R Z1392 u123 123),Z2366,Z3425⟩,⟨Z765,Z1585,Z2620,Z3689⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3975,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1003,(R u101 Z1937 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u26 Z457 26),(R (R Z4157 u50 50) u114 114),(R u26 Z457 26),(R u26 Z457 26)⟩,Z1196,(R u124 Z2259 124),(R Z3259 u123 123)⟩,⟨Z609,(R Z1469 u30 30),Z2389,Z3483⟩,⟨Z790,(R (R Z1627 u28 28) u30 30),(R u124 (R u100 Z2693 100) 124),Z3758⟩⟩,⟨⟨⟨Z293,Z4002,Z293,Z293⟩,Z1051,(R u57 Z2067 57),(R u124 (R Z3104 u122 122) 124)⟩,⟨Z496,(R u57 (R u26 Z1242 26) 57),(R u101 Z2307 101),Z3319⟩,⟨Z687,Z1535,(R Z2434 u103 103),Z3568⟩,⟨(R u1 Z814 1),Z1656,(R u56 Z2755 56),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,Z902,(R u100 Z1854 100),(R (R Z2853 u103 103) u120 120)⟩,⟨⟨(R u71 Z366 71),(R (R Z4059 u50 50) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1128,Z2156,Z3158⟩,⟨Z547,(R Z1363 u28 28),Z2346,Z3380⟩,⟨(R u71 Z736 71),Z1566,(R u57 Z2503 57),Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3954 u50 50) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z968 u67 67),(R u37 Z1907 37),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z430 65),Z4139,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1172 71),Z2224,Z3211⟩,⟨Z581,(R u124 Z1427 124),Z2370,Z3434⟩,⟨Z772,Z1590,Z2632,Z3710⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3982,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1018,(R u101 Z1941 101),(R u57 Z3013 57)⟩,⟨Z467,(R u56 Z1201 56),(R u124 (R u100 Z2263 100) 124),(R u124 Z3291 124)⟩,⟨Z631,Z1487,(R Z2404 u39 39),Z3510⟩,⟨Z796,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u37 Z2716 37),Z3763⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z4011 u50 50) u114 114),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1067,(R u57 Z2083 57),(R u57 Z3111 57)⟩,⟨Z503,(R u57 Z1253 57),(R u101 Z2316 101),Z3324⟩,⟨Z700,Z1542,Z2440,Z3574⟩,⟨(R u65 Z840 65),(R (R (R Z1735 u33 33) u36 36) u50 50),Z2773,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,Z919,(R u100 Z1866 100),(R u56 Z2860 56)⟩,⟨⟨(R u71 Z370 71),Z4070,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1143 7),(R Z2168 u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z559,Z1372,Z2351,Z3386⟩,⟨(R u71 Z745 71),Z1572,(R (R Z2537 u97 97) u114 114),Z3641⟩⟩,⟨⟨⟨Z153,Z3960,Z153,Z153⟩,Z973,(R u37 Z1912 37),(R u57 Z2928 57)⟩,⟨⟨Z441,Z4145,Z441,Z441⟩,Z1182,Z2250,(R Z3233 u64 64)⟩,⟨Z594,Z1437,Z2374,Z3445⟩,⟨Z776,Z1595,(R Z2644 u123 123),Z3718⟩⟩,⟨⟨⟨Z264,Z3991,Z264,Z264⟩,Z1025,Z2026,(R u124 Z3096 124)⟩,⟨Z479,Z1213,(R u124 Z2268 124),Z3300⟩,⟨(R Z651 u69 69),Z1496,Z2414,Z3522⟩,⟨Z800,Z1641,(R u101 Z2732 101),Z3787⟩⟩,⟨⟨⟨Z334,Z4034,Z334,Z334⟩,(R Z1098 u30 30),(R u121 Z2102 121),(R u57 Z3118 57)⟩,⟨(R Z519 u3 3),(R u121 Z1279 121),Z2329,Z3331⟩,⟨Z704,Z1553,(R Z2458 u64 64),Z3579⟩,⟨(R u65 Z853 65),Z1756,(R (R Z2802 u114 114) u120 120),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3868,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u26 Z869 26),(R u100 Z1799 100),(R u56 Z2815 56)⟩,⟨⟨(R u7 Z341 7),(R (R Z4044 u50 50) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1107,Z2124,(R u121 Z3137 121)⟩,⟨Z529,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2339,Z3339⟩,⟨(R u7 Z714 7),Z1558,Z2481,Z3609⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3941,(R u65 Z63 65),(R u65 Z63 65)⟩,Z952,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z410,Z4077,Z410,Z410⟩,(R u71 Z1158 71),Z2195,Z3199⟩,⟨(R Z572 u28 28),(R Z1389 u123 123),Z2361,Z3412⟩,⟨Z758,Z1582,Z2616,Z3665⟩⟩,⟨⟨⟨Z178,Z3972,Z178,Z178⟩,(R Z995 u28 28),(R u101 Z1933 101),(R u121 Z2942 121)⟩,⟨⟨Z453,Z4152,Z453,Z453⟩,Z1193,(R u124 Z2255 124),Z3246⟩,⟨Z599,Z1447,Z2382,Z3456⟩,⟨Z785,Z1604,(R u124 (R u100 Z2681 100) 124),Z3754⟩⟩,⟨⟨⟨Z285,Z3998,Z285,Z285⟩,(R Z1046 u5 5),(R u100 Z2055 100),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨(R Z491 u90 90),(R Z1233 u120 120),(R u37 Z2294 37),(R Z3314 u120 120)⟩,⟨Z679,Z1529,Z2427,Z3563⟩,⟨Z805,Z1653,(R u101 Z2745 101),Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3876,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u26 Z881 26),(R u100 Z1850 100),Z2843⟩,⟨⟨(R u71 Z361 71),Z4056,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1123,Z2148,(R u121 Z3144 121)⟩,⟨(R Z541 u67 67),Z1358,Z2343,Z3372⟩,⟨(R u7 Z722 7),Z1563,Z2486,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3951,(R u65 Z68 65),(R u65 Z68 65)⟩,Z961,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4134 u50 50) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1167 71),(R Z2221 u123 123),(R Z3207 u122 122)⟩,⟨Z577,(R Z1393 u123 123),Z2367,Z3427⟩,⟨Z768,Z1586,Z2626,Z3696⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3978,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1012,(R u101 Z1938 101),(R u57 Z3010 57)⟩,⟨⟨(R u26 Z459 26),Z4160,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u56 Z1197 56),(R u100 Z2260 100),(R Z3260 u123 123)⟩,⟨(R Z621 u5 5),(R Z1470 u30 30),Z2392,Z3488⟩,⟨Z791,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2700,Z3759⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4008,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1053,(R u57 Z2070 57),Z3105⟩,⟨Z497,(R u57 (R u26 Z1244 26) 57),(R u101 Z2310 101),Z3321⟩,⟨Z689,Z1536,Z2435,Z3569⟩,⟨(R u1 Z817 1),Z1657,Z2762,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z912 u90 90) u114 114),(R u100 Z1856 100),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R u71 Z367 71),Z4060,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1129,(R Z2164 u122 122),Z3166⟩,⟨Z548,(R Z1364 u28 28),Z2347,Z3382⟩,⟨(R u71 Z739 71),Z1568,(R u121 Z2525 121),Z3619⟩⟩,⟨⟨⟨Z87,Z3955,Z87,Z87⟩,(R Z969 u67 67),(R u37 Z1908 37),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z431 65),Z4140,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1174 71),Z2227,Z3225⟩,⟨Z584,Z1428,Z2371,Z3437⟩,⟨Z773,Z1591,Z2633,Z3713⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3983,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1021,Z1957,(R u57 Z3014 57)⟩,⟨Z470,(R u56 Z1202 56),(R u100 Z2264 100),Z3293⟩,⟨Z635,Z1489,(R Z2408 u39 39),Z3512⟩,⟨Z797,Z1633,(R u37 Z2719 37),Z3764⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4012,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),(R u121 Z2093 121),(R u57 Z3112 57)⟩,⟨Z509,(R u121 Z1274 121),(R u101 Z2317 101),Z3325⟩,⟨Z701,Z1546,Z2444,Z3575⟩,⟨(R u65 Z843 65),(R u100 Z1749 100),(R Z2778 u50 50),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,Z922,(R u100 Z1868 100),(R u56 Z2869 56)⟩,⟨⟨Z386,Z4071,Z386,Z386⟩,(R u7 Z1145 7),(R Z2169 u122 122),(R (R Z3182 u30 30) u64 64)⟩,⟨Z564,Z1373,Z2353,Z3390⟩,⟨(R u71 Z746 71),Z1577,Z2594,Z3645⟩⟩,⟨⟨⟨Z155,Z3961,Z155,Z155⟩,Z982,(R u37 Z1913 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u26 Z443 26),Z4146,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1184,(R u100 Z2251 100),(R Z3234 u64 64)⟩,⟨Z595,(R u124 Z1438 124),Z2375,Z3446⟩,⟨Z777,Z1597,(R Z2645 u123 123),Z3719⟩⟩,⟨⟨⟨Z267,Z3992,Z267,Z267⟩,Z1028,(R u56 Z2027 56),(R u124 Z3097 124)⟩,⟨Z481,Z1219,(R u124 (R u100 Z2269 100) 124),(R u124 Z3302 124)⟩,⟨Z652,Z1497,Z2415,Z3524⟩,⟨Z801,Z1642,(R u101 Z2736 101),Z3789⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4035,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1100 u30 30),(R u121 Z2106 121),(R u57 Z3123 57)⟩,⟨Z522,(R u121 Z1280 121),Z2330,Z3333⟩,⟨Z705,Z1554,(R Z2459 u64 64),Z3589⟩,⟨(R u65 Z856 65),(R (R Z1763 u97 97) u114 114),Z2806,Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2076740 ok2076740)
