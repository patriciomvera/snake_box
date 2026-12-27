import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1936521 : Store4 := (node (node (node (node (node (lf 286739) (lf 136903761928345) (lf 3408255) (lf 286739)) (node (lf 972878685320454280) (lf 136904835899561) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1433771) (lf 8255299679) (lf 1433771) (lf 1433771)) (node (lf 105015575691422) (lf 3473729) (lf 105015575691422) (lf 105015575691422))) (node (node (lf 9740205152083120300036) (lf 1843421) (lf 136350717116456) (lf 9740205152083120300036)) (node (lf 2214846489) (lf 909419) (lf 2214846489) (lf 2214846489)) (node (lf 11745452199) (lf 3260675) (lf 11745452199) (lf 11745452199)) (node (lf 21878079559) (lf 3244369) (lf 21878079559) (lf 21878079559))) (node (node (lf 3288473609) (lf 141302345441441) (lf 125359358771296) (lf 3288473609)) (node (lf 1351717) (lf 1007715) (lf 1351717) (lf 1351717)) (node (lf 417811) (lf 3211543) (lf 417811) (lf 417811)) (node (lf 6241787981) (lf 3490145) (lf 6241787981) (lf 6241787981))) (node (node (lf 1252017190694215698) (lf 1603340847750348836) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 30239724199971) (lf 16712130743) (lf 30239724199971) (lf 30239724199971)) (node (lf 136901614297257) (lf 3375413) (lf 136901614297257) (lf 136901614297257)) (node (lf 51132995510293) (lf 3506545) (lf 51132995510293) (lf 51132995510293)))) (node (node (node (lf 1089541) (lf 104576584825608357357961242) (lf 92369177608216) (lf 1089541)) (node (lf 1794203) (lf 7315742763) (lf 1794203) (lf 1794203)) (node (lf 15906201741) (lf 1720442135784570974) (lf 15906201741) (lf 15906201741)) (node (lf 1613893) (lf 3178821) (lf 1613893) (lf 1613893))) (node (node (lf 92919001391241) (lf 1826911) (lf 125356540198966) (lf 92919001391241)) (node (lf 6509830169) (lf 7449960495) (lf 6509830169) (lf 6509830169)) (node (lf 16040452263) (lf 3449251) (lf 16040452263) (lf 16040452263)) (node (lf 1646665) (lf 3490133) (lf 1646665) (lf 1646665))) (node (node (lf 1543675923) (lf 6778806307) (lf 136354877866086) (lf 1543675923)) (node (lf 6778331173) (lf 811059) (lf 6778331173) (lf 6778331173)) (node (lf 1499191) (lf 3408153) (lf 1499191) (lf 1499191)) (node (lf 1712209) (lf 3424613) (lf 1712209) (lf 1712209))) (node (node (lf 86871620378770) (lf 1062977070777794724) (lf 86871620378770) (lf 86871620378770)) (node (lf 127005875314855) (lf 25233924214) (lf 127005875314855) (lf 127005875314855)) (node (lf 12752076954) (lf 3506485) (lf 12752076954) (lf 12752076954)) (node (lf 1531274456545656852) (lf 3375481) (lf 1531274456545656852) (lf 1531274456545656852)))) (node (node (node (lf 11074084997) (lf 53332555767885) (lf 123155503644696) (lf 11074084997)) (node (lf 14765211788) (lf 7315742821) (lf 14765211788) (lf 14765211788)) (node (lf 129754184630412) (lf 1720439936224313406) (lf 129754184630412) (lf 129754184630412)) (node (lf 55531042086981) (lf 3342663) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 1155205) (lf 1843297) (lf 1736788) (lf 1155205)) (node (lf 10805780625) (lf 202317522370608) (lf 10805780625) (lf 10805780625)) (node (lf 3288719401) (lf 3178761) (lf 3288719401) (lf 3288719401)) (node (lf 119310502125705) (lf 3277149) (lf 119310502125705) (lf 119310502125705))) (node (node (lf 5704425491) (lf 15504007331) (lf 5704425491) (lf 5704425491)) (node (lf 11342749829) (lf 16510632146) (lf 11342749829) (lf 11342749829)) (node (lf 135802505339063) (lf 3227943) (lf 135802505339063) (lf 135802505339063)) (node (lf 12396644407632368042000) (lf 3359079) (lf 12396644407632368042000) (lf 12396644407632368042000))) (node (node (lf 1261025489527685128) (lf 8781695141208057757862) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 26940786647049) (lf 141303956185273) (lf 26940786647049) (lf 26940786647049)) (node (lf 1564735) (lf 3424567) (lf 1564735) (lf 1564735)) (node (lf 120960574963908) (lf 3473785) (lf 120960574963908) (lf 120960574963908)))) (node (node (node (lf 22541666230281) (lf 14832853205) (lf 1376296) (lf 22541666230281)) (node (lf 12819112095) (lf 1941739) (lf 12819112095) (lf 12819112095)) (node (lf 7449485359) (lf 3187075) (lf 7449485359) (lf 7449485359)) (node (lf 125908377215173) (lf 3195211) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 148437157003280) (lf 1585320401457348688) (lf 1835104) (lf 148437157003280)) (node (lf 2617548835) (lf 1007735) (lf 2617548835) (lf 2617548835)) (node (lf 11879702697) (lf 3211535) (lf 11879702697) (lf 11879702697)) (node (lf 181426532859980) (lf 3375457) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 1237015) (lf 1603340847750594628) (lf 1237015) (lf 1237015)) (node (lf 25841275035683) (lf 974951) (lf 25841275035683) (lf 25841275035683)) (node (lf 1107989974287311014) (lf 3457321) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14698586323) (lf 3408241) (lf 14698586323) (lf 14698586323))) (node (node (lf 119309428072601) (lf 128108608659657) (lf 119309428072601) (lf 119309428072601)) (node (lf 6789194545579406164104) (lf 1007707) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4228309039) (lf 3350935) (lf 4228309039) (lf 4228309039)) (node (lf 136903762026697) (lf 3219847) (lf 136903762026697) (lf 136903762026697))))) (node (node (node (node (lf 141839281831940) (lf 1117015867454554312) (lf 3441023) (lf 141839281831940)) (node (lf 1269787) (lf 136904835670185) (lf 1269787) (lf 1269787)) (node (lf 1400995) (lf 7986864223) (lf 1400995) (lf 1400995)) (node (lf 516129) (lf 3506497) (lf 516129) (lf 516129))) (node (node (lf 84122371432581) (lf 14832804045) (lf 116560447045686) (lf 84122371432581)) (node (lf 6509830175) (lf 7449960495) (lf 6509830175) (lf 6509830175)) (node (lf 12819226795) (lf 3285391) (lf 12819226795) (lf 12819226795)) (node (lf 21878325319) (lf 3391829) (lf 21878325319) (lf 21878325319))) (node (node (lf 5435957257) (lf 1859683) (lf 126458870415456) (lf 5435957257)) (node (lf 2751766563) (lf 1007699) (lf 2751766563) (lf 2751766563)) (node (lf 417829) (lf 3227927) (lf 417829) (lf 417829)) (node (lf 7315529805) (lf 3514795) (lf 7315529805) (lf 7315529805))) (node (node (lf 1252030385236402194) (lf 1062977070778040516) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 10847144912193109418018) (lf 16577781943) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 136901614297241) (lf 3391797) (lf 136901614297241) (lf 136901614297241)) (node (lf 1531274456545771588) (lf 3539313) (lf 1531274456545771588) (lf 1531274456545771588)))) (node (node (node (lf 2483101701) (lf 999920078253867162) (lf 100065759117336) (lf 2483101701)) (node (lf 10738679948) (lf 16040960235) (lf 10738679948) (lf 10738679948)) (node (lf 15906152589) (lf 1720442135784570942) (lf 15906152589) (lf 15906152589)) (node (lf 46734412161093) (lf 3195205) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 110511187435657) (lf 6510338139) (lf 136351656640566) (lf 110511187435657)) (node (lf 6509830161) (lf 16040935598) (lf 6509830161) (lf 6509830161)) (node (lf 16040583343) (lf 3482023) (lf 16040583343) (lf 16040583343)) (node (lf 44535120437257) (lf 3539285) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 14161207443) (lf 15504023779) (lf 14161207443) (lf 14161207443)) (node (lf 55528088969221) (lf 679987) (lf 55528088969221) (lf 55528088969221)) (node (lf 11437512784544503578662) (lf 3424537) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510223437) (lf 3457381) (lf 6510223437) (lf 6510223437))) (node (node (lf 1253401) (lf 13208400242012121219110) (lf 1253401) (lf 1253401)) (node (lf 1035923583082487970) (lf 25233924214) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1556650) (lf 3522869) (lf 1556650) (lf 1556650)) (node (lf 121510599237843) (lf 3408249) (lf 121510599237843) (lf 121510599237843)))) (node (node (node (lf 13221798021) (lf 1567305453124927564) (lf 125354526933016) (lf 13221798021)) (node (lf 14765260940) (lf 7315693645) (lf 14765260940) (lf 14765260940)) (node (lf 129753781928076) (lf 17249018081) (lf 129753781928076) (lf 129753781928076)) (node (lf 55531042021381) (lf 3408201) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 1679501) (lf 53332690051153) (lf 123159530176596) (lf 1679501)) (node (lf 15100813465) (lf 1657385143260282928) (lf 15100813465) (lf 15100813465)) (node (lf 401455) (lf 3211529) (lf 401455) (lf 401455)) (node (lf 8560226109437932765320) (lf 3211615) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 1677893637) (lf 15772442787) (lf 1677893637) (lf 1677893637)) (node (lf 15369314469) (lf 2023543) (lf 15369314469) (lf 15369314469)) (node (lf 105015642742935) (lf 3375401) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728595) (lf 3178861) (lf 1728595) (lf 1728595))) (node (node (lf 1261025489527668744) (lf 9076843046387410583718) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1333091880732508196) (lf 1153058410315186392) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 516151) (lf 3473719) (lf 516151) (lf 516151)) (node (lf 123709622493385) (lf 3506553) (lf 123709622493385) (lf 123709622493385)))) (node (node (node (lf 40134926016521) (lf 1810651) (lf 123156577386536) (lf 40134926016521)) (node (lf 12819095707) (lf 1941733) (lf 12819095707) (lf 12819095707)) (node (lf 7449468967) (lf 3195139) (lf 7449468967) (lf 7449468967)) (node (lf 125908377247941) (lf 3244363) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 11678236816) (lf 1585320401457348640) (lf 1867876) (lf 11678236816)) (node (lf 2885984291) (lf 974947) (lf 2885984291) (lf 2885984291)) (node (lf 11879653521) (lf 3244303) (lf 11879653521) (lf 11879653521)) (node (lf 1925325) (lf 3408225) (lf 1925325) (lf 1925325))) (node (node (lf 17044108140563) (lf 1603340847750594596) (lf 17044108140563) (lf 17044108140563)) (node (lf 30239321546787) (lf 974903) (lf 30239321546787) (lf 30239321546787)) (node (lf 1107989974287310998) (lf 3506473) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119860996235410) (lf 3441009) (lf 119860996235410) (lf 119860996235410))) (node (node (lf 828750302635278472) (lf 136904835915977) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8560118009301034123428) (lf 2097388) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4228309023) (lf 3375425) (lf 4228309023) (lf 4228309023)) (node (lf 119311307448473) (lf 3416479) (lf 119311307448473) (lf 119311307448473))))) (node (node (node (node (lf 1335443) (lf 1008925627771322520) (lf 3506559) (lf 1335443)) (node (lf 1302683) (lf 1117020816129425576) (lf 1302683) (lf 1302683)) (node (lf 1925291) (lf 7986864191) (lf 1925291) (lf 1925291)) (node (lf 401441) (lf 3522881) (lf 401441) (lf 401441))) (node (node (lf 92918464454789) (lf 1810645) (lf 1490998) (lf 92918464454789)) (node (lf 2214797329) (lf 909415) (lf 2214797329) (lf 2214797329)) (node (lf 16040452267) (lf 3326211) (lf 16040452267) (lf 16040452267)) (node (lf 1638599) (lf 3424597) (lf 1638599) (lf 1638599))) (node (node (lf 5436219409) (lf 6913040483) (lf 136354475212896) (lf 5436219409)) (node (lf 6778298403) (lf 1007667) (lf 6778298403) (lf 6778298403)) (node (lf 303125) (lf 3277079) (lf 303125) (lf 303125)) (node (lf 6241755205) (lf 3539297) (lf 6241755205) (lf 6241755205))) (node (node (lf 100615582834835) (lf 1062977070778040484) (lf 100615582834835) (lf 100615582834835)) (node (lf 100616656707747) (lf 2039929) (lf 100616656707747) (lf 100616656707747)) (node (lf 136351858360472) (lf 3424565) (lf 136351858360472) (lf 136351858360472)) (node (lf 1531274456545771540) (lf 3359091) (lf 1531274456545771540) (lf 1531274456545771540)))) (node (node (node (lf 4630585349) (lf 1810525) (lf 116558433779736) (lf 4630585349)) (node (lf 14765260954) (lf 1071986469458690218) (lf 14765260954) (lf 14765260954)) (node (lf 96768433094796) (lf 1720442135784439870) (lf 96768433094796) (lf 96768433094796)) (node (lf 55530505183301) (lf 3227973) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 110512261243017) (lf 6510338079) (lf 1638472) (lf 110512261243017)) (node (lf 10805829785) (lf 7449747505) (lf 10805829785) (lf 10805829785)) (node (lf 1450033) (lf 3514795) (lf 1450033) (lf 1450033)) (node (lf 1477224663142154308) (lf 3359067) (lf 1477224663142154308) (lf 1477224663142154308))) (node (node (lf 1677893651) (lf 15772459235) (lf 1677893651) (lf 1677893651)) (node (lf 6778298373) (lf 13651140118577370775602) (lf 6778298373) (lf 6778298373)) (node (lf 11437512784544503578646) (lf 3490073) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510223433) (lf 3506533) (lf 6510223433) (lf 6510223433))) (node (node (lf 18143619768329) (lf 13208400242012120989734) (lf 18143619768329) (lf 18143619768329)) (node (lf 1384489) (lf 3080313) (lf 1384489) (lf 1384489)) (node (lf 1556634) (lf 3359031) (lf 1556634) (lf 1556634)) (node (lf 119311307530437) (lf 3424633) (lf 119311307530437) (lf 119311307530437)))) (node (node (node (lf 1122313) (lf 1567303803656110156) (lf 136349643374616) (lf 1122313)) (node (lf 2214846487) (lf 1639370194860933196) (lf 2214846487) (lf 2214846487)) (node (lf 129754184581260) (lf 17249009888) (lf 129754184581260) (lf 129754184581260)) (node (lf 11953868503918762827780) (lf 3424585) (lf 11953868503918762827780) (lf 11953868503918762827780))) (node (node (lf 253969) (lf 53332690051105) (lf 125358553464916) (lf 253969)) (node (lf 15100813457) (lf 202317522141232) (lf 15100813457) (lf 15100813457)) (node (lf 401449) (lf 3227913) (lf 401449) (lf 401449)) (node (lf 8560262142083443753096) (lf 3244383) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 5704458261) (lf 1053968771944571042) (lf 5704458261) (lf 5704458261)) (node (lf 15369281669) (lf 991351) (lf 15369281669) (lf 15369281669)) (node (lf 135802505322647) (lf 3408169) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107603027) (lf 3285391) (lf 6107603027) (lf 6107603027))) (node (node (lf 119307817394327) (lf 9076870068535266164902) (lf 119307817394327) (lf 119307817394327)) (node (lf 1333091880732508168) (lf 1121531562716496056) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 516143) (lf 3506487) (lf 516143) (lf 516143)) (node (lf 136904298930389) (lf 3539321) (lf 136904298930389) (lf 136904298930389)))) (node (node (node (lf 40134926082057) (lf 15101305045) (lf 125355600674856) (lf 40134926082057)) (node (lf 12819095703) (lf 1941709) (lf 12819095703) (lf 12819095703)) (node (lf 91277957943850287122169894) (lf 3227907) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 954875284611965060) (lf 3260747) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 1187857) (lf 1585320401457250336) (lf 1884262) (lf 1187857)) (node (lf 15235063971) (lf 974931) (lf 15235063971) (lf 15235063971)) (node (lf 450611) (lf 3260687) (lf 450611) (lf 450611)) (node (lf 15705260236) (lf 3440993) (lf 15705260236) (lf 15705260236))) (node (node (lf 30238247673875) (lf 1603336999258325028) (lf 30238247673875) (lf 30238247673875)) (node (lf 30239724216359) (lf 7986798647) (lf 30239724216359) (lf 30239724216359)) (node (lf 1107986675685179542) (lf 3522857) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1744981) (lf 3457393) (lf 1744981) (lf 1744981))) (node (node (lf 972865490711134344) (lf 136904835915945) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8560118009301034123400) (lf 2097372) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12819292335) (lf 3408193) (lf 12819292335) (lf 12819292335)) (node (lf 136903762026649) (lf 3359103) (lf 136903762026649) (lf 136903762026649))))) (node (node (node (node (lf 10872832132) (lf 6376104027) (lf 3539327) (lf 10872832132)) (node (lf 1269907) (lf 1925227) (lf 1269907) (lf 1269907)) (node (lf 11476967565) (lf 7986733119) (lf 11476967565) (lf 11476967565)) (node (lf 175926021586976) (lf 3547567) (lf 175926021586976) (lf 175926021586976))) (node (node (lf 110511187370117) (lf 1810637) (lf 123157516910646) (lf 110511187370117)) (node (lf 53328528744465) (lf 909359) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819226791) (lf 3350935) (lf 12819226791) (lf 12819226791)) (node (lf 1884359) (lf 3473749) (lf 1884359) (lf 1884359))) (node (node (lf 14027202705) (lf 7181475939) (lf 136354743648356) (lf 14027202705)) (node (lf 2751766533) (lf 811091) (lf 2751766533) (lf 2751766533)) (node (lf 169328146415636) (lf 3375385) (lf 169328146415636) (lf 169328146415636)) (node (lf 15906611405) (lf 3391845) (lf 15906611405) (lf 15906611405))) (node (node (lf 100615985504407) (lf 1044961022799544484) (lf 100615985504407) (lf 100615985504407)) (node (lf 100617059377319) (lf 25233924214) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819194011) (lf 3473717) (lf 12819194011) (lf 12819194011)) (node (lf 1531270608053633044) (lf 3252619) (lf 1531270608053633044) (lf 1531270608053633044)))) (node (node (node (lf 4630814725) (lf 53332555817045) (lf 1245208) (lf 4630814725)) (node (lf 120957017735308) (lf 1941613) (lf 120957017735308) (lf 120957017735308)) (node (lf 129754184630436) (lf 1720442135247568958) (lf 129754184630436) (lf 129754184630436)) (node (lf 55531042054213) (lf 3227975) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1187981) (lf 1576312652513886238) (lf 136352864600136) (lf 1187981)) (node (lf 15100813471) (lf 202317522370640) (lf 15100813471) (lf 15100813471)) (node (lf 3288719401) (lf 3547567) (lf 3288719401) (lf 3288719401)) (node (lf 1477224663142137864) (lf 3490139) (lf 1477224663142137864) (lf 1477224663142137864))) (node (node (lf 46730922074131) (lf 15772475619) (lf 46730922074131) (lf 46730922074131)) (node (lf 11342749859) (lf 2023651) (lf 11342749859) (lf 11342749859)) (node (lf 105015777091735) (lf 3522841) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510223377) (lf 3539301) (lf 6510223377) (lf 6510223377))) (node (node (lf 1261025489527685140) (lf 9076870068535266394310) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 22542605918217) (lf 141303956185305) (lf 22542605918217) (lf 22542605918217)) (node (lf 1392794) (lf 3408183) (lf 1392794) (lf 1392794)) (node (lf 120960776315090) (lf 3449251) (lf 120960776315090) (lf 120960776315090)))) (node (node (node (lf 22541666164741) (lf 15101305051) (lf 116559507521576) (lf 22541666164741)) (node (lf 6375596055) (lf 15906726117) (lf 6375596055) (lf 6375596055)) (node (lf 3288719399) (lf 3162371) (lf 3288719399) (lf 3288719399)) (node (lf 11953940561512800755716) (lf 3162443) (lf 11953940561512800755716) (lf 11953940561512800755716))) (node (node (lf 385055) (lf 53332689952801) (lf 136353669906516) (lf 385055)) (node (lf 1008894837821472912) (lf 202317387923504) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 401425) (lf 3162383) (lf 401425) (lf 401425)) (node (lf 876635) (lf 3277151) (lf 876635) (lf 876635))) (node (node (lf 5704425477) (lf 55531981545509) (lf 5704425477) (lf 5704425477)) (node (lf 1368103) (lf 8121147495) (lf 1368103) (lf 1368103)) (node (lf 855785096552431766) (lf 3424553) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5704933395) (lf 3375473) (lf 5704933395) (lf 5704933395))) (node (node (lf 119307280507017) (lf 136904835916005) (lf 119307280507017) (lf 119307280507017)) (node (lf 1333091880732491784) (lf 1007723) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 516127) (lf 3522871) (lf 516127) (lf 516127)) (node (lf 123709622493337) (lf 3187075) (lf 123709622493337) (lf 123709622493337)))) (node (node (node (lf 9740205143287027277828) (lf 15101305037) (lf 126455112319016) (lf 9740205143287027277828)) (node (lf 1318945) (lf 1957999) (lf 1318945) (lf 1318945)) (node (lf 12819243183) (lf 3252619) (lf 12819243183) (lf 12819243183)) (node (lf 1026932878649892996) (lf 3342667) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 2214731785) (lf 1585320401323032608) (lf 2031736) (lf 2214731785)) (node (lf 1017906985415508131) (lf 974899) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 417827) (lf 3326223) (lf 417827) (lf 417827)) (node (lf 5436448837) (lf 3473761) (lf 5436448837) (lf 5436448837))) (node (node (lf 30238650343447) (lf 13134568224772871192612) (lf 30238650343447) (lf 30238650343447)) (node (lf 56628540153895) (lf 16712130791) (lf 56628540153895) (lf 56628540153895)) (node (lf 101717107875993) (lf 3457327) (lf 101717107875993) (lf 101717107875993)) (node (lf 46734814781461) (lf 3482023) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 972878685320454294) (lf 128108608430249) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8560118009301034107016) (lf 1933532) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12819292319) (lf 3440961) (lf 12819292319) (lf 12819292319)) (node (lf 136904298930377) (lf 3383707) (lf 136904298930377) (lf 136904298930377))))))
set_option maxRecDepth 524288 in
private def p1936521 : Prog := (q (q (ReplayFast.packedGroup 6 0xb7c093c27d05e9025e16a848d02e6025a091c1d3058605ec10540bf8246049c05f431f81920504026814685d7073411c40f381e60d6417540db81ba036c18f44f985be09dc17a41ed83da0b4227bc17502ee119227ac1f905e90aae15382a108c9093e12782aa84eb09f413a44f3819203ca278c1cd04790db61b6839889df05141de43d785720f5c270435f846e0ad2156c2ad06be0bdc185414586ae0d2c039814501ed067625d819d04c50ace0c384d5056512c60ba82a7026612c415c44e785ee139a276c1750266061a275c2b7041a1292274c2a507fe0ae417b83f689cf0be423244e5849e0b42271c21903dd0d7e0e7835e84bf0b1c12f44938192124a1b2c20f04220d920cec0130339117e22f818689c3073415a41c7838e0bf226fc20d05f9137614782fa88ef063c23b44db84420bf223bc05508ed136610e831305f9135e09a83ee89ab0cec1c044c1819a051a0a6c13d02e6053223bc0c909820b241638477028d130606484c089a70f5c157418b83d213140c5846489630f5c15a42a3805e024a04bc4b10619025604a80970475046e08d811901e504c609882a2867f052c19f814c89a3029419044c9802e032c07b40f581ee02e407a42a385460ac212dc25b09920a4c1c5417b84520c320bcc17b02f20ce2103c20703ca084e0e28212899f083c11d4453838206fc0f44323826a114c17641e78396084411c41c583ca07140f3421386460ec410943b7840e0eda1d9c31b076608ba266c0a1012e01ba1dbc33d076e08ba103c1d5040e0792248c231062908260ea820f045608220ebc1d70922018a265c03906720e2418d81d703ca079c0e281968993096c130819107150c2615282d90611131e11e82ad0571096e148824704b513160ea820f03c9130e15a82370571130612e83cf079a0dac196814705960e5a0c4c189039206ca25fc22d00c512f60ba817706410f8e14d82fe87c30a4c15b41e1839a0ad41f183db07c20cbc0f044bb849609dc132412984de09cc09482aa86cb014402b8364892f083c10881b888bb0f1c1ec845c87ff0b64152830a87f3063c24b43f7845608b423240a78032029c03943ef803a03da1f3c1d703c90f7e108823e87bb00c4049435f839611920f0c35f078200740e6839d035e078411f43d5851e0ada19fc0dd01b611ca0d1c33f03450b3e16d814a81cb040c06780e5017e0b3c0ae815900ce05f401d8029027603e21e1c15702b60b8c0b5810301d50ebe043816c875b113c1b74399827a05321cac13d029509c613882cf04e90de608281bc864b0de4192400387aa000a1a8c3e706a10d0e1f38342871f0f9c1c7438b87f20e6218dc3f906350e1e1fc838a80730fdc01c435d870e0d721afc3ef07290cde1e18336823b0f7c08e433b87be0f72104c3ff075a082219bc3af041104761af811c80730cdc01c4321867600e2001c32100050c96192800288f3057c23c42678532099a25cc345067b0cf401c4491800612441a0431b8636000a25bc25b0592051a25ac13b00750b361ff82cc8967040c0b544b187fa0fa224dc145093602021fdc10502d50e7e20480c908250d8e02a836307f60fac17482bf057a0e7c0a341df83be078a134c0d304d10cf61ea833c81bf04f406f44af805e022a256c03101a2044a0efc2c703be097223cc15b02b2019c23c44ab805e02c4049431787ee0c5c001438d87ce0e32254c11702950cd61f38334873f0f940f241b9873e06e2253c0c901ed129614782fe894708940f744a180aa01ca24fc2c303c911ce02f805d063d0e8e0648470848b063c122436386c60e8c1a7c147059607921a5c3ef06950cbe197834e86730ce401c435988e60d62195c32b06b10b7614e82dc86af0fbc1ab449d839a08fa1cdc39b0371091612282588937005407b4499815201ba24bc25d058e079a24ac18f03d10e7600e8072872f01540f342d785ae0baa1a6c0e502b10c8e0dc832307390b76019811484f30f0c1a64267820a044a06fc2dd01be052a0f8c21903b207c20ccc24b033209e4133431986320e5c0dc4493848a096a248c3f906350c4609b81cf056d049614582ab025604940b5430f808200fc0c342b986220ae4187448f857e0b14186448d85aa0ba2245c0c9088d0e961f783a48913120401d84878202121a1ccc3990371121e0be816a890b0c5417e4483820605ba240c08502fe05b223ac16d02de026423a447f827200ea23ec0e702fa055a23dc1fb086111e6073803a88ef0f940f34475824600ea239c32b07e111c609e814688df091412e446d87b20f1e1fd83c688a7114c0c3446b85360bea1e4c3ef079111a6100843e88cf0b7c13b82f286db01bc1b683ff068d119601c81b906720fe41cc446382b2057404e806888c3089417e445f87060f061e183c087af0ff41eb4377865e0dda1fec3ff07f90fb61f783ec88bb0a94158445b844a0bfa1b8c3ef06e11166054818686d70cbc1b5434986c60fec1a443e5865a0da2166c3e505990ea601c8021066e0fdc1984391805e045219fc391064f00e4193833e865b0cb41d443d187fe0f4222bc37b08ab0ffc1b6445387da0fbc1bf431f800600e418d83f906710c76001831f06390f2e1ef83ca870b0cbc1c2445187f60e8a1b2c00303720c741f3839a86530ca41b2444f87f60d8a226c1670221112e05a80af0075) (q (ReplayFast.packedGroup 6 0x59c0ff808a81fb05bc04481db05a203f414c829b04a903f6172850c81ef10f409a82a508fd027610d808c807300e40db82e50a16057c07482e3013903ce0688006813b080c016827f013a03f201cc1b705ca00e4079843305c606c2079c1dd036500e60fa841903f610c403581b7007204c40b883228073060c05580a305d20fd41ae83e907fa00e41068211046a0f8c18682b909ce10ec064811a807302ac051818505d20fac22883f506ba0dac17280390192081201cc1a9069e03dc0798057003e0ccc19884c301b200e2102c177087507ae19084bd025e061a0d8c4850432088c0f581b083ff00c400341f5836e0b940f7c50b040507b60c783c708a2032412e81df07f2091c124836483bf063c1e3845103be12520f0c0a30475071e0ee8202836f06dc21f41c18542125a0dbc1fd03670b8c244802f016212ac045821b044e021c0ed81b189ca06f20bdc1d9041505de18a846a8257117414c850c8023004400981b28253089c255400185aa0002077c33b002d012e14f8016805700ac01d4017826a1382000c04b002e10fc000816105a604a413e80e9081e03bc241827304e20564095824e802f10fc08f801681e30bf40e380f105f5005e094801702ee05ec0d882bd057610c420c843b0192122405881b7040210b40c7825d079a0cb414681e2836f032409a82bb057e0b4c17a827b085a063c12e83cf06d60d7424d8146836308940ccc4ab0911005e0bb801702530b6421e401785a613e413b801702f60804241812882f70004207401789f207f400b41778002058c207413182da0fec04481bd024f0a7411382fe8227088421940f185320fba071c0550931000616a8001087d02fe18a84de80030004025c2db0849000616c843d01c6000403582d301e202fc20c816104fa03a402540f185a6038c078816104fa01ac0748113040a06c404ec4fd0276027401d41138226012a078c001083103be0b0812681c70b6416d8001083210f40bd8424802f09dc27c84f503d9000600b82d9087a0004071800105a610e4189846705e610ec13d842d08ee118421840e3887202fc0fa81ff086210b423b843b014f09dc094401785b60b542158001088a005c243844b00e30a8c244406f844210e200bc221087200060378135002e000406480c101520b6416a8449086e111c0cc842f09aa07341838303092501be16c843d0002032421d80c1053612ea00bc1350152015400080c3018e032415e80710422083c00b837d06fe0e04228834b06760e5c1ce806f00e6029c0cb80ef07120e3418c8317097a016c26582a9023a0a2409840178152015400080c3018e03240c3817502ee005c1e283bb065e11441ce80a70995005e0548187060e05dc0ba8305002e000406180c7019208f407883a70676038a078c05503c2073c26540e3894a0ac2038c0a9057a0d641d583a5070a0ef40db4017800202a415e820d038201541ac83ab074a0e1419783bd00e608ec07880e28003000402a801700e207061128430836f08ec071c307030d01c626b823105aa01c4285843680e310c421681f9009b07bc0ec8508802f000402680550152005c09a835506b60d5c13c83c106fe0f6c0c38307047608f40e78070800302a409a82db05b20afc0a3836906ce0ca413c83c106560dfc03780a7030e05d40bb8307097a08ec1a18351041a018c00080e309e60bfc14d843a802f0afc00b805300e60d240a34071838205dc0ba830501520f1c16d82bb097a0cf401c838d06860ec41e98063042a01c40db801d032a097414a82b088db063c1cb4245848a11b415744938926061a286c31505f5142e18a846089df0f8c23582210629136e018809089ab02a409a801d09de13c2249c4d505690cd60648362807f00fc051801f066a0c82193c0ab064d0b3e09e8173059d03ee0b080fa88bb089c1f7c21b0379047e18984da822713d40d2410389fa00ea05fc1ff034902f621a8055082500161f785070009026e22e8492800b0bfc08180bf0222044c0b5811f02de026c05e850b07de001411082fb03020c5417081db05a1130e028831a89670c5c198447f86fe0f6c2618186851b083425540bf817e12ca129c13b08fd042e09a841a817f040c1f78033005e06f4129816f013612240c080bf0256042c146450b87de0894284c2ff0a0f0a7414c81bc890708040d241c7838e0bea1f7c08909050d6602a81e4809f013c1f342ed85da0d641f745058112023a281c36b0a0311441a744ff8202043227dc08902d9134e06380c30639053616d814c88c70224048420b8112082a094c2df02510a2e171828a82470af409140e582be03920bdc16102f50a2e0b084fa84eb0b7c13a420985f20822131c10502dd06ee1bf8186833b134c15c404b84e2012c2314129849609bc09481bb051606720f6c24b040a06941378129051607b413144fd81ce05f40ac4251810e024204ec15d013a0562012c13b004a034407f41b185060b8417a80e901fa06c4138804b04a105e616d8179067208b4186439d81520e7227dc0e909f6056413e82f509fe03a4095824f09fa09ca27fc0e904ea13f60d2820108c513ee13e82f501d205740ac809d09fa09d427d84b581fa047c25a44fd81d2012e0ac812b02ba012c12782d084a303a413e827504e609440ae8159000e02740958025007513ee0d881a482f7) (ReplayFast.packedGroup 6 0x11b41cb819306360ccc1a08021006a018a001c00905d20fac22883f507e60f041c283e907fa1154033802b009205cc167814d008a00dc054840d002605dc001403780ce0162001c13d082600dc001404980120ba41f983c100ce0fac22883f5065e0124205842301521284071836306b205dc00581d7018a10a2024c0490902029c20b8487007604ec0178485044e086c0de837905320442053c2e907e60f0403383eb08a20fd41978013014e02a425080e300aa0d8c1ac823f001607a40eb845300c606ac0628341070e065a053c009081201a4242409b836202560ff809280d30014113821b00a701940de800705320414256404980120ba41fa838500d202fc1f5845107ea0cbc1f983c106d60e141f4845500ce02540b982cf029a011406e832102ee026c1d1804901b6014c02b840c8137104c05e8435009e134c238409582ee02542058335084501a60a480bf001201a420a843700aa122401e8077088e122c04d83c50a060eea04dc0550152019c0f5834301360eac027834f00c60da413c80e281370dac197831f00c6038a034c2e907d20fcc1fe83c100d200ae17c822b00560c32034c00905d20fd41f583f3065e11441e383c100ce05dc04a80c900d2027412e8261058e070c0f1809a813b06440df809b881a02a411f406981920ba41f983c100ce0fd41ae83e907fa0fb42438481001203b40b28485044e086c0328069078605c4022809b050e06f204dc465025e05d408d847e812b104c21a836301c60d6406380c303ad02061c28377030e0e5405180ab01b501fe0ec84e280fb0f241d2825f03c501ae126829704c901660c38059047d019e11681e080c3061c11f8119055900de02b8193006e0f940f44059822e0ab2001c00300c2038425c40458156061c022823e806f015c2604003864a000c18d834500c200dc01a809502f20bdc24b4011855a08fa004c0110012001401c800701a200c4133845d012612ac056803b005304e427f400988720024014804b8946116c0ec8506808f0aac273830a807f0ae418682f9055500260048418804f131c0c3401380a20f9a004c4310026019c0b9822d045600a40088135000a00e4003800900f610ec064801b085a009c0238135003603240b9806b029a0e5402c80dd00fa00fc04f83cf030e096c1be8341089e018402883a2808f0dbc1b9845506e20f1c195837b080611fc12d84a7054e0c3c19c401380ce011c014801100ee004c01cc087075e05bc08281010072022c046803307dd004e035804b085a04d400281730876001c0648075002501de00283e300f6089c10d800700cb021c13181bc8027004c10682ff09b60a7414c80890379004e0138031047608e404f81c90026024a025c17300ca0734258813507ae0a8403b804b092d01ee1f1821b044e00c406a8267037901de0b9813500ca073417583d7014602ac25883b907760a8419e845508a20d140a6818b00a2018200dc1ed031e07341c983d9035e0ad40d6801b054e0a940d1403f826a0e141ae8187007e129a03ac3b9078a0eec1fe8385078e0c3415c818705f20a9c055825b01460ce2009c45d01020a6413382fb00260bc40da402581960092033c0110849019609a845f09e1012e0518326805300a40fe850a805310e420c8047002210942418201086205cc2168135039a012c21e80a7005210ec17781ed05f60f641ea404b82e6037c15280ef06e5011e0958484807302640c0402d81120272014c425085a10ec0f6836f07b20e5406b804b04e100960c9825c804700f42444011802200a4012807f010201942448005004500a6014814f02da05ac044837902521222014c48100220014243803b016201f40d880238046001a012c0b10911005e11584ce802310e401c843d0052005c008807700ce019410082e105ca057c023802d00ea0d3400382e102be009423c407582a612d2016c42d05de0a0421d81cd054a13741224029802e00440af82e102b6057407380290059005e00b8438805b05fc01d4017802e11ec0f74029805201ea00bc1c708d200440e3807500ca019c01c843d002e05540a8401785ae0fa41f683d107fa026c01681a902be13f401d803d054a005c0b884bd02b20e3c06b81a104d9005e152815f07fe11fc00b812d01ae03e407280f28137057c081803d07d20fcc1fe83c1054a0c240f382b905ee0be427b407b816201ea03ac011038e00b40af807b0022057c05880ad08fa00ea00bc2c1060209aa008c4390832004400b404780ea10fa00bc039008e005c03ac1fd0861011e0238448802f00e421e8039008e080400b4047862a04d4235844709ba026a00bc2e102c607742168005090e1224075802f02ba0194255820d0436089c0ed81bd05a2099c12680c10876077c1ec82a5002d00ae0c1823a802300e4015806500ea069c1728489000a00bc25580070116089410d8227037a080c14c826707f603542268285008e004203cc171026100ae01c8079091a0fc419d83eb078e106c22182e50902069c243850b040600ac18a810b08d60a942208285056a03240c4846e80f30b942858005083200e417483e907da0ff403c80fd01d603dc0ab40fd82fa055c090816a80f300e403c80fc81ef05c407b40fd85ca03f40a8c16d07f60224286829d037903f62408487036205440b380fc8363021c257803a82cf))) (q (ReplayFast.packedGroup 6 0x408f80028013003c00b8415000200240fb804a802f003c00ac00b086d003e0078001023e0022007c00100561034112811f009d002e016800b003e015400a400b8002006c0078221000a009c0038031001604ec09c803b08960036042808e80170344018800d021a0454080829d0896002c0de400f803600ac110802d00aa08c400f8421026a0f8c223848b004a061c02c837d001e0a442278451002e051a012c02b084204d400d8221005a015400f83e3088e0094253806d005e10ac01b83ad074500be00d82210069007e0008171003e006a00ac02d05aa0ba41fa8385005e0fa41fe83eb08a20cbc00d8231002900b6000801b0442103c059802d0072001404a402d803600b4207403780020e6201ac09f00e100b61108198802b005418684cd005900be0528137030d007e00284fb02d60ebc0808105000e112c0de8031003d005617b82f9002900b6185830d054e0eda00ac2c3002900ae08f801a804b032402a813506a60d541ab83fd089e0f1c18f8147058a0b2409f830b004a0c7415381bb01421342010c08700420232013c08700420944011c08d005e11d2010c217043e019200fc21f0125006e0ee8002802f0b2c10340158426127a009c281053609a2008c28100d5003e1bd837d07fa113c24781468007000c218400d853204140874003800610e2005c21b0a09000e03c801101520154001800f080e10041c2836b065e0ddc2768187093201cc09a8041001a050c0058425008a052a006c05508e20032007c0110152000c093800f026e073c0c3838107060cec1e084eb047d003e0548017015201542278451003e050c00a801306da017402f800f06f60dfc1c1845506960f040a580730172002c18d832508e60ccc01e8021092e1272007c055098a02a42768063001d004e00a8055098a02a400d837f07020e0c1a583c1093201cc011820d04220f8c17f8429051e0a6401681bd045a004a011c00b00aa00ac01f80bb017204cc153811c8037005402a84c5015213b4007820d04220f8c17f804708520a640134013811200d2007c0a909da015400981e503d20f14161800f065e0c2c1868073054208b40c583a8802b04d4063801b08b2115c19f400380060044054800500aa05241708023006e101c2008405070a0cbc22883c109da061c24c8073025a04d400a800d018200fc10683e305fe0a6420c8161009203fc12a828305a2074c21d846d085900fe0548067008500de0548037002f0df41dd8016806f113c228805501520b840a48005003e03040a1801b007e1224017813b0722099c147829b0092095416881d306b2071401b843c809309f407480fa807f01542628127015200fc106821107c60bfc20e828f053200b4013c1bd045a02240138034807f07940f481d305860b441ff830b061a107c15382a104960fdc0c8841c8037015426280a9026a031c061845906fe0e041c1834b06760f0424c802b041a084417f828f005a0ac402d801a805b0aac023802d007d00de15284e9057200b609982330565005e2768187002e131c1168047055a0f7a006c0a900aa113c2288061028e007c1088407080a0cbc1e08499001a01ca015c06703ae079200fc4c5028e0d3c162848f04220c2c11682aa80370c940e04011824e00440b883fb09f606f2008c00900ee00441cf8069009d004600d800900ee104c008809f0056083400f402b85fe0a7414c81bd0112023c084816e803f061405580a300c20eec1ec8401003e00ac01f82ab06bd006e0048011030a02ac051809f000a015c028804f005a08341138069037a01942048287000e01ec01884130116020c01b83b9077e01d4104833b046e0f8400d4037803e006c17c822b0056075419b8404803711940dc801b064a101c06c835d09e5007e04e81cb05260adc03e83da80370aac1c581b908fe0ccc192801b06ae007c07a401180120044205813d009211c41b08369065211541fe832d07820dfc0a584c509da061c09b84c7006e08b4031c211008d0126027820d00d20124204404f85fe0a7414c81bd011200b4048802f021202dc04c81688093014402b8135009202040e783c5047d00460048011041a013a02cc135030e0df422783c7096d004602c806106fa0eec20084ed030e005c033801080c3113c280405980ae013c034840900460122027c4870902001417f809b053a0a6405b81bd005e118a024c135030e0dec1be837f07060ff42288357078200ac033823f093a072c155830b05860bdc0f1838b07360ccc1c6801f094e065a021c00b00aa0d640f4823f03ae06ac02180c30751004e02a84c501520d6403382c3002500f617b817305520c2c203838506ee12a40c34027868e0d2c1fe837f077a009a01ac0cd00aa02a4039803d06f60ff40918034807b02a402a807309320334062818709da00f420283c109e20ea4010805b096500f60668123098e00d41dc4003800610fa009c0610615000e0018433017e002420882e907ea0fac228832f07d20ff422a8055009e0d8c1ac81e9058607540078013084e0b3c0a6805f012e02e41d9401380121044244803d02ee1104062831d076a12f418684cd045d0036009800c800702fc0014045817211ca006c2cb027e05041cb800d06360c5c1a08389032e06ac25f823c806b11b41cb802104ae0ccc16682f70715004e165813f0282) (q (ReplayFast.packedGroup 4 0x124409381bd00fe004c00a40038532116c000c00b001e000c20b806f000e001401982dd0052094c000800c800b0044002800300a6105a007c00905ca12440784007819e0344003808702de04040838001011d000e00482e500ee0b5417383f5086a03241ae83f1000604d401084a7099203c400c8491003a12940074015802a01fa000c001002d005600a81f1003e067c00d83dc801f0cec1e58261001e0ada00bc01700750046044826308ba0042010c13505d9007e00a82fc803b00540894001815e000200dc2410001005e05a8000802b0874000401383e60002007c1bf032a004c0e840018002003c28540018866000400d4013871a0e82007c2e5001d004601180908007000c005840d016608840028093004207fa004c0090022003c2854009801200440f9821d0099004600a800f8012003c0fc804a801310fc00780170012004c06983e30336004410c81bc8013003c00b80790012047c0d2801d085a0a2c21d8439084a02a411282ff051e04940e6827d05be09d413780d704860b3c1b7837306ea11541e3833b07820dec12c82af062213c4276818d05420fda00ec42d087210f40e682a5024e089417f828f053206740de822902f5000e0008002802f01e4004800f09b210b420c8017015210e200bc01d026a061c0a2837e801f) (ReplayFast.packedGroup 0 0x482e5000213bc001822505fa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1936521 : (runProg 5 (evenMask 217) (s1936521,get4 s1936521 0) p1936521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  intro h28 h30 h32 h43 h44 h52 h56 h58 h63 h74 h86 h89 h90 h107 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u26 := (R (R (R Z4026 u43 43) u90 90) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u29 := (R u32 (R u30 (R u26 Z1501 26) 30) 32)
  have u14 := (R u32 (R u30 (R u26 Z1512 26) 30) 32)
  have u62 := (R u32 (R u30 (R u26 Z1513 26) 30) 32)
  have u78 := (R (R (R Z3972 u14 14) u43 43) u107 107)
  have u93 := (R (R (R Z4057 u29 29) u43 43) u107 107)
  have u126 := (R (R (R Z4145 u43 43) u62 62) u107 107)
  have good : Claims4 f s1936521 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z2269,Z3882,(R u1 Z15 1)⟩,⟨(R Z598 u74 74),Z2688,(R Z598 u74 74),(R Z598 u74 74)⟩,⟨(R u93 (R u86 Z1051 86) 93),(R u63 Z3225 63),(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩,⟨(R (R Z1604 u96 96) u127 127),Z3617,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩⟩,⟨⟨(R Z164 u3 3),(R u126 (R u78 Z2371 78) 126),Z3996,(R Z164 u3 3)⟩,⟨(R u32 Z764 32),(R u63 (R u56 Z2808 56) 63),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u71 Z1167 71),Z3323,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),Z3691,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43)⟩⟩,⟨⟨(R u7 Z340 7),Z2480,Z4147,(R u7 Z340 7)⟩,⟨Z864,(R u57 Z2923 57),Z864,Z864⟩,⟨(R u57 (R u26 Z1245 26) 57),Z3424,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u37 Z1907 37),Z3762,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R Z2567 u52 52) u58 58),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z928,(R u121 Z3029 121),Z928,Z928⟩,⟨Z1429,Z3563,Z1429,Z1429⟩,⟨Z2135,Z3831,Z2135,Z2135⟩⟩⟩,⟨⟨⟨Z35,Z2299,Z3940,Z35⟩,⟨(R u93 (R u78 Z635 78) 93),(R u37 Z2710 37),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u86 Z1112 86),(R (R u63 Z3232 63) u64 64),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1712,Z3632,Z1712,Z1712⟩⟩,⟨⟨Z184,Z2382,Z4044,Z184⟩,⟨(R u32 Z777 32),(R u63 Z2821 63),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u71 Z1174 71),Z3333,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1818,Z3713,Z1818,Z1818⟩⟩,⟨⟨(R u1 Z389 1),(R u57 Z2497 57),Z4159,(R u1 Z389 1)⟩,⟨(R u26 Z879 26),(R u57 Z2927 57),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1341,Z3433,Z1341,Z1341⟩,⟨Z2011,Z3778,Z2011,Z2011⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R Z2593 u122 122),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨Z952,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z952,Z952⟩,⟨(R (R u93 (R Z1494 u89 89) 93) u94 94),Z3569,(R (R u93 (R Z1494 u89 89) 93) u94 94),(R (R u93 (R Z1494 u89 89) 93) u94 94)⟩,⟨(R (R Z2143 u44 44) u58 58),Z3858,(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2340,Z3953,(R u65 Z64 65)⟩,⟨(R (R u78 (R Z703 u74 74) 78) u94 94),(R u56 Z2754 56),(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R u63 Z3236 63) u64 64),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z1729,Z3651,Z1729,Z1729⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z2435,(R (R Z4132 u43 43) u107 107),(R u86 (R u78 Z290 78) 86)⟩,⟨(R u78 Z795 78),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u56 Z1189 56),Z3351,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z1853,Z3746,Z1853,Z1853⟩⟩,⟨⟨(R u26 Z450 26),(R u121 Z2529 121),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u86 Z902 86),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1374,Z3501,Z1374,Z1374⟩,⟨(R Z2033 u39 39),Z3784,(R Z2033 u39 39),(R Z2033 u39 39)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z2643,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z982,Z3096,Z982,Z982⟩,⟨Z1553,Z3575,Z1553,Z1553⟩,⟨(R (R Z2168 u74 74) u122 122),Z3862,(R (R Z2168 u74 74) u122 122),(R (R Z2168 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨Z158,(R u126 Z2361 126),(R (R Z3991 u43 43) u107 107),Z158⟩,⟨(R u71 Z739 71),(R u126 (R u86 Z2788 86) 126),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1139 7),Z3318,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1752,Z3663,Z1752,Z1752⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z2456 u44 44) u64 64),(R (R Z4140 u43 43) u107 107),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u1 Z814 1),(R u57 Z2919 57),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u86 Z1209 86),Z3384,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3758,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨Z493,(R (R Z2562 u52 52) u58 58),Z493,Z493⟩,⟨Z918,(R u63 (R u57 Z3010 57) 63),Z918,Z918⟩,⟨(R Z1389 u89 89),Z3512,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u121 Z2096 121),Z3827,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨Z591,Z2676,Z591,Z591⟩,⟨Z1017,(R u63 (R u57 Z3117 57) 63),Z1017,Z1017⟩,⟨(R u63 Z1571 63),Z3613,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2263,Z3868,Z2263,Z2263⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z2270 u107 107),Z3883,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z599,Z2693,Z599,Z599⟩,⟨(R u93 (R u86 Z1054 86) 93),(R u63 Z3228 63),(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z3618,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩⟩,⟨⟨Z178,(R u126 Z2372 126),Z4041,Z178⟩,⟨(R u32 Z768 32),(R u56 Z2810 56),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u71 Z1169 71),Z3324,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z3708,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43)⟩⟩,⟨⟨(R u7 Z341 7),Z2488,Z4148,(R u7 Z341 7)⟩,⟨(R u26 Z866 26),(R u57 Z2924 57),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u30 (R u26 Z1293 26) 30),Z3425,(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u37 Z1908 37),Z3763,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z2588 u122 122),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R Z943 u3 3),(R u121 Z3040 121),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1430,Z3564,Z1430,Z1430⟩,⟨(R (R Z2138 u44 44) u58 58),Z3832,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2325 u125 125),Z3943,(R u1 Z38 1)⟩,⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R u101 Z2729 101),(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u86 Z1121 86),(R (R u63 Z3233 63) u64 64),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1723,Z3633,Z1723,Z1723⟩⟩,⟨⟨Z185,(R u63 Z2385 63),Z4047,Z185⟩,⟨(R u32 Z778 32),(R (R (R Z2856 u103 103) u120 120) u127 127),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u71 Z1175 71),Z3335,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1831,Z3715,Z1831,Z1831⟩⟩,⟨⟨(R u65 Z428 65),(R u121 Z2516 121),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z880,(R u57 Z2928 57),Z880,Z880⟩,⟨(R Z1363 u28 28),Z3434,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u56 Z2025 56),Z3780,(R u56 Z2025 56),(R u56 Z2025 56)⟩⟩,⟨⟨Z546,(R Z2616 u52 52),Z546,Z546⟩,⟨(R Z966 u67 67),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z3570,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2144,Z3859,Z2144,Z2144⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2353 u14 14) u62 62),Z3954,(R u65 Z71 65)⟩,⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R u56 Z2765 56),(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R (R u86 Z1127 86) u94 94),(R u126 Z3302 126),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z1732,Z3653,Z1732,Z1732⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),Z2437,Z4133,(R u86 (R u78 Z293 78) 86)⟩,⟨(R u78 Z797 78),(R (R u56 Z2883 56) u64 64),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z3352,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z1867,Z3752,Z1867,Z1867⟩⟩,⟨⟨(R u26 Z454 26),(R u121 Z2532 121),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u86 Z903 86),Z2999,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1384,Z3508,Z1384,Z1384⟩,⟨Z2064,Z3810,Z2064,Z2064⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z2644,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z3099 u122 122),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3577,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2260,Z3863,Z2260,Z2260⟩⟩⟩,⟨⟨⟨Z160,(R u126 (R u78 Z2365 78) 126),Z3992,Z160⟩,⟨(R u71 Z745 71),(R u126 (R u86 Z2797 86) 126),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1148 7),Z3319,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1755,Z3665,Z1755,Z1755⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z2458 u44 44) u64 64),(R (R Z4141 u43 43) u107 107),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u1 Z817 1),(R u57 Z2920 57),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u86 Z1220 86),Z3385,(R u86 Z1220 86),(R u86 Z1220 86)⟩,⟨(R u101 Z1892 101),Z3759,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z494,(R (R Z2563 u52 52) u58 58),Z494,Z494⟩,⟨Z919,(R u63 (R u57 Z3012 57) 63),Z919,Z919⟩,⟨(R Z1390 u89 89),Z3514,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R (R Z2112 u97 97) u107 107),Z3828,(R (R Z2112 u97 97) u107 107),(R (R Z2112 u97 97) u107 107)⟩⟩,⟨⟨(R Z593 u74 74),Z2681,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1018,(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126),Z1018,Z1018⟩,⟨(R u63 Z1572 63),Z3614,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2264,Z3875,Z2264,Z2264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2271 u107 107),Z3885,(R u65 Z31 65)⟩,⟨(R u93 (R u78 Z628 78) 93),(R Z2695 u120 120),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u93 (R u86 Z1058 86) 93),(R u63 Z3229 63),(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z3619,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩⟩,⟨⟨Z179,(R u126 (R u78 Z2374 78) 126),(R (R Z4042 u43 43) u107 107),Z179⟩,⟨(R u32 Z775 32),(R u63 (R u56 Z2811 56) 63),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u71 Z1171 71),Z3327,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z3710,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107)⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z2490 57),Z4150,(R u7 Z344 7)⟩,⟨(R u26 Z873 26),(R u57 Z2925 57),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u30 (R u26 Z1305 26) 30),Z3427,(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u37 Z1910 37),Z3764,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z522,(R Z2589 u122 122),Z522,Z522⟩,⟨Z945,Z3052,Z945,Z945⟩,⟨(R (R Z1446 u90 90) u96 96),Z3566,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R (R Z2140 u44 44) u58 58),Z3833,(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2329,Z3951,(R u1 Z39 1)⟩,⟨(R (R u78 (R Z701 u74 74) 78) u94 94),(R Z2748 u125 125),(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R u63 Z3234 63) u64 64),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z1724,Z3635,Z1724,Z1724⟩⟩,⟨⟨Z187,(R u63 Z2392 63),(R (R Z4106 u43 43) u107 107),Z187⟩,⟨(R u78 Z785 78),(R u56 Z2869 56),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1182,Z3337,Z1182,Z1182⟩,⟨(R (R Z1839 u44 44) u52 52),Z3733,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩⟩,⟨⟨(R u26 Z443 26),(R u121 Z2519 121),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u26 Z884 26),(R (R u57 Z2929 57) u58 58),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1364 u28 28),Z3437,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u56 Z2028 56),Z3782,(R u56 Z2028 56),(R u56 Z2028 56)⟩⟩,⟨⟨Z551,(R Z2619 u52 52),Z551,Z551⟩,⟨Z970,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z970,Z970⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z3572,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2145,Z3860,Z2145,Z2145⟩⟩⟩,⟨⟨⟨Z141,(R (R Z2354 u14 14) u62 62),Z3957,Z141⟩,⟨(R u7 Z710 7),(R (R Z2778 u22 22) u62 62),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R Z1734 u33 33),Z3654,(R Z1734 u33 33),(R Z1734 u33 33)⟩⟩,⟨⟨(R u7 Z304 7),Z2439,Z4134,(R u7 Z304 7)⟩,⟨(R u78 Z799 78),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z3353,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨Z1870,Z3753,Z1870,Z1870⟩⟩,⟨⟨(R u26 Z456 26),(R Z2537 u97 97),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u86 Z909 86),(R u63 (R u57 Z3000 57) 63),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1386,Z3509,Z1386,Z1386⟩,⟨(R u57 Z2070 57),Z3823,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨Z579,Z2645,Z579,Z579⟩,⟨(R (R Z995 u28 28) u52 52),(R Z3102 u122 122),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3578,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨Z2261,Z3864,Z2261,Z2261⟩⟩⟩,⟨⟨⟨Z161,(R u126 Z2367 126),Z3993,Z161⟩,⟨(R u71 Z748 71),(R u126 (R u86 Z2799 86) 126),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1151,Z3321,Z1151,Z1151⟩,⟨(R Z1760 u97 97),Z3666,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨Z334,(R (R Z2460 u44 44) u64 64),(R (R Z4142 u43 43) u107 107),Z334⟩,⟨(R u65 Z847 65),(R u57 Z2921 57),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z3386,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3760,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨Z496,(R (R Z2565 u52 52) u58 58),Z496,Z496⟩,⟨Z922,(R u57 Z3014 57),Z922,Z922⟩,⟨(R Z1391 u89 89),Z3515,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2117,Z3829,Z2117,Z2117⟩⟩,⟨⟨(R Z594 u74 74),Z2682,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨Z1021,(R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126),Z1021,Z1021⟩,⟨(R u93 Z1590 93),Z3615,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2265,Z3880,Z2265,Z2265⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u37 Z2278 37),Z3886,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u93 (R u78 Z631 78) 93),Z2700,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u86 Z1108 86),(R u63 Z3230 63),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3620,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩⟩,⟨⟨Z182,(R u126 (R u78 Z2375 78) 126),Z4043,Z182⟩,⟨Z776,(R u63 (R u56 Z2815 56) 63),Z776,Z776⟩,⟨(R u71 Z1172 71),Z3328,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z3712,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107)⟩⟩,⟨⟨(R u71 Z370 71),(R u57 Z2493 57),Z4155,(R u71 Z370 71)⟩,⟨(R u26 Z878 26),(R u57 Z2926 57),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z3432,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u101 Z1939 101),Z3776,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z525,(R Z2591 u122 122),Z525,Z525⟩,⟨Z948,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z948,Z948⟩,⟨(R u93 Z1487 93),Z3568,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2141 u44 44) u58 58),Z3854,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2330,(R (R Z3952 u43 43) u107 107),(R u1 Z45 1)⟩,⟨(R (R u78 Z702 78) u94 94),Z2753,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R u63 Z3235 63) u64 64),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z1726,Z3645,Z1726,Z1726⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),(R (R Z2404 u39 39) u43 43),Z4111,(R u86 (R u78 Z287 78) 86)⟩,⟨(R u78 Z788 78),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u32 Z1187 32),Z3339,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z1844 u44 44) u52 52),Z3739,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩⟩,⟨⟨Z444,(R u121 Z2525 121),Z444,Z444⟩,⟨(R u86 Z891 86),(R u121 Z2936 121),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1373,Z3439,Z1373,Z1373⟩,⟨(R u56 Z2031 56),Z3783,(R u56 Z2031 56),(R u56 Z2031 56)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z2641,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z973,Z3095,Z973,Z973⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z3574,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R (R Z2166 u74 74) u122 122),Z3861,(R (R Z2166 u74 74) u122 122),(R (R Z2166 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨Z155,(R u78 Z2359 78),Z3990,Z155⟩,⟨(R u7 Z723 7),(R u126 Z2784 126),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1135 7),Z3317,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1735 u33 33),Z3661,(R Z1735 u33 33),(R Z1735 u33 33)⟩⟩,⟨⟨(R u7 Z314 7),Z2444,Z4137,(R u7 Z314 7)⟩,⟨(R Z809 u96 96),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z3382,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u37 Z1885 37),Z3754,(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨(R u26 Z460 26),Z2551,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z917,(R u57 Z3001 57),Z917,Z917⟩,⟨(R Z1388 u89 89),Z3510,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u57 Z2074 57),Z3826,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨Z581,Z2675,Z581,Z581⟩,⟨(R (R Z996 u28 28) u52 52),(R u63 (R u57 Z3116 57) 63),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z3579,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨Z2262,Z3866,Z2262,Z2262⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R u78 Z2370 78),Z3994,(R Z163 u3 3)⟩,⟨Z758,Z2806,Z758,Z758⟩,⟨(R u71 Z1163 71),Z3322,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1761 u97 97),Z3670,(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z2461 u44 44) u64 64),(R (R Z4144 u43 43) u107 107),(R u7 Z339 7)⟩,⟨(R Z859 u89 89),(R u57 Z2922 57),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z3390,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u37 Z1906 37),Z3761,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z499,(R Z2566 u58 58),Z499,Z499⟩,⟨Z926,(R u121 Z3027 121),Z926,Z926⟩,⟨Z1428,Z3540,Z1428,Z1428⟩,⟨Z2126,Z3830,Z2126,Z2126⟩⟩,⟨⟨(R Z595 u74 74),Z2683,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1022,(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),Z1022,Z1022⟩,⟨(R u93 Z1591 93),Z3616,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2266,Z3881,Z2266,Z2266⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1936521 ok1936521)
