import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 57349) (lf 57349)) (node (lf 88253503491431971867082756) (lf 139653278580836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 46734143692805) (lf 57731273269289)) (node (node (lf 1302663) (lf 102264782405656) (lf 1302663) (lf 1302663)) (lf 1062952877763674252) (lf 647239) (lf 69826572574823)) (node (node (lf 963857191877664902) (lf 126455380754476) (lf 963857191877664902) (lf 963857191877664902)) (lf 29140480991253) (lf 136904298930389) (lf 16980599003)) (node (node (lf 12819095707) (lf 13423370312) (lf 12819095707) (lf 12819095707)) (lf 106115557187757) (lf 69825498701915) (lf 3326217))) (node (node (node (lf 4630683653) (lf 10200743943) (lf 4630683653) (lf 4630683653)) (lf 100617059377319) (lf 1646665) (lf 8255299691)) (node (node (lf 10805715081) (lf 98966515908636) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 123709085524113) (lf 62129856913457)) (node (node (lf 119307280507017) (lf 131953475846196) (lf 119307280507017) (lf 119307280507017)) (lf 30239925518358) (lf 6376087635) (lf 2089087)) (node (node (lf 35736342732817) (lf 16643981379) (lf 35736342732817) (lf 35736342732817)) (lf 139100905971885) (lf 53332622835744) (lf 3195163))) (node (node (node (lf 40134925950981) (lf 548871) (lf 40134925950981) (lf 40134925950981)) (lf 468400752277356552) (lf 876635) (lf 62129722662957)) (node (node (lf 15944596496389) (lf 139648446742556) (lf 15944596496389) (lf 15944596496389)) (lf 91880723694654925561987088) (lf 50583239802948) (lf 67076786634802)) (node (node (lf 10404369013426501156891) (lf 131953610063926) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614297257) (lf 68725718605853) (lf 17114734817)) (node (node (lf 106113677893777) (lf 14227767375) (lf 106113677893777) (lf 106113677893777)) (lf 140200551866527) (lf 486445941139456068) (lf 3195179))) (node (node (node (lf 9887797112474236461060) (lf 15301927012) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 128654538801323) (lf 6241755205) (lf 139104396091621)) (node (node (lf 117110136348821) (lf 131952670539816) (lf 117110136348821) (lf 117110136348821)) (lf 132503030800529) (lf 9076798002144061571270) (lf 16577781943)) (node (node (lf 8117414157133615939732) (lf 138550948364346) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9150449853405299277976) (lf 139103053766813) (lf 1144050660901912768)) (node (node (lf 24741763391523) (lf 138552693194836) (lf 24741763391523) (lf 24741763391523)) (lf 12953575585) (lf 495453140528185382) (lf 3342663)))) (node (node (node (node (lf 155655) (lf 3342687) (lf 155655) (lf 155655)) (node (lf 25841275035683) (lf 138554572243056) (lf 25841275035683) (lf 25841275035683)) (lf 97926090784102505085681668) (lf 66527500738633)) (node (node (lf 927837191354318982) (lf 10201194520) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 1695943) (lf 69826438324271)) (node (node (lf 13745439023113) (lf 100067638165556) (lf 13745439023113) (lf 13745439023113)) (lf 3557064724) (lf 136903762026649) (lf 17114816699)) (node (node (lf 14966841503) (lf 14227767363) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 12913288357382577569822) (lf 3244303))) (node (node (node (lf 73735) (lf 11274616839) (lf 73735) (lf 73735)) (lf 819750800968704134) (lf 468418346611163204) (lf 16040960235)) (node (node (lf 1812111379) (lf 10469531676) (lf 1812111379) (lf 1812111379)) (lf 35737416622121) (lf 8855446076609906966672) (lf 508967238281003056)) (node (node (lf 119309428072601) (lf 102266795671606) (lf 119309428072601) (lf 119309428072601)) (lf 9076653869361651925142) (lf 14832853203) (lf 8523825246)) (node (node (lf 53328528744465) (lf 17046683715) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405487) (lf 15101305041) (lf 3178785))) (node (node (node (lf 40134926082057) (lf 13422362631) (lf 40134926082057) (lf 40134926082057)) (lf 101166882300070) (lf 1794253) (lf 68726792429645)) (node (node (lf 46730922074117) (lf 102265856147496) (lf 46730922074117) (lf 46730922074117)) (lf 97318524526761) (lf 50583239688212) (lf 2056403)) (node (node (lf 119857371906203) (lf 105565599039546) (lf 119857371906203) (lf 119857371906203)) (lf 136902151184565) (lf 68725987057741) (lf 16980582625)) (node (node (lf 123708011454617) (lf 15301640271) (lf 123708011454617) (lf 123708011454617)) (lf 9371810785588483047582) (lf 15839568068) (lf 3260721))) (node (node (node (lf 112160656195725) (lf 16107233392) (lf 112160656195725) (lf 112160656195725)) (lf 59926672416811) (lf 3984911095072614285324) (lf 139104396091565)) (node (node (lf 1237015) (lf 98967589650476) (lf 1237015) (lf 1237015)) (lf 3557187619) (lf 9076798002144061472918) (lf 136905708208312)) (node (node (lf 2214846491) (lf 109964048269376) (lf 2214846491) (lf 2214846491)) (lf 67074169126938) (lf 139103322218653) (lf 3195139)) (node (node (lf 55528357404707) (lf 16107880560) (lf 55528357404707) (lf 55528357404707)) (lf 1597507) (lf 135255433986214) (lf 3260747)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309933) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 1026932878649893058) (lf 66528037642281)) (node (node (lf 5435957261) (lf 125354526933016) (lf 5435957261) (lf 5435957261)) (lf 11879702695) (lf 53331750395977) (lf 110621361574202983892762670)) (node (node (lf 17593863946248) (lf 13087703092) (lf 17593863946248) (lf 17593863946248)) (lf 103366241173652) (lf 136903761928345) (lf 68727732019293)) (node (node (lf 35736342749213) (lf 15033172035) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021021) (lf 9371954918371161129118) (lf 3178773))) (node (node (node (lf 1122439) (lf 12080021511) (lf 1122439) (lf 1122439)) (lf 22542605918217) (lf 468418346611146760) (lf 62129722712165)) (node (node (lf 3025491222364862709779) (lf 116558702215196) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62125695672361) (lf 12470404363979179180050) (lf 16175177905)) (node (node (lf 7969822190145161576596) (lf 109963377180726) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719541) (lf 14967070875) (lf 9408965512754617893054)) (node (node (lf 87046201075363972919820304) (lf 14362935368) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691372703) (lf 6778806307) (lf 3178789))) (node (node (node (lf 92919001391241) (lf 1695879) (lf 92919001391241) (lf 92919001391241)) (lf 101166882300040) (lf 1925315) (lf 110016382146554406048989228)) (node (node (lf 46732801187861) (lf 109962437656616) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849705) (lf 121510599237781) (lf 17114800375)) (node (node (lf 3394345040695296950284) (lf 12482895930) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 106115288604825) (lf 51132995575837) (lf 16980385985)) (node (node (lf 2617548835) (lf 16912449615) (lf 2617548835) (lf 2617548835)) (lf 532528) (lf 15839568068) (lf 3178821))) (node (node (node (lf 385041) (lf 16912539772) (lf 385041) (lf 385041)) (lf 486413501586505740) (lf 14832738501) (lf 130307497500845)) (node (node (lf 30238650327059) (lf 11543273516) (lf 30238650327059) (lf 30238650327059)) (lf 3691405331) (lf 136903762043093) (lf 8389615707)) (node (node (lf 6375596059) (lf 14362869824) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 139103053652125) (lf 3285391)) (node (node (lf 55528357437477) (lf 125359358771296) (lf 55528357437477) (lf 55528357437477)) (lf 811075) (lf 66527500755045) (lf 3211601)))) (node (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (lf 56628540203047) (lf 127008023060679) (lf 7449976939)) (node (node (lf 3288604689) (lf 138548666662936) (lf 3288604689) (lf 3288604689)) (lf 12819226791) (lf 62128917192721) (lf 9372026984762365821102)) (node (node (lf 101715094462613) (lf 14362771508) (lf 101715094462613) (lf 101715094462613)) (lf 3691397158) (lf 6376104027) (lf 68727664902236)) (node (node (lf 53330676293663) (lf 15435874371) (lf 53330676293663) (lf 53330676293663)) (lf 106115557073053) (lf 53332689952801) (lf 3326229))) (node (node (node (lf 1122313) (lf 12482723847) (lf 1122313) (lf 1122313)) (lf 216195324652584968) (lf 7969930299079227113608) (lf 59930565189677)) (node (node (lf 46730922074131) (lf 126454307012636) (lf 46730922074131) (lf 46730922074131)) (lf 35737416572945) (lf 1744981) (lf 1007667)) (node (node (lf 1269787) (lf 14362787894) (lf 1269787) (lf 1269787)) (lf 106115288719529) (lf 68725987057755) (lf 17114833089)) (node (node (lf 123705863954585) (lf 131954818023496) (lf 123705863954585) (lf 123705863954585)) (lf 105015911309487) (lf 59930162520133) (lf 3211559))) (node (node (node (lf 900803498022609030) (lf 1753223) (lf 900803498022609030) (lf 900803498022609030)) (lf 10994736874783114616866) (lf 5436448837) (lf 132507057873069)) (node (node (lf 83418980840616371454885892) (lf 14362673192) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132504104607917) (lf 990909030104334484) (lf 17114783975)) (node (node (lf 121506840682637) (lf 123157785346106) (lf 121506840682637) (lf 121506840682637)) (lf 7084382990303170461848) (lf 105181121517887267174711324) (lf 16175079617)) (node (node (lf 2886000675) (lf 123159530176596) (lf 2886000675) (lf 2886000675)) (lf 4362469408) (lf 61029808365607) (lf 3342661))) (node (node (node (lf 9961593105864873607174) (lf 92369177608216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739125901) (lf 14832738445) (lf 1957999)) (node (node (lf 118208171548823) (lf 116559775957036) (lf 118208171548823) (lf 118208171548823)) (lf 12550840499) (lf 123709622509721) (lf 8523833403)) (node (node (lf 10805829783) (lf 131954281152576) (lf 10805829783) (lf 10805829783)) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 3178761)) (node (node (lf 29140078338053) (lf 139653010145376) (lf 29140078338053) (lf 29140078338053)) (lf 1613893) (lf 62129454243913) (lf 3277139))))) (node (node (node (node (node (lf 155653) (lf 3244383) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 131956831289446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55530236715013) (lf 66528037642341)) (node (node (lf 1433735) (lf 105563317338136) (lf 1433735) (lf 1433735)) (lf 1062952877965025420) (lf 778319) (lf 62129856897071)) (node (node (lf 963870386419851398) (lf 131952938975276) (lf 963870386419851398) (lf 963870386419851398)) (lf 3557179428) (lf 123709622493337) (lf 16980598971)) (node (node (lf 14966579355) (lf 1695811) (lf 14966579355) (lf 14966579355)) (lf 106115557187741) (lf 53332690034719) (lf 3178765))) (node (node (node (lf 4630814725) (lf 10201653272) (lf 4630814725) (lf 4630814725)) (lf 127005338443943) (lf 44535120453701) (lf 7449960491)) (node (node (lf 11879456905) (lf 100066027552796) (lf 11879456905) (lf 11879456905)) (lf 26941189365801) (lf 132505178546321) (lf 62129856716849)) (node (node (lf 119309428007063) (lf 136351522422836) (lf 119309428007063) (lf 119309428007063)) (lf 100617327796375) (lf 8255168603) (lf 69827243663455)) (node (node (lf 53328528777233) (lf 16644595832) (lf 53328528777233) (lf 53328528777233)) (lf 139100905971869) (lf 53332488618016) (lf 3244315))) (node (node (node (lf 22541666230281) (lf 1597447) (lf 22541666230281) (lf 22541666230281)) (lf 97318121824393) (lf 12175328519692063703106) (lf 68727060930637)) (node (node (lf 29139004497941) (lf 94569274638376) (lf 29139004497941) (lf 29139004497941)) (lf 91882494649641645491191848) (lf 50583239802900) (lf 2056439)) (node (node (lf 10404369013426501148690) (lf 136351656640566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136901614297241) (lf 53332555767885) (lf 17114734785)) (node (node (lf 123708011454621) (lf 14228774996) (lf 123708011454621) (lf 123708011454621)) (lf 140200551833775) (lf 486445941139456036) (lf 3260715))) (node (node (node (lf 9887797121270329483268) (lf 15435874311) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128655344124075) (lf 7315497029) (lf 132507057823949)) (node (node (lf 116558702772373) (lf 136350717116456) (lf 116558702772373) (lf 116558702772373)) (lf 1466419) (lf 8191327264458147414166) (lf 16577650871)) (node (node (lf 8117414157133615939724) (lf 139650460008506) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1531963) (lf 139103322218709) (lf 1135043461647171776)) (node (node (lf 29139809902627) (lf 15034138720) (lf 29139809902627) (lf 29139809902627)) (lf 12953526449) (lf 135255904018630) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3195235) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 139654083887216) (lf 30239321546787) (lf 30239321546787)) (lf 97926681079912863791333380) (lf 66527500738601)) (node (node (lf 1187857) (lf 13892780056) (lf 1187857) (lf 1187857)) (lf 3154468903) (lf 1827023) (lf 69826438291503)) (node (node (lf 18143619751945) (lf 102266661453876) (lf 18143619751945) (lf 18143619751945)) (lf 103366442524850) (lf 136904298930377) (lf 16846250171)) (node (node (lf 8191210140627843104918) (lf 14228676692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021045) (lf 140202833862871) (lf 3260687))) (node (node (node (lf 188423) (lf 11275395112) (lf 188423) (lf 188423)) (lf 1035923583082487942) (lf 360328107062231048) (lf 15906726059)) (node (node (lf 5570207763) (lf 13087506460) (lf 5570207763) (lf 5570207763)) (lf 62125695688745) (lf 1728595) (lf 508967238012370992)) (node (node (lf 119309428007049) (lf 105565330604086) (lf 119309428007049) (lf 119309428007049)) (lf 9076626847213796245654) (lf 16846135515) (lf 8523726942)) (node (node (lf 53330676293657) (lf 17047249022) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405471) (lf 8302034753247350751392) (lf 3211553))) (node (node (node (lf 79790579942186610048679940) (lf 13422878792) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 96768366002312) (lf 1925325) (lf 68726792429613)) (node (node (lf 46732801155093) (lf 105564391079976) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783085) (lf 121510599237843) (lf 2056371)) (node (node (lf 119859250970779) (lf 12482797626) (lf 119859250970779) (lf 119859250970779)) (lf 101716973658265) (lf 53332555702301) (lf 16980582593)) (node (node (lf 8264866511433774596240) (lf 15435874383) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9371806279240076607646) (lf 1933541) (lf 3309873))) (node (node (node (lf 112161729937549) (lf 16643981319) (lf 112161729937549) (lf 112161729937549)) (lf 59926672416805) (lf 14027432133) (lf 132507057627309)) (node (node (lf 17044108140563) (lf 100067101294636) (lf 17044108140563) (lf 17044108140563)) (lf 3557187603) (lf 9076798001593970114710) (lf 2056315)) (node (node (lf 2214846487) (lf 12885549120) (lf 2214846487) (lf 2214846487)) (lf 67074169061402) (lf 139103053717709) (lf 3227907)) (node (node (lf 55528894275619) (lf 16644751480) (lf 55528894275619) (lf 55528894275619)) (lf 565315) (lf 1108016365720617126) (lf 3293515)))) (node (node (node (node (lf 1589382) (lf 3211631) (lf 1589382) (lf 1589382)) (lf 56628540153895) (lf 1630279) (lf 62129453998121)) (node (node (lf 2214731785) (lf 126454038577176) (lf 2214731785) (lf 2214731785)) (lf 11745452199) (lf 62128917192781) (lf 140203907735783)) (node (node (lf 17593863929864) (lf 109963242962996) (lf 17593863929864) (lf 17593863929864)) (lf 103366442524820) (lf 9150593986187843240136) (lf 68727664902236)) (node (node (lf 53328528793629) (lf 15033983072) (lf 53328528793629) (lf 53328528793629)) (lf 106115557138605) (lf 1843297) (lf 3195157))) (node (node (node (lf 1237127) (lf 12080701492) (lf 1237127) (lf 1237127)) (lf 26940786663433) (lf 110514274869385) (lf 68727060930667)) (node (node (lf 1220629) (lf 14362574876) (lf 1220629) (lf 1220629)) (lf 35737416605713) (lf 14430150867) (lf 1085498367919390896)) (node (node (lf 7969822186296669536392) (lf 12214460470) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974313) (lf 9224371956933029675162) (lf 17114833145)) (node (node (lf 88521357631641) (lf 123158724870216) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117047) (lf 7181492323) (lf 3227941))) (node (node (node (lf 110511187435657) (lf 14227767303) (lf 110511187435657) (lf 110511187435657)) (lf 32438613270563) (lf 1925339) (lf 110016824868412175078228012)) (node (node (lf 46732801122309) (lf 11274936360) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766697) (lf 990910679573217476) (lf 16712130791)) (node (node (lf 88521223397517) (lf 13893058618) (lf 88521223397517) (lf 88521223397517)) (lf 136902151184553) (lf 68725718556701) (lf 16712081633)) (node (node (lf 2885984291) (lf 17046683727) (lf 2885984291) (lf 2885984291)) (lf 532512) (lf 15839568068) (lf 3195205))) (node (node (node (lf 253959) (lf 17046683655) (lf 253959) (lf 253959)) (lf 486415151055273996) (lf 15906480325) (lf 139104127393965)) (node (node (lf 10256524826167014998022) (lf 13087637548) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3959840803) (lf 119311441764505) (lf 8389615675)) (node (node (lf 6375596055) (lf 123158187999296) (lf 6375596055) (lf 6375596055)) (lf 138001260044443) (lf 9298167940976811344076) (lf 3293443)) (node (node (lf 29139809902597) (lf 126458870415456) (lf 29139809902597) (lf 29139809902597)) (lf 1614019) (lf 57731273498697) (lf 3244369)))) (node (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (lf 88858040197222780681601030) (lf 7896134315035445444742) (lf 7315742819)) (node (node (lf 5436088337) (lf 139648178307096) (lf 5436088337) (lf 5436088337)) (lf 16040452263) (lf 101553310987325458780586000) (lf 1974385)) (node (node (lf 119307280507029) (lf 123157382692916) (lf 119307280507029) (lf 119307280507029)) (lf 3691397142) (lf 6241869907) (lf 8389492828)) (node (node (lf 18143888220177) (lf 15436636262) (lf 18143888220177) (lf 18143888220177)) (lf 139101174472877) (lf 53332555735073) (lf 3211543))) (node (node (node (lf 13745036271621) (lf 12483354682) (lf 13745036271621) (lf 13745036271621)) (lf 468400752277372964) (lf 936859236700815496) (lf 68726792478765)) (node (node (lf 29139004465171) (lf 131951865233436) (lf 29139004465171) (lf 29139004465171)) (lf 62126769446953) (lf 51132995624981) (lf 811091)) (node (node (lf 32437539397651) (lf 123157516910646) (lf 32437539397651) (lf 32437539397651)) (lf 106115288719513) (lf 53332555816989) (lf 17114800369)) (node (node (lf 88521223381137) (lf 136352864600136) (lf 88521223381137) (lf 88521223381137)) (lf 105015911309471) (lf 59930162520101) (lf 3227943))) (node (node (node (lf 900812294115631238) (lf 15033171975) (lf 900812294115631238) (lf 900812294115631238)) (lf 10994736881380318601250) (lf 6241787981) (lf 139104127639781)) (node (node (lf 99516339658901) (lf 123156577386536) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833297) (lf 990910679573102740) (lf 17114783959)) (node (node (lf 121508719763613) (lf 125356808634426) (lf 121508719763613) (lf 121508719763613)) (lf 9150449853405433594024) (lf 123709890977949) (lf 1144052860462170336)) (node (node (lf 3422871587) (lf 125358553464916) (lf 3422871587) (lf 3422871587)) (lf 12953575613) (lf 495453140528414790) (lf 3211591))) (node (node (node (lf 1187975) (lf 94568200896536) (lf 1187975) (lf 1187975)) (lf 846773498580123788) (lf 15906480269) (lf 62129856929895)) (node (node (lf 118209782161559) (lf 14362705964) (lf 118209782161559) (lf 118209782161559)) (lf 12550856883) (lf 136903762043081) (lf 8255266875)) (node (node (lf 12819112095) (lf 138551351017536) (lf 12819112095) (lf 12819112095)) (lf 9224227824150619963546) (lf 9298154428528259072156) (lf 3211529)) (node (node (lf 55528894341157) (lf 126459138850916) (lf 55528894341157) (lf 55528894341157)) (lf 46734412161093) (lf 62129454243881) (lf 3178845))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (node (lf 88255274414894044026257412) (lf 138553901154406) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55531042086981) (lf 62129454227529)) (node (node (lf 1433759) (lf 10201096216) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 909391) (lf 69826572574767)) (node (node (lf 1253401) (lf 138550008840236) (lf 1253401) (lf 1253401)) (lf 3557179412) (lf 136903762026697) (lf 17114816747)) (node (node (lf 12819095703) (lf 1597519) (lf 12819095703) (lf 12819095703)) (lf 139101174472891) (lf 69825498701855) (lf 3162383))) (node (node (node (lf 2508919334607006007301) (lf 10469212167) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 127005875314855) (lf 40136939708425) (lf 7181459499)) (node (node (lf 7674638256168252833928) (lf 102265050841116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622125) (lf 8855446076609906966728) (lf 62129722499121)) (node (node (lf 119307280490633) (lf 138550545711156) (lf 119307280490633) (lf 119307280490633)) (lf 7010591510958326464662) (lf 4501428942933745877018) (lf 69827176546398)) (node (node (lf 53330676293661) (lf 16912449603) (lf 53330676293661) (lf 53330676293661)) (lf 139100905906333) (lf 15101321437) (lf 3277083))) (node (node (node (lf 40133852274697) (lf 1105987) (lf 40133852274697) (lf 40133852274697)) (lf 101716168335497) (lf 1695949) (lf 68727060930605)) (node (node (lf 46731190542357) (lf 98967321215016) (lf 46731190542357) (lf 46731190542357)) (lf 91882494582086001678942224) (lf 46734747664404) (lf 2023635)) (node (node (lf 102815008792731) (lf 138550679928886) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703145) (lf 68725987057749) (lf 17114603713)) (node (node (lf 106113677861009) (lf 1753167) (lf 106113677861009) (lf 106113677861009)) (lf 140200551833759) (lf 468429893160960036) (lf 3309867))) (node (node (node (lf 95118293082253) (lf 15436144742) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 7315628109) (lf 132507057823917)) (node (node (lf 116560313385109) (lf 138549740404776) (lf 116560313385109) (lf 116560313385109)) (lf 3691421747) (lf 9076798002144061571222) (lf 2039929)) (node (node (lf 8117414157133615890572) (lf 12885450816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 32438948806682) (lf 123709890928797) (lf 3162371)) (node (node (lf 55528088969251) (lf 15302574180) (lf 55528088969251) (lf 55528088969251)) (lf 12953460897) (lf 135255904018598) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3228003) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 138555109113976) (lf 56627600613411) (lf 56627600613411)) (lf 125908377247941) (lf 57731139051561)) (node (node (lf 1140957193) (lf 116558433779736) (lf 1140957193) (lf 1140957193)) (lf 7449468971) (lf 1958095) (lf 110620845065368920025317422)) (node (node (lf 17593863946260) (lf 105565196386356) (lf 17593863946260) (lf 17593863946260)) (lf 846777897163571348) (lf 123709622395033) (lf 16846119099)) (node (node (lf 1318945) (lf 1753155) (lf 1318945) (lf 1318945)) (lf 103916399599773) (lf 140202699612375) (lf 3293455))) (node (node (node (lf 319495) (lf 11543085063) (lf 319495) (lf 319495)) (lf 1384489) (lf 468414498119122952) (lf 16040943787)) (node (node (lf 1812127763) (lf 109961632350236) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 6107603027) (lf 508966138500743216)) (node (node (lf 6789122479188201341064) (lf 12214362166) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076653869361651826838) (lf 14832853147) (lf 17114718399)) (node (node (lf 53330676293649) (lf 13422420040) (lf 53330676293649) (lf 53330676293649)) (lf 140200686117051) (lf 6913040483) (lf 3277089))) (node (node (node (lf 79791760533807327459983364) (lf 1695751) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 101166412513416) (lf 1794255) (lf 59930162339885)) (node (node (lf 29139004465157) (lf 11274838056) (lf 29139004465157) (lf 29139004465157)) (lf 132503030849709) (lf 121510330785989) (lf 1728691)) (node (node (lf 1286173) (lf 13087752250) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 68725987057693) (lf 16980517089)) (node (node (lf 8265006124671624773776) (lf 16107044943) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1581121) (lf 15839568068) (lf 3326257))) (node (node (node (lf 139271) (lf 16644104312) (lf 139271) (lf 139271)) (lf 3984712917445207425036) (lf 14832771277) (lf 139104127590605)) (node (node (lf 30238247673875) (lf 102266124582956) (lf 30238247673875) (lf 30238247673875)) (lf 3959873587) (lf 123709622509781) (lf 8523849851)) (node (node (lf 6375612447) (lf 13893107776) (lf 6375612447) (lf 6375612447)) (lf 549471593488007194) (lf 121510330736797) (lf 3252619)) (node (node (lf 29140078370853) (lf 16913186940) (lf 29140078370853) (lf 29140078370853)) (lf 581699) (lf 1108016365720617126) (lf 3342667)))) (node (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (lf 30239724199971) (lf 12027628456416746422278) (lf 66527500509225)) (node (node (lf 3288473609) (lf 131951596797976) (lf 3288473609) (lf 3288473609)) (lf 12819226795) (lf 62128917192777) (lf 140203773485287)) (node (node (lf 88520954929301) (lf 12080242740) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 9150593986187843141784) (lf 8389607532)) (node (node (lf 35736342749209) (lf 15301640259) (lf 35736342749209) (lf 35736342749209)) (lf 106115557138589) (lf 53332690051153) (lf 3227925))) (node (node (node (lf 1368199) (lf 12214255623) (lf 1368199) (lf 1368199)) (lf 57727112241161) (lf 114912455614601) (lf 62129722712109)) (node (node (lf 15944596496403) (lf 123155772080156) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446957) (lf 14698586323) (lf 1007715)) (node (node (lf 7969822190145161576584) (lf 13893025846) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974297) (lf 1810525) (lf 17114833137)) (node (node (lf 106113677910173) (lf 125357748158536) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117039) (lf 106993846205060452603936802) (lf 3309861))) (node (node (node (lf 110512261177481) (lf 14228185172) (lf 110512261177481) (lf 110512261177481)) (lf 32438747488291) (lf 1053962173398220994) (lf 132507057873125)) (node (node (lf 83417800140907063963435012) (lf 13892911144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030833321) (lf 990910679573217428) (lf 16712130775)) (node (node (lf 121506572230805) (lf 116560715481146) (lf 121506572230805) (lf 121506572230805)) (lf 136902151184537) (lf 68725718491165) (lf 16712081601)) (node (node (lf 3422855203) (lf 17047347326) (lf 3422855203) (lf 3422855203)) (lf 4362469408) (lf 1892455) (lf 3227973))) (node (node (node (lf 385055) (lf 17046757502) (lf 385055) (lf 385055)) (lf 97318390292621) (lf 13758931085) (lf 9298240007368016167116)) (node (node (lf 10256632915856606773254) (lf 109962706092076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 3959840787) (lf 123709622509769) (lf 8523833451)) (node (node (lf 423355959239458838) (lf 125357211287616) (lf 423355959239458838) (lf 423355959239458838)) (lf 7010609527555859234970) (lf 8265136760400524181660) (lf 3326211)) (node (node (lf 55528894308389) (lf 131956428636256) (lf 55528894308389) (lf 55528894308389)) (lf 1630403) (lf 57731273498665) (lf 3342673)))) (node (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (lf 88859811084653856798556166) (lf 8486430125394151096454) (lf 7315742763)) (node (node (lf 5436219409) (lf 92369446043676) (lf 5436219409) (lf 5436219409)) (lf 16040583343) (lf 101553901283135817486237712) (lf 62129856946257)) (node (node (lf 88520954929289) (lf 125356405981236) (lf 88520954929289) (lf 88520954929289)) (lf 30239925518358) (lf 8255152219) (lf 16980598973)) (node (node (lf 35736342732825) (lf 16107044931) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472861) (lf 53332622934096) (lf 3227927))) (node (node (node (lf 22541666164741) (lf 12885426183) (lf 22541666164741) (lf 22541666164741)) (lf 468396903785332744) (lf 972888033719779464) (lf 68727060930661)) (node (node (lf 46731190509587) (lf 136349911810076) (lf 46731190509587) (lf 46731190509587)) (lf 62125695639569) (lf 46734814781461) (lf 811059)) (node (node (lf 50031738724379) (lf 125356540198966) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184567) (lf 68725718605909) (lf 17114800353)) (node (node (lf 106113677893785) (lf 138551887888456) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866551) (lf 55531981545509) (lf 3309863))) (node (node (node (lf 24740957888517) (lf 15033491552) (lf 24740957888517) (lf 24740957888517)) (lf 102816082665643) (lf 7315529805) (lf 130307900350637)) (node (node (lf 117108525703317) (lf 125355600674856) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 119311441748167) (lf 17114783927)) (node (node (lf 121506572181645) (lf 126456320278586) (lf 121506572181645) (lf 121506572181645)) (lf 9150418326558640242840) (lf 139103053766869) (lf 1144052860462039232)) (node (node (lf 3422904355) (lf 126458065109076) (lf 3422904355) (lf 3422904355)) (lf 12953575609) (lf 495453140528414758) (lf 3227975))) (node (node (node (lf 1302673) (lf 98966247473176) (lf 1302673) (lf 1302673)) (lf 1062952877965025450) (lf 1695823) (lf 69826572574827)) (node (node (lf 118209782210711) (lf 123156845821996) (lf 118209782210711) (lf 118209782210711)) (lf 102266796671155) (lf 119311441666201) (lf 17114833147)) (node (node (lf 14966595743) (lf 139650862661696) (lf 14966595743) (lf 14966595743)) (lf 9224218816401005428890) (lf 9298167940976408625308) (lf 3227913)) (node (node (lf 55528357404677) (lf 131956697071716) (lf 55528357404677) (lf 55528357404677)) (lf 55530505183301) (lf 66527500755017) (lf 3195229))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (lf 55531042021381) (lf 62129454227497)) (node (node (lf 1695903) (lf 13087473688) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 1712335) (lf 69826438324327)) (node (node (lf 18143619768341) (lf 139649520484396) (lf 18143619768341) (lf 18143619768341)) (lf 29140413874196) (lf 119311307448473) (lf 17114816731)) (node (node (lf 14966579351) (lf 1695939) (lf 14966579351) (lf 14966579351)) (lf 103916399665325) (lf 12913153249393756454942) (lf 3211535))) (node (node (node (lf 1105927) (lf 10470088732) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 44535120437257) (lf 4501501009324950700074)) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (lf 62125695688749) (lf 8855378520966094717072) (lf 508967238281003088)) (node (node (lf 119309428007061) (lf 139650057355316) (lf 119309428007061) (lf 119309428007061)) (lf 9076653869361651925158) (lf 14967087323) (lf 8523825262)) (node (node (lf 35736342700049) (lf 16913031292) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405495) (lf 15101305049) (lf 3326235))) (node (node (node (lf 40134926016521) (lf 1597575) (lf 40134926016521) (lf 40134926016521)) (lf 828759099802173576) (lf 1679555) (lf 62129722466349)) (node (node (lf 29138736029701) (lf 100066832859176) (lf 29138736029701) (lf 29138736029701)) (lf 91882494649641645491191824) (lf 414377900465750036) (lf 2023603)) (node (node (lf 120409073885339) (lf 139650191573046) (lf 120409073885339) (lf 120409073885339)) (lf 106115288703129) (lf 53332555767837) (lf 16980582641)) (node (node (lf 123705863905425) (lf 15033172047) (lf 123705863905425) (lf 123705863905425)) (lf 9371810785588751483038) (lf 486445941139210276) (lf 3178801))) (node (node (node (lf 112711552966797) (lf 16107044871) (lf 112711552966797) (lf 112711552966797)) (lf 26941055131685) (lf 6241755149) (lf 139104396091597)) (node (node (lf 116560313417877) (lf 139649252048936) (lf 116560313417877) (lf 116560313417877)) (lf 3959857203) (lf 9076770979996205891734) (lf 16711884985)) (node (node (lf 1302559) (lf 13087801408) (lf 1302559) (lf 1302559)) (lf 67074169126954) (lf 123709890863261) (lf 3187075)) (node (node (lf 29140078338083) (lf 15436791910) (lf 29140078338083) (lf 29140078338083)) (lf 7121298999747529801888) (lf 130857387475110) (lf 3244363)))) (node (node (node (node (lf 548899) (lf 3195245) (lf 548899) (lf 548899)) (node (lf 30239724216359) (lf 139654889193596) (lf 30239724216359) (lf 30239724216359)) (lf 954875284611965122) (lf 66528037642313)) (node (node (lf 2214731789) (lf 123155503644696) (lf 2214731789) (lf 2214731789)) (lf 7449468967) (lf 1712209) (lf 110621361578709332567638062)) (node (node (lf 13745371906056) (lf 12080144436) (lf 13745371906056) (lf 13745371906056)) (lf 101167217918100) (lf 136904298930329) (lf 2072701)) (node (node (lf 18144022470681) (lf 1753283) (lf 18144022470681) (lf 18144022470681)) (lf 139100906021037) (lf 140202699579551) (lf 3326223))) (node (node (node (lf 581639) (lf 11543830572) (lf 581639) (lf 581639)) (lf 26940786663461) (lf 468418346611163144) (lf 1941613)) (node (node (lf 5570224147) (lf 10469629980) (lf 5570224147) (lf 5570224147)) (lf 35737416605737) (lf 5704933395) (lf 16175194349)) (node (node (lf 7969714099905612644488) (lf 13087719478) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076653868811560468630) (lf 14967070931) (lf 17114587327)) (node (node (lf 87046200935750735069642768) (lf 116561655005256) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691372719) (lf 7181475939) (lf 3326241))) (node (node (node (lf 79791760605864921497911300) (lf 1105999) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 828759099802173576) (lf 1794243) (lf 68726792233005)) (node (node (lf 46731190509573) (lf 13087604776) (lf 46731190509573) (lf 46731190509573)) (lf 106114751783081) (lf 121510599237829) (lf 137455463973042)) (node (node (lf 51129505521691) (lf 109963645616186) (lf 51129505521691) (lf 51129505521691)) (lf 136901614280857) (lf 68725718556749) (lf 16980517057)) (node (node (lf 8265006124671624741008) (lf 16107823216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 4362469408) (lf 1876164) (lf 3350935))) (node (node (node (lf 253969) (lf 16912449543) (lf 253969) (lf 253969)) (lf 486415151055323148) (lf 15906513101) (lf 139104127590573)) (node (node (lf 30238650343447) (lf 105564659515436) (lf 30238650343447) (lf 30238650343447)) (lf 3691405347) (lf 119311441764553) (lf 8389615723)) (node (node (lf 2080595991) (lf 116561118134336) (lf 2080595991) (lf 2080595991)) (lf 549471593488007194) (lf 139103053717661) (lf 3260675)) (node (node (lf 24741763391493) (lf 17047404670) (lf 24741763391493) (lf 24741763391493)) (lf 680003) (lf 62129454243941) (lf 3178833)))) (node (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (lf 56628540137507) (lf 12027736546106338197510) (lf 1925227)) (node (node (lf 5435957257) (lf 136349643374616) (lf 5435957257) (lf 5435957257)) (lf 16040452267) (lf 53331750363153) (lf 8855513644349823500462)) (node (node (lf 84122774184073) (lf 116560312827956) (lf 84122774184073) (lf 84122774184073)) (lf 30239992635415) (lf 9150593986187708924056) (lf 8389607516)) (node (node (lf 53328528793625) (lf 15302418532) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472885) (lf 53332690051105) (lf 3277077))) (node (node (node (lf 1630343) (lf 12214919222) (lf 1630343) (lf 1630343)) (lf 26940786647049) (lf 972891882211819716) (lf 68726792478821)) (node (node (lf 29138736029715) (lf 125354795368476) (lf 29138736029715) (lf 29138736029715)) (lf 62125695672337) (lf 14698602707) (lf 1007699)) (node (node (lf 7969822190145161560200) (lf 116560447045686) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297269) (lf 53332555817045) (lf 17114833121)) (node (node (lf 106113677910169) (lf 126457259802696) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117023) (lf 1876069) (lf 3326245))) (node (node (node (lf 110512261243017) (lf 1753095) (lf 110512261243017) (lf 110512261243017)) (lf 58827831861283) (lf 1679437) (lf 139104396091627)) (node (node (lf 83418980732527781374738436) (lf 116559507521576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751766673) (lf 972894631594852500) (lf 16712130743)) (node (node (lf 121506572230797) (lf 14362820666) (lf 121506572230797) (lf 121506572230797)) (lf 136901614182553) (lf 105181121531399715726917660) (lf 16711950529)) (node (node (lf 6644080675) (lf 14363033684) (lf 6644080675) (lf 6644080675)) (lf 4362469408) (lf 61029942616103) (lf 3293509))) (node (node (node (lf 647199) (lf 85772107743256) (lf 647199) (lf 647199)) (lf 130304007577771) (lf 15906611405) (lf 9298240007368015970476)) (node (node (lf 100615985504407) (lf 11543371820) (lf 100615985504407) (lf 100615985504407)) (lf 12282405043) (lf 136904298930391) (lf 8523833435)) (node (node (lf 10805829787) (lf 126456722931776) (lf 10805829787) (lf 10805829787)) (lf 9224227824150620029098) (lf 9298167940976811344028) (lf 3350935)) (node (node (lf 55528088969221) (lf 138553498501216) (lf 55528088969221) (lf 55528088969221)) (lf 1728707) (lf 66528037642343) (lf 3227987)))) (node (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 88859811120685952352403462) (lf 8486466157489704943750) (lf 7449960547)) (node (node (lf 2951695242168969035784) (lf 94568469331996) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8781505959783715651750) (lf 132506252353737) (lf 62129856946225)) (node (node (lf 119307817394327) (lf 126455917625396) (lf 119307817394327) (lf 119307817394327)) (lf 3691298838) (lf 6241869851) (lf 1139548160517701820)) (node (node (lf 53328528777241) (lf 16107724912) (lf 53328528777241) (lf 53328528777241)) (lf 103915996946589) (lf 53332622934048) (lf 3277079))) (node (node (node (lf 40133852209157) (lf 12886007872) (lf 40133852209157) (lf 40133852209157)) (lf 468400752277372936) (lf 972891882211819656) (lf 62129722662989)) (node (node (lf 46732801122323) (lf 138548935098396) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446929) (lf 51132995510293) (lf 679987)) (node (node (lf 10404368998033204142098) (lf 126456051843126) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107875993) (lf 51133398294557) (lf 17114800321)) (node (node (lf 123705863938201) (lf 139651399532616) (lf 123705863938201) (lf 123705863938201)) (lf 140200551866543) (lf 59930162274341) (lf 3326247))) (node (node (node (lf 42334217805837) (lf 15301640199) (lf 42334217805837) (lf 42334217805837)) (lf 129205167038635) (lf 5436448781) (lf 139104127639725)) (node (node (lf 117110136316053) (lf 126455112319016) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607913) (lf 119311441649815) (lf 16577781975)) (node (node (lf 6936696433977169445004) (lf 131953878499386) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9150449853405433495704) (lf 121510733455517) (lf 1144052859925168320)) (node (node (lf 3615787041520735256611) (lf 131955623329876) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12953575601) (lf 468430992672604198) (lf 3260743))) (node (node (node (lf 1433745) (lf 100065759117336) (lf 1433745) (lf 1433745)) (lf 8707709976289488486540) (lf 663631) (lf 62129856929839)) (node (node (lf 819742003801809030) (lf 125355869110316) (lf 819742003801809030) (lf 819742003801809030)) (lf 1482805) (lf 136903762043033) (lf 16980599019)) (node (node (lf 10671579287) (lf 13422362691) (lf 10671579287) (lf 10671579287)) (lf 106115557187765) (lf 1826911) (lf 3293449)) (node (node (lf 55528894275589) (lf 138553766936676) (lf 55528894275589) (lf 55528894275589)) (lf 55531042054213) (lf 66527500754985) (lf 3277149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x280a508c2b507a1 0x27f2509c6030be2 0x284e50989fb0bee 0x2856249854b0b45) (w 0x285e10c86830bb9 0xc6250cc34b0615 0x84c2ee8a1b8d7a 0x287e1a686e8943b)) (q (w 0xc2a510c225049d 0x20743e34a238726 0x1e41628a258f0a 0x443bb8774944f) (w 0x28ae37987149453 0x1f9a516c62f0b95 0x44221876b1036 0x28c60598310945f))) (q (q (w 0x1722519c6610b95 0x3a418d4a3588e2 0x28e61728304946f 0x1daa51dc2a10495) (w 0x28f6008876d8eda 0x1e43b4881f0f0d 0xcd41874a3f8022 0x212c4c080129483)) (q (w 0x290e02882509303 0xc3a522c0df061d 0x6ac1e94a4781b6 0x292e17383049493) (w 0x93a526c1f50605 0x19942e54a4f80a2 0x1c5413483d094a3 0x81c1244a5386ce)))) (q (q (q (w 0x1940524a558632 0x29660f6830294af 0x1e3a52dc54d0b3d 0x1f843c7c0790eee) (w 0x297e1a5831294bb 0xc42530c0650505 0x20743bc4a6381c2 0x299603c804f0f0a)) (q (w 0x1c5a533c1c70111 0x12cc2704a698aa6 0x159c2ad845494d7 0x29b611285e88acf) (w 0xf62537c56f0e3d 0x1c0c3674a71833a 0x29d617b830a94e7 0xda253bc5090dd1))) (q (q (w 0x6942cf4a798272 0xc3a53ec54714f7 0x2a0626a8a7f8d9a 0x37c541c3970625) (w 0x2a1e36b86e8950b 0xbdc544c38b0615 0x1c7638e830a9517 0x139a546c6290bc5)) (q (w 0xd3c53b4a8f8966 0x2a4e2b284d49523 0x2a5617b8337061d 0x110c3c3881f0fc9) (w 0x60c0a44a9780f2 0x2a6e1a5824c9533 0x27aa54ec3450499 0x248a54fc51109fa))))) (q (q (q (q (w 0x2a8648689250e96 0x2a8e1a3834b1195 0x2a9628681c90269 0x1f0e3d288150f85) (w 0x25ca553c0df0625 0x20ec0094aa98e6e 0x270c0444aab929a 0xd2c49149c390aa)) (q (w 0x127c21f4aad86ae 0x2abe17c830a893f 0x2ac6467882b0025 0x1c7a559c66f0b95) (w 0xb4c1234ab58d96 0x207c3e04ab786a2 0x23bc16f89028f83 0xb4c16a89789573))) (q (q (w 0xb541254ab99572 0xb4c1a282469577 0x21b44d18012957b 0x21a44cf80129347) (w 0x1e8640f87a0957f 0x151c2644ac18f36 0x2b1620c85e89587 0x259e41f89670025)) (q (w 0x12a2563c6db09c9 0x11ae21f843d08d6 0x39a564c1c9025d 0xfcc2e74acb8972) (w 0x2b3e1768318959b 0x23ce41788f30025 0x4a568c2cf0111 0x122421f4ad3907e)))) (q (q (q (w 0x884127443f890e 0x2b5e073812c95ab 0xc9256cc0350499 0x1b4c2f24adb875e) (w 0x2b7e0bd808895bb 0xebc570c6c70659 0x22256dc22115b6 0xfd421e4ae38756)) (q (w 0x4d2572c01307e6 0x1712573c1c90a1e 0xc1a574c5ad0be2 0xd441284aeb85ca) (w 0x2bbe443801295db 0x1b0c1bc4af19046 0x2bd6379871695e7 0x1c5257bcacd0025))) (q (q (w 0x4a57cc6ed0c96 0x1b7c27349119222 0xd2c5224afb8832 0x1f7e40a87de95fb) (w 0x93257fc3a10615 0xf141944b01844a 0xb541284b038dba 0x1ace31786b2960b)) (q (w 0x1722583c6610ba5 0xa540444b098cde 0x215642a80129617 0xca2586c2210111) (w 0x15142d14b0f874e 0xed41db80889623 0x2c5641380129627 0x2c52488c8331221)))))) (q (q (q (q (q (w 0x262c42a4b159156 0x4a4c5c50710ab 0xe8c50c48ab9156 0x2c664c98012962f) (w 0x2c760df8b1b90ba 0x4ba58fc0e1061d 0xef41944b2181ba 0xdf40bd8b0a9647)) (q (w 0x2b8a0bbc17706f2 0x1ddc3f6417b8752 0x2534009437d8886 0x2b8e0df812e8eef) (w 0x15bc585c4b309a9 0x24bc0094b2581ba 0x2ca6559891c964f 0x1d6a56ac2c915a9))) (q (q (w 0x4a595c7030e12 0xf040444987930e 0x18941b74b2d877e 0x2cbe13c81628c4b) (w 0x110a598c3b906ed 0x38c1884b338fca 0x2cde20c84ea966b 0x1a9a59cc62f0b91)) (q (w 0x9745984b3b8d02 0x5141dd83789663 0x2cfe5988089167b 0xc425a0c6b90e2d) (w 0x14345714b438746 0x2d1635a85c495c7 0xd9a5a3c6b90e51 0x1afc2624b498df2)))) (q (q (q (w 0x2d360658b4b860a 0x2d3e21680970851 0x2d460c185310b21 0x2d4e30c861f0b81) (w 0x2d5604a809307ad 0xdda5abc3f30ba1 0x18a434c829d052e 0x2d6e376871496b3)) (q (w 0xafc5aec4990d59 0x2d8640f876896bf 0xc0a5b1c5ad0b85 0x10642734b6585ce) (w 0x1f8c2214b6781f6 0x20743e847678ece 0x34c5b4c40b0fc6 0x1bbc26184c10886))) (q (q (w 0x2dae38986b70de2 0xd445b6c05704a1 0x8942f24b6f85be 0xb46168808896e3) (w 0x2225b9c18d07a5 0x12d426c4b7581ee 0x1d9440e879096ef 0x1c523c8c01101ae)) (q (w 0xdfc5574b798c7a 0x11dc3158454955f 0xbec1d383788c57 0x2df6065830896f7) (w 0x1e0a5bbc55d16ed 0x110c03087e3103a 0x8f2030c4930932 0x8ea3f1c2130c02))))) (q (q (q (q (w 0x1c525bfc5f50426 0x2e0e2e18b818d6a 0x2e16015802d0639 0xc625c3c6451455) (w 0x1b4c5624b898426 0x2b1636f8ac49717 0x10ba5c6c0fb0655 0x2e463098b8f892a)) (q (w 0x29620dcc1b914cd 0x1ad42e14a6785ce 0x17325cac7191727 0x12408745cd8cca) (w 0x26ac43a8012972f 0x2e6e10783189733 0x1fa25cec0670505 0x91a3b8c4430ee2))) (q (q (w 0xa841f3411d823a 0x2e7e37e8b988fd3 0x1a625d0c0cb0989 0xcfc1944ba38536) (w 0x1240894ba581f6 0x2ea61fc84c8974f 0xca25d5c19f174d 0xffc2644bad81f6)) (q (w 0x2ec615d83d8975f 0x2ece2e286bb0989 0x4325dac547175d 0x18142e34bb78356) (w 0x14443744bb987fe 0x2ef607d84e69777 0x178c2f487471745 0x2e8e37f86fd0d86)))) (q (q (q (w 0xf4a5dfc5ad0b81 0x1f9c2214bc1833a 0x2f1624a85a29787 0x2eaa5e3c4950861) (w 0x36c1884bc9818a 0x2f360d283d69797 0xa025e7c225064d 0x60c0a5428180ce)) (q (w 0x134c09384d88307 0x3841864bd18d92 0x2f5606f830c97a7 0xc125ebc2af07ad) (w 0x16b42ed4bd98166 0x1e1e3c3807897b7 0x28961608a2500f1 0x2f7616b82cb0111))) (q (q (w 0xc1c5efc6bf0985 0x1c4c1fc8b3897c3 0x2efe1ff8bbe9673 0x28fa5f1c1f515d5) (w 0xc0a5f2c0ef01da 0x1adc2614be785ca 0x2fae2a284c297d3 0x14445f6c0570879)) (q (w 0x2fc6065811297df 0x135a5f9c3950625 0xc425fac30f0d9a 0x2fe626b8bf78d9a) (w 0xcac194829915bd 0x2fee24b842e95bf 0x1c7a5fec2e50639 0x181c1204bff8c5e))))))) (q (q (q (q (q (q (w 0xe1c1884c0183ea 0xa841244c0385f2 0x1fb42214c05840e 0x301e1a283128fdb) (w 0x1bcc604c54d0e2d 0x136c25985149817 0x2f7c1824c0d89b2 0x1ba2607c0d117bf)) (q (w 0xd341894c118da6 0x13a425b85909827 0xce456d4c1589ce 0x1b6434985e295b7) (w 0x1df640d877c982f 0x1ab424a845916d5 0x15c1274b6b8a8a 0xa1c18c4c19844a))) (q (q (w 0x1f5640d87d49837 0x1d9640e87650021 0x307603281bb02c9 0x139260fc6ed0e51) (w 0x308e0748c218afe 0x24f2612cb410609 0x20ec0444c278b96 0x30ae1fc85c89853)) (q (w 0x1c5a616c0e909c9 0x8945624c2f8dda 0x15f422485769863 0x15f65a08a588aef) (w 0x4a619c4950d59 0xcc07d898f931e 0x19dc2298572986b 0x113c2b9445388ee)))) (q (q (q (w 0x19144fe4c37888e 0x15c1264c398c96 0x30e661c871a9877 0x1c5c61ec6b70981) (w 0x30e42e983f9187f 0x12e413284530a6a 0x191438d44538e1e 0x3106018812c9873)) (q (w 0x30dc229874315a5 0x292229c4b90e1e 0x1d042294ad380a2 0x1d1461c89789887) (w 0x114e22985351886 0x222621c0fb0269 0x2b421e1c3c3078a 0x185442543c585ba))) (q (q (w 0x17fc4db4ad19056 0xfd421b4c4591a2 0x17f446f443787e6 0x2272622cc450c2a) (w 0x17aa623c8cf0ace 0x222624c035006e 0x13921d7c3b1075e 0x149c2704c4b8d9a)) (q (w 0x7242bb4c4d8a52 0x8841934c4f837a 0x314e07d813098a3 0xca419380f71619) (w 0x31564cd8012961b 0x2c9a62bcc370025 0x14d46174b27906e 0x14d46178b9898b3))))) (q (q (q (q (w 0x12f42e2445388a6 0x16fc1814c5b8d76 0x3176172871b187e 0x1dd420587cf0fb1) (w 0x25da3ecc01108c6 0xb945264c5f958a 0x209c571882298c3 0x2292571c0330062)) (q (w 0x4a631c94d0ace 0x5ec4b1444f889e 0x2292632cc1f10ea 0x2bb2413c82702f6) (w 0x128c52b4aed85be 0x1114226857294af 0x14ac296837898cf 0x1c3c25c8c568a57))) (q (q (w 0x1d6427e885918d3 0x31b61728b8898d7 0x2bd449488c912ba 0xa0c332886098df) (w 0x2cc0ae8aeb03ea 0xcc41b882b025e 0xb641cc8c6b18d2 0x2bb43878c4f0aee)) (q (w 0x31a2576c4b90eb2 0x11e40354c6b905e 0x2bb46354c7182be 0x2bd44ab4aed8eb2) (w 0x31ce0188c6898d7 0x4a576c75915da 0x81c1254c758062 0x31e6172831918ef)))) (q (q (q (w 0x31ee0bd8af51252 0x295e16c81c114ad 0x31ec63ec0350495 0x31fe33c85ea98f7) (w 0xc643768727040e 0x2bd4494896305ca 0x31ac63784190dbe 0x30aa640c17b1626)) (q (w 0x7d443084c90cca 0x208c41580cb15d6 0xb6463d8c81106e 0xa0c31787129857) (w 0x57426186b718f7 0xdd20aec5350166 0x256a1bac37b0d96 0xdee31785bf0ba6))) (q (q (w 0x320616c8c7d18d1 0x31a443a86ed18f5 0xd741f3874302b2 0xe6452b8c2b1902) (w 0x14d437282ff05b2 0x1c3c25c8c670aee 0x23fa52bc75915da 0x1c4c31785bf0ba6)) (q (w 0x130c26486b707f2 0x23ac43d80cb15d6 0x1541ae83e69857 0x31cc52b4c7b8382) (w 0x14d43ac8aed1856 0x14b40ae815e94af 0x2bb6052846d0ae6 0x313c16b805300ca)))))) (q (q (q (q (q (w 0x1c3c25c85770732 0x11b623684a89857 0x14b42b984770505 0x31ce2bb84a982be) (w 0x10ea3c5c8150f15 0x2cc5d44c8187f2 0x216427e812f0872 0x14d46348033006e)) (q (w 0x1c3c25c8c6708da 0x1c3c25c8c3718ea 0x313c2298a571856 0x11b638784b912ce) (w 0x30dc229882f0025 0x4ba5d4c70f0972 0x11b45d44c2b8072 0x1940ae84a888db))) (q (q (w 0x15dc1cc81c105ae 0x2f92254c70f0972 0x1a743428b110352 0x1c9c01181d10e26) (w 0x2c465f084c90dda 0xb9418c831b12c6 0x20e44a88b130196 0x257c49489591296)) (q (w 0x2ea657a883b1102 0xc6418d80cb1621 0x20dc411887505ca 0x213c422885d10d2) (w 0x2ea40bd83ad004e 0x12e463385350952 0x31ec5764b118e1e 0xbfc0e082d700ca)))) (q (q (q (w 0x12e42bb83990dca 0xc463e4aed8e1e 0xf9c1ae8c691753 0x15dc1cc86e505fe) (w 0x31d6588870f0972 0x2e1462e87d916d5 0x78c257883705ca 0x2f8426184c90046)) (q (w 0x208c41580cb0c22 0x213c422885d10d2 0xa8416980130fb3 0x12e461b842118ea) (w 0x2f825b5c5350e1e 0x32c5f887d9046e 0x31a44118ba91056 0x2dac0c684210a6a))) (q (q (w 0xb2c3ec80889753 0x6d45d482a105a6 0x14d45888aed16d6 0x12e463385770842) (w 0x2da422147d98e1e 0x1c4c2df86330c86 0x132435b84ad0046 0x21ec0658aeb0986)) (q (w 0x23c447b88eb1206 0x108429a846d0fb2 0x11b6229896714ae 0x1941ee80e7026d) (w 0x313c2508053014a 0x3a409840e78a1a 0x1286172831b07ba 0x10d42f347d9926a))))) (q (q (q (q (w 0x5ec2508928886b 0x313c1cc815d0fb2 0x1c3c25c80e70a1a 0x128629a8af505fe) (w 0x1116222844d0af5 0xe64250815d15c5 0x113629a8c0f020a 0x303c2268445104d)) (q (w 0x12e4073853515ea 0x13a2073c2ff0e1e 0x4a222c6df0832 0x11362868437886e) (w 0x128627186c509d1 0x258a226c5a90899 0x14d4271caf5185e 0x97c1ba44e98e8a))) (q (q (w 0x15ee571856702aa 0x13a4226884710a2 0x39c082814d0732 0x2304068830481cf) (w 0x251a226c2e518b2 0x14d43a2844d185e 0x1f660688a4a889b 0x265a073c0e70899)) (q (w 0x1c4c31e882796ae 0x267c1ba86ed04ee 0x22400981451356 0x534423857a84ef) (w 0x15ec3a282768af7 0xf7c1cc81050a6a 0x295c07382cb05ae 0x9de61789d481cf)))) (q (q (q (w 0x39c274457b8e8a 0x23cc22685350af6 0x169c2d4843681cf 0xdc61b8827a886f) (w 0x208c226c0cb1849 0x57a21bc535086e 0x5141ba827501ca 0xe640e1808902f6)) (q (w 0x10da274c2d70596 0x114c4b3846d01ce 0x1c3c41f8c5681cf 0x1b7c2f244378972) (w 0x20743d4446d8cf2 0x1adc59c45a98f0a 0x2240748c408f53 0xeac1d484a90636))) (q (q (w 0xb946278c6707ce 0x12e42bb839902ba 0x19e462449358e1e 0x21d443287270dbe) (w 0x174a52bc3ad1712 0x1b1c2754aed881e 0x14a4293852b1623 0x14a45ce85728a53)) (q (w 0xb94389862f14ae 0x4bc289882b006e 0xe640ae80330062 0x1b943878c4f0aee) (w 0x14d449a83510972 0x11dc5ce493598d2 0xeb42948a578ae6 0x144c49a86ed10ea)))))))) (q (q (q (q (q (q (q (w 0xcc0188037025e 0xe64372815d18d2 0x1c3c25c8c4f0aee 0x10dc0738c69106e) (w 0x149c36d85908a53 0x12ac42c84a109ce 0x217441180cb17d6 0x31a401980370102)) (q (w 0x319c37285290a2e 0x14a6073870f0972 0x219249ac6df0bd9 0x19e442c89351712) (w 0x20ac17284950d56 0x212c41b886915a2 0x31a401a803710ba 0x2ce616982d90542))) (q (q (w 0x2d5e42c857f0941 0x39c21b8b390a51 0xb941a88a548a53 0x1c9c23689569673) (w 0xc644b182070dda 0x319c2548b1318de 0x20ec21b870f0972 0x2bd4294892905ca)) (q (w 0x103c2e6446d8a6a 0x57461b8c7308f2 0x12e462785770732 0x24a462e895b0e1e) (w 0x39c21b852915ea 0x1f3c404415d8a6a 0x12b400885890eea 0x130c0f981e3095e)))) (q (q (q (w 0xfec1be44a997c2 0x30fc3ba86f10dde 0x34c0f180110e2e 0x16a403c437d817e) (w 0x12a41be83028b53 0x1c841bec59d02da 0x257c3ad8495178a 0x1b9459c88c902ba)) (q (w 0xb944a888391296 0x2bd44a789591252 0x1c3c21b85290a6a 0x1ea4264415d81ce) (w 0x220406584c30eeb 0x24a462e895b02ba 0x576294853515ea 0x62c2968a350ae5))) (q (q (w 0x256c2368c6b01f2 0x6d4169892918ba 0x20ec16b82cb0112 0x1c3c25c857718ce) (w 0x1ab4317859d0afe 0x257c3078959092a 0x14a44a7843705b2 0xa8429a80e715ea)) (q (w 0x1c843ad446d82ba 0x11b444080cb0952 0x22424a81670b3a 0xb2c16b895f1192) (w 0x25440ae82d905a6 0x256441d894b1072 0x1b9457a8529129e 0x10dc0738c670a6a))))) (q (q (q (q (w 0x93a0aec70f0972 0x12a6028846d840e 0x174c61b8471081d 0x1c3c25c8c5d11fe) (w 0x14d437687130c5e 0x14a6229890708a6 0xdf624a837d1789 0x1d0c1a889031186)) (q (w 0x23dc478882d07ce 0x1c3c25c8c4f05ca 0x23b447783ad0e42 0x1ea6229853515ea) (w 0x15fc33c86c70e61 0x5142ce86ab06f2 0x2ae4044860f092a 0xeb41c182cf05ba))) (q (q (w 0x240a51ac2a10e12 0x28d4461874306fa 0x319c29487210f52 0x20bc47b88f1105a) (w 0x23b41c182e511ea 0x23bc47e853515ea 0x1c3c25c857708a6 0x32c3ba8bea86fb)) (q (w 0x317447f837d10f6 0x14d40ae88eb11fa 0x13020aec0e708a6 0x1974500437d98b6) (w 0x13044d583ff0ace 0x18bc38986b70dda 0x174c4cb45298a6a 0x1bb4389863d0aef)))) (q (q (q (w 0x4c1f9899f1356 0x14d413b85350a52 0x28ba13bc7450eb2 0x7cc0f184af095a) (w 0x22aa294cbe10986 0x9de13b8535181e 0x9dc617874510e9 0x26044b3815d0a6a)) (q (w 0xeb45cc40e781ce 0x30bc3a2890684ef 0x14d40ae80e711de 0x15c58240e788a6) (w 0xbec2958a5682bb 0x1c3c25c8399074e 0x2f840fa89fc8eeb 0x5140af80b30ba2))) (q (q (w 0xb5c4708089036a 0x1dd416c82d30596 0x11dc2388c670a6a 0xbec295857308f2) (w 0x1c3c25c8399074e 0x1dd60658be088f3 0x11e443482d91739 0xe9c295857308ee)) (q (w 0xe6425c870f05f6 0x17ae34985ea88f3 0x4c3d4caf51075 0x30dc073853508f2) (w 0x11e621b870f0972 0x1d6a455c6330a51 0xbec1d3832f0dba 0x31a43d480350066)))))) (q (q (q (q (q (w 0x39c29a86e50e1e 0x10de23c869b086e 0xdda23cc6ed0e31 0x1ea617d870b04be) (w 0x9ea51ac6e116e1 0xebc03282830c56 0x156c4a9883b129a 0x14d457a83a70732)) (q (w 0x295e3d485669077 0x295a55cc99f12be 0x26aa52bc881110e 0x9ec317862b08f2) (w 0x209a315c5350506 0x311c13c882783ea 0x5343d483750ace 0x190c294415782ae))) (q (q (w 0x2324631861708f2 0x252c41c895112c6 0x18ac0ab82798a6a 0x2ae452b80cb17c2) (w 0x55e2ad814d0a6a 0x32c23c86431155 0x273c4ea888b11aa 0x11f623e884d1306)) (q (w 0xcec23e8af502ad 0xf9c3a287590672 0xe640e185351076 0x11f64a98c2882af) (w 0x159e1d383b115ea 0x3dc0c581550261 0xcc01a832482ab 0x62e23e808905f6)))) (q (q (q (w 0x13a444080cb04f1 0x16940c5808102aa 0x12e417f87450b4e 0xb5c2b38ab9029a) (w 0x55c16c82d30596 0xf8c1cc85350386 0x3ec250415582ae 0x55429a857a82af)) (q (w 0x62e29a8af482ab 0x39c21b896702aa 0xcc0188ad681cf 0x9e60688c2482ab) (w 0xf8e29a8c0f1629 0x10de37180fd0651 0x114c47980e707c5 0x1f2440a87ac81cf))) (q (q (w 0xe341b8816287c7 0x207c409437180ca 0x114e221868d0fca 0x4fc008876d0f45) (w 0x74c056816f01a6 0xd9c1b48a4b0606 0x13a637982e50636 0x13a22b3c54515e9)) (q (w 0xdd2274caf50a7a 0x196422a8147165e 0x28fa2bdc38d0cd6 0x4fc1b645a5817e) (w 0xb6c16680888b4f 0x18ae0728164859b 0xc0c0eb861b145d 0x1bcc17386c10e2a))))) (q (q (q (q (w 0xc1406980bf0976 0x19662a7853d05ce 0x30ba335c6bd0b85 0x15145f0476d8cb2) (w 0xdc61b8817a8f47 0x1940b1844f0295 0xdc41cc807d0f5b 0x60414a83ca8f93)) (q (w 0x295213fc16304fe 0x151457a892905ca 0xa5413d483b86a2 0xa560b181810796) (w 0x16aa1e5c2990491 0x94402b8125094e 0x2240c4818102c2 0x1d6414a80670796))) (q (q (w 0x2c4c1a8883b1632 0x4961cc83710f92 0x25620c0c54509c5 0x216c4c8893b09d2) (w 0xdc40a68181052b 0x39c4b387c91626 0x207c40085868303 0x19f41e5c4430fca)) (q (w 0xc6c632872702e6 0x257c23c853d0a9e 0x254417286ed0eb2 0x28ac49489631296) (w 0x1f2458983710c5e 0x29e40b044a78b26 0x10d42d544e38166 0xf74576850d154a)))) (q (q (q (w 0xf764a681f512b6 0x1da440f879b01e5 0x34c05f84358022 0x5cc33c83dd15d6) (w 0x82c074895d0afe 0x2e246328727040e 0xb9437683190636 0x258c4a588391192)) (q (w 0x19c08284b91252 0x2c4c09284a704fe 0x4961cc83710f92 0x1bcc13fc4e31495) (w 0x39c0c0812505ce 0x9f2092c9670732 0x5840a2808904ba 0x209c3d181818166))) (q (q (w 0x151423c862f14c2 0x4c4c989ab119e 0x4941f3835101ce 0x1c4a1b8c9670732) (w 0x15fc39843dd8a8a 0x11445668674894f 0x138e009870f088e 0x24bc2a28c5d0aed)) (q (w 0x138c00983f31326 0xdc64b383710e86 0xdc42a28af50eed 0xa561b8814d052a) (w 0x2a5a1b8c0b315d5 0x1a9c356867d057a 0x4c5ad89aa89c7 0x60457545778c5e))))))) (q (q (q (q (q (q (w 0x24bc4678a61104e 0x258a0c0c5770026 0x1b022bbc9a909d2 0x13a425d85ab87e2) (w 0x1bb43bb8af51496 0xb940a68b850aee 0x251c3b689288aef 0x15dc41a8933125a)) (q (w 0xd4414a87450302 0xe64073812507ce 0x1eb41d7412592ce 0xcec1f383a70762) (w 0x259c1cc80e7024a 0x6061ff842c824b 0x49214ac54f0885 0x1bb41ee4125930e))) (q (q (w 0x18bc2bd89931356 0x9f431783dc8aef 0x514044825d0d6e 0x5940b084c300ca) (w 0x221c07285450196 0x12e417f80131326 0x194315457b8732 0x24ec2b389288c57)) (q (w 0x26444e386588f5b 0xb945c2856715ea 0xfe41bd83dc8cb3 0x1e8c5f584c90d6e) (w 0x22044ac80cb0a8a 0x15ec3d6865906f7 0x15ee092896701ce 0x97413e85cf0ce9)))) (q (q (q (w 0x58403281450112 0x111c22880e502ca 0xe64387801307e6 0x12e40738967024a) (w 0x15ec4b3875905fe 0x13a406588848cb3 0x1da400844e99496 0x2e1427487768ed3)) (q (w 0x19641728125029a 0x1db43a2894689d3 0x20d4499892d1252 0x259c2bd865909d2) (w 0x15dc41344e9930e 0x1b944c98b2b0f46 0x89c4cd45778e12 0x1c9c33c8681053e))) (q (q (w 0x26ac2bb8759133e 0x224375870906e6 0x5840328145167e 0x39406588cf02ca) (w 0xbec1f388870672 0x12e417f83a70026 0x4944b3839901ce 0x32c44740e589d2)) (q (w 0xdec57a8a4b0a8a 0xeba14fc0e5024a 0x292a1b9c3990c56 0x258c44d837b8196) (w 0x15ee25786c08aef 0x78c0fa80110b6a 0x20343b5830703e6 0xf4011823c8c57))))) (q (q (q (q (w 0xba45d08011043e 0x1eec31586bf05d6 0xa52315c0cb0ed6 0x118c29442958a7a) (w 0x1f9c14a84c90e26 0x1a14340862b1036 0x1c9c06586ed0cfa 0x22044af88c90c22)) (q (w 0x1bb44a5883912a2 0x292c0658aee852b 0x1d6418a8577052a 0xf9c19c829f0e8a) (w 0x39c09280e506e6 0x259c1cc82ff0972 0x1c2439840e589d2 0x261c07241258dba))) (q (q (w 0x445b0879a81cb 0xa7e3c58078852b 0x22d21b9c6190e49 0x10645f644e98eb2) (w 0x3960728b148a53 0x39413cc55304f1 0x15de5f4871681cb 0x1772315c9970025)) (q (w 0x1cc634086598b5a 0x10723b5c48b16a1 0xfd420d441d87ea 0x107e1fa841e8837) (w 0x104234cc48d0d31 0x122c2c8441187e6 0x8a601a82288917 0x8aa2c8c48d0d2d)))) (q (q (q (w 0xcc07f422b806a 0x40e019810281ff 0x1292080c0330201 0xc402c4487890e) (w 0x16e018805a80b3 0x492207c3f3081d 0xac0794125877a 0x3d601580f481e7)) (q (w 0x105224dc47f0935 0xbc20b4415805e 0x12e014804a882f 0x13a026c0290099) (w 0xfac204404f8052 0x129624185868813 0x1a422c3c4830b11 0x12143464589890a))) (q (q (w 0x102e1f5840a8d1b 0x1a3a24ec47f0939 0xfc42da468f890a 0x12c61f784b08b6b) (w 0x86a10ec02d0439 0xb410f421b805a 0x1a4602b8a9a843f 0xc6a34bc35515cd)) (q (w 0xbec598476d85da 0x1e2e2f88b628eef 0x5da3d1c02914c9 0x12345ac4087810e) (w 0x114e242845282ef 0x182246c2fb167d 0xac5f2406188fe 0x1f2619f8b0c8f5b)))))) (q (q (q (q (q (w 0x1cb431486af0d31 0x1cb63b780108c53 0x1e2008c7730021 0x1e1403c476f8f12) (w 0x1e63c680788ee7 0x12c2221c7eb0885 0x1fdc25847858ff2 0x1e2640585b48963)) (q (w 0x1dca2dac80d0b69 0x207c3c94773903a 0x1e4e40f87d28f1b 0x203a3e9c81f0ff9) (w 0x207c3b447e5903e 0x1f9e40f8b328ed3 0x1f723c4c81f0f11 0x206c3ca47dd9036))) (q (q (w 0x1e7640d879c8f2b 0x1eea3d9c81b0f65 0x206c25847bb9036 0x16d640d85b48963) (w 0x1dfa396c8150e59 0x201c3eb477f900e 0x4640380108faf 0x110a03cc80700f1)) (q (w 0x1f3c3c04443900e 0x1e663e787988f03 0x1eba3d3c7cf0f4d 0x1f3c3db47af8f9e) (w 0x1efe3e787be8f6f 0x4a3e6c7cf0f99 0x111c00943f387e6 0xfde1fb8012888f)))) (q (q (q (w 0x4a228c4510025 0xfd400943e987d2 0x1f3e421801287eb 0x4a3f5c9850025) (w 0x211c22a4013934e 0x10561f6841488ab 0x105220bc3ed082d 0x120420b44158902)) (q (w 0x1fde4288986882f 0x106a20ec4890839 0x122420f441b8912 0x122614e8628883f) (w 0xfd21f4c84507d1 0x9c3e743f5806e 0x1f3e42787ea8c53 0x18aa22ac85108a9))) (q (q (w 0x219462a462b90c2 0x1fe642c898e8fd7 0x21a009c8710025 0xe3424640878102) (w 0x1ff63708a6c891b 0x1ec45e186490405 0x222403c765147a 0xfcc26c480b8fee)) (q (w 0xc62407c6cd101b 0xb9418d481585ca 0x207636684d89037 0x5ec044814506e9) (w 0x209e2d886c0903f 0x1fb43b887851452 0x1b1c579483b8b02 0x211e2d786c09087))))) (q (q (q (q (w 0xe0416582d7103d 0xef43848376909b 0xbac51e485185f6 0x128c052488785d2) (w 0x1c3429940a580a6 0xca4370822a8947 0xf9a445c2fb064a 0x222a447c2d306a2)) (q (w 0xf9c1658bdd01ee 0xe9c1c0833b111e 0x222e3e78a3e8597 0x1e3c404489b87d2) (w 0x5b428c84a50132 0x307c1e983d10e2e 0xe3453048ab8dda 0x4bc1228130919f))) (q (q (w 0x916103831d01d2 0x23561568633152d 0x236a497c6c909a9 0x2e6a46dc9f10c16) (w 0x7c4120494785da 0x254615783d0929b 0x82c18c495390f6 0x172c239840e9307)) (q (w 0x254444e49858b9e 0x1b544f34987913e 0xbbc4c1498f8da6 0x265e15a86ac9327) (w 0x105a4cdc3f709c9 0x8f2240c48114ba 0x8fa0f0c20b03c2 0xa8e3d6820f0546)))) (q (q (q (w 0x1eb24cfc2b10d59 0x1d244b949a78416 0x6ac1e749ab8e96 0x269e10789a6879f) (w 0x2e424e7cc7f0e4d 0x269c18c49d58092 0x295e5e08b1494ab 0x29861768a550ed9)) (q (w 0xf3a532c1ab1761 0x2b040794a79855e 0x219254dc0ad027e 0x19e42f24aa58bd2) (w 0x23ca560c7271573 0x25444744acd92a2 0x443e2825895af 0x277a576c62315cf))) (q (q (w 0x6024ecc9d914ca 0xdc1fb41818c1a 0x2a5a577c4a109ca 0x10042164af38926) (w 0x184c0d38a610902 0xaec4d983d70092 0x278c4f989f51716 0x2e145c48991138e)) (q (w 0x83c103876d01de 0x44a582c2ed0632 0x27344ce89a70192 0xf5c15c82bb0466) (w 0xc644ec8b050356 0xbb43a387490eda 0xf5c15d8abe93b3 0x2aac4ec8af0960b))))))))) (q (q (q (q (q (q (q (q (w 0x1e440b868c93b3 0x1c9c1b7828d0c46 0x19045dc4b0d8df2 0x27664ec80129627) (w 0xb9458cc0cb0609 0x4fc3e182589657 0x1f0e4ec89a284b3 0x259a4ecc0b30625)) (q (w 0x1ccc4be4b2f8e96 0x12bc2614b318e96 0x2ce636185e49667 0x2c625780ed0161) (w 0x2cba59fc03d0479 0x10c3d647c38f86 0x17b25a8c113021a 0x44a5acc6df0832))) (q (q (w 0x2a5a5b0c0430352 0x268a5b4c5810b0a 0xffc5d947c38f86 0x16b42ef4b6b8c1a) (w 0x2e2e10985f516e3 0x1c9a3e1c7c30025 0x13ec3744b918d02 0x2ea61fb86ce9737)) (q (w 0x2e8e17b86d71746 0x2e8c26e871d0d9d 0x19f43f344dd8dd2 0x78c0f985a48e3b) (w 0x150c3f645a5835a 0x17125dcc5371747 0x19042e34be587fe 0x2fc0698a2e97db)))) (q (q (q (w 0x178c14d82289853 0x30de20c8ac50453 0x178c2f4829b0d31 0xf5c0d58b1a8537) (w 0x1be43934c418e92 0x3102624c681188f 0xa641154c418576 0x31066208af0989f)) (q (w 0xbdc41f896d09b9 0x13763a586d7066e 0x25b606285470985 0x13763a584dd12e1) (w 0x2bfc47782b10d55 0x1b5c5cd8969092a 0x17ec17b83371356 0x2cc43a589770d02))) (q (q (w 0x3f424584e09357 0xca4627832a81fb 0x13744d589709663 0x1f0c620892b1542) (w 0x29944ac44dd8e96 0x1d1c26e8abe8f87 0x6ac0ce88b489bb 0x2a86074810e9357)) (q (w 0x1fd2620c1f10b85 0x1d9c3f747f59452 0x7d41834c55893a 0x32c52587c298af) (w 0x2acc47747c38e92 0x25d262ec74b14ce 0x1d2c0658c5d18ae 0x3f42734c5785ce))))) (q (q (q (q (w 0x1f0c62b894881fb 0x292c4af47c38e96 0x1d1e06587470f86 0x1f0e0158029021d) (w 0x2afa62bcab311e5 0x1d1c26e4c5d8cd2 0x1c7a26ec85515e2 0xc2a32dc6ff0cb6)) (q (w 0x318e1cb87478662 0x319e33e86310d51 0x31a625685370985 0x31ae31885af0b85) (w 0x268a637c6810e49 0x2cc18744dd89ba 0x137626e801298e7 0x2ac263ac63f1785))) (q (q (w 0x150c20544dd89ba 0x31ee25784c3098a 0x171c63ec4050fcd 0x16f42624c7f98d6) (w 0x7dc3b484af0d82 0x31f45d94c8383ca 0x1da263ecc8318d6 0xbcc17a84c5080e)) (q (w 0x1c9a63ecc7d0d7e 0x321e37c8c858d0a 0x1ab435484930e39 0x16c462d86c08e3b) (w 0x16143944c8983ca 0x3d2646c6f91917 0x1e4c63e879f18f6 0x2d8401e8787053e)))) (q (q (q (w 0x31ee086811318d2 0x16aa644c2f31911 0x120c39245ab87de 0x16cc3f34c8f890a) (w 0x324e0b687289923 0x130c26284610815 0x1e1c3e88769095e 0x5cc3944c958ee6)) (q (w 0xa5407a4c978df2 0xdb264cc4af052b 0x149264dc2f303a6 0x149625685370b02) (w 0x31f264ec37b1221 0x16b45864c7d98d2 0x12bc0568c950d82 0x1e7c07a800b05ea))) (q (q (w 0x1a6c01e82a9053e 0x1d845d3811307ae 0x1c842c981ab176e 0x327e1e686f9191e) (w 0x328625685190985 0x432651c8050949 0xf5a652c19502e6 0x32a615c8ca7834e)) (q (w 0x1be46498c970219 0x32b609f8b0c9957 0x32be49587511275 0xfec20b8c910d81) (w 0x1254218842f095e 0x32543b487dd0092 0x16ac3e187870ede 0x1c7a648c61118d2)))))) (q (q (q (q (q (w 0x1d3c5054cb18cde 0x1cd44bc4cb38e72 0xf42659ccb312fa 0x3d40874cb58552) (w 0x1e7c2058003007a 0x1f0c3b9829f0fa2 0x32e60ca83d2996f 0xda265dc0cb1221)) (q (w 0x32fe0058cbd827e 0xfac27183730fcd 0x13142a1859b0b2e 0xdce6348c8f0986) (w 0x32f2271c6df186d 0x67c1b986bf095e 0x321c3c387a10c22 0x1f0c65586f9191e))) (q (q (w 0x298463d437398d2 0x2e9c3e186110df2 0x131261bc113007a 0x30da63dc3ef07d6) (w 0x32ac37c8c8f06e6 0x1d1a1b9cc8718f6 0x3284252474785ee 0x330637c8729186f)) (q (w 0xa7c4028cc39956 0x1be464787c3190e 0xbdc6314cc59956 0xbcc17a876898c7) (w 0xdce1b98cc4998f 0x165c3f3861f0e49 0x323c26186c10a86 0x2502662cc6918f6)))) (q (q (q (w 0x2c32664ca610e8e 0x2c3637c8c8f1712 0x33263a783971991 0x94c0ec82c70475) (w 0x81c1068c5e9997 0x83664d8ccb03be 0x77c559825311dd 0x834305823512ea)) (q (w 0x326c664896912e2 0x2e5c087803d0ed2 0x12bc09f8b0d01ea 0x31a463d8cc50d76) (w 0x1e843b987c7033e 0x1f0c14f879f0f0e 0x83665586f9191e 0x150c2008407196d))) (q (q (w 0xbd426184c50ed2 0x83435f82ed05e6 0x1f0c37c8c8f0f0e 0xd9a106cc7b1956) (w 0x165c14684c30d7e 0x1be410687290e4e 0x10142d787e6841b 0x12bc64a84c50d82)) (q (w 0x3d43c38c7b0016 0x323c14f879f18d2 0x1be46478787198e 0x11642d1423598f6) (w 0x1f9c09f85431586 0x2b407a879b0f42 0x2e8a3e3cc6918f6 0xbd42618b0d9452))))) (q (q (q (q (w 0x1f1c1b786bf05e6 0x8d4393828d0d12 0x434089803d14c2 0x323c634820d174e) (w 0x31ec65587c30df2 0x1d443a789f4841b 0x25cc3a68978846b 0xdcc1068979846a)) (q (w 0x16fc3c487b8841b 0x3b426286c1043e 0x33021b9c1d1095e 0x119432947899002) (w 0x1da401181ef0992 0xdcc3c487e51906 0x7be0e88c7b0df2 0x87c01187690f71))) (q (q (w 0x1afc17682f5098a 0x186434081d103de 0x1ab411f86ab0482 0x31ec65587c30c22) (w 0x2640878b6100e2 0x25e402181130136 0x328a0f7c20d16c2 0x321c3b0829f0b26)) (q (w 0x323c39086e50d36 0xf4530420d8df2 0x323c0d58c9f0226 0x31ec65587c30df2) (w 0xa7c65143739952 0x155a3f2cca10ca7 0x13124bcc7710ffe 0x32b2230c4c308c2)))) (q (q (q (w 0x1f9c23086bf095e 0x1a2425288010f42 0x8341b987e50d16 0x1c9c6548bc11942) (w 0x31ec0f783cd0e52 0x1be464787c31956 0xbd464841ef8dca 0x1672106c00b0006)) (q (w 0x2b0a1b9c4930a86 0x95c2d38bc90816 0x1f0c6348c7b0ed2 0x67c65e45a78f42) (w 0x1f9c2d3803d0226 0x1e84634858706e6 0x1f0c63d861118fa 0x1a9c30e836a8b4f))) (q (q (w 0x44c10f859b0cf6 0x4fc3f3803d047a 0x25b423087690046 0xbb417984c3098a) (w 0x31f410685a70d7e 0x1f443088c6918f6 0x1e8403c87bd0ee6 0x1f0c14f88050f0e)) (q (w 0x1bec23087e6841b 0x31ec3c3820d0d6e 0x25aa106c7c318d2 0x8ea2d3c9d30e72) (w 0x1a0c14785b50b7a 0x16e420545b58556 0x16d435586a9092a 0xaac3b38bc30fa2))))))) (q (q (q (q (q (q (w 0x187c30d86a88b6b 0xbd436085b58b6a 0x1a26155800b0006 0x75e10481d70475) (w 0x25ae01e80230481 0x75e15581d70b69 0x1aa424a86310815 0x2f0c3e8867f0d56)) (q (w 0x1b041798a3d0eca 0x1184344896b03ae 0x1f0c6348c7b098a 0x4fc64d41d78556) (w 0x1240f2840b1586 0x28a4104823f0476 0x16d63d38c6918f6 0x43c11f820f01e9))) (q (q (w 0x1d9c3e885b48d13 0x16d66348c7b0fda 0x1c7c1cb83a111dd 0x19fc354862f0c6a) (w 0xdcc01e85b4972f 0x75c25785870d12 0xaac30887c318d2 0x4320ebc8010f36)) (q (w 0x1ab42cd83650f8e 0xa3c18c823b0b7e 0x25ac20584c3051a 0x1f4426286110556) (w 0x31a463d84610ece 0x2b414583648b6b 0x166c2df810d0476 0x102c2da86ab0d52)))) (q (q (q (w 0xaac262896b0986 0x11843b387d10c22 0x1aaa145cc6918f6 0x12424a823f051e) (w 0x8240ef46898556 0x1aa451485bf04aa 0x1f4420585b50516 0x11844b587ed0ece)) (q (w 0x1ae435a86b7098a 0x1f0c6348c7b03ae 0x75e30886890556 0x150c35684630991) (w 0x2e5c0eb87e70926 0x32cc308820d0556 0x31a463d8b9f0b4e 0x12742c385a083af))) (q (q (w 0x3d2106cc6908c2 0x83435f84af14aa 0xa7c3f788050f3e 0x8360d58c7b0ee6) (w 0x95623f84830b41 0x2edc3e18a650419 0x954089803d174e 0xaa41eb420d8356)) (q (w 0x75c0d5820d0517 0xbcc413840a83af 0x1fb43b38a290fa2 0x169e31286c0841b) (w 0xdac11b86230d51 0x1f442058c6b0c62 0x8342d382f30eca 0xda22dacc7b098a))))) (q (q (q (q (w 0xd922dac5b50d7e 0x170c352823b03b2 0x28a43e8840b03ca 0x1bec26287ed0ece) (w 0x16d435c86b50d6e 0x16d663d8cb30c22 0xbcc37d825706dd 0x1fcc3f88a3d0fce)) (q (w 0x16d41eb82bb093a 0xf42d0859f0a86 0x44c0b980eb02de 0x1dc0cb8ba7021a) (w 0x31a463d87c303ae 0xe841d1889e80ef 0x95e15d83d083af 0x1aaa2dac1951761))) (q (q (w 0x27d2312c47f090a 0x27e2344c7370e6a 0x1a263448a0b0e9a 0x27e2352caa912f9) (w 0x1a923e3c7390ea2 0x1dc34487c704ae 0x1a940d3811280ef 0x1dc0218b610f8e)) (q (w 0x1de64e84dd03de 0xc4418982f706bd 0x2c541afc3a303df 0x31405983cd0dca) (w 0xbdc198830c8d13 0x1fbe39c8b988d4b 0x229a3f8c6e503de 0x1fc2413c3970746)))) (q (q (q (w 0x31434488270166 0xac01481108d13 0x16ac176892c8fe3 0xbcc2928cbe92d7) (w 0x5843d087690272 0x298441a88a30f0e 0x25ac6438c8f191a 0x149637c88270d4a)) (q (w 0x7442c0867d1619 0x8fc2d086ab0b46 0x6a415e84990482 0x25ac292806d0086) (w 0x1a6c30887610d4a 0x323c39085930dca 0x2502292c8270df2 0x1d3c352899d14c2))) (q (q (w 0x2956024823c92fb 0x2cc372897d03dd 0x209c37c8c8f0192 0x188c1b7497d818a) (w 0x204c39381390d1a 0x22ec3b4821302c2 0xbdc3a785ab1282 0x74418881ef05c6)) (q (w 0xdbe37c8241047e 0x114a532c82703dd 0x2e2409c87270b4e 0x26744a0816105da) (w 0x29943a786a51176 0x168c2c084bb0a86 0x1be4059809d0b42 0x27a22d3c071104e)))))) (q (q (q (q (q (w 0xbb418c8207158a 0x1a944dc8a031282 0x18542ff8a650e9e 0x10c0d485a706de) (w 0x14944be806d00e2 0x1b943448a49104e 0x32405c80c50166 0x22d439b88c080db)) (q (w 0xd7e37287c706be 0x2cc37283cd03dd 0x26445308cae86df 0xdbc53287510d4a) (w 0x1be464780b30dca 0x75c4a888268a4b 0x1aa455c89f28b4f 0x1c7c657862f1712))) (q (q (w 0x1b1c36582f70ea2 0x81c18881ef05c6 0x149402182bd047e 0x2cc372861106de) (w 0xdbc11a81ee86df 0x324036835f0b4e 0x327403b80b3018a 0x2f0a036c4dd0dca)) (q (w 0x1da451e87870cfe 0x8ec00c823e80ef 0xd7e2308978846b 0x1e1a1b7c1a507a5) (w 0x1186356871d0932 0x2bc226ec1a30b45 0x7942e1406d80da 0x169e4438bc28a4b)))) (q (q (q (w 0x2472036c06d1555 0x2afa33fc9210cc2 0x66c08946898cc2 0x1a24315419b8086) (w 0x1f1e2bf87288e3b 0x1b6009806d10a9 0x28a425780b90989 0x18fc31885bf0fda)) (q (w 0x25e64098588904f 0x3ae05c80eb0219 0x31fc4bec63f0fcd 0x87c11f4a6198d6) (w 0x2aa6157890494cb 0x2c3612081d1047d 0x2e5e01e81f70481 0xc6a5d1c1a70edd))) (q (q (w 0x176a4d3c319134e 0x1b7c59b4bb78cf6 0x317e55988c2966f 0x2a5a036c06d1561) (w 0x31f64e4899510be 0x23dc41688f1152d 0x1f0c63d8a9698ff 0x1dbc3d982049907)) (q (w 0x8fc120802d03a2 0x189464180c90216 0x191432186330a7a 0x69c65a87150e2e) (w 0x1bcc5bc85b507ae 0x42e17f88550576 0x1a9a102c5b10a49 0x20d2292c47f090a))))) (q (q (q (q (w 0xb8c18845b5970a 0xfbc1f584c08c4b 0x323c3a289d28f67 0x260c5934c91938e) (w 0x167264ac7ed1452 0x1c4a64dc47f0906 0x328e2a78c9f8c86 0x28043c4ccab0f11)) (q (w 0x27244f887e70e8a 0x227a656cc7b12ea 0x32b2657c3950726 0x16d464a4cad8b96) (w 0x1d1c312896b1922 0x2e40648967195e 0x151429e8cad0166 0x18bc32286330aa6))) (q (q (w 0x328c5bc87150e2e 0x10dc5ee4c918de6 0x19f43934c9587ce 0x65c07781109947) (w 0x32be1988bf2995b 0x1b40858c9110a9 0x32463a08abe8217 0x23f2659cb1b1732)) (q (w 0x240a65bc8b5073e 0x32ca65ec8bb073e 0x32fe37986190e4e 0x2734393874113a5) (w 0x2a5a660c485138e 0x2a5a662c85b1322 0x2a5a663c867133a 0xf2a664c8731352)))) (q (q (q (w 0x332439488ab1082 0x32a46628cc70e82 0x14f465f8cb91982 0x1c5438b854508ca) (w 0x1ca21e5c6f3196a 0x1f9c4008cab094a 0x32ae1e589669953 0x1d0c4008cc313f1)) (q (w 0x31ec4e389f50fce 0x282c3f38788997f 0x32fc3ac8745139a 0x1c9c5cc478998f6) (w 0x2c6a65fcabf0e86 0x110c4084cc18eb2 0x1f2c16346518ca2 0x1d143938a0a858f))) (q (q (w 0x1c9c4fc47cb93ea 0x18643e587590e86 0x322451447cb8de6 0x26744e688118fda) (w 0x26444084c8990ce 0x32243ac885b138e 0x1d644c886509023 0x204465f8abf090a)) (q (w 0x1e263c480b90192 0x4e4179825306d9 0x2e406481611452 0x282c09ccca90166) (w 0x22ec4fa87ed0e8a 0xdb6433899d139a 0x22d44fc81390fd9 0x1d0c42d89c71322)))))))) (q (q (q (q (q (q (q (w 0x4e63c4836d0eb2 0x4e41ca84e91175 0x1514232853d0f96 0x32ac51587170aa6) (w 0xbb45c441398de6 0x42c09c885486db 0x327442a410b80da 0x7dc5d9410b8216)) (q (w 0x42c5784139880e 0x3bc086410b9556 0x321454b44e99926 0x1f2e20984ea8f13) (w 0x2a5a408c7cf1905 0x28f24fac8251152 0x31f24fccbc30b62 0x3bc18d4a0b8b96))) (q (q (w 0x1702642c2ed18fb 0x5a41b44c898b5e 0x29a63798a6882d3 0x327614782890475) (w 0xf4a2bdc2f50af5 0x5cc2cf416982d2 0x16bc6204ca982d6 0x32fe25784c49957)) (q (w 0x1c5a661c7411635 0xf2c4ba4cc58a8a 0x182c3088a2b145a 0x254a1e5c06d0216) (w 0x224444a888314a2 0x42c308860b0796 0x236c51687148797 0x2afc37987590ace)))) (q (q (q (w 0x151461748db8c22 0x42c46d83ca92a7 0x30ba036c85500da 0x1b4555410b8aa6) (w 0xf2e31e83dc80db 0x29c230fc61f0d81 0xbdc18748db8576 0x2e6e36a8b9a94e3)) (q (w 0x1fb2664c53d0e2d 0xda430e813f0f4e 0x1aec26047a786ce 0xffc3068ccb8b82) (w 0x1b4c11485e8999b 0x333e3258c408453 0xffc668c6b50b81 0x29aa669c63d0796))) (q (q (w 0x37c6014cd58b16 0x10243c9877a99af 0xbbc178876899b3 0x7c41588b7e99b7) (w 0xbdc19a832a96ff 0x32ae31c8caa99bb 0xc9c194822716e9 0x1c9a5bac33b075e)) (q (w 0x30c1824cdf8d72 0xf4060811299c3 0x339620884d299c7 0x176c1088a5d0829) (w 0x7d42e24a5d8bba 0x10543ee8bc299cf 0x339c35e830699d3 0xbec5874ce783ea))))) (q (q (q (q (w 0xbe41c3830a961f 0x33b637c896099d7 0xc1a168c2e105a1 0xa4c13042e183fe) (w 0x1b542788a6a99df 0x33ce0cc83d299e3 0x135a67ac3f30ba1 0x1b3426a4cf78a0e)) (q (w 0x33ee1f98bf499f3 0x1042546ca8d0b95 0x43267ec4d508e2 0x12cc3674cff833e) (w 0x340e50b87ac9a03 0x1aaa673c0cb19cd 0x30a2682c4950c26 0x2eaa614c5370a86))) (q (q (w 0x12645794d078186 0x342637b872495e7 0xc32685c55d09a9 0xff42144d0d81b6) (w 0x344637b8a969a1f 0x2e4439586f516d1 0x12cc2694d138d02 0x345e20188869a2b)) (q (w 0xf5a63ac63118e9 0x1bd46884d19855a 0x1b340c484369a23 0x346e25084e7182a) (w 0x1aaa68ec18701fd 0x34742704d1f8b32 0x12542d04d1d89ce 0x348e1c987469a43)))) (q (q (q (w 0x10e4692c3f90b81 0x2fd606f8bf49a4f 0x2eea38cc6b50e31 0x37c67d4d29869e) (w 0x1cc62f7873099f7 0x34ae2f7868117b5 0x296a696c4f10dd1 0x17e459d4a5b833e)) (q (w 0x19f454b4d2f892a 0x14143744d318d0a 0x34d637787149a67 0x34de15688d5152e) (w 0x1da269ac6331a69 0x1e1c0f981e305d6 0x181c0fa823a9a73 0x34f60fa85c69a77))) (q (q (w 0x2f0a673c3ff19cd 0x1c642e04d3f8c6e 0x18f40fa8b628e33 0x3506335830296c7) (w 0x1da444380b70609 0x221a6a1c7870ede 0x35161848303018e 0x4b26a3c53509a9)) (q (w 0x6b41ec4d49831a 0x6b454b4d4b8572 0xffc5a28cc49a9b 0x307a5a2c60d03ea) (w 0x8bc1814d4f8b2e 0x14e45e14d518632 0x354e38b871508ca 0x14e46aac6f10e2d)))))) (q (q (q (q (q (w 0x17a410388149aaf 0xb946a883d09ab3 0x356e05c810e9aa3 0x357605c80c90ed1) (w 0x1b4c2f44d5f821e 0x358e05986249ac3 0x3472549c0e11525 0x359625984f10daa)) (q (w 0x288a6b3c5450b3d 0x8c40874a238692 0x83c1058a3e8463 0xafc32188d49ad3) (w 0x35ae0f5830291ab 0x1ba2696c6d51a59 0x192c4ad4d6d89ee 0x18ec38a4d6f91da))) (q (q (w 0x24c2d04d718dde 0x25c3564093812e 0x50c0a84097812a 0x54663881608287) (w 0x31c60e081b50111 0x35ce2b886670e3d 0x17126bac1eb1479 0xc126bbc3030d7a)) (q (w 0x221c3b48d798176 0x29326bdc1eb03fe 0xa1c2ee4d7d8d7a 0x5e40994d7f8512) (w 0xcfc5804179826e 0x303e2a38c0e9603 0x10226c0cb410605 0x2dd23e8c7650fa2)))) (q (q (q (w 0x1ae438a4b758dc2 0x7ec3258d838606 0x15042aa8d3e9b0b 0xba45a08a3d0e2a) (w 0xc0c05d80cd0d72 0x15046aa40bb8612 0x15340618c248a83 0x1b8c2798a8e9a7f)) (q (w 0x3dc1964d5581f6 0xb7416783af0112 0x1b2426c42cf86a2 0x27e62d789f8865b) (w 0x167a6c3c4950b39 0x131229dc53b0b02 0x36262df8827095a 0x362e26286bb0b81))) (q (q (w 0x1c526c6c1fb1a81 0xc1a6c7c6ef0c6e 0x36460fa82eb016e 0x1c4a6c9c39f14c5) (w 0x8c418e4d9597d2 0x115417e8ba88463 0x138427c80fe85fb 0x1fe42c586db09d6)) (q (w 0x3fe22a83f707ea 0x12ac35b87c70a65 0xc9657083248a67 0x2a363698a8d0535) (w 0x3022536c3f514d9 0x28c1264ae18dda 0x183467340a38492 0x31c01f811299cf))))) (q (q (q (q (w 0x4060bf81009b2f 0xd9c0e98285147d 0xad443d417f835a 0xc8617683209b33) (w 0xc4a6cdc39f11e5 0x1d5455f4d9d873e 0x17bc2e14d9f92ce 0x322c3c34da18b5a)) (q (w 0xc401a824e9b47 0x134e1f984d29b4b 0x24026d3c7cd0fd9 0x23ea4bbc977056a) (w 0xde26d4c971056a 0x36ae38182f90716 0x309e317863d184d 0xc326d6c73d1635))) (q (q (w 0x1cfc5cc4daf8712 0x36ce3768b909b63 0xca26dac68b0e4d 0xd41954db78202) (w 0x33f426b4db98066 0x349669284d699fb 0x36ee32081fb1b41 0x13aa6dec6ed0e49)) (q (w 0x6141934dbf8312 0x16412641858656 0xff42018a2e80b3 0x28b65168b5a9b83) (w 0x16826e1cd8f1aa5 0x6b42d14dc5892e 0x28c02c4dc7892e 0x28e2e7862a80b3)))) (q (q (q (w 0x2dc26e4c41109b1 0xbe45554b718be6 0x36826e6c30b1b97 0x1b342704da18c82) (w 0x374636b8a6c9b9f 0xc9a6e9c3910e3d 0x375617d82210772 0x2261d784370111)) (q (w 0x13aa20dc0370835 0x3622191c6cd0646 0x18bc3534d8983d6 0x1bb431e87129baf) (w 0x190415386a89bb3 0x33a62c08ce8854f 0xc9a6edc6e30201 0x122a6eec3a705f6))) (q (q (w 0x1132297c1890a5e 0x1b445cc4ddf8a8a 0x100c0ff85c48da3 0x1b1c1a6830e9bc3) (w 0x379600b87909bc7 0x2f92081c1790205 0x13020bcc5ad0be6 0x10545db4de78a6a)) (q (w 0x12bc51487e10fda 0x6b43b74bb7895a 0x107601b841c9bd3 0x2bc220fc037083d) (w 0x38442a4deb81b6 0x21e03e80869bdb 0x120262ecc5d11e5 0x1b8c5de4481805e))))))) (q (q (q (q (q (q (w 0x17ce2f98bbe977b 0x2c2191c6c70645 0xb9c67040b185e2 0x33263788cc8977f) (w 0x2b7a5b3c4fd16cd 0xe0c40f4adf9b72 0x3f637180fc903f 0x331a4fac8af13e9)) (q (w 0xac64c4cc7939a 0x1f461f587d09933 0x33a25b1c5fb16c5 0x10fc2354ce98906) (w 0x11ae2418b68887f 0x35a244dc6291135 0x11fc5794b69805a 0x34c62428d3095e7))) (q (q (w 0x2fb26b4c3eb1b81 0x121403b46138c26 0x1f9624187e480ef 0x34da3c4cc8f0f11) (w 0xfac1064bed857e 0x20ee241883a841b 0x34de01a80370bcd 0x29b26e0c7091555)) (q (w 0x2e40584def8dc2 0x2d9e3718b668163 0x33a264cc3ef1931 0x18146694ce987da) (w 0x184e0f8861299a7 0x20ea6f8c2f7164d 0x51c251483b8b56 0x2536306894c8947)))) (q (q (q (w 0x300a6f9cb471711 0x16a40d74df58166 0x37de2d68c408b53 0x37e60f981e31479) (w 0x2a5a6d7c0db1b5d 0x2d6c38b86490a72 0x1c6a6fdc6ed1b1e 0x37fe3248dfd8a92)) (q (w 0x38061c482f914c5 0x380e386814706f1 0xc42702c25d04f5 0x1e440b4e0785f2) (w 0x382e6e583109c13 0x38360d480430221 0x58a707c81d0621 0xffc6c54147828e))) (q (q (w 0x3392709c6091c23 0xffc3094ce58966 0x186030826c8c27 0xdd2136c4ab0985) (w 0x1a742ce43a98752 0x385637b85810e4a 0x168c2ce81a908d5 0x11aa70bc69d0d0a)) (q (w 0x2cca70cc2bd0556 0x32409c4e1b8172 0x387e06584c29c3b 0x32c1708d89060d) (w 0x388633583069b13 0xe9433787010e3d 0x389602d812e9c47 0xc32066c0cd110d))))) (q (q (q (q (w 0x11c5fd4e2785f2 0x2ad655a8310808f 0x247a714c63d0b8d 0x2312715c9211722) (w 0x2502716c9210576 0x2fc3b44e2f98da 0x308c3944e318f66 0x3a440d4c239036)) (q (w 0x1b5c19e8ddc9c67 0x38d62a2871a9bbb 0x38de28584f70835 0x38e66968d330835) (w 0x38ee17880ed0639 0xc2a71ec1651629 0xacc3c34e3f8666 0x2a5a720c7e7054a))) (q (q (w 0x7d411e4e438566 0x391e1ff85c69c8b 0x32ba724c2870479 0x13cc5354caf81c2) (w 0x392e109831e94d7 0x1514726c3ff187d 0x39460d6878e9c9f 0x35ae4438d6b1479)) (q (w 0xc32729c0410481 0xbe45e54e558716 0x2eb63718bac9797 0x395e17b83350619) (w 0x396617b83350615 0x290272dc0dd1629 0x103c2e94e5d85ee 0x398606d8bf29cbf)))) (q (q (q (w 0x2f4a731c3ff0981 0x37e45e14e6585f2 0x39a6381871e9ccf 0xc22735c0db1cad) (w 0x5340a440cd819a 0x39be0fa8e209cdb 0x39c619d81bd07cd 0x376e1938ddb0649)) (q (w 0x1c6a739c3470615 0x10142e045558aaa 0x39de321871a9ceb 0x128273cc1d1147d) (w 0x1ed41004e7b89fe 0x98c13e4e7d8022 0x3a060de888e9cff 0x1372741c0e90649))) (q (q (w 0xafc1ec44dd8932 0x2e92743c1ad1d0b 0x39aa5d2c6e305f6 0xd045434e6b8746) (w 0x1b4c1ab8a768683 0x3a2617d832a950f 0x1682745c56f1629 0x2b9222dc59f08b6)) (q (w 0x19bc4794e8d806e 0x3a461f98d149d1f 0x128a749c6070b85 0x39a2251c55b096e) (w 0x38e42f4455b871e 0x201e0f588068bd3 0x2ea271cc7331731 0x14ae2958e6988aa)))))) (q (q (q (q (q (w 0x3a563f583f50451 0x52a74bc7091731 0x14b60af81650a5a 0x12320bdc7f702f5) (w 0x1fdc0dc448d8fee 0x30563fb8c148373 0xb3256fc7f715bd 0x1fdc3e442cd8fee)) (q (w 0x31963fb8c648f93 0xf0a596c7f71659 0x1fdc1d743c38fee 0xb2e3fb82ca875f) (w 0x213240fc7f7103d 0x1fdc5ee484d8fee 0x32563fb8c9497bb 0x2dd2168c7f705a1))) (q (q (w 0x1fdc6384b758fee 0x346e3fb8d1a98e3 0xb3a044c7f70111 0x1fdc1e242cf8fee) (w 0x168c28c8586878b 0x3a6640485868fef 0xf3a38ec71d0b91 0x8942f443cf856a)) (q (w 0xd41f945e98fd6 0xcc01a83249d37 0xcc01b84e69d3b 0x3a861d28cb09d3f) (w 0x3a8e38482fb0d9d 0x2d92752c0e90221 0x1d045044ea783ea 0xbec5914ea98e6e)))) (q (q (q (w 0x14d41f984da9647 0x197632e85d09d57 0x1036206845507e5 0x26d2383c7070b9e) (w 0x2aaa756c6150c16 0xe441bc4eaf977e 0x3ace110880a9d63 0x26d275ace8b0025)) (q (w 0xcba75bc60f0c06 0x2f1275cc3bd05f6 0x18244dc4ebb8a6a 0x1b3a4feceb713fa) (w 0x1a542f647058e0a 0x3ade60e848c8d2b 0x123624682db119d 0x341275ec3570dd1))) (q (q (w 0x14c4054ebf8576 0x5fe0cc817e9d83 0x3a7c761c3f309ad 0xfd46aa4ec58966) (w 0x1c241c68eb69d8f 0x3b262af840c9d6f 0x202a765c2ad07a1 0x4c409b80f900a2)) (q (w 0x2c3e07d8b0e9d9b 0x3b3e0e281b71015 0x3b4627587010915 0x103c033847102c9) (w 0x894167824e9da7 0x37e41fd8bc2849f 0x2c0e07b8b029dab 0xc9276bc481085d))))) (q (q (q (q (w 0x346a76cc33f044a 0xfd45474edb87ea 0x3b7e0dd812e9dbb 0x2c02770c0a902fd) (w 0x2d3c0254ee380ae 0xe40964b4f885a 0x137e20984df085e 0x2b7a772c25d0455)) (q (w 0x13fc4d14ee78376 0x37a66fc8de89dd3 0x2ea2775c0bf02fd 0xbec3708eed8e06) (w 0x3b9e08f8ee69ddf 0x2d9405f80d302fd 0x95c4f44ef19496 0xbec6dc8eee9de7))) (q (q (w 0x2d945554eef8dc2 0x3bde4a889049deb 0x254c4bd4ef9871a 0x3bf627f87f89df7) (w 0x178a77fc95313d9 0xbdc52346af8d5e 0x3bf44d14f01866a 0xf1c03e805a9e07)) (q (w 0xca409682271dda 0x1b846dc8ee70656 0x89e12b868880b7 0x256a344c40f160d) (w 0x13aa782c90b149a 0x15fc2cc818d09be 0x3c1437c872907a6 0x18543b08d730d12)))) (q (q (q (w 0x137e37284b90a26 0xc0c1e98c8d0b49 0x25fc4d6894f060a 0x32d426f89131092) (w 0x379c38f44df9562 0x1b3417d84de9ae7 0x1b8402d82e30d96 0x1b9425c851301f6)) (q (w 0x254c009405b9e06 0x2c2202dc05b09bf 0x23cc3158b099da6 0x12e452c830303ea) (w 0x3c1e0cc859e9bcf 0x226c784c4010981 0x2d1c04c81990b2e 0x1afc4c083d107a6))) (q (q (w 0x24446f382e905d6 0x1d826f3cab1196a 0xdf45d74b07960e 0x16c4614437d87fe) (w 0x17141be8b6b0b5e 0x16c0948de696d7 0x1d842b8868880b7 0xf42113c2270e3e)) (q (w 0x217c4e4899502fe 0x2fc0fa86f907a6 0x5fe18283031e0a 0x253c4ad81f517c9) (w 0x3ab40bf86bd05ce 0x16962d28a4a82ff 0x2aaa02dc05b09bd 0x30a64888be59496)))))))))) (q (q (q (q (q (w 0x49c6148eef09bd 0x2daa02dc05b0166 0xc225b5c3ff03ea 0x5fc6f3c1f301a6) (w 0xb9c37c8ef082ff 0x234c46688291192 0x3bbe0bf83d107a6 0x78c778ce310f0d)) (q (w 0x3c160d6859703e6 0x1942519ca330ec1 0x1bc42be83fb04ae 0x151461f871b0dde) (w 0x28cc507857d998a 0x26fc30a8b6b1402 0x21cc4d489d311ce 0x3c0c372805b124e))) (q (q (w 0x28064a888ec80b7 0x78c41685971de1 0x292c6478729035a 0xf4c5b28951191a) (w 0x379c65a8a010df2 0x379e13383d09467 0xb9c37c8b6506ce 0x28ce51988c91186)) (q (w 0x28ce5198ad71189 0x258e4838a6712c5 0xe44519892711ce 0x7cc7754ad7874a) (w 0xf4c5b28a4b07a2 0x3bc617386f91dd7 0x21bc4e88ef912c2 0x254c49288e5134a)))) (q (q (q (w 0x283c5a2857c9df3 0x26a44e988e7137e 0x16c56b8ef9124e 0x15f606e885480b7) (w 0x3be638f86690ec1 0xda41e881f31dc1 0x1be41e98b651496 0x2624429895505ce)) (q (w 0x11d420841f39382 0x1c045e8840d1e17 0x15bc06e81650dfe 0x28065338a008dff) (w 0x2f4646b84f311b1 0x7cc2798a0111f5 0x35a4b1cbd112c6 0x13cc3fc4a018002))) (q (q (w 0x16e02d88551e1b 0xf4a0f9c1f311ad 0x27b4787cc2f1a9e 0x32c423885749e23) (w 0x254444f4f13960e 0x22dc36784b71e26 0x2094457861516d6 0x144c456889d1152)) (q (w 0x12de37284b9181e 0x227a789c36f1161 0x132c3674f1586de 0x1c7c35787608997) (w 0x3c4c279841b0996 0x12de38186e5096e 0x1a2658384710d11 0x28f2145c28b0edd))))) (q (q (q (w 0xdf405e80cf03ca 0x32c2357c547176a 0x1abc48e86898d12 0x2f142c289210516) (w 0x12e42a38dc70b3e 0x245448788310dca 0x244c30a81a5124e 0x245c2658ef88517)) (q (w 0x2f32145c6e50516 0x228414588e9055e 0xbec38184b7118a 0xa2e02d8f030dc2) (w 0x20944578ef11149 0x303c460889d1152 0x132e1b788b2896f 0x2302357c1f309e6))) (q (q (w 0x1abe35788c186de 0x1aba583c36f1139 0xdbc45046af896e 0x16c14586af1de3) (w 0x261e60789868517 0x209430a8e530f21 0xbac0d288ad1152 0x29641ec830905d2)) (w 0x394e78a82af03da 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(8,14942159955973048942596),(9,2064508),(35,3837359656632314044433),(37,9740061028098951421956),(38,9740205143287027277828),(39,9740205152083120300036),(44,900821091886612632),(45,23203914533627574240960218221485150590057323438145),(48,10323059698186064803007398237336947566836132839428),(54,544757697216952384430357291049),(59,153826074712310752356334116195437035700228),(60,14942214005766452543494),(67,9224218816401005355167),(68,532372554352735999789439778950),(73,53332622319625),(75,508966138500227081),(81,1605732),(82,72845197015620544632070284),(88,382836206641291283),(93,309515538076279680325013184518),(102,119988322805688495463702534),(114,3570132465858263811203232050970677),(115,8154023897059201384501),(117,382823562593116179),(121,1252017190694215698),(122,1252030385236402194),(126,628941247846624910751009652919),(127,77077655090088882575163550),(128,117658147291287),(129,534854781291855219797339046024),(133,69827377668125),(142,55617081717386495095152791),(146,1148548761762881719),(156,3837377677625946963973),(161,46857153055948558150017808277369405452),(163,66499000599488434414002316),(168,56825859922511189674983568),(170,64079857652130375701569671),(171,8191327264457341984921),(174,8892235968219786322073),(180,549474892626935839),(187,628949106676212739968446455986),(188,463926292661215268),(189,869299743993495686),(191,310370753104764384656632994633643511423017),(192,3726625148994528288776),(193,122610177753243),(194,9076626847213796245663),(197,14832083003),(205,184663529318678545),(220,1013405584475758726),(235,1139514621720625180),(240,3837170490052855488520),(247,74960485212607560323104916),(249,524942797906291336064889528373),(258,486445941138989091),(262,1360489751789420792851608668341622488193613828),(269,10846928735012546469922),(270,10847144907794660253730),(271,10847144912193109418018),(275,23204159877219275584345157297447487851803854774313),(276,1121523314097307816),(277,126455515512999),(280,16624574878776449472577556),(282,468400752277372933),(290,534841180249096177520994607154),(295,4990044749133920792454660816437382),(298,6510207008),(299,7583834153),(300,17614096474918247351157474233877225490),(310,116004651442196),(315,106115691405438),(316,68725181423645),(319,544750442702754444329548685362),(320,8707786544080223551645),(325,190088477502290557099361377614517882532148015744688193),(330,163424406938748711427205283844),(333,9372054006909886062790),(335,14794640053176776130566),(337,1159744929389318345341210996211433194479747076),(339,4169459613798752444461),(355,122105640140007374858846224),(357,58337570702943275355152518),(358,1085464828586475654),(359,609124836751509062139663032454),(360,1085464828318040198),(368,454892702778163205),(382,619044377214654560521313239220),(400,32439284318230),(401,8191322751510859112615),(402,855785096552431766),(406,1130524467044843668),(416,136903694672041),(431,168797668211071234014984479319514989953044),(438,56628808704041),(439,6510092317),(440,81917307691044),(441,508960090515742797),(442,855787295844155546),(445,46733204037657),(446,3837377681477190885412),(468,7121289991997915218074),(471,869299743725060230),(481,1148522920622030982),(482,869292046204256390),(485,4612235519711112863829),(487,508960088569258009),(494,563017030879158357),(497,2498849),(500,67),(505,1613958),(506,199),(507,1728646),(516,11953868503918762827780),(517,11953940561512800755716),(518,1053968221517553861),(519,116561924391109),(520,125358017413317),(522,21878079559),(523,21878325319),(525,14362935495),(526,15436677319),(527,15436792007),(538,163418362162049664093891117060),(539,7932955736791659724959),(543,72543814291110806080848008),(545,14942340130748496445506),(546,8523395679932774949014),(547,1679494),(550,563000536660877337),(551,1794182),(552,1925254),(553,277332120402588647808542720046),(554,128657491853447),(557,53332622811168),(560,1416251145683230387555718943855657895103545350),(565,2576128492272046993798200480104454),(566,828759099801927719),(572,69827377856604),(574,837765198806908986),(576,459406197741830160),(579,1080987069898653896),(580,16040960191),(581,1144037465621479582),(582,619042866131027395395489865862),(589,12396644407632368042000),(590,12396716465226405969936),(591,8892344072204908544136),(592,999917878962077846),(593,8302034752697527656605),(594,1576312652513886238),(595,9408965512754617630815),(596,6789194545578533593127),(600,1787978535727161362),(603,628929761206393883545676816437),(613,117658213949505),(617,990910679573217414),(622,508960090381066257),(623,138546988720213),(625,1040449724912943272),(628,4686022464115415654420),(658,62129655578703),(660,69823436044569111323549849),(661,5071211538142560840257239738966194),(662,56826376431345803499569292),(663,1144037465621422271),(665,9224362949179656364115),(669,572010485097168925),(672,8389353501),(682,68726725124125),(685,1139540462862295213),(691,68725986992187),(699,68725651447828),(701,549493036313698323),(702,86321931657300),(707,1576329145188302878),(708,13503584176538450182190),(712,1080995317913796782),(722,8861301564168602421894097904852034734542266023942),(723,2150158270771006118239079124484100),(724,1947304454500553425822304321011718),(725,8187830322),(730,12214222855),(742,132506520682669),(756,75264709028462819206832230),(757,9408947495606859382950),(761,486445391383535689),(777,4169419070954866581545),(783,549500184615862322),(786,103366240927795),(788,7),(789,1867876),(808,2271899778577775274351287710793772),(809,237713202851774099552966148102),(812,495453140528439334),(813,1139539913710731452),(814,129207985799341),(821,486445941139071012),(831,9335119953372283437108),(836,2832539047512118631316706002060620541329899693),(838,13503521126143666995246),(839,13503584177088541573166),(840,905323042246541465),(842,9408947492308324499622),(843,9187491964736656031880),(844,1144046262788374702),(850,869298094457921684),(855,5152269361525823563456592099156021),(857,1085498366040080493),(872,16712130686),(895,5132071140006273317043586819399833),(898,1148553160681996466),(899,1148555909394112725),(908,4612172464368527310916),(910,1139536612960370788),(918,14794586003383372529668),(920,572019281996062758),(931,106115490046133),(946,14351864145614343290884),(947,14352044320389790793794),(948,14499438098204019703812),(949,139653010940059),(950,3959873558),(951,14610172612439680614406),(952,14794766178158820032578),(953,14351918195407746891782),(954,414377898519330841),(955,9224218816401341014189),(958,3252489),(959,3318025),(960,3350793),(962,1801489334609272850),(963,14462598659850004201478),(964,21103969166863673719611631572235714566),(965,544994935452770340),(966,3219733),(967,15089787958356128956422),(968,1703885825068828578298268649308164),(969,3219781),(970,3252501),(972,3350805),(974,3252503),(976,3219739),(977,193140408490553001469529890820),(979,166075907614470545595699788911587885285394),(980,8670825501939333521581),(982,1582191373794443236556237485244420),(983,3350817),(985,6174711875),(987,3350821),(989,3252519),(991,3350823),(992,3219755),(993,1677885447),(995,14966317178),(996,609123930057148854766536884358),(997,9076798001593969721415),(998,3350833),(999,79),(1000,207996898847158477818741964804),(1001,3219805),(1002,3252549),(1003,3318085),(1004,46733204037661),(1006,3252551),(1007,3285319),(1009,3800358072196287201288),(1010,237713202667162534831030665222),(1011,14499618272979467206722),(1012,7121298999747529670705),(1013,1884262),(1014,15053020595190753755202),(1015,16980123774),(1016,2147688455),(1018,12433402761948549922820),(1019,105785658232688023620026398),(1020,214),(1022,127006882062505),(1027,93546062451159088094922321490890741462446933677228036),(1029,95668115996806),(1030,990909030103941254),(1031,990909028023566470),(1032,2150158272886626212480041504374800),(1034,3691421734),(1037,3691421718),(1038,990909029164671124),(1039,58337570662409229239976070),(1043,1260140483612286810789112826616193675690033156),(1053,1416263395516071695166875080784786096824303620),(1057,1112493574183149722),(1059,549497985189953586),(1062,58337570675921678262050950),(1064,1148521271623344298),(1066,1736788),(1091,14647012061241271173124),(1093,163421989087109479419942584324),(1095,58337681405925716353351833),(1101,1697253593662491852804),(1109,38388006891171353228328966),(1120,1144000075715584065),(1127,8707705472689861009553),(1130,20771479616322655426023469252228661254),(1133,508942494772469785),(1145,1409068),(1160,1474612),(1175,1130524467246309524),(1178,1071983719337214118),(1187,32439284391977),(1190,3726571092053426774024),(1192,4362444841),(1193,69827377766485),(1201,42207390609620756000377874875765235765),(1203,1572928),(1205,100063745957947),(1206,436895898602283033),(1211,8486367059600433004593),(1212,14462814868371346866222),(1214,973055027054580654505458253890),(1216,1638472),(1217,30239925542947),(1218,15369666760),(1219,51990009052052694810239029),(1221,119310501748820),(1223,16712130662),(1225,3691323427),(1227,4169450606598088564781),(1229,9076798002144061079686),(1231,4169450606598088400937),(1233,2031736),(1235,193138595433910014896731455492),(1237,1008892082800304153),(1249,954858789118541908),(1255,9076838524641814241402),(1258,4169401049959085973529),(1260,103366442524693),(1274,386269332112014665571836854288),(1276,2048768509300306193827614299308036),(1278,1080989268317249641),(1280,83418980732527781374738439),(1285,584339738766673457918419124240),(1288,7583834157),(1289,1080990369707925609),(1290,508960089374457885),(1291,4169432591651031146543),(1292,846776247694729369),(1293,6644228134),(1294,495453140528062505),(1295,1121531561642467497),(1296,8523224525002375504008),(1297,1121502422235496621),(1298,1582186420220897410657437207363590),(1299,2271823009066154195719340926566406),(1300,15089733908562725355524),(1301,8389492795),(1302,15368970365),(1303,2150158270771006118228631549427716),(1304,103366241173525),(1305,460568102622480756494318608449),(1306,130857387352233),(1307,10133889074),(1308,3691421716),(1309,92919873732657),(1310,14647012050793696116740),(1311,1582191371073917402547305542893572),(1312,824258249557745812),(1313,828759099802067089),(1314,959367887847833753),(1315,828761849185149081),(1316,6510092313),(1317,3959857172),(1318,55528894382121),(1319,6789194545579406074001),(1320,16175112365),(1321,4612235493320014839853),(1322,3837251552646923583513),(1323,10469515289),(1324,29140413947945),(1325,563003286043729945),(1326,18278994567686642679536689850850869254),(1327,846776247090618516),(1328,7971266780119782930207345771823140),(1329,959370086871089309),(1330,5963285945831363328468749115473928),(1331,32439150157865),(1332,68725181472797),(1333,9076798001594171441305),(1334,135255433863337),(1335,9335178530960543547549),(1336,101167352160404),(1337,1139545959749345458),(1338,103366442541237),(1339,1121531561441165465),(1340,436884901003075609),(1341,436900847075991581),(1342,436900846606229533),(1343,116010826244244),(1344,8117540287062052610196),(1345,1139516820946329748),(1346,9335011874132884627609),(1347,1121523315103834265),(1348,1139513522411446450),(1349,1139513522411462837),(1350,9372067517708566831302),(1351,9076770979996407218326),(1352,1121531561441140889),(1353,8302007727800892956829),(1354,136901480063124),(1355,2150158270771006118235229424582662),(1356,122610177507483),(1357,3320549056651515330583),(1358,869294245227577480),(1359,119310501748856),(1360,83014805782536),(1361,833265447134036008),(1362,1107994371125469286),(1363,959370087072440473),(1364,9297933700459605139497),(1365,1523770),(1366,833258850064728116),(1367,106115422945461),(1368,1376296),(1369,16980418733),(1370,9335115471767989559444),(1371,7121222428107295891592),(1372,135255433724015),(1373,1085462629294850184),(1374,7121258459103539544200),(1375,1966192),(1376,1108012513067262074),(1377,436895897662758932),(1378,127008023060646),(1379,9408839395470833500310),(1380,68010047216041584393093256),(1381,98966516703317),(1382,11543257129),(1383,3959873574),(1384,900812293511520361),(1385,62870636635070971071570060),(1386,6789226074075802443912),(1387,5152358494115789251450520298233921),(1388,101166412267655),(1389,869295345141883030),(1390,136905171460262),(1391,74355727132375418508853392),(1392,69827377766429),(1393,8301940138067320078360),(1394,118760745795718),(1395,2150098839976533167854894152990724),(1396,544992186539212836),(1397,30240126828564),(1398,2251510887994791519974630409420804),(1399,1108007568621101206),(1400,1245208),(1401,2292174757820739162940200003551238),(1402,8389361723),(1403,1876102),(1404,69827377799213),(1405,8523368657784919367830),(1406,959366238378991769),(1407,1139511872942653613),(1408,1040432130579177608),(1409,9408668240540568117401),(1410,131945757745184),(1411,756690505815302184),(1412,5132016670342313305401236894490772),(1413,990910679707459732),(1414,468400752277348360),(1415,74356870875548934120857753),(1416,8191322758108935512214),(1417,4169419070954866581540),(1418,1277980),(1419,9334867750697464733849),(1420,46732801359897),(1421,1835104),(1422,88521223381088),(1423,959367887847833757),(1424,65289853292827638014066824),(1425,9408947465916891193494),(1426,9335025397028340605081),(1427,1490998),(1428,1139509673381888052),(1429,46732935602201),(1430,1148522920890466438),(1431,16980582464),(1432,74357424237336549335040150),(1433,50583239294995),(1434,7822266263500544508056),(1435,8523395679382683590806),(1436,138004683088038),(1437,4685981960860727042128),(1438,75564800543959785789448349),(1439,3837107435809445978117),(1440,8389361715),(1441,1139510223473713300),(1442,37782658542155949037494313),(1443,8523595827),(1444,69822948196394),(1445,46733808017428),(1446,46733808017433),(1447,653663775507530689626870317060),(1448,12961311734124079252163651856108781572),(1449,499958389490360388),(1450,4362215433),(1451,972886381230612575),(1452,1071983719337238694),(1453,8523849836),(1454,4169450606599229276177),(1455,4169450606599229415441),(1456,436871705521192977),(1457,4612194981816908029993),(1458,3959857188),(1459,8523364151435908800665),(1460,1582191373794258791636246970105860),(1461,17282012708759935339513769215345893382),(1462,905324691983769753),(1463,1085478024068276377),(1464,463926291855884326),(1465,1318977),(1466,69822587350213885338714246),(1467,1139531116543770772),(1468,68727664943205),(1469,9224241334949502181530),(1470,46732801245209),(1471,4169428086949006385193),(1472,8389492835),(1473,563009334029361188),(1474,3691397127),(1475,68727060521005),(1476,56628540227625),(1477,463926291654434857),(1478,74356870835014338048475289),(1479,4169432588350818664456),(1480,69827176570983),(1481,554002134774620196),(1482,4612172464368527310884),(1483,3837377657284981891077),(1484,2080894),(1485,136903627710648),(1486,8707786544080424902813),(1487,16980598910),(1488,382851052867067929),(1489,980472087565787576298069237766),(1490,7932955738440927092889),(1491,328785314934104084),(1492,137455463710854),(1493,3578997135614385790996),(1494,7932955736791659724953),(1495,454914145604149268),(1496,62126769381408),(1497,3837377677627759034388),(1498,3726679198787327729684),(1499,10323015092612445390802234088533407480576980598788),(1500,123314344747336099095494722),(1501,1121531560635859097),(1502,7969961829224420925593),(1503,32439150026777),(1504,4362313753),(1505,14610298737421724516418),(1506,508960090381426720),(1507,4169432588350818648072),(1508,3579051196402905620505),(1509,846779546430840985),(1510,53330676416541),(1511,74357461157846844609806505),(1512,977373488384475176),(1513,7859159753297432559773),(1514,7859159753297432559769),(1515,35737148137504),(1516,9999654962),(1517,495453140528439366),(1518,869292046472691846),(1519,50583239565332),(1520,414377898519330836),(1521,454893802491289620),(1522,12482682900),(1523,3691421732),(1524,67626139820052),(1525,563003285440184340),(1526,20771479569277307081933198623699615750),(1527,9187383881097264046233),(1528,382835107532316680),(1529,869295895300251796),(1530,7969952814327645249689),(1531,116011094679700),(1532,7969952814327913685140),(1533,3837359656632313847816),(1534,30240126844950),(1535,1139548159443697773),(1536,4169419053361002782728),(1537,102816485318804),(1538,101166411554855),(1539,869298094323605652),(1540,68727664812061),(1541,68725986779165),(1542,614085967448973804700899147924),(1543,53332018634781),(1544,136904701575352),(1545,1121499673456353428),(1546,628947897159993720095179522198),(1547,140203907670214),(1548,69822882502625414641688729),(1549,30239925608495),(1550,66497856833785376866992273),(1551,8523849822),(1552,9076770979996205498463),(1553,609131789255712062669834346549),(1554,68725651185684),(1555,819723859242360886),(1556,12483723284),(1557,7969714099905612644361),(1558,9076798002144061571095),(1559,8523849820),(1560,1040449724912951465),(1561,4169450606599229481008),(1562,12282175639),(1563,12913153249393420517396),(1564,68727060791341),(1565,905324691513983129),(1566,67626139820100),(1567,68725651447876),(1568,3984965149814423920681),(1569,65289927187904618030112904),(1570,1035937876733272169),(1571,8523726907),(1572,69826572509243),(1573,9076798002144061317270),(1574,9076793500193768792262),(1575,126456656363687),(1576,74355948497810652570968233),(1577,65289927187904618030112916),(1578,2271892346101135253292025345753104),(1579,16980418604),(1580,14832099453),(1581,3837377677628765667349),(1582,139104126631980),(1583,1139536611080765480),(1584,55529028624425),(1585,139101174423733),(1586,76773910849008106535108666),(1587,4685981960310971211824),(1588,53332421550100),(1589,508965588745101348),(1590,56628540252201),(1591,572024230469492830),(1592,869290396399935622),(1593,101167217917973),(1594,119687825596956837415600194),(1595,96768365756455),(1596,792726452277010485),(1597,5704802324),(1598,30239925461017),(1599,425883413369146834369548369936),(1600,936859236700323909),(1601,17614096571487847502423012084151386128),(1602,32439284260889),(1603,69826572148783),(1604,486447590608248900),(1605,69827176439839),(1606,69825498406943),(1607,8523825231),(1608,17114603632),(1609,69827175915551),(1610,35726917362247160087874104322480668806),(1611,69822948040727),(1612,25692736069540179337207812),(1613,6510313551),(1614,499956736397221924),(1615,563017031214661709),(1616,52232909922324),(1617,69827176570987),(1618,427877700808679444),(1619,35737349333009),(1620,53332488216599),(1621,481942341511651369),(1622,436879402505281544),(1623,959372835784401053),(1624,9335178527112722612397),(1625,8456634464),(1626,4362461225),(1627,8264992624863697272860),(1628,4362330137),(1629,98961750958101),(1630,8855288435223476666396),(1631,46733807747091),(1632,16174817376),(1633,17114734688),(1634,68727664812117),(1635,594245072691046850945888796688),(1636,8389353557),(1637,3984965149814021595204),(1638,3984951634066867298345),(1639,4612154448320548675625),(1640,554002134774620228),(1641,4612194980717128228937),(1642,77078097811945552831226054),(1643,959369537115234457),(1644,9777152703221035737092),(1645,14499438109751106387972),(1646,9076622342513851834518),(1647,8523726899),(1648,29140413816857),(1649,184665178854596613),(1650,68916889258322026468835528),(1651,3726625148993387438105),(1652,38387305919409498479984711),(1653,102816686710957),(1654,1135009369202589819),(1655,128654404575399),(1656,1121518367436087494),(1657,6510092319),(1658,15839568006),(1659,7859258841836089974932),(1660,990910679572963476),(1661,7969952807730373927046),(1662,8412688192243150422164),(1663,436865108451442708),(1664,1126035161202991282),(1665,1260133678297417632908114007417335278865612804),(1666,4169459609948582707241),(1667,3578997142212260896793),(1668,69826371108955),(1669,9335038908376978964628),(1670,6936804533563976556697),(1671,3837377674879584247878),(1672,2576170576490284032236265043787782),(1673,21103786600415719543054219865393070086),(1674,990910679707459780),(1675,982954919263072627079889969158),(1676,62126769430560),(1677,5152341173534668555019712390946966),(1678,74356907868128918665347224),(1679,34156213156237184223019041),(1680,508960090515644448),(1681,106115154485421),(1682,534854480019477860843445330018),(1683,4381515518200931488604199255318626),(1684,1121531560635834521),(1685,572019281996062790),(1686,136903627808952),(1687,4685981960860659884105),(1688,2576145827663652890332513010057222),(1689,1121531561441304760),(1690,8389533803),(1691,15973802119),(1692,12961311729173830436795617726582358022),(1693,4169419053361002782758),(1694,3984965149812410720297),(1695,563003283292266521),(1696,486445941139087396),(1697,12961311729172318836749695477174288388),(1698,14647012061240264695814),(1699,972894631594459229),(1700,6789090952341407989793),(1701,53330676359185),(1702,144295842289536806560234485344763241545734),(1703,572025878663110689),(1704,35737819324457),(1705,119688268377364150849486914),(1706,968391031162069145),(1707,8389402715),(1708,1108012515214155829),(1709,382819713698390024),(1710,118780098020886115820675078),(1711,973046562987099060803037364230),(1712,136904701427878),(1713,103366240133141),(1714,9187446939738518765720),(1715,563003286044188704),(1716,2150185509078721673959301611405318),(1717,119989614136321548591611908),(1718,1121531562246725816),(1719,8412553061708635938874),(1720,8389484589),(1721,76473782525615021933346884),(1722,982954919004746136508650536964),(1723,468429891147571236),(1724,29140413816851),(1725,983043171880908645190596796422),(1726,55531981414441),(1727,468430992672432175),(1728,68725651185700),(1729,68726724927524),(1730,68726255165485),(1731,508960090515800137),(1732,18777556473198315224145453590945931270),(1733,3984965149813551693844),(1734,486445941139087405),(1735,8389484645),(1736,454892702174224403),(1737,959366238379024541),(1738,563009333223923732),(1739,328791912003870725),(1740,6346364570626215518232),(1741,103915996815404),(1742,828761848849604756),(1743,16711024704),(1744,508963389520060452),(1745,970583378695953346030236467206),(1746,101166882300039),(1747,11252991316006586122306),(1748,963875884917202993),(1749,1139515171880214682),(1750,17114800224),(1751,6899911045416557453465),(1752,16711688318),(1753,69827377897575),(1754,69827176489007),(1755,609131183870347988869542273176),(1756,1107986675685277831),(1757,508963389520125997),(1758,69827377872990),(1759,74356870952116175569674390),(1760,17114816570),(1761,119688268377361402070417474),(1762,436900845800652817),(1763,436899746289295377),(1764,68916889244808478203642004),(1765,12148170810),(1766,103366442524730),(1767,9076798002144061472947),(1768,136904701305001),(1769,9335178530961013301405),(1770,9076640358562769789097),(1771,1067415241476603984),(1772,572025879736918108),(1773,57430765657770610398552216),(1774,1121502422638190758),(1775,563003285439946777),(1776,3837377684774920298501),(1777,1121532109049372820),(1778,1703885825068828578298268649332742),(1779,35737148153893),(1780,1081692321194664008250424543110471812535959558),(1781,99516339626008),(1782,99516339626068),(1783,15503646889),(1784,12148170806),(1785,572013783833567273),(1786,102816485318677),(1787,3984965150914136875049),(1788,119988322805682997972582406),(1789,21104029984379203205912739140348280838),(1790,68726725288013),(1791,68726255525965),(1792,117110539198621),(1793,8080529691580627828893),(1794,6936818041613878403212),(1795,103366643851412),(1796,13540261456164526620678),(1797,103366240927802),(1798,436871705521209361),(1799,8117526766917590098068),(1800,3984965149813551734804),(1801,4464598510128509558804),(1802,4685981961410013003867),(1803,172882219992894570350111999319061985173510),(1804,21103786607843360405955800021114101766),(1805,50583239335955),(1806,3837377677625947004933),(1807,414377900465627161),(1808,3984965149811403948052),(1809,9335083946572678275229),(1810,534850549461091679044652662928),(1811,846779546632364180),(1812,4612194982366663966756),(1813,8855473082259450314804),(1814,8855247895676850700337),(1815,8855256872092330008617),(1816,973048679308345234545711300612),(1817,10133889077),(1818,68726725288021),(1819,136904298930375),(1820,16980582526),(1821,30239120105491),(1822,8117414157133011845148),(1823,846777347407757481),(1824,17614096554156082120668578286408024070),(1825,144294678971646624732516993322805295824902),(1826,3837377660033761067016),(1827,3984965149813551734820),(1828,3837143469554602901512),(1829,56628540153878),(1830,563005484933226569),(1831,563005485268770889),(1832,1012664271464551554390421651462),(1833,33234188855348590752036772141328572440),(1834,9334894775594569318548),(1835,846777347407552660),(1836,103366375415961),(1837,117108257234972),(1838,100617461899412),(1839,1062975420369567944),(1840,869295895300251801),(1841,454914145604223049),(1842,7859159754946901352605),(1843,17614096554156082120614530692296097798),(1844,9224480051020600803506),(1845,1139511323186667673),(1846,119857371897885),(1847,3984965149811403989012),(1848,58337681405931214381228185),(1849,869298094323679385),(1850,3984965149814424248397),(1851,68727060791373),(1852,12961311711839042777250506621497425924),(1853,9187478466035421749398),(1854,1338767792904755849467804898082820),(1855,71335257280268613717442733),(1856,58337681405925716353327257),(1857,855785096552431639),(1858,62126769307665),(1859,62128917061649),(1860,9076640358562769715350),(1861,139103053717532),(1862,118760746311816),(1863,139104127590444),(1864,990910679707459718),(1865,4169450604950028886052),(1866,136901412847718),(1867,16845856894),(1868,1837537923575791646),(1869,1613991),(1870,104465954168967),(1871,1108004270019068039),(1872,9335178527112722489501),(1873,1148553159004086455),(1874,83015275585544),(1875,55529297059881),(1876,140202833051760),(1877,972894627433594973),(1878,1026930674324283433),(1879,102258138390553),(1880,76473782318448895560229018),(1881,6752269531134546804870),(1882,121510330073116),(1883,5172559199072495879951453772742790),(1884,9408947465916823945366),(1885,995357646566006816),(1886,1121531561642369177),(1887,4169459609948582846505),(1888,7416374830838089588870),(1889,972894631594459270),(1890,1108004270019092628),(1891,118211795673241),(1892,8634107672321068671133),(1893,7583834159),(1894,4381532844222661455497714086346886),(1895,869290396399902854),(1896,42208120937321059761590064915854639254),(1897,524947030216845904905967476884),(1898,1182062011298844228272158004467860038370869254),(1899,257522358731567110080079986696),(1900,8523251546599669833878),(1901,628947897159993720094240202902),(1902,1108004270019092630),(1903,65287787225962336526409864),(1904,91300099497732746570352261232207139469689956929159172),(1905,1040442027123482777),(1906,8486344542155944820903),(1907,609132090343347264607361409177),(1908,119311441272952),(1909,166073913671064817181280638558191462195206),(1910,1139545958205767814),(1911,310370753104764397048344114705466535714869),(1912,810733701343748148),(1913,131955757162537),(1914,12482682916),(1915,1135001672419385385),(1916,5152358512554417010003859836731565),(1917,9298023774103567769664),(1918,16711884953),(1919,1135024762365157461),(1920,100617461932185),(1921,14563876984),(1922,8861413077424495190774902537951148348795051483142),(1923,436900847075991583),(1924,414377900465790981),(1925,125357748953229),(1926,14564368537),(1927,69827377766465),(1928,1135024762365157441),(1930,774704904324784172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c1a066c0cd0605 0x4141c789871ca6 0xa2c02d8f030d5e 0x22fa145c05b1de2) (w 0x261e60786af92a6 0xdbc45884f31165 0x230646089871ca7 0x261e4928ae11141)) (q (w 0x16c14588c1124e 0xa2e27e87f880b7 0x3bfc4eb405b80b6 0x249e1c78cb09183) (w 0x3326bcc2eb1af1 0x6843b74eff9bf2 0x16c58d4f038322 0x68c6e2405b92ce))) (q (q (w 0x3c046f7805a9b8b 0x30bc77b88e480b7 0x3c061b78b149def 0x46c187405b80b6) (w 0x259c02d8b1a9e27 0xa7614e85e480b7 0xddc78bc2930455 0x2c244794f19865e)) (q (w 0x26045b5862b12a2 0xfa43e7862910aa 0x3c6e62283911222 0x8aa77acef51221) (w 0x245a78ec32f010a 0x28ce2798a3312c6 0x2fc65a8cf31bd1 0x18a442a8ef507a6)))) (q (q (q (w 0x244461483e90f9e 0x4a42798f1b09e6 0x37a6093805b09fa 0x22c44568b6b116d) (w 0x22844548825115e 0x244460788549deb 0x12dc4584f1b962a 0x3c6a25bc36f1142)) (q (w 0x37a655884f31bd2 0x2cc2627cc4f0651 0x2cc66f4805b0dc6 0x242c4aa8cb11ddd) (w 0x1ca424586f90ac2 0x3bbe1d2857f0312 0x21424585611df1 0xe9477783250456))) (q (q (w 0xbec2758a33096e 0x37a459886cb0d9a 0x1b8c27984fd083a 0x3b02519c6e500b6) (w 0x28cc3fc4b318062 0x1ca46da8f049467 0x2d9464683d31496 0x275c4f389570df2)) (q (w 0x37a648c8857138a 0x2b32760c6c31df1 0xe4438f87610cd2 0x3be2777c56f0e06) (w 0x28cc5cc4f05874a 0x1d82519cc351636 0x259a78fc71f0cc2 0x1a2c6884a339466))))) (q (q (q (q (w 0x1ca439581990922 0x3c866e3859f0b3a 0xc0a791ca3309bd 0x1bc461f80bf1daa) (w 0x151461286b90dde 0x274c50789bf198a 0x28cc79188731352 0x35345eb487389fa)) (q (w 0x21cc42a49bf9ae2 0x24c120487389e6 0x194454b81f50572 0x1bb46de8c6f0d0e) (w 0x21ce43987f893a7 0x239c472895317a1 0x21ce4888a3310e6 0x239e4588ae113c1))) (q (q (w 0xf441e982b90b51 0x21ce4398b1a9467 0x1c0c5e8c2fb1e31 0x21ce4398ee89a9b) (w 0xbec1bb8f17064d 0x21ce43987f89b7b 0x215276ac9531409 0x313c7444ee98a12)) (q (w 0xcd45454f1985f6 0x3ec6278cdc9517 0x132c627c33505ee 0x2bfc47d4f239cd6) (w 0x1b8c45981a517ae 0x39ac19a82f71e46 0x2aa2792c87300b6 0x313a554c3d1073e)))) (q (q (q (w 0x254c4f68c4f8dc6 0x3c96792887300b6 0x395c15783a111f5 0x275c45980df179a) (w 0x3c8e7358f230dc6 0xf4a793ce6b1629 0x16c6274f298b2e 0xe7c47d4c4f90e6)) (q (w 0x14e42a689bf1166 0x395c6178cf30a92 0x275c37680df1b6a 0x215c4e2898d13ce) (w 0x3c947918c4f13da 0x23ea4dfc05b10e6 0x69472c83a117ae 0x313c46c4db59166))) (q (q (w 0x13aa4dfcb1b137e 0xc3c0c480b304da 0xca420e8299078e 0x3ec27e8a8b19ba) (w 0x25c419a82f70dc6 0x3bec73588a70a8e 0x16c4df897310e6 0x229c522896e914f)) (q (w 0x26fc439833505ee 0x229e1c4831290e7 0x21ce4398c4f13dd 0x1441fb8dbf1015) (w 0xcac7738299025a 0x1b8c19f8db90652 0x1be4394429981f6 0x15fc4dfcaab12e7)))))) (q (q (q (q (q (w 0xa6436682fb09d6 0x144c07d86e3083a 0xeec2454c4f8972 0xfdc2278c2909d6) (w 0x36fe3718db90652 0x2cc6df82fb1851 0x3ec20e833f189e 0x22e2627c4b90a26)) (q (w 0x3c6a6dfc91f181e 0x21cc25c805b189e 0x1ad439185dc989f 0x39662a38b148e47) (w 0x1adc773c7c709d5 0xfdc2754efb8956 0x3acc1924f1b8afe 0xa2c6274eb39d3a))) (q (q (w 0x3c8e0598d48989f 0x19fe48e867f0b91 0x11b2792c6810e55 0x13cc42a446d8542) (w 0x1440dd812c9e57 0x3cbe1fb880c9e5b 0x2dcc0964f318062 0x15bc19f80dd1e62)) (q (w 0x313c4398f2b0a26 0xf42729cc4f1ca6 0x1be41b483d31dc2 0xc14181801f05ce) (w 0x313c4c58e529dc3 0x1d8435882509317 0x15bc38183910e3e 0x1ca437c89568d63)))) (q (q (q (w 0x3b861738ee09ca7 0x120c48c8857131a 0x132a729ce5312ae 0x1ac62898e530d62) (w 0x484358850713ad 0x21cc19f898b01f6 0x1ac64b3875d189e 0xa6617b80db0531)) (q (w 0x26f445f85471e41 0x121460f89a510de 0x2a2c555498b8e56 0x262e39486f91316) (w 0x1be45028a8b12b9 0x262e4c587290dda 0x278437c8a8b12a9 0x2704790854d0e52))) (q (q (w 0x26bc458898910a6 0xa6478d898b13ba 0x13cc27e8db9083a 0x21cc19f805b0dc6) (w 0x3c4c35887f905ee 0x1ac417b8873067e 0xa942d4405b92ce 0xa661e983d10132)) (q (w 0x2e6477e805b1635 0x1ac6409868e80b7 0x305403e81b31c49 0x21ce07d86e3083a) (w 0x30524c5c22b065d 0x1b8c02d89af87ea 0x3a3460a4c4f81f6 0x1b8c07d812f0366))))) (q (q (q (q (w 0x6ce02d85d510e6 0x8e615781ed0471 0x21417d83bb1315 0x1b8c0c4899a9317) (w 0x3ec78e499b8062 0x2ef2712c5d50dc6 0x3892746c6cd07ea 0x3a3462780fb1336)) (q (w 0x12da0d9c05b0366 0x262c627499b8972 0xcd42ea81b31336 0x25ca0d9c0fb0dc6) (w 0x6cc3fc498b8afe 0x33cc2d28b648367 0x3b7a2d2c3d3196a 0xeec1dc880b1662))) (q (q (w 0x266e1738eea8773 0x1392627c3911a99 0x1b2438680850916 0xe3c5e8422b8456) (w 0x6cc4b34d4d8e06 0x389629a8f1e8367 0x175462783bb135d 0x16c00987f90dc6)) (q (w 0x2b2c4a981b30232 0xcd461483350366 0x215208cc1b30166 0x30844e941b39dde) (w 0x1c5425984650a72 0x23dc47886ed185e 0x17fc48288f9105a 0x30aa4e9ccf3196a)))) (q (q (q (w 0x25444e94acb831a 0x2b2c12049d38dc6 0x2b2e15781ed17ae 0x17fc56589d311f5) (w 0xee401b8c1493a7 0x2f421dcc6e30776 0x21cc1dc832f0456 0x1fe41c682fb0dc6)) (q (w 0x8ae2ea805b13a6 0x4ba0d9c1190366 0x305420e8b3116e6 0xe3c3bb8d4d0776) (w 0x1c0c2ea86e31e2a 0x21ce74588b08773 0x17fc56583b90995 0x22fa1dcc1b300b6))) (q (q (w 0x15fc60f83d3034a 0x1b8c47384b309ca 0x6cc1dc836f1166 0x37920d9c11900b6) (w 0xc2417482eb0052 0xabc0f68a590482 0x239e17d8eec8773 0x3c020d9cc350365)) (q (w 0x4640d989d38afa 0x6ce19a89111562 0x15bc47d892f1e09 0x5f4097492f964a) (w 0x135c29384330916 0x12cc20e84e509aa 0x3c020bec6e3151e 0x17fc56581f3125e))))))) (q (q (q (q (q (q (w 0x10ce0d9811900b6 0x10cc46b817d11b1 0x10ce08c85d500b6 0x24bc533894b0771) (w 0x7cc7808105029a 0x3ec1dcc8d90bfe 0x6cc08c805b0866 0x3ec2ea817c8867)) (q (w 0x2b2e02d81f31e22 0x2b2a0bec0fb02f9 0x10ce0d981190866 0x10cc48b817d1231) (w 0x46419a85d500b6 0x2b2e0598be48867 0x2b2c48b80dd1de1 0x46419a81b30866))) (q (q (w 0x6ce23187d08233 0x4664b381191345 0x4cc09880a115bd 0x3b6a050c6e301f6) (w 0x2362219c6e301f6 0x3ec78c4acb9bd2 0x175408c87f90dc6 0x10ce02d84329663)) (q (w 0x36d2565c5d51595 0x10cc56588d91cd6 0x2302565cb310232 0x230608c8acb0866) (w 0x2844608eef0995 0x2ac408c82fb00b6 0x30bc0198eaa9597 0x16c4f689190456)))) (q (q (q (w 0x16c17d80a10972 0x16c17d80a10996 0x27b457088b28457 0x2841158daf1663) (w 0x2b2c46c805b05f6 0x46417d80a11182 0x333a050c9a300b6 0x274a115c5ad0bea)) (q (w 0x28446089d38972 0x29c41dc89188143 0x4642ea805b02fa 0x28605088c10972) (w 0x16c050817d1e21 0x23044e988c10baa 0x17540be89ea8143 0xdbc45e411980b6))) (q (q (w 0x28408c80dd02fb 0xf4a050c9671182 0x3bfa08cccb51e06 0x2c6a08cc1191af2) (w 0x3ec4d740a18142 0xbec3818b3d0dc6 0x21521dcc7f90722 0x254c61785351616)) (q (w 0xee43fc805b0026 0x14d458543b980b6 0x1a263448760917b 0x22b645686151dea) (w 0x11143b5852f06f1 0x14be07d82fb16ce 0x12e4259887309a9 0xe3c29788ac90e7))))) (q (q (q (q (w 0x30ba297c70310e6 0x1abc45f88b1117a 0x22cc4a8889f0a5e 0x28402d83b91172) (w 0x26644e581188773 0x262408c452f90c6 0x29ca357c9c110a6 0x21ce37082fb0966)) (q (w 0x271442b898d0231 0x303c29786af10e6 0xfe41ff867e8a5f 0x12ac48984c1178a) (w 0x151c2bf84e5088a 0xee233fc1a514fa 0xee617d8a4106de 0x26644e585a512b9))) (q (q (w 0x23c42d246af90c6 0x21ce476882d11ee 0x1b2437587c709c9 0x5fe113817e915b) (w 0x106460a808107ed 0xe94456817f15f6 0x2844a886af10e6 0x12dc371805b01f6)) (q (w 0xffc6b9417f8772 0x89c3b0891d0cd2 0x111445684ab1226 0x23a42bf83a509ca) (w 0x242c37c89510e52 0x28402d817f123e 0xee425b80fb0dc6 0x7ce0f9891682ff)))) (q (q (q (w 0x3b820bfc3b902fe 0x22944548825115e 0x2c940bf42279142 0x1694492417f80b6) (w 0x25844e889a510de 0x21bc77044b792a6 0x326c6178961134a 0x24922d2c4b31a8e)) (q (w 0x13942bf85a5183e 0x5fc25b81f30966 0xee402d86e301f6 0x1be4647899a82ff) (w 0x7cc42b898d12ae 0x12de4a8892e83e7 0x5fc48c805b03e6 0x89c0bf8f110772))) (q (q (w 0x2ac472e836f0772 0xe4459e89ae82ff 0xbec07d86e300b6 0x34e418441f38e06) (w 0x32d46a5830519e6 0x89e2978825115e 0x36fc113867f1141 0x28402d8c7b03e6)) (q (w 0x3ec371817f0166 0x5fc0598c2910aa 0x16c37180fb1dba 0x137c42a40a18ff2) (w 0x2841b78e5b03e7 0x36c78040a182fe 0x268c558817f0142 0x346a050cb1b12ce)))))) (q (q (q (q (q (w 0x16c374417f81f6 0x28605086d70686 0x215c4c68ee112ad 0x3a241e34227938a) (w 0xd404080831d3a 0x15c57243b98066 0x10ce19f843289cb 0xee448c88e7044d)) (q (w 0xcfc02d841d02fe 0x10cc05042278142 0x14be1dc84e48867 0x16c050833f044e) (w 0x89c37187f8844f 0x16960188132844f 0x89e0508def044d 0x259a14ec29d1015))) (q (q (w 0x1b347614227844e 0xcfc0988f2d15be 0x3754729467f81ba 0x4dc0dd86af9016) (w 0x19fc07b80dd067e 0x21cc02886ae90e7 0xee40f9867f01ee 0x10cc050833f00b6)) (q (w 0x89c0f943b9844e 0x4cc01983f283e7 0x1b1406e84d7067e 0x1abe01883f28cff) (w 0x7cc06e84d70cfe 0x28402d83b90d8a 0x259c11384331662 0x1b5c53b41f39636)))) (q (q (q (w 0xbdc19f8a46844f 0x22cc6398bb48773 0xcfc4eb89b10772 0x5fc3fc43b985ee) (w 0x28419f817f883a 0x26144f2443380b6 0x10cc58d86e30772 0x31ba1dcc0a103e6)) (q (w 0x14ba219c5dd0d6a 0xee402d80a1067e 0x10f474d86908a5f 0xee429786e3083e) (w 0x2c0402d80a103e6 0xbdc050833f148a 0x15c4c243b983e6 0xee402b817e887b))) (q (q (w 0x16e02d80a1067e 0x2cc06d8bb51165 0xbdc4eb89b1061e 0x10f44f1833f13ca) (w 0x7cc02d86e300ae 0xa7202dc0a10772 0x1b8411287c9030a 0xc40288a4500b6)) (q (w 0xbdc050833f0772 0x9b202dcb9903e6 0xad41eb40a18166 0x6161a1822682ff) (w 0x7ce00f81d10f21 0xbe4275898b1251 0x8d2113c3110d9a 0x336c14ec29f0572))))) (q (q (q (q (w 0x1614079879b0f3e 0xac242868b07da 0x286c2ef82f1168e 0x84c5c48e4b143a) (w 0x10f61ff8ae88773 0x2522297c6c70621 0x23aa33fcacf1c0e 0xee41578227073e)) (q (w 0xc42113c60107a2 0x254c47589450742 0xee41e88937055e 0x89e30082270d8e) (w 0x13ac29a857f1e41 0xc4436586cd1e3e 0x14bc41488cd11a6 0x235c4a988e50746))) (q (q (w 0x16c1ad8105044e 0x14d477d84c08a5f 0x18bc1888ab50d8e 0xffc47283a30be6) (w 0x89c46b88dd1c9e 0x16c1ad81050a5e 0x25ec1d1867e844f 0x232c4b7821312a6)) (q (w 0x144c20e82271256 0xd6c09181270842 0x31141dc422780b6 0x14be49888d11376) (w 0x23641dcc5ff0771 0x14bc27e8a9f1272 0x13f44b8452f820a 0x16c113852f12d2)))) (q (q (q (w 0x13ac4c5895c844f 0x14be36386cd05f2 0x14bc4a98b431409 0x279c4ee84fd083a) (w 0xd6c0918127044e 0xe24703422780b6 0x114e10784528a5f 0x241233fc1270621)) (q (w 0xf4415788f912a6 0x19fe33f83a3073e 0x1a4647f83ff11e9 0x12bc18d80a70985) (w 0x1e463d9876919b6 0xdf23e4c4811a1d 0x16642ca83d7046e 0x21ce1ff8429085a))) (q (q (w 0xc62456c4070b89 0x19fc1ad48b199b6 0x254447a467f80b6 0xfd437c8ee69167) (w 0x22e636686c71b96 0x81c56048bd8246 0x24e44ab83190df2 0xbe436382e3117a)) (q (w 0x16c1ad867f00b6 0x2d0c4724227844e 0x16c1ad812712a6 0x87233fc22711ae) (w 0x2f0c393828f0f76 0x1ad42d785b11436 0xdf42e284650a6e 0x19fa45ec3ff0b8e)))))))) (q (q (q (q (q (q (q (w 0x89c09188d91172 0x1c9a091c05b06b6 0x14dc35a8a1b08a6 0x32ac1be85c50a86) (w 0x89e1ff81f10c26 0x2daa091c12312cd 0x1b9c091467f8c1a 0x1e7c14e87688247)) (q (w 0x5cc34580f30f36 0x392c50e82ef05e2 0xa761098b891be6 0x230618886cb0d11) (w 0x16a2312c6250631 0x48c58d48e78136 0x1e7400180f28247 0x32a43c3876f0f22))) (q (q (w 0x1c0c34447919b8e 0x24a4475893d15ae 0x254430a8b6b128a 0x24cc49889531dc2) (w 0x1a264848835125a 0x352497cd511221 0x7dc257872d0f2e 0xdf45d784c103ca)) (q (w 0x24bc344496f87fe 0x166c1eb468980b6 0x262e21684290466 0xa2c42a86891345) (w 0xe8c189428b92ce 0x254c55483128d13 0x23e24cdc0db0d12 0x36c4cd89511b3a)))) (q (q (q (w 0x3952091c1230516 0x48c4b3428b85f2 0x2ba445e41239562 0x23e606d8688917b) (w 0x48e58d8efd0245 0x2ddc26c845507ed 0x11ec3b086570822 0x1bfc38f81651e3e)) (q (w 0x1424094835b0746 0x11ee2b780dd0a0e 0x255c47d87031df1 0x263448c8ee112a2) (w 0x246237fc9c510ae 0xe9427984b912c6 0x13cc2b786ff0722 0x1a2455881230a12))) (q (q (w 0x48c06e805b08f6 0x13cc6a8891888f7 0x24e237fc4f31272 0x2944779476189e6) (w 0x251c6a58dfa92c7 0x266e37687290b0a 0x27944cd8c0312ad 0x27b44a888fb12c6)) (q (w 0x13cc4e28857131a 0x236437f876101ba 0x48c279805b08f6 0x48c27989e312ce) (w 0x11ee02d8b268247 0x1bfe015802d063d 0x3c023b0cc3d0e4d 0x66472841238246))))) (q (q (q (q (w 0x266e0688a3892c7 0x1bdc18c849108a5 0x1cac2ce8d870dea 0x114e3948df3168e) (w 0x2a224d7c34f0515 0x6841eb49b185f2 0x3bb24e9c2b91383 0x48c4b349e785f2)) (q (w 0x1b1c6e741239636 0x24be497847a93d7 0xc6c10386b9139d 0x2ac24e7c6df063e) (w 0x10646ac492f925e 0x287614783189437 0x1ca422986eb1c49 0xfac4c587b288a7))) (q (q (w 0x2d1c229831907da 0xe8c5e544538c2a 0x336c35f8f089317 0x371c3c887870636) (w 0x8cc76b47918dfe 0x165c2ca83d70572 0x8cc3d987908467 0x1614312820f0416)) (q (w 0xee430a84530906 0x36c08288c11166 0x22e418842b98746 0x262c4ae876d01d2) (w 0xee406d82b909c6 0xae61d1805b020a 0x1b2437587c709c1 0x240429a8ef91d82)))) (q (q (q (w 0x10744db822712de 0x1bfc1dc899913f6 0x21cc4ca42279d5a 0x8cc3c8445387da) (w 0x1894241820f0416 0x262c4df84530b0a 0xe8c08283b901b6 0x3a457742339d5a)) (q (w 0x253c4df876d0afe 0x89c36f82331316 0x89e1d1810505fe 0x2d62119c0e9139d) (w 0xc6433c895d040e 0x1ca45a3872b0df2 0xc443638c4a88a7 0xee44ae876d01d2))) (q (q (w 0x106411984448c4b 0x114c2bf86250467 0xe8c15c82271316 0xee449780db0246) (w 0x1ca2113c10508f6 0x165c15ccc1f19da 0xe241cf8ef707a6 0x8d611a804c888b)) (q (w 0xb8c3668c2d0635 0x3b542bf86df0622 0x89c2228bcb0572 0x11ec09181050772) (w 0x35a2113c92f01b6 0x19ac39385c50c32 0x1ae435e82ef05e2 0x89e11388548573)))))) (q (q (q (q (q (w 0x268a1dcc1f71159 0xacc1eb4227844e 0x1fe41138ab0888b 0xc62113c36f162a) (w 0xa1c144845399be 0x89e11389668c4b 0xc423e3c2130cb1 0xd3c45340a18142)) (q (w 0xd3c374487381b6 0x22b6559893c914f 0x16c1138c6d1d29 0x244406d89ae9167) (w 0x230623d82271166 0x26fa497c34f0625 0x22cc23d495d9182 0x30441a789109167))) (q (q (w 0x1db407484a1083a 0xd3c48f496f9556 0x15fc4b78b9b09c6 0x10a2271caab06da) (w 0x229c48c496f87fe 0x2aac1b6898f09c6 0x16c4ae88b31182 0x138e113847b0246)) (q (w 0x2442459c8a71249 0xdb4555887390e6 0x281436988b29183 0x48c6a888c112a6) (w 0x138e271847b044e 0x245a459c34f1b39 0x275c36a8d51114e 0x11ec113812309c6)))) (q (q (q (w 0x2e4435c8b88844f 0x89e1138b1489c7 0x2512453c1a51761 0xd3c60848c195c2) (w 0x89e1b7822692bb 0x3ca4c5c0bf1665 0x89c55849bf895e 0x1ca437b8d30844f)) (q (w 0x18144b749cf8e56 0x89e113896692df 0x228a219c6810865 0x20d449689330232) (w 0x89c5928f0093af 0x35444eb4a418246 0x16c1138123164a 0x89c0918b25160e))) (q (q (w 0x37462c84d493af 0x35444a28ae11146 0x3c3c4724a458966 0x89c09189d7148a) (w 0x354449c49d780b6 0x16c4eb88d9148b 0x291e520875c93af 0x246478080df096d)) (q (w 0x291c4eb82270246 0x12de5238f111562 0x11ea4ebccb10c55 0x37c4d74a479aa2) (w 0x23e445149af9222 0x29ce484836f069e 0xdb448c898f1521 0x291c4d78aab14e6))))) (q (q (q (q (w 0x290425b822700b6 0x37476249af9562 0x89c25b81230daa 0x269437685aa9483) (w 0x290402d8a44948f 0x251457088a29483 0x16c4d78a411aa2 0x290636a8a909147)) (q (w 0x2424522c34f19f5 0x29044884a73906e 0x2a4611384b71146 0xdb4474895d1201) (w 0x2574459891892bb 0x3744a888731556 0x16c1138a731522 0x21ce09184b71146))) (q (q (w 0x3a7c1b78a451141 0x21cc59886d50966 0x12dc11381231146 0x308c4624873935e) (w 0x48c25986d51482 0x2394376805b118e 0x26bc25b822711b2 0x2b72091c96710e6)) (q (w 0x2c6a113c2070cf2 0x17fc14e41238246 0x221c0f38302853b 0x2f7c0698e31096f) (w 0x165c68887288bff 0x1dbc3c385ff0a86 0xf441e982a50566 0xb2470245ff99e6)))) (q (q (q (w 0x21ce30488bc8593 0x20541e882071475 0xf42095c12b1147 0x4ac459c815180a) (w 0x1e6c4ca87688257 0x2f9c07981e703f6 0x34c05f86ff1036 0xb941e983050332)) (q (w 0x25760fd8be6917b 0x259a451c0571145 0x4ae23d81230256 0x105c3b78b5517f5) (w 0x1da43ef8215042e 0x3cc3cd879f0f3a 0xb143e68bb88fbf 0x1ca469083d70dea))) (q (q (w 0x1bc2c281991952 0x1f7e37f87df00ea 0x120e24284830e55 0x2ee24d7c1ff0c55) (w 0x1bc6548da30dea 0x1da43cf80f300ea 0x32fa51dca290e5a 0xd2c72a4a41817e)) (q (w 0x1e4426189130166 0xe4478f85350f66 0x242a3c8c1050e06 0x16141478791162e) (w 0x1afc1778b470e4e 0xc7c18d82e30d72 0x1e4624181230eda 0x35414780210ec1))))))) (q (q (q (q (q (q (w 0x1e6c3cf878d053e 0x1d8624180a701e6 0x1c9c3cf828f053d 0x1d8426186b7137e) (w 0xacc47a47618906 0x1e360d68dc707ae 0x130426180211475 0xc6435f82ef05e2)) (q (w 0x1ecc654878d0ec2 0x24423c6c4830dfe 0x286678f86cb1432 0x242c522c59712e5) (w 0x28641d1839107a6 0x5343c8878d0a6a 0x1e323c8c123020a 0xf4c0d288a5148a))) (q (q (w 0x1e44780478d8716 0x247430482b88f23 0xd2c68642b99226 0x170413583d09433) (w 0xae430483ff148b 0x1bfc4748913123a 0x2d1c2c086bd0906 0xc6c1718b170636)) (q (w 0x12bc05384c48573 0x21cc0f481fd1476 0x23a4489891d07fe 0x29ce24186ff121e) (w 0xe8c548c0db14bd 0x41415c8a73153f 0x396426142b9845a 0xb8c35f830d0166)))) (q (q (q (w 0x6944524a738696 0xc6c539838b07a6 0x22e41854aa98eda 0x3a43c6834b1173) (w 0x1e4415c8ef11552 0x5f215cc123020a 0xae4556892311f2 0x11ec095812309fa)) (q (w 0x246454f84ca82fb 0x4ac091817d0573 0x132e095891082fb 0xe84189811b1171) (w 0x5f409184cb0696 0x259c09581230572 0x17fc479411b90aa 0x4ae24186ff0f66))) (q (q (w 0x3c7c2ff86eb0b55 0x120c37f82e511e6 0x1f7a095c12b0a6a 0x1824520887303fe) (w 0x23fc34888f111ea 0x205440d812b117a 0x34c170412b8906 0x414451812a82fb)) (q (w 0x4ae23d8123045a 0xae606989af15d5 0x6b41eb809d0b45 0x1e7c10a829f0997) (w 0x262c65480f31476 0x205440d86ff0f66 0x1bac61142158906 0x14d47608ef90d92))))) (q (q (q (q (w 0x4ac55982b9042a 0x1fe423d811b020a 0x4ae2c28f068237 0xc6a08dc11b1345) (w 0x244215cc3190ec2 0x34c10a411b8236 0x252a10ac2e5060a 0xa3c68889f50722)) (q (w 0x120c39586f90dea 0x165c39486ff102a 0x151c1e98199035a 0x41410a85370a86) (w 0xae210ac11b08f6 0x1be417687290b2e 0x69445083911216 0x20c41e98199035a))) (q (q (w 0x11ec082811b042a 0xb8c50c8a728237 0x132c1b782b8842b 0x2c5215cc6ff0256) (w 0xae42a385ff953e 0x85617f8105042a 0x48c10a83a31e01 0x2f6a08dc47b0236)) (q (w 0x46c4b342158be2 0x28444f4411b90aa 0x48c36a8ebc8573 0x46c77e87f90236) (w 0x190424a89968237 0x36c58a46918c0a 0x46e08d84de8ec3 0x215226fc3f513d5)))) (q (q (q (w 0x35ec066411b8236 0x7ca3c6c7870ede 0xdbc0f9cbe7014e 0xc144c688151036) (w 0x4143c8c2e5170a 0x11ec08d84b909e6 0x74400f8a3e8fbf 0x29c45481ad050e)) (q (w 0xdbc1e983d117ce 0x206c2da848319e6 0x21ce1728305102a 0x16c0828791164a) (w 0x1f7c23d811b0972 0xd2c344447b9222 0x48c08d847b01ba 0x4da23dc36f162a))) (q (q (w 0x1a261a580df0d5e 0x21bc40a81f31035 0xb941828f0f148e 0x21ca0f9c4b9020a) (w 0x11ec59381f3029a 0x16e488811b00b6 0x15e429384df15f9 0x1a24238831302b6)) (q (w 0x13cc25984d709aa 0x16c788834b01be 0x259c08d812308f6 0x46e3048b5280b7) (w 0x3be20f9c4b51a15 0x3442d4447b871e 0x16e02d8b1a896b 0x3b2c04c81910f19)))))) (q (q (q (q (q (w 0x2e6226fc3d107a6 0xa1c73c405b80b6 0xf441e988150132 0x1e1c0d684448d13) (w 0x1a22357c1e70ed2 0x1a2600f881b014e 0x36723c6ce4107a1 0x33cc3c6479181b6)) (q (w 0x26245d088848f1b 0x1ca21f7c3ef07d6 0x32623efc6f70b02 0x16c578487383d6) (w 0x22e64d583d29147 0x1322339c6730e3d 0x292445148bd880a 0x51e2b081469147))) (q (q (w 0x169a451c8a31635 0x169e61283050a7a 0x194201ec03d0225 0x390a47cc1f503da) (w 0x124c03b49239ae2 0x228e451896680ef 0x2a224c4cd9907a1 0x23ca4cbc2f70666)) (q (w 0xabc4a649ab94a2 0x1836306837c855f 0x253617b833315fd 0x10ac21885fd082d) (w 0xbdc199830c8857 0x426084831e8bfb 0x2ac218fc2f91461 0x8943f549af8576)))) (q (q (q (w 0xd7e1af8be89477 0x28fe02486150481 0xf2523cdeb0625 0x33ac479403d8192) (w 0x1c841e688a294a3 0x2a265288aaa94e7 0x2a7e18c86bf0981 0x1e1a554c0230991)) (q (w 0xa245134aad834e 0x2b063708bce956b 0x38a565c1f11b41 0xbdc25c830f1bd6) (w 0x2b763b0830e95af 0x2822572c4f902ad 0x143402b849f1722 0x2bbe2ea841f137a))) (q (q (w 0x4d257ec1a10889 0xa4416881b901f2 0x15c286824d04a2 0x2a3471b8c1081f3) (w 0x7f401f80248373 0x12fc184402580ba 0x100469a85a680bb 0x11342a780cb169a)) (q (w 0xb460b586888523 0x8fa200c023110d 0x95c55845a78092 0x2c0619b8910951b) (w 0x2c1e1f583f10b81 0x87258bc6ff1069 0xf42592c36703b2 0x2a3455f4b318d3e))))) (q (q (q (q (w 0x2d0e3c889049667 0x2e8a532cb0d14c9 0x5b42d44b0d832a 0x29cc3a98b32969b) (w 0x1c2c7728cee9667 0xbec1938dbd06ea 0x2d563a98a728e17 0x4c5b3c6ed16f1)) (q (w 0x3a125b5cabf0c56 0x2e8e4438d43161a 0xd02556c1951559 0x28e44a04bcf8a16) (w 0x1d245aa8b6a97a3 0x1b546b64b5594e6 0x27b46d989e896d7 0x2f7e1a6805897b7))) (q (q (w 0x301644c8db31129 0x1ba4610c34d1221 0x29cc5ed86d509ee 0x1d4c53987491666) (w 0x36cc4f64c2994e6 0x30b66d980129857 0x2dae5398b6b17b5 0x2ccc5b583571809)) (q (w 0xd046168bd096d7 0x2dac0658bdb09ee 0x1d246148b3314e6 0x13de539875314e6) (w 0x2d525b5c3570371 0x2dac5024bd1945a 0x29cc3908bd11132 0x2dae27b8b551666)))) (q (q (q (w 0x308439081b90fd5 0x2ccc5398b5509ee 0x26641488a028373 0x37444db89cb10c6) (w 0x13dc5998a73179e 0x2d6a148c1b916d6 0xa4451c8941184e 0x4c5b581b90196)) (q (w 0x29cc3a98a730e92 0xa463718b8c8373 0x13de2a786490e25 0xd7a4ccc1b91345) (w 0x1a143f2435f8d6e 0xd7a3f2c7270e52 0x1faa1afc6f50dee 0xccc52349b78dc2))) (q (q (w 0x24424e5c87d10ee 0x272e4e5833f14ea 0x208442b8ba51071 0x1c9c59887149407) (w 0x1a841e84a478dda 0x1b8419346a18e4e 0x2cc60d38e8494eb 0x28d2599c2e91745)) (q (w 0xa244554b558cf2 0x29cc2c983d11157 0x2afa5b5c6ed0e4e 0x1bdc2524a47948e) (w 0x291c0094b8d8e56 0xab425a8304948f 0xf4c35c816d057e 0x1a04393872b07a2))))))))) (q (q (q (q (q (q (q (q (w 0x2f9a25aca730b26 0x206c1e98a3905a2 0x2e8e66d831a85a3 0xf4c7658aad020e) (w 0x2ccc01184c4955b 0x32c1828b7d0d7e 0x1ca465287e4898b 0x33420083048fcb)) (q (w 0x270615f89c0819b 0x21f2599ca8b1221 0xcfc4d84997932e 0x2f6e308823e97a3) (w 0xa401688290576 0x30861758304980b 0x18445584c27817e 0x275e4eb88f29853))) (q (q (w 0x2f4445083911395 0x2b043f548a1932e 0x21ea4e5c33f132f 0x4625e8c87d129a) (w 0x23a447b88f1105a 0xe2c1c78a111186 0x32c429a84c6985b 0xc1446e86bf188b)) (q (w 0x38b406884df019a 0x23344618f031516 0xf4c60282bb055a 0x28444d1848307a2) (w 0x291c61687030372 0x131e35d84c69517 0x137a616ca3512ed 0x10c44da4c4b960e)))) (q (q (q (w 0x26544fd80cd1dc6 0x3340118c44819b 0x1ed462582030032 0xad411680791e06) (w 0x6441e882ad057e 0xba435f830907a6 0x202a066c0d1060a 0x218c1dd8225149e)) (q (w 0xe3c3bb80cd1406 0x19e434f86a3185a 0xc1435c8b910e4e 0x2ccc17f80d102aa) (w 0xf441e982a1031a 0xd8c25c83cd0906 0x2a2c19f814d0e06 0x317a066ca4715e2))) (q (q (w 0x184430188dd1422 0x26220aac1b91346 0x225c30188911566 0x306447a43bb8372) (w 0x1ed6150833f12ee 0xcfc5098c1913f9 0x23d43378cf491eb 0xcfc1508da50f6a)) (q (w 0xf443dac60f0bee 0x5541dd89a31422 0x33452381b9079a 0x17042028bc2819b) (w 0x5f434f81eb147a 0x1bdc3958c270606 0x237435c86b50dea 0x32c4649816d118a))))) (q (q (q (q (w 0x16a42b48e6b0722 0xab4466889d1186 0xf4c15d82b5057e 0x120c381859307a2) (w 0x6e457889a3180a 0x3c9c488415594e6 0x3340aa8a4682db 0xeee17d8b2682ab)) (q (w 0x301a47ac3471cc1 0x1b6434a49778726 0x262636e8b228d2b 0x2c6a4fdc6dd1d71) (w 0x36c48845638ac6 0x15862b08e2293fb 0x2c3a501c6dd1d45 0x1b1c5364a138676))) (q (q (w 0x29b63818eb0949f 0x51a545c2fb1679 0x13f429441478722 0x1f1e2fa87c68a53) (w 0x27e2036c22d00d9 0x11fc47349f987e2 0x239e74e8c9488ff 0x93a2fac5f51bed)) (q (w 0x141c272424f8672 0x962018024961f 0x385a1afc6ed06bd 0x1b8c5094b238cfa) (w 0x93e370824e9427 0x92599c0d31c61 0xa9449140258182 0x1abe0fc86ae9247)))) (q (q (q (w 0xf4c1e880991699 0xcd417b8afe967b 0x2d343ec8e2c969b 0xaec15a88c91186) (w 0xf4434d8a470d36 0x1f6634d8af1019a 0x1be43938b551c55 0x291c479894d1216)) (q (w 0x2f92461c2b50d36 0x3341e888c301a2 0x268a066c7d90d36 0x1a6c0dc81551852) (w 0x1a6c0b68a4682ab 0x25ca0b6c0cd15e2 0x20a446487d9967a 0xf4412b82ad11a6))) (q (q (w 0x5540668a730b26 0x291c06688a082ab 0x227a450c1550d36 0x1c8a1c7c391071e) (w 0x2e4425a872b005a 0x36a225ac4830d02 0x1b84112832b01f6 0xf4419f83cd1202)) (q (w 0x2d1c5ec8c1c8e47 0x218c4328b3d1016 0x30d419548638906 0x1ddc43186e1044a) (w 0x2c542b48a8b0e46 0xf4415687b5096a 0xbec19f8593079a 0x2bc40aa89a30e06)))))) (q (q (q (q (q (w 0x28441c78a730372 0x1a6c52380cd1142 0xe3e3018b28844b 0x120c476882d0fb1) (w 0x20943ec88a4896b 0x13e462946e18906 0x2d1c18289570166 0xf4c0c68839167a)) (q (w 0x1c8e2418a730b26 0x1c8c37c82e704fd 0x12d43708569074a 0x2bc40aa833f148e) (w 0xab41e9818d1422 0x334112816d07a2 0x33634d8a730b26 0x5563408b8d1721))) (q (q (w 0x194a0b6c34b14a1 0x25bc48942258906 0x246424084f90466 0x1e3c4048155123e) (w 0x15fc2c984830dfe 0x1bdc35187268467 0x1bfc2c982250466 0x1ad434f8e74844b)) (q (w 0x894394872b139e 0x243c37f8ab3123a 0x2c9c0b688e9071e 0xab415f8a73135e) (w 0x2bc434d8a47056a 0xf441e981911346 0x244a0b6c0cd0372 0x39f2112c91f16b2)))) (q (q (q (w 0x137c456423383a2 0x28e4475892d106a 0x344066869b148e 0x5b60b68a110906) (w 0x5c40b78b470635 0x1a14107845282e3 0xe3e0668b2684ff 0xbb437c8b25159d)) (q (w 0x120c78187bb1892 0x2aac12b838f0dfe 0x5b60b683d31d96 0x5ac64986b90635) (w 0x114c23f86ac88a7 0x11fc55c86aa8d47 0x1bdc4be447f9042 0x87400580f28dc3))) (q (q (w 0x1ef4404879f02aa 0x55603c878f053e 0x2c52391c8891042 0x2f2c462479f82da) (w 0x1a1435447b58722 0xad41eb8bff0d46 0x17b43f547d98dfe 0x1c0c5ff86a290c7)) (q (w 0xe3c37f83910ad2 0x29cc2c9816d148e 0x155c3d948898d36 0x1bdc22e87d30fda) (w 0x1aac3d587af0dea 0x1a140d787270d52 0xf5c229888900e2 0xe3c3cf84830e1e))))) (q (q (q (q (w 0x291c539859302da 0xbe450c45578d36 0x1ed61c889110f6a 0x1fac1ff8b591301) (w 0x19e4340869f0b82 0x1ca439587f90d6a 0x32c4315815502e6 0x206c40a820711e6)) (q (w 0x155c15f82ad0f6a 0x164c37f84830fb2 0xe3c0b682570e06 0xe44539856915e2) (w 0x155e34d8a470f3e 0x155c3018a1113ad 0x1c0c3cf85690722 0x6e434d8a471346))) (q (q (w 0xab425a439194e6 0x11fa25ac3a507a2 0x1a8c317871f0d86 0x224c39182bf07ae) (w 0x321c6248207192e 0x12d42b48acf0eda 0x5b458a8a111042 0x291c12b8a730b26)) (q (w 0x2204066887f0d36 0x2acc44840cd8722 0x225c43d80cd0c06 0x1a6c52381b91422) (w 0x23c416888e8819b 0x1c7a23fc4830dfe 0xf5c351862f1672 0x325c33c8155057e)))) (q (q (q (w 0x321c3938e2b040e 0x242c37c8acf0eda 0x2a4424186ff0ad2 0xe3c25a80cd151a) (w 0x164c0b68b151422 0xe44523825714e6 0x16ac16841558d36 0xb9424186ff0dd6)) (q (w 0xafc22985a88aaf 0x120c37f83d107a6 0x29cc1c7859302da 0x1eac63386e08b53) (w 0x252c4ad87270d52 0x321c68c8685035e 0x16a40388075055a 0x11fc0aa85571962))) (q (q (w 0x2a441c785690906 0x284425a80cd151a 0x164c0b68391162a 0x1c634d8a4714e6) (w 0x1c455586f90d41 0x1a6c52340718722 0x12e40a68b34819b 0xe2c17c8071020a)) (q (w 0xd7c3f24155819a 0x2cc42418a730b26 0x1c43e18c7b00e2 0x265430185c482db) (w 0x5b21c7c3eb07e2 0xbe41c581551462 0x2f040384155819a 0x11fe50881d68723))))))) (q (q (q (q (q (q (w 0x25aa25ac5fd164d 0x12d22abc94b0df2 0x155c0648483155a 0x5b4059847f0bfa) (w 0x5540668a8d0722 0x11fc2fe8b1700e2 0xe44546816d0166 0x5b2066c911019a)) (q (w 0x1c406680cb1782 0x3363df881880e3 0x556017802d0bbd 0x2b720b6c10b0025) (w 0xe4656b816d05ee 0x1e9a23fc0e114e1 0x266442a44b588ca 0x95c4348cfa8ad3))) (q (q (w 0x16a657885690a12 0x17f618786cd19f9 0xf3409187530b51 0x48e1168af10e42) (w 0x33ea2d4c05719f9 0x378c37446a19056 0x48c06f85090d42 0x48e4d18af10ad2)) (q (w 0x48c4d1834f15e1 0x1a860598a388247 0x1b5437684b31845 0x1b86287805a8d47) (w 0x2afa391c34314ed 0x38ba3cfc75316ce 0x16c0c282570ea6 0x15a44888721079a)))) (q (q (q (w 0x23623d3c12315e2 0x1e9c0c288c70d46 0x244439083cd0dc2 0x1e9e0918af10ad2) (w 0x23940c28c6d1289 0x2bc42b489110f4e 0xf3402d87490246 0x25023d3caf10e42)) (q (w 0x1d4c48882571aa2 0x1eae1e6872100b6 0x1bb440a82270e4d 0x231c46f874911ca) (w 0x16c3d381850f56 0x1c840918af11222 0x30aa0c2c569079a 0x89e69689e91a5a))) (q (q (w 0x89c48f88b3127d 0xd0402d87530e92 0x15a40c28357150e 0x1c841e68af10dc2) (w 0x249a091c9a30246 0x2cc08941858e06 0x89e091819d152a 0x245a2b4cded0625)) (q (w 0x6e442a46e18372 0x140458086e88f4f 0x2b844f147ab8dae 0xbdc19b8bd28f6b) (w 0x292448d88b5196e 0x33923dac22b0f6a 0x33c407e84490a4e 0x1eac3da84f10966))))) (q (q (q (q (w 0x3f62ea841d0e42 0x1e9a3d5c7531241 0x1fe207ec12301fa 0x175420e80fd1aca) (w 0x3f609187a7020a 0x24843a989871235 0x236c0a68049044e 0x38458a42278246)) (q (w 0x89c4888a950f6b 0x29244f142278f4e 0x32f478581648fb3 0x15940c6895109b6) (w 0x248445d83d301c2 0x2f04280875304ae 0x21ee52489f28fcb 0x1f9443d822d0451))) (q (q (w 0x2a4c45d42298836 0x2f0412b87e59242 0x21ee27884b30ea6 0x292445a80e119f9) (w 0x21ec60883591782 0x13c42598d65083a 0x4141e682270452 0x3f4091822d0f4e)) (q (w 0x1d4c52489b281fb 0x48c07e82571372 0x89e3a988e081fb 0x1f9445d86cd163d) (w 0x1404113834d0ea6 0x2d9c1e9819d0f56 0x8a65248b1a844f 0x48c113834d8246)))) (q (q (q (w 0x134a07ec0fd0f4e 0x18aa113c3f70aca 0xd3207ec01301fa 0x30c089434d8f3e) (w 0x218411388b7033a 0x26d428081230092 0xd6452489f086b3 0x3f409187a7069a)) (q (w 0x20ac113889c86b3 0xbc014842e844f 0x1e7c3ec81228a03 0x292449d479f93ca) (w 0xd641a088dc8f57 0x13c4351834d127a 0x4c07e87a70f3e 0x406080870a81fb))) (q (q (w 0x3f21a6c6d5151d 0x16cc2ed40fd945a 0x1a8e1fa8d6486b3 0xca207ec0fd0025) (w 0x268a080c2fb0202 0x18ec3f640fd81fa 0xbdc6c9470b8c9e 0x1e9e2768a928f3f)) (q (w 0xf3443dc7491145 0x6e44ef48898e42 0x224e39088a29123 0x2afa07ec88901f9) (w 0x1d24449488980e2 0x3f607e89a28e93 0x2aaa449ca1b13b9 0xe34478489d9d4e)))))) (q (q (q (q (q (w 0x95c46b48a19152 0x22463a988910372 0x134a452c257157d 0x2f0411348ad87ee) (w 0x22443a9850b114a 0x89e53980fd0246 0x277c49b8db31125 0x6e44f08753179e)) (q (w 0x13ec50f8a730dc2 0x89c3fc86d501fa 0x1a8a0dcc3cd0e92 0x6e41a08123020a) (w 0x3f411387f909f6 0x1b245d440fd9346 0x1c0c1c5871e8247 0xbdc1d18a628373))) (q (q (w 0x86410b87ac844f 0x2eb210bc3190636 0xe4210cc2f7066a 0x35f42e24341866a) (w 0xd2c0ae439183ea 0x7d402e83908a17 0xe461ff8b4a80bb 0xd06488834115e1)) (q (w 0x3f4305805d185d 0xf8c0d7405d8026 0xa2404c8c93058a 0x2be439383d107a6) (w 0x17400980710dda 0x5b453985930682 0x5b61448b3c80bb 0x217c4e48b6b13fd)))) (q (q (q (w 0x9ac21e405d80ba 0x1d3444441af8be6 0x17602e834194e6 0x32d41e984531465) (w 0x2e2a1f1c6ff0906 0xa7607e829d07da 0x10f634684410949 0xa7c03c8805102e)) (q (w 0x1c465a83d30322 0x1ca437f89d30906 0xfac2e244a58b26 0x3c41eb8011045e) (w 0x206440b878f0322 0xee4107820b0d1a 0x1ad437a831b0632 0x274c24180710d72))) (q (q (w 0x129407e860b0dfe 0x5cc10786528023 0x1ae437b831b0632 0xa7400887270e56) (w 0x164c4e98b270dfe 0x2c9a008ca730906 0x29cc2c9801107c6 0x3c602e8b268023)) (q (w 0x6bc4de80f915dd 0x1ca421e834b10e2 0x19342e040f98b26 0x6be35a8d11080a) (w 0x205c0d780f90e4d 0x64414f8079100a 0xf441e98925054a 0x1bfc0388afd05a2))))) (q (q (q (q (w 0x3f408589a50906 0x6443128a2681f3 0x1bfc1e883d30342 0x42c47280f90906) (w 0x10644f640f980e2 0x26f42868057093e 0x182408588e5140a 0x3e607e80f90be2)) (q (w 0x307c393816d07a1 0x164c37686ff0906 0xd2c14c8b428217 0x2744168892508a6) (w 0xf4c45f886f134a 0x3e42c9810b11ca 0x445788a73148e 0x2462008c0f100ba))) (q (q (w 0x29ca02ec91f0832 0x18ac44480110e9a 0x12dc51e401190aa 0x34c0fc830881e3) (w 0x4c516801081f3 0x3a920b6c3410217 0x329455a41a18072 0x2d220d7c7270e52)) (q (w 0x1712107c2f304a6 0xd04009425393f2 0x323c37689d08533 0xbce2008b7c853b) (w 0x2c341ec809517e1 0xba401182f31a86 0x32c5be8b191696 0xa744378925134a)))) (q (q (q (w 0x2cc29740958682 0xa2430c8c8313ea 0x2d6c393853d0a9e 0xd0414e86ed185e) (w 0x6540ce83d10132 0xf661a0801307a6 0xa2430c8cbb1905 0x2d6c393853d0a9e)) (q (w 0xd0414e86ed185e 0xf4c0ca83d10132 0xd7c0d743e387b2 0x25406582a9054a) (w 0xf8c4378925134a 0x2640ce819507b2 0x164c03883d107a6 0x2561a0829d14e6))) (q (q (w 0x289c16288411b4d 0x6bc57c8a0a835f 0x18bc144861900da 0x1c9c29a853d0a9e) (w 0x4143768c2f16b6 0xd0414e80710972 0x6341e88099012a 0xa6407e83d3032a)) (q (w 0x2562a78e7680db 0x241c47e87411205 0x26a43a0899c835f 0x193c38d42999322) (w 0xb165188112853b 0x2a5a14ec54f0539 0x2c521a0c98d10ae 0x14c454c43d98712)))))))) (q (q (q (q (q (q (q (w 0x2a5c5f68ca687c7 0x248c6538a968803 0x1b45cc443d9ae2 0xd064e283408907) (w 0x100637886ef0801 0x127e4848ddf1275 0x1ff2252ccc9145d 0x17648f891300ba)) (q (w 0x12de42d81ab0fe1 0x9564e381ab04a9 0x14be30381f10475 0x164229ec4ad0985) (w 0x129a14bc62d052e 0x129e35585a10cf2 0x2c9a2c8c4990b45 0x177230cc30505ca))) (q (q (w 0x3324491462d8bee 0x32a418d4653853a 0x33243e7843c8d1b 0x3aa44fb46a3853a) (w 0xa9415a82990d46 0x33245f6429980da 0x6bc47b86a3812a 0x1bfc14c890511e2)) (q (w 0xf4c1e881950356 0x324458d406d80da 0x6540d58bed035f 0x115c1e983d11992) (w 0x1f3c3fc86db1cd2 0x4c12f862907d2 0xbe4701837700da 0x331a036cb15164e)))) (q (q (q (w 0xad414e8d71054a 0x233c47e42999992 0xad4467890488af 0x9f412f80fe8dab) (w 0xd0463f84a3173a 0x2afc76580951a6a 0x6540d382a10532 0xf041e983d11992)) (q (w 0x3fe58a87410e5e 0x654150865308ad 0x217459683d307a2 0x12dc12a8a491322) (w 0x3aa207fc0ff162a 0x6ac15089f70daa 0x22fc59683d307a2 0x3fe03680ff10e2))) (q (q (w 0x1ae43778c1b152d 0x1c5404581950a9e 0xf4c1e88cc90e36 0x29244c8885d165a) (w 0x9563d584b704aa 0x2ac44d680550495 0x1494308860f165a 0xa1c6418cc7109e)) (q (w 0xc6c18c8107040e 0xa842a786b90dde 0x1c6c38a8195034e 0x268c1e983d11992) (w 0x4c12a8b270e82 0x2aac03680ff0c5e 0x9a412c40559b82 0x3b414381d90c3a))))) (q (q (q (q (w 0xd9c1e88cc90e2a 0x321418d831906d2 0x15459382ed0de6 0x32e435140558026) (w 0xccc415406d87a2 0x2ac207fc2f71b72 0x1d0445282f71c7e 0x15602a8a491636)) (q (w 0x2afa12ac7410451 0x20b403642599422 0x96465e88f111ee 0x4c58a839f04aa) (w 0x156114873d00aa 0x1da212ac73d0451 0x1a8c490434183ca 0x1bfc5958915121e))) (q (q (w 0x250415684c488af 0x242449688351266 0x127a22bc3d108ae 0x127e524891b1656) (w 0x1d041e9819508ad 0x123222bc055093e 0x218447f895b0e12 0x18bc13585cb116e)) (q (w 0x2df45a587150b7e 0x2c641e886b905ce 0x2482135c9110196 0x2454418890f00da) (w 0xaa44e68b0c80db 0x1d943d882030576 0xa6401182f30b7e 0x1f0c5a583ef0e2a)))) (q (q (q (w 0xf4c0ca81a716fa 0xf4435c82e905d6 0x9ac03680cb1632 0x1faa036c4b9020a) (w 0x1540364195982e 0x15639b801308ae 0x1b617b8333061d 0x24a202ac0550451)) (q (w 0x22f2101c2e505ce 0x2f0402a426b8a86 0xa6614383d080ab 0x120a179c7f50939) (w 0x12fc129405580aa 0x2322187c5430a6e 0x35d222bc8ed129a 0x15442a448383fe))) (q (q (w 0x2f9c0fc8d42893b 0x128e2768cd4893f 0x127e5f381e7093d 0x9bc13981d304b5) (w 0x1c6c38a840108ce 0x3c2137cd710c8a 0x2f0c139c305016e 0x1c5438d86b90a92)) (q (w 0x221c13944019ae2 0x2f0c3788d5284e7 0x12de46a855488cf 0x131626b8ec909a9) (w 0x10fa12ac2551345 0x14961fa803100f6 0x294a2aac2a507a1 0x351230ec6f305da)))))) (q (q (q (q (q (w 0x25620fcc27303f2 0x2c32139c61d1c02 0x246c4c889c703f2 0x155452486ff07a6) (w 0x69e0d384448ca7 0x9c2222ca4911f9 0xc740ec81d100be 0x336c3b4843d0e16)) (q (w 0x2d43c3878f0a82 0x26744e687e5002e 0x1fc40bf8111021a 0xbfc65c8555034e) (w 0x187415a826e802f 0x22a441287870f82 0x5c0ce88bb115e 0x32e42aa81a71526))) (q (q (w 0x273424f8920802f 0x5c5088867133a 0x3a40d385551972 0x13b4259858b158e) (w 0x382434740178e82 0x9cc45c417f890a 0x5c32980171492 0x12dc63f4017893a)) (q (w 0x20b40ce854107ae 0x34d459888f711e2 0x2dc0e88768833b 0xc145f3831d018e) (w 0x227c54988e905ca 0x32e47658787033a 0x23dc478882d1662 0x13b44818ac701d2)))) (q (q (q (w 0x111425987410b16 0xae200bc49d002e 0x23ec00b87d90e82 0x1e9a00bcb27002e) (w 0x7d4120419d8966 0x71c767805a834f 0x5ce0b9881a83b3 0xe9c50780fd12f5)) (q (w 0x9a4513426f877a 0xd9c0b483d1050a 0x22aa134c6f30e2a 0x1bb439383d11492) (w 0x9ce3258a2a84e3 0x25ec477894912ea 0xad617b8a62850b 0x35ba15cca791131))) (q (q (w 0x10f638b871b0de6 0xe241cf814d1d6a 0x39a2222c535056a 0xbdc22287050e0e) (w 0x11162b6855f0dba 0x268c5d483371b71 0x111436486dd05ee 0x241415c88e4866f)) (q (w 0xa16142843d13ee 0xa142e886550ec5 0x1b9423f8333066a 0x1b242668e69066e) (w 0xad41c4839f088a 0x15bc2b2855f0ada 0x1b7465782f70a6a 0x363c6b888fe850b))))) (q (q (q (q (w 0x1b7417b8122856b 0x48e14280e1101a 0x48c07f8acd107d 0x48e657879f0dba) (w 0x1692142c03115b1 0x40c09942b98066 0x4ce3258b828207 0x2fc069830f06f9)) (q (w 0xcce1ff86091766 0x354a19bc0b50225 0xac4297443d9ae2 0x11fe2768d14888b) (w 0x1c9a242c4f11a29 0x38a2146c367051a 0x9741d443678c06 0xd621d4c38d18e2))) (q (q (w 0x380443b43598cf6 0x12de2b78dd2893f 0x5961ca80e102c9 0x11ea266c2fb14e9) (w 0x1f543f9447b8e06 0x1bbc31b87128a5f 0x18763698d288b4b 0x194e15e82ab152d)) (q (w 0x8fa2d3c6010b4d 0x8442f04655857a 0x1b1473445e18d06 0x1a8e22a88ac8d07) (w 0x36321d0c3a111e5 0x74457646d38c06 0x2b3c5a48727014e 0x1b56146801f0eda)))) (q (q (q (w 0x188c0e980a915cd 0x7c5a483690e4e 0x29c51e40a9851a 0x153461c401d803a) (w 0x1b861d9821883a7 0x2ac237bca4f1581 0x60a382c0b317c6 0x33245e141838a62)) (q (w 0x1b0214ecd71053a 0x309c25247078a36 0x1c2e05b8c20894b 0x90230dc61b0d81) (w 0x6a402185a3013a 0x1d062418d448e5f 0xa8a099c1f10265 0x12ec30d41e183c2))) (q (q (w 0xb9c38b8465094a 0x1540b642a39496 0x58a30dc4b90977 0x360a0b1c38d0752) (w 0x53c25a43a98c7a 0x1c5438b80ad0a3e 0xc6c1b4816907a6 0x1a22056c6f305da)) (q (w 0x182c099414f99e6 0xe2e1c5831082d3 0xa9a25ac1930b3d 0xa1c240451f9a62) (w 0x3bc0c7810c8e93 0x1d4e1bf8310831f 0x1c4a322c645133d 0x10f23cfc6f10a72))))))) (q (q (q (q (w 0x13cc26a41f983f2 0xb64141443d8966 0x1d046e147a78cca 0x51453647418e16) (w 0x1f0627e8c428f57 0xdcc3eccd310e55 0x1f9610e881486e7 0x2f0a25ac5470969)) (q (w 0x3c414e47f38906 0x2d2c011830881e3 0x1034196429d81a6 0xcb632d85611962) (w 0x47e767811f15b5 0x1c6c2a487e712f1 0x10363cf8d3516b6 0x15143fac63d1b29))) (q (q (w 0x203631e871a8ffb 0xaf435648198a8a 0xbec1bb48258932 0x1be4054482d874e) (w 0xb2c3bb8ece90b7 0x1b52433c39b0e06 0x2b6c76746d58df2 0x21de02b80fb0f82)) (q (w 0xc1406980bf01e1 0x33606685889113 0x2d9438a81e30545 0x309c07842a38de6) (w 0x22462bf8c1e81e3 0x1b6c3f58f2510e9 0x29244b348938dbe 0x22a63a78868913f)))) (q (q (q (w 0x21c20b6c16d10a9 0x12ec42a48ab8ea2 0x22be5248af0915b 0x20dc459c6e310b1) (w 0x2c540df8b20916b 0x20cc41585030232 0x16c66e833f115a 0xc4422884f004e)) (q (w 0xcbc1d389671d12 0xd44fd887505f6 0x51c52b41198066 0x1124293847b00d6) (w 0x13b427581cf0916 0x1544e18a8f0966 0x1ec01b811915e2 0x3f437280830102))) (q (q (w 0xbec19783a712ce 0xcc01a89fb10ea 0x9c4578411990b2 0xdc42780271aaa) (w 0x4644388967115a 0x22d419783a710b2 0x11f417d89fb10ea 0x20403d80350066)) (w 0x8cc8370106 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(8,1026937271796375576),(9,2064508),(11,9408659227290441883673),(14,119988322720104708374110214),(18,3726571090403085459461),(30,382828510462550021),(35,3837359656632314044433),(37,9740061028098951421956),(38,9740205143287027277828),(39,9740205152083120300036),(42,5704785945),(44,900821091886612632),(45,139653010686105),(46,6752319071826200821812),(48,10323059698186064803007398237336947566836132839428),(54,100617462030484),(56,69826572361793),(59,1260143205206608170497214324796108801478541316),(60,14942214005766452543494),(67,9224218816401005355167),(68,532372554352735999789439778950),(73,53332622319625),(74,68727060734029),(75,508966138500227081),(80,7785372775353124880469),(81,1605732),(82,72845197015620544632070284),(84,2576168096982800741274628516913158),(86,4612037335486569078839),(88,382836206641291283),(93,309515538076279680325013184518),(102,10884146518071693852718),(114,3570132465858263811203232050970677),(115,8154023897059201384501),(117,382823562593116179),(120,309510702373001221808918151172),(121,1252017190694215698),(122,1252030385236402194),(124,46732801318917),(126,8523808833),(127,1107986125794893864),(128,40878426354490770703382073526501834904),(129,65289890294415920385392776),(132,247718871904198665),(133,1135023662853267480),(140,9060171830),(141,4464612024227000295492),(142,55617081717386495095152791),(143,65591346981557735961862278),(145,1148535015250239645),(146,1148548761762881719),(149,572010485164548127),(153,563007134804320297),(156,3837377677625946963973),(161,46857153055948558150017808277369405452),(167,1967586870150014898543850309197830),(168,56825859922511189674983568),(170,57181517660167),(171,8191327264457341984921),(174,8892235968219786322073),(177,544751954856225219438200324230),(178,66498779261074249501352076),(180,563016480653156393),(182,116556755902488),(184,69822679605275),(185,52230493741087),(187,628949106676212739968446455986),(188,463926292661215268),(189,869299743993495686),(190,454910295165779973),(191,311994743918519630106273644550),(192,3726625148994528288776),(193,14966800539),(194,1139536614571597997),(197,14832083003),(199,247715023881969684),(202,140203907399782),(205,184663529318678545),(206,1013428127954018461),(208,83022322073625),(211,3837377660034230853640),(215,17113677920),(217,269896318663066720822047588356),(220,1139540462862295221),(233,563012082338209821),(235,1139514621720625180),(236,9371729704300569567366),(240,141570425950844524577784504902469338333188),(247,74960485212607560323104916),(249,1139531116745236628),(252,2535603287145373550777453458432006),(257,102266795630643),(258,486445941138989091),(262,1360489751789420792851608668341622488193613828),(263,69822948155427),(266,544996034964398150),(267,255039224581488765096761098244),(268,968378385771700377),(269,10846928735012546469922),(270,10847144907794660253730),(271,10847144912193109418018),(274,71939019177761330239701044),(275,1139527815995498653),(276,15032918041),(277,563006585048506409),(280,16624574878776449472577556),(281,1338767792904755858476653420265476),(282,5354813648654648176182131672875017),(284,2398315445104255746056),(290,534841180249096177520994607154),(295,69822587350208937536323718),(297,17282012691426659095524608977703845892),(298,140195786137625),(299,7583834153),(300,16106659885),(308,2535578522601710553129703453097990),(309,454916894383251476),(310,116004651442196),(311,9298019303495060914296),(313,68726255214637),(315,106115691405438),(316,68725181423645),(319,572019278774394921),(320,8707786544080223551645),(322,12349415559),(325,1139513522411446420),(326,572024226845179951),(328,7932928714643804045465),(330,163424406938748711427205283844),(331,131957436235947),(332,4362461223),(333,9372054006909886062790),(334,5704687621),(335,14794640053176776130566),(337,2535511673839626036084655653961732),(339,4169459613798752444461),(343,3726571101399275610120),(346,125355869315179),(348,972878684850651271),(354,6936791021106028027912),(355,122105640140007374858846224),(356,6936818041063988338828),(357,58337570702943275355152518),(358,1085464828586475654),(359,609124836751509062139663032454),(360,2877989348811915829254),(368,454892702778163205),(377,18610835004355367077211853694760435716),(382,619044377214654560521313239220),(391,141574248110181199457729880137267545161732),(399,103366643851285),(400,32439284318230),(401,8191322751510859112615),(402,855785096552431766),(406,626466878999102119137745543316),(409,2454421655249375191581341805477894),(411,144131132672335880),(416,973051398690409051113929097220),(422,9187451444438664528022),(428,508965588745117766),(431,314473947989597450677443067924),(435,4612231016111485255716),(438,56628808704041),(439,6510092317),(440,81917307691044),(441,21103786585559532820027335759324381190),(442,855787295844155546),(445,46733204037657),(446,3837377681477190885412),(453,1139513522210095252),(455,1026887243077804068),(456,454910296507981844),(464,139100905971756),(468,563012082606710820),(471,869299743725060230),(476,3837377684775725506565),(477,12550823990),(481,1148522920622030982),(482,869292046204256390),(485,4612235519711112863829),(487,508960088569258009),(492,103916399665180),(494,563017030879158357),(497,14966554779),(500,67),(503,116558433640501),(505,1613958),(506,199),(507,1728646),(512,170159130006028912433743596102082615099396),(516,11953868503918762827780),(517,11953940561512800755716),(518,2535581008457013749381908014841902),(519,116561924391109),(520,125358017413317),(522,21878079559),(523,21878325319),(525,14362935495),(526,15436677319),(527,15436792007),(533,12027822115598904098824),(537,4685981958661636603942),(538,163418362162049664093891117060),(539,7932955736791659724959),(542,990910129816936596),(543,72543814291110806080848008),(545,14942340130748496445506),(546,508962286250303526),(547,1679494),(550,563000536660877337),(551,1794182),(552,1925254),(553,69822679621663),(554,128657491853447),(555,76471421103678956757155880),(557,53332622811168),(560,1416251145683230387555718943855657895103545350),(563,119688268305301607734149186),(565,2576128492272046993798200480104454),(566,828755249295925287),(572,69827377856604),(574,837765198806908986),(575,1013430876867567812),(576,459406197741830160),(577,119989614136321549866778630),(578,1121517267924459716),(579,1080987069898653896),(580,16040960191),(581,1144037465621479582),(582,619042866131027395395489865862),(589,12396644407632368042000),(590,14227611673),(591,7859155248046590361624),(592,999917878962077846),(593,9408947486809692741830),(594,20771337580030681127386421645872775172),(595,42374213577169033840686215346713395232),(596,6789194545578533593127),(600,1787978535727161362),(602,436900846605951005),(603,9335178530960543539357),(605,116556756066369),(610,70730610029136197289484436),(611,445906946349367316),(613,53332488495121),(614,8523251548799699968166),(617,990910679573217414),(622,508960090381066257),(623,279804977133430560325644820486),(625,572019281995685929),(626,972888031773270150),(628,4686022464115415654420),(635,563017030409297997),(640,57179973951495),(645,8892235966570518880409),(655,1416251145018555525099057819221079660219727878),(658,1080987070368391303),(660,8523364146487770816665),(661,5071211538142560840257239738966194),(662,56826376431345803499569292),(663,2761029),(665,9224362949179656364115),(669,572010485097168925),(670,50583642480660),(672,8389353501),(682,4362461229),(683,102266796236867),(685,1139540462862295213),(688,1139536614504374429),(689,139103053717600),(691,68725986992187),(692,846777897163399252),(699,68725651447828),(701,549493036313698323),(702,86321931657300),(707,1576329145188302878),(708,13503584176538450182190),(712,508960090381090833),(722,68726658211932),(723,3800358068347996520473),(724,564565947767651419570452988041),(725,8187830322),(730,12214222855),(742,132506520682669),(752,4169432591649152032809),(756,75264709028462819206832230),(757,9408947495606859382950),(761,486445391383535689),(762,486445391383207977),(766,68916741670850389626757268),(767,1139510222869700636),(774,3726656680789190975524),(777,4169419070954866581545),(780,12214247444),(781,8523522113),(782,1121523314298626201),(783,549500184615862322),(786,69822679752751),(788,7),(789,1867876),(790,4464621033075656900646),(802,4612194982365254492201),(808,2271899778577775274351287710793772),(809,18777495598732707710884511605890203654),(810,4169432557562143842312),(812,495453140528439334),(813,1139539913710731452),(814,129207985799341),(821,486445941139071012),(825,9335178522163913654445),(831,2048763556028991764277431701413894),(833,9224425999028509573298),(836,1582191376817089912561127653548038),(838,436899745081212959),(839,13503584177088541573166),(840,4169419077551936512045),(842,1148547113099509926),(843,9187491964736656031880),(844,1144046262788374702),(848,9999671349),(849,8634067138275356352716),(850,869298094457921684),(855,132042519677083008819631920249563324235782),(856,14462814868921438257198),(857,1085498366040080493),(872,16712130686),(873,4464621031976010686509),(874,2576029445582633020405649082851334),(880,9408807857626910466201),(891,1040435979876753577),(895,450567),(898,756686657792958517),(899,549493036850831410),(901,3556974611),(908,4612172464368527310916),(910,1139536612960370788),(913,1121531561441157273),(918,14794586003383372529668),(919,31435650392684366317953041),(920,572019281996062758),(928,2535603288355000400717226486996998),(931,106115490046133),(932,3763455573550944206864),(937,869297544567865492),(944,99516071190556),(946,14351864145614343290884),(947,14352044320389790793794),(948,14499438098204019703812),(949,139653010940059),(950,3959873558),(951,14610172612439680614406),(952,14794766178158820032578),(953,14351918195407746891782),(954,414377898519330841),(955,9224218816401341014189),(958,3252489),(959,3318025),(960,3350793),(962,1801489334609272850),(963,14462598659850004201478),(964,21103969166863673719611631572235714566),(965,544994935452770340),(966,2150175605558407404426254113677318),(967,15089787958356128956422),(968,828761848849604761),(969,3219781),(970,3252501),(972,3350805),(974,3252503),(975,68726725288027),(976,3219739),(977,193140408490553001469529890820),(979,8892362073958161686668),(980,8670825501939333521581),(981,9334908288042517389469),(982,1582191373794443236556237485244420),(983,3350817),(985,6174711875),(986,117110136283164),(987,3350821),(989,3252519),(991,3350823),(992,64987179224166896868991112),(993,1677885447),(995,495452590638030889),(996,2109623169076116712805080313872400),(997,9076798001593969721415),(998,3350833),(999,79),(1000,207996898847158477818741964804),(1001,3219805),(1002,3252549),(1003,3318085),(1004,2576145822525718156970339017555974),(1006,3252551),(1007,8523620443),(1009,3800358072196287201288),(1010,88859811125193400740282402),(1011,14499618272979467206722),(1012,7121298999747529670705),(1013,1884262),(1014,15053020595190753755202),(1015,16980123774),(1016,2147688455),(1017,17614319690372888063741562890643193862),(1018,4612194980716792684564),(1019,105785658232688023620026398),(1020,214),(1022,4612194980717128228884),(1027,93546062451159088094922321490890741462446933677228036),(1029,95668115996806),(1030,68727060865116),(1031,990909028023566470),(1032,2150158272886626212480041504374800),(1034,3691421734),(1036,563012082607071317),(1037,3691421718),(1038,990909029164671124),(1039,58337570662409229239976070),(1042,4169450606599229218833),(1043,1260140483612286810789112826616193675690033156),(1046,9224241334949502181546),(1053,1416263395516071695166875080784786096824303620),(1057,1112493574183149722),(1059,549497985189953586),(1062,58337570675921678262050950),(1064,1148521271623344298),(1066,1736788),(1069,314456719431451236076594831366),(1073,1108016363505762406),(1075,76471679376111494430400646),(1081,2048733844862700471540044466937860),(1083,532374972536421128722632089734),(1085,139654957310144),(1091,14647012061241271173124),(1092,309510702373001221809254014982),(1093,163421989087109479419942584324),(1095,58337681405925716353351833),(1096,14966317181),(1097,1112507314521120862),(1101,1697253593662491852804),(1102,102261359812649),(1103,12885696537),(1104,851283138406875164),(1105,17047486656),(1106,16106659881),(1107,508960088569225245),(1108,139101174030448),(1109,123708011241596),(1110,14228119617),(1111,10201342017),(1112,14499438109750233972740),(1113,16577388679),(1120,9297978738107293810717),(1130,20771479616322655426023469252228661254),(1139,4361195967071186534164319375302816),(1145,1409068),(1146,106115020071065),(1148,18611402986106112290205841887171256357),(1160,1474612),(1175,1121499673456222356),(1178,1071983719337214118),(1187,32439284391977),(1190,1139511323186798761),(1192,4362444841),(1193,69827377766485),(1198,55529028624429),(1201,123616244075262640916799494),(1203,1572928),(1206,436895898602283033),(1209,8523595835),(1211,869294245496037524),(1216,1638472),(1217,30239925542947),(1218,15369666760),(1220,1148520721666203798),(1221,50583239565331),(1223,16712130662),(1225,3691323427),(1227,7010591510958326489190),(1229,46732935602205),(1231,4169450606598088400937),(1233,2031736),(1235,193138595433910014896731455492),(1237,16175112236),(1240,139100771778741),(1243,16577388646),(1247,10256772556582583205911),(1248,62126769283089),(1249,954858789118541908),(1253,7010587004609315938406),(1255,314470925601220898813535977478),(1257,35736879603729),(1258,4169401049959085973529),(1259,9335178522162772082732),(1260,103366442524693),(1267,1139545958205792390),(1269,999917878962077875),(1276,250093812170447533423001124868),(1278,86321931657268),(1280,83418980732527781374738439),(1281,140201826934967),(1288,7583834157),(1289,968380035307593881),(1290,508960089374457885),(1291,4169432591651031146543),(1294,61026586738735),(1296,8523224525002375504008),(1297,1121502422235496621),(1298,1582186420220897410657437207363590),(1299,2271823009066154195719340926566406),(1300,15089733908562725355524),(1301,8389492795),(1303,2150158270771006118228631549427716),(1304,103366241173525),(1306,130857387352233),(1307,10133889074),(1308,3691421716),(1309,100616656707686),(1310,14647012050793696116740),(1311,4464440855001540362265),(1312,46733808017427),(1313,828759099802067089),(1314,31435797993673399111884837),(1316,6510092313),(1317,3959857172),(1318,55528894382121),(1319,127005875396777),(1320,102816686710828),(1322,3837251552646923583513),(1323,10469515289),(1324,29140413947945),(1325,563003286043729945),(1326,18278994567686642679536689850850869254),(1327,846776247090618516),(1328,7971266780119782930207345771823140),(1329,959370086871089309),(1330,727940178934492593807220350984),(1331,32439150157865),(1332,68725181472797),(1333,9076798001594171441305),(1335,9335178530960543547549),(1339,1121531561441165465),(1341,436900847075991581),(1342,436900846606229533),(1343,116010826244244),(1344,8117540287062052610196),(1345,1139516820946329748),(1346,9335011874132884627609),(1347,1121523315103834265),(1348,101167216934956),(1351,9076770979996407218326),(1355,2150158270771006118235229424582662),(1357,3320549056651515330583),(1358,869294245227577480),(1359,414377899526119462),(1360,83014805782536),(1361,833265447134036008),(1362,1107994371125469286),(1363,959370087072440473),(1364,414377897445457925),(1365,1523770),(1367,106115422945461),(1368,1376296),(1371,7121222428107295891592),(1373,1085462629294850184),(1374,7121258459103539544200),(1375,1966192),(1377,436895897662758932),(1378,127008023060646),(1380,68010047216041584393093256),(1381,508963389520060457),(1383,3959873574),(1384,900812293511520361),(1385,62870636635070971071570060),(1386,6789226074075802443912),(1389,869295345141883030),(1391,74355727132375418508853392),(1392,69827377766429),(1393,8301940138067320078360),(1394,8302034750497363517593),(1396,544992186539212836),(1397,30240126828564),(1400,1245208),(1401,2292174757820739162940200003551238),(1402,8389361723),(1403,1876102),(1404,69827377799213),(1405,8523368657784919367830),(1407,1139511872942653613),(1409,9408668240540568117401),(1410,131945757745184),(1411,59380608049219),(1412,5132016670342313305401236894490772),(1413,990910679707459732),(1415,959377232891158662),(1416,8191322758108935512214),(1417,4169419070954866581540),(1418,1277980),(1420,46732801359897),(1421,1835104),(1422,88521223381088),(1425,21103786620226387650127486045204455430),(1427,1490998),(1429,46732935602201),(1430,1148522920890466438),(1431,16980582464),(1432,62126769250321),(1433,118780356360881986638880774),(1435,8523395679382683590806),(1437,4685981960860727042128),(1439,3837107435809445978117),(1440,8389361715),(1442,37782658542155949037494313),(1443,8523595827),(1444,69822948196394),(1446,1139511323186798745),(1447,653663775507530689626870317060),(1448,12961311734124079252163651856108781572),(1449,499958389490360388),(1451,972886381230612575),(1452,1071983719337238694),(1453,8523849836),(1454,4169450606599229276177),(1455,4169450606599229415441),(1456,436871705521192977),(1457,4612194981816908029993),(1458,3959857188),(1460,1582191373794258791636246970105860),(1462,905324691983769753),(1463,1085478024068276377),(1464,463926291855884326),(1465,1318977),(1466,69822587350213885338714246),(1467,1139531116543770772),(1468,68727664943205),(1469,9224241334949502181530),(1470,46732801245209),(1471,4169428086949006385193),(1472,8389492835),(1474,3691397127),(1475,68727060521005),(1476,56628540227625),(1477,463926291654434857),(1479,4169432588350818664456),(1480,69827176570983),(1481,554002134774620196),(1482,4612172464368527310884),(1483,3837377657284981891077),(1484,2080894),(1485,136903627710648),(1487,16980598910),(1488,382851052867067929),(1489,14499438109749160230916),(1490,7932955738440927092889),(1491,328785314934104084),(1492,137455463710854),(1493,3578997135614385790996),(1494,7932955736791659724953),(1495,454914145604149268),(1496,62126769381408),(1497,3837377677627759034388),(1498,3726679198787327729684),(1499,10323015092612445390802234088533407480576980598788),(1500,123314344747336099095494722),(1501,1121531560635859097),(1502,7969961829224420925593),(1503,32439150026777),(1504,4362313753),(1505,14610298737421724516418),(1506,508960090381426720),(1507,4169432588350818648072),(1508,3579051196402905620505),(1510,53330676416541),(1512,76471310360148176395403288),(1514,7859159753297432559769),(1515,35737148137504),(1516,9999654962),(1517,4464620998986635198472),(1518,869292046472691846),(1519,9187379368149975875736),(1520,414377898519330836),(1521,454893802491289620),(1523,3691421732),(1524,67626139820052),(1525,563003285440184340),(1527,9187383881097264046233),(1528,382835107532316680),(1529,869295895300251796),(1530,7969952814327645249689),(1531,116011094679700),(1532,7969952814327913685140),(1533,3837359656632313847816),(1534,30240126844950),(1536,4169419053361002782728),(1537,102816485318804),(1538,756671265435557895),(1539,869298094323605652),(1540,68727664812061),(1541,68725986779165),(1542,614085967448973804700899147924),(1543,53332018634781),(1545,1121499673456353428),(1546,628947897159993720095179522198),(1550,66497856833785376866992273),(1551,8523849822),(1554,68725651185684),(1555,5704687635),(1559,8523849820),(1560,1040449724912951465),(1561,4169450606599229481008),(1562,12282175639),(1563,12913153249393420517396),(1565,905324691513983129),(1566,67626139820100),(1567,68725651447876),(1568,3984965149814423920681),(1571,8523726907),(1572,69826572509243),(1574,9076793500193768792262),(1576,74355948497810652570968233),(1578,2271892346101135253292025345753104),(1579,16980418604),(1580,14832099453),(1581,3837377677628765667349),(1582,139104126631980),(1584,55529028624425),(1585,139101174423733),(1586,76773910849008106535108666),(1587,4685981960310971211824),(1588,53332421550100),(1589,508965588745101348),(1590,56628540252201),(1591,572024230469492830),(1592,869290396399935622),(1594,119687825596956837415600194),(1595,96768365756455),(1596,792726452277010485),(1597,5704802324),(1598,30239925461017),(1600,936859236700323909),(1602,32439284260889),(1603,69826572148783),(1604,486447590608248900),(1605,69827176439839),(1606,69825498406943),(1609,69827175915551),(1614,499956736397221924),(1615,563017031214661709),(1616,52232909922324),(1617,69827176570987),(1620,53332488216599),(1621,481942341511651369),(1622,436879402505281544),(1625,8456634464),(1628,4362330137),(1630,8855288435223476666396),(1632,16174817376),(1633,17114734688),(1634,68727664812117),(1636,8389353557),(1637,3984965149814021595204),(1638,3984951634066867298345),(1640,554002134774620228),(1641,4612194980717128228937),(1643,959369537115234457),(1644,9777152703221035737092),(1645,14499438109751106387972),(1646,9076622342513851834518),(1648,29140413816857),(1649,184665178854596613),(1650,68916889258322026468835528),(1651,3726625148993387438105),(1652,38387305919409498479984711),(1657,6510092319),(1659,7859258841836089974932),(1660,990910679572963476),(1662,8412688192243150422164),(1663,436865108451442708),(1664,1126035161202991282),(1665,1260133678297417632908114007417335278865612804),(1666,4169459609948582707241),(1667,3578997142212260896793),(1668,69826371108955),(1673,21103786600415719543054219865393070086),(1674,990910679707459780),(1675,982954919263072627079889969158),(1676,62126769430560),(1678,74356907868128918665347224),(1679,34156213156237184223019041),(1680,508960090515644448),(1681,106115154485421),(1682,534854480019477860843445330018),(1683,4381515518200931488604199255318626),(1685,572019281996062790),(1686,136903627808952),(1687,4685981960860659884105),(1688,2576145827663652890332513010057222),(1689,1121531561441304760),(1690,8389533803),(1691,15973802119),(1693,4169419053361002782758),(1694,3984965149812410720297),(1695,563003283292266521),(1696,486445941139087396),(1700,6789090952341407989793),(1701,53330676359185),(1703,572025878663110689),(1704,35737819324457),(1705,119688268377364150849486914),(1706,968391031162069145),(1707,8389402715),(1709,382819713698390024),(1710,118780098020886115820675078),(1711,973046562987099060803037364230),(1712,136904701427878),(1713,103366240133141),(1715,563003286044188704),(1716,2150185509078721673959301611405318),(1717,119989614136321548591611908),(1720,8389484589),(1723,468429891147571236),(1727,468430992672432175),(1728,68725651185700),(1729,68726724927524),(1730,68726255165485),(1732,18777556473198315224145453590945931270),(1733,3984965149813551693844),(1735,8389484645),(1736,454892702174224403),(1739,328791912003870725),(1741,103915996815404),(1743,16711024704),(1745,970583378695953346030236467206),(1749,1139515171880214682),(1750,17114800224),(1752,16711688318),(1755,609131183870347988869542273176),(1756,1107986675685277831),(1757,508963389520125997),(1758,5071211536932491250450796998221992),(1760,17114816570),(1761,119688268377361402070417474),(1762,436900845800628241),(1763,436899746289295377),(1764,68916889244808478203642004),(1765,12148170810),(1766,103366442524730),(1770,9076640358562769789097),(1771,1067415241476603984),(1772,572025879736918108),(1773,57430765657770610398552216),(1774,1121502422638190758),(1776,3837377684774920298501),(1779,35737148153893),(1781,99516339626008),(1782,99516339626068),(1784,12148170806),(1786,102816485318677),(1788,119988322805682997972582406),(1789,21104029984379203205912739140348280838),(1790,68726725288013),(1791,68726255525965),(1792,117110539198621),(1795,103366643851412),(1797,103366240927802),(1798,436871705521209361),(1799,8117526766917590098068),(1800,3984965149813551734804),(1801,4464598510128509558804),(1802,4685981961410013003867),(1804,21103786607843360405955800021114101766),(1805,50583239335955),(1806,3837377677625947004933),(1807,414377900465627161),(1808,3984965149811403948052),(1811,846779546632364180),(1817,10133889077),(1818,68726725288021),(1820,16980582526),(1821,30239120105491),(1822,8117414157133011845148),(1826,3837377660033761067016),(1827,3984965149813551734820),(1828,3837143469554602901512),(1830,563005484933226569),(1831,563005485268770889),(1835,846777347407552660),(1837,117108257234972),(1838,100617461899412),(1839,1062975420369567944),(1841,454914145604223049),(1842,7859159754946901352605),(1843,17614096554156082120614530692296097798),(1844,9224480051020600803506),(1846,119857371897885),(1847,3984965149811403989012),(1848,58337681405931214381228185),(1849,869298094323679385),(1853,9187478466035421749398),(1854,1338767792904755849467804898082820),(1855,71335257280268613717442733),(1856,58337681405925716353327257),(1857,855785096552431639),(1859,62128917061649),(1861,139103053717532),(1862,972895729294401689),(1863,139104127590444),(1864,990910679707459718),(1865,4169450604950028886052),(1867,16845856894),(1868,1837537923575791646),(1871,1108004270019068039),(1872,9335178527112722489501),(1875,55529297059881),(1879,102258138390553),(1881,57430765657765662059315344),(1882,121510330073116),(1883,5172559199072495879951453772742790),(1885,995357646566006816),(1887,4169459609948582846505),(1891,118211795673241),(1893,7583834159),(1894,4381532844222661455497714086346886),(1895,869290396399902854),(1896,42208120937321059761590064915854639254),(1897,524947030216845904905967476884),(1900,8523251546599669833878),(1908,136903761535060),(1920,10469777473),(1925,125357748953229),(1926,14564368537),(1931,126455314186407),(1937,6789090952340601839637),(1940,53332690051137),(1942,55616823408919120069165201),(1943,120960574455942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128c0918f011635 0x259c1e380551386 0xcbc6dc8af10662 0xd40198df119ba) (w 0x20c040807b006e 0x48e08c8363106e 0x194416c86171cfd 0x5840c68d2110d2)) (q (w 0x14e4524883f0732 0x23cc31784650a6a 0x7e438a87170e82 0x34fc1828b150166) (w 0x2c6c425857f0306 0x13b42778af109d6 0xcc5478d550966 0xdc422884f004e))) (q (q (w 0x1bcc1b188370106 0x464091883305ce 0x48c1bd8832828f 0x48e0a388550232) (w 0xecc275889110e9 0xcec19583250d9a 0xd401981231046 0x2b92091c837006e)) (q (w 0x2e64662885d0b16 0x259c02a88230216 0xdc0a388550246 0x46443886f3106e) (w 0xf4c7918a4a8217 0x2e62091c0310066 0x21620a3c0fd0e7a 0xcc46dc410b8216)))) (q (q (q (w 0x21820dfc8371be2 0x1ccc43641cf8b96 0x3c02138cb990216 0x42c41b8361044e) (w 0x89e13886e512ce 0x89c66e8ea71065 0x46441b80350066 0x95c4154271845a)) (q (w 0x20dc02a8823067e 0x23cc2b78ea086c3 0xc0c5e681ed162a 0x89c66e883305ce) (w 0x8b413882bb10c2 0x46441b80350066 0x21a41b089c30dfa 0x259c0858b990e6a))) (q (q (w 0x89e03d80830102 0x1dbc138c48310c1 0x15bc65c8b651d42 0x2dc1eb8b15055a) (w 0x2cc40d588f30186 0x2bc417383cf060a 0x20ac07f833f1066 0x21a41b089c3044e)) (q (w 0x211442780270e6a 0x20dc041808100f6 0x2e6437e89670232 0x1cdc42e40ff8216) (w 0x42c5cc80ff044f 0x2bc40d5822681ff 0xbdc419812307a6 0xcc5cc80ff0656))))) (q (q (q (q (w 0x42c08c8837006a 0x99c05440ff92ce 0xc145a483d116ca 0x20cc37c8845004e) (w 0xf1c19782e305ee 0xcc4b380ff0e42 0x20dc0418081006a 0x2bc2054c11906c6)) (q (w 0x215207fc33b1632 0x20cc08c82e71632 0x2c52091c0a9037e 0x3440968227837a) (w 0x48c41183050166 0xb9c42a80ff0062 0x2a40df88330232 0x219207fc8370066))) (q (q (w 0x1c7c5c884890bda 0xcc096813509a2 0x48e01b80350062 0x219453784890bd9) (w 0x2bc46708b91162a 0xf6c1f088690246 0xcac19286cb0e9e 0x20cc01b80350066)) (q (w 0x23cc19688608247 0x2cc1818a6703ea 0xe742b782e7060a 0x20ac5788ce1162a) (w 0x3fc09183390676 0x20cc173810b106e 0x46437c80a9037e 0x2e6439c810a81ff)))) (q (q (q (w 0x20dc45980ff0152 0x3fe69b88648153 0xe1441982d112cd 0x211442780270372) (w 0x42e381871f0152 0x37c08cca391065 0x122c293843d0166 0xcc54784a10db6)) (q (w 0x21640548081006e 0x6fe51c80a88247 0x21a2196cbd7105d 0x159c4388bb10e6a) (w 0x259c1cf83111b96 0x27f415c834b1056 0xd2c415832d05fe 0x6340e689fd0572))) (q (q (w 0x48c42a808100f6 0x2c6c4b3805b05fe 0x2c545ab8a7c8573 0x259c15c812f13fa) (w 0x2c6c01b80310066 0xae617f812310aa 0xdc0198b570b3d 0x6f458a8547065b)) (q (w 0xae41a38135031a 0x215458d80310066 0xf4c4b342b98246 0x151c58a81bd065f) (w 0x63409188551636 0x48e58d818d065a 0x19bc131828108a9 0x23cc32d81850ac2)))))) (q (q (q (q (q (w 0x20ac38281ed10c2 0x4ba0c2c0a90106 0xae441981230d42 0x48e05480310066) (w 0x98e07781970219 0xcc36287391829 0x14ca140c081006e 0x170443042b98d86)) (q (w 0x42c2eb862f0cc2 0x21c443483190d6a 0x224c5a387290e56 0x21d44b9847d183e) (w 0x1b7c36d83f90fd6 0x20403d8a8f1a2a 0x12842bf80a90106 0x21a2085c0370066))) (q (q (w 0xa0474f874f1126 0x1542a2883f10e2 0x14d458d810b10aa 0xdc01984a10afe) (w 0xa061cc88f28217 0x48c578810b10b1 0xcb65fb84d48217 0x2c521b0c97711e5)) (q (w 0xe5455588711816 0x168a1b1c37f072e 0xb821bdcaf30352 0x149c0b042e1818e) (w 0x139a1e3c76b0916 0xd8c1e386db17ee 0x6ac41f818d0102 0x15fc2cf819f162a)))) (q (q (q (w 0x42c01b80330942 0xf3e58d812315e2 0x139c42a84ab1c3d 0x11ee01b8033151e) (w 0xf1c4b9838308f9 0x20cc23d86db10ea 0x67c41f8b15079e 0x15fc2cf818d0356)) (q (w 0xdc01988590942 0x2c6c041808100f6 0xf3e085812315e2 0x46605981190151) (w 0x2a3c68e826d10a9 0x2a418a80370066 0x149c15c426d8166 0x21d43b5848b0986))) (q (q (w 0x9b458a86db1bda 0x12842bf859f033e 0xcc059811910b2 0x2bc458d8081006e) (w 0x42e1e7810b0246 0x2c4208cc6030d55 0x544732830d0306 0xc40198abd068a)) (q (w 0x12cc03d8037006a 0x2a2091c4b91bda 0x2b1443241518636 0x9b601a85f70307) (w 0xd401882df0495 0x54408381be8573 0xd454e410795e2 0x2e2405441518062))))) (q (q (q (q (w 0xd40a8882b0306 0x2c6c0d5883f10b2 0x60e083883315e2 0x15b40b284751819) (w 0x300c0a541bf81c2 0x1ec0b2816100d6 0x5960df80e10102 0x205c34787c70fd5)) (q (w 0x1e44b986950c7a 0x251c2bf83c70e26 0x1b1c6e584eb0de6 0xd442780270066) (w 0x185c0548081006e 0x1ac32e886114c6 0x38442c84b300f6 0x1ae2b788710a6a))) (q (q (w 0x133c0358e010a59 0x6a4040845502ca 0x48c41580e1032e 0x145c0df885906c6) (w 0x20fc0cf8b150216 0x6345788b1b0356 0x2c44188406b8dca 0x157c091c1610a62)) (q (w 0x145c25980e100d6 0x41c41983630306 0x6ac0cf883f162a 0x1b9401b8033031a) (w 0x2164578810b1636 0xcc070812280d7 0x23ca083c4b3006e 0x12540f088690f4e)))) (q (q (q (w 0x338c0888431092e 0x301c4158ad10092 0x213c60683f90822 0x2bc458d86e5108a) (w 0x1a458a884b0152 0xd402c406980f6 0x2e9c415834509de 0x1ac08380690166)) (q (w 0x216408584ef1096 0x2c6c57883630892 0x1f8c3a4823c80b3 0x269a034c049147e) (w 0x10b424b8069003e 0x1245d38cad0862 0xfe4603882b15a2 0x1640e580e1181a))) (q (q (w 0x1ec422884f06c6 0x2bc458d86e50102 0x13bc425806b0152 0xf4a02cc8590216) (w 0x164034c96700d6 0x11f43a9883e80b3 0x13ac605836f0d8e 0x15742938b1510e2)) (q (w 0xcc02c855f09a2 0x20c040807b006e 0x216408584b31636 0x34842f5886880b3) (w 0x1b7c275857f0916 0x20401b80350066 0x20aa083c4b31636 0x2c540708c071712))))))) (q (q (q (q (q (q (w 0x21a439a887114b6 0x13ac2bf848b1a42 0x2a404080370066 0x41c3f584b31636) (w 0xd145d3882a820f 0x1b1c188830b0166 0x2bc458d8363020e 0x42c277884b00d6)) (q (w 0x166034805910b2 0x1b6c3f58d2f10e9 0x34842bf84eb0dbe 0x9c2034c0370066) (w 0x21a44798bc30cca 0x1a420086ef0a92 0x18bc3cf87150e36 0x1c2c422884f004e))) (q (q (w 0x37e455d882a820f 0x152443488f31786 0x1c6c03484010dde 0x213c013879f0e2a) (w 0x1c2c01a8031108a 0x1c443a081ce8247 0x586422884f004e 0x15fc5cc86db09d5)) (q (w 0xdc019859f185e 0x41c091816102cb 0x12cc58d88710606 0x212c02c88331b2e) (w 0x2bc442c810b09de 0x1b0c275410780d6 0x348429a857f0e3e 0x58601b8033178a)))) (q (q (q (w 0x1cd438f86c31da1 0x60e04080370066 0x1b6c421874f0791 0x15fc5df84eb08fa) (w 0x15bc2cf8b150292 0x21a40c185350aba 0x1ec01b803302c2 0x2c6c18a80830102)) (q (w 0x212c25980a915e2 0x58642c810b09de 0x10440fd837116ed 0x1984417845510c2) (w 0x21a433486570cce 0x41c0b0862f00d2 0x12cc03580a91636 0x216408584ef1096))) (q (q (w 0x259a034c0591066 0x9c1ce8107829e 0x5860548845109e 0x7e44798399020d) (w 0x21c40b281230e22 0xc0c0618b1502c2 0x20cc6cb8069060a 0x12cc277884b00b2)) (q (w 0x2c6c422884f004e 0x21640548af10216 0x2cac419405980d6 0x15441f80a906c6) (w 0x2cdc52e87ea80d3 0x130c41584ab0d76 0x126434e831f02a2 0x1614434857f04da))))) (q (q (q (q (w 0x21d43a7859f0b46 0x18bc0dc87390a6a 0x216442780270066 0x1a402a883f0842) (w 0xbe40508854820f 0x48e1a289b08143 0x1fac0548b891056 0x15fc01980a1166e)) (q (w 0x145c03588590b3e 0x15441f86e50216 0x2bc402c885500d2 0x2d6443240a19636) (w 0x58601a85951676 0x168424c8c7d06e5 0x21a40bb826d02c2 0x6e439c88750e9e))) (q (q (w 0x41c05085350a6e 0x211401382f90e06 0x42c28b806b10b2 0x1a402a883f0dca) (w 0x2bc4054805910aa 0x1a0445440a19636 0x41e0198b370fd6 0x179436085d90fd5)) (q (w 0x15fc08384ab0d8a 0x1be462389730cf2 0x28455587ef159e 0x42c28b8859006a) (w 0x215402a883f0dca 0x28657880a900b2 0xdc0188c810981 0xfe451884c8820f)))) (q (q (q (w 0x12ac27586c70876 0xdc0188033020e 0x123c2bf854500d2 0x21c42a28d670b46) (w 0x145c03588590142 0x16442a86e50216 0x20ca035cb1b15e2 0x16442a806b1632)) (q (w 0x9fc434405995e2 0x21c401e8b510e9e 0x130c5f5882b0b2e 0x2a4422884f02a2) (w 0x1a45188055107e 0xbbc35f82e315e2 0x2a402c82e51066 0x380458a403d9636))) (q (q (w 0x21c2035c0c100d3 0x1e5c06c8c090716 0x9c059806b0e5a 0x1ae41718af1108a) (w 0xb9441982f105de 0x2a402c82ed08fa 0x20401e89c31636 0x226a035c07b0106)) (q (w 0xfc02287270d16 0xbc417786b90226 0x67c03440a18152 0x1b7c3f5806b0142) (w 0x12cc27784eb1096 0x15fc2c2803d1386 0x42c58d80370066 0xb94419885915e2)))))) (q (q (q (q (q (w 0x2a402c82ed08fa 0x1ca4040807b0106 0x145a01ec0590d72 0xb8c08586e51a02) (w 0x2e6438488590db6 0x164176847d007a 0x20403d80830152 0x1fbc662887080d3)) (q (w 0x13bc42a8055107e 0x2bc40858b1b00d2 0x16401e88590d72 0x37c1a38312807b) (w 0x125415d86ac80b3 0x13cc42c40698c5e 0x2ada035c03d0216 0x4b2050c0350062))) (q (q (w 0xcc41989fd068e 0x397a060c1bd0062 0x21842b888f30cde 0x20ac382818503da) (w 0x42c27e839d00d6 0xf406080b315d6 0xcc096824d0152 0xf40de80350062)) (q (w 0x19e449a886481b3 0xac411d8d050426 0x21a4584882f03da 0x6f401b80350e9e) (w 0x21845688127073a 0x3641a8882b0cfe 0x9c05480c11636 0x1ac42a8845109e)))) (q (q (q (w 0xf408584fd1096 0xc0a06ccb1510b2 0x41e1728305029e 0x213c013834b1066) (w 0x2a458d8967108a 0xf40188033025a 0x1b1c5c48aa48217 0xd6c1d1831105c6)) (q (w 0xcc096810b1056 0xf401b80350062 0x2dcc05483150dca 0x36606c8967162a) (w 0xf44fe86a10151 0x41a06ccb1501b2 0x259c422884f004e 0x27f418841078152))) (q (q (w 0x20cc1c48dcb007a 0x2c6c2b3847d020e 0x364438806b10aa 0x2c54040807b0106) (w 0x42e2a28c3e820f 0x2f0c0508df91055 0x3c4377846311e6 0x30fc664871b0606)) (q (w 0x213c013829d198a 0x2a44c582e5108a 0x2c6c06c88710a8a 0xf458a81070182) (w 0x13aa050c06b10aa 0x259a060c6db17ee 0x36658d80a106de 0x3641b18e730079))))) (q (q (q (q (w 0x25cc3f7403d9636 0xdc01984eb0afe 0x372c605887110b2 0x28401e86c70d9a) (w 0x20ca01ec0d91636 0x284054803d1336 0x21a201ec06b10aa 0x300c479406b8eb2)) (q (w 0x3663a28b988143 0x22aa078ca691629 0x4d2083c03d14d2 0xcc27c81c9068e) (w 0x38c3a941278062 0x11f46e584b9029a 0x20403d8083020e 0x41e01e8859024e))) (q (q (w 0x53e01b80351269 0xfec3f3868701fd 0x114089809b0856 0x19e46508845109e) (w 0x15fc25084f51096 0xf442c80370066 0x3fe40187dd1002 0x44c147803f1161)) (q (w 0x1ebc07f81b1053e 0x30dc40088051012 0xd7c0548727004e 0x212c2c9884f108a) (w 0xcc2bf84a109ea 0x13a401e8859006e 0xd7c3a88871183e 0x2bc42c98845109e)))) (q (q (q (w 0x2a401e8859024e 0xf406c883f020e 0x162c06040ff907e 0x216401b80331732) (w 0x312403540c1872a 0x311c33c814f0fd6 0x2cc0608e071556 0x41c58a839501fe)) (q (w 0x1ae01e8859107e 0x12842c588ad10e9 0x1ac02a882309f2 0xdc01984b910b2) (w 0x36ac23e406b807a 0xf2437686f910e2 0x2a418a83cd0e52 0xcc25083e30afe))) (q (q (w 0x1b6c43a819d006e 0x270c27684b31d3e 0x1ec041808100d6 0xdfc42140c1807a) (w 0x21c44b9847d18ca 0x21d4060883f0ea2 0x128436d857f07c6 0x67425984ed1d3e)) (q (w 0x270c01e80370066 0x1ec041808100d6 0x724197406b90b2 0x140c059812f031a) (w 0xcc5df8823060a 0x20cc172803d0062 0x2162060c0a900d6 0x3fe58a85651616)))))))) (q (q (q (q (q (q (q (w 0x30601e8aab0182 0xf4083c4ed10b1 0x49c35080c0824f 0x306054806b1066) (w 0x2a403586a11065 0x1b543f78870824f 0xd444158a670546 0xa741818823025a)) (q (w 0x9c0198b2b060a 0xb940188845109e 0x2aac054806b1066 0xf40e180c110aa) (w 0x5ac1e94127824e 0x2d9452586891036 0x20cc422884f004e 0x4be55580a900d6))) (q (q (w 0x20fc093899b1629 0x20cc0608855025e 0x2b22060c0a900d6 0x30c4e188230a06) (w 0x1ec018803301a2 0x49e05980830102 0xc1408380b301fe 0x1ac41980a905ca)) (q (w 0x2f0a07fc83f007a 0x21c46648d35012a 0x211442788691612 0x23cc76985cd10aa) (w 0x318452c8df910c2 0x2b8c09683511056 0x21545958c271046 0x2c540e1838301fe)))) (q (q (q (w 0xc1418180b3024e 0xc442280270066 0x1ac41982e5007a 0xf641f80c10152) (w 0x2114427802705a1 0xf4054806b1066 0x9c39d886c804f 0x208c1ab824c807b)) (q (w 0xc415c896704aa 0x1ae013886d006a 0x1444060c05515e1 0x358443240ff90aa) (w 0xdc01a8d60820f 0x367a093c02710da 0x21b401e887501fa 0x41a096c69b004e))) (q (q (w 0x21b401b80350c02 0x3f443a4107804e 0x9c15c806b12ce 0x2a4109873080d7) (w 0x122c73d88588153 0xdc01880330d2e 0x4be013886d0102 0x179c3f580a9039d)) (q (w 0x1a6443a8037006a 0x4b443480830896 0x2a6013886d0e7e 0x21b20a7ca2311e5) (w 0x259a0a8c0270e7e 0x4b443480a904ae 0x9c0a3886c8153 0x4b43ab883e825b))))) (q (q (q (q (w 0xa12096c02710da 0x21b4054882b06a6 0x141407f4147804e 0x1ec01b8031087e) (w 0x2e6207fc02710da 0x58601380fd04aa 0x9c43683570509 0x259c0b0882302cb)) (q (w 0x2a6054882b028e 0x41c01e886900d2 0x9c4b380fd1732 0xc42888438807b) (w 0x11cc013886d006e 0x4ba034c0a908de 0x212c01e844902a2 0x2c6c0b2882b00d2))) (q (q (w 0x1514731403d9046 0x20ac083864480d3 0x1514226883317be 0x19b43388871105e) (w 0x2a4013886d006a 0x125401e8421020a 0x1adc1ee40359636 0x1a6430862f00d2)) (q (w 0x21b402a874b107d 0xd40348871004e 0xd60548b1b007a 0x2c541a480b317e5) (w 0x15145e48833175e 0x20ac438886119ce 0x21a403586670cc6 0x21b402a883f006a)))) (q (q (q (w 0xf458d80a9004e 0x11cc2428858806b 0xd44e180a908ee 0x21b403d80830102) (w 0x10ec4254035804e 0x11cc01b8031006a 0xc609680a908de 0x107201aca210fd5)) (q (w 0x175420f403d8baa 0x1ae34987ea80d3 0x1faa054c5e30fd5 0x1b7c3f541078bca) (w 0x51e36c87ea825f 0x1faa0a8c4190fd5 0x2bec3f541618446 0x5ae5ba87ea82cb))) (q (q (w 0x1faa0bbc29b0fd5 0x30c43f5418396b2 0x6762ea8f16830b 0x1faa0d5ca870fd5) (w 0x14a43f541b1849e 0x6fe76c87ea8373 0x36f20e1ca4f0fd5 0x28d43f541c98baa)) (q (w 0x4062ea81008397 0x1faa0e7c6f70fd5 0x13343f541e18c3a 0x88e2ea829683f3) (w 0x21b2093c1270fd5 0x3a3c2e9424d804e 0x2e6439d80fe849f 0x4b4126802701fa)))))) (q (q (q (q (q (w 0x9b6096852481ff 0x1d5413684fb0ff1 0x3fe12680ff12ce 0x49c2e4862f1a5d) (w 0xf346cf8cd30c56 0x1d2c009812d1636 0x49e126873f1732 0x13fc250857f0b39)) (q (w 0x2bc412680370066 0x1254009854500aa 0x1fe44b3812d1636 0x2e64399873b157e) (w 0x103c093896701fa 0x1ec4e180ff1302 0xc401380830102 0x13c41a64027849a))) (q (q (w 0x1fe412680370066 0x3f45cc4027804e 0xce15886a88063 0x227c58d847f0ff1) (w 0x15442a83f31d6a 0x2f04013870f12ce 0x1ee39c803792ce 0x1a8a040cded14ad)) (q (w 0x20e2c985030ac6 0x15442a84a30ff1 0x259c1fa86c715e2 0x1fe206ccb9901b2) (w 0x2e646e08ba90db6 0x8a206cc02701b2 0x1fe4617853508fe 0x4c02a885507e6)))) (q (q (q (w 0xde1e68037004e 0x1ee01b807b1731 0x280c0098c03002d 0x5e0138aab07ee) (w 0x18ac3258c61100d 0x1bbc378862f0ba2 0x1c2c38b871b018e 0x5c4888c2517ce)) (q (w 0x3cbc5018535164e 0x1f3c31483e907e6 0x2e6402a885507ee 0x9c555807b0026) (w 0x292406c8b1a802f 0x3cbc08280b31496 0x14d402a8855006e 0x2bd400b40c7804e))) (q (q (w 0x31c01b8c250166 0x3cbc0c58016818f 0x9c01b805510aa 0x31c48880550102) (w 0x5c03d8012802f 0x1c42db871c802f 0x114404188550022 0x16c22383f3089e)) (q (w 0xf3400b8af10e42 0x30c67f4037804e 0x1ee27784e080b7 0x2062c28c930b3d) (w 0x1c6a041c02b0529 0x9c40540c78a9a 0x3fe013817a81b3 0x113a093c0270599))))) (q (q (q (q (w 0x9c596412d804e 0x8a601383c282f7 0x392126c027075d 0x9c16540e5804e) (w 0x9c6013881e84db 0x2132142c027088d 0x9c1fb4295804e 0xa6e0138450852f)) (q (w 0x203a151c02707e5 0x9c5ee42b9804e 0xb360138ba88597 0x31c20b5c02702d5) (w 0x9c044430b804e 0xc7e01384d28113 0xf12167c027059d 0x9c0d8432f804e))) (q (q (w 0xd360138ecc8363 0x3ada1adc0271d9d 0x9c4f3435f804e 0xdc60138b0e86c7) (w 0x13921b9c0271e5d 0x9c246437f804e 0xe2e0138af68713 0x7621cec0271d21)) (q (w 0x9c0b141d9804e 0x47e013811e82c7 0x21da1d1c02710cd 0x4bc3674027804e) (w 0xb7456943af8966 0xf160228bfa8787 0x27e21e3c0df0879 0x30ea1e4ca4101a6)))) (q (q (q (w 0xcba1e7c33f1476 0xf8e1f38379028a 0xf7c19780f70649 0x81c43143f386a2) (w 0x73c028824c87ef 0x88408e41b18362 0x4761a8835b15b6 0x2a820e7c0ff06f1)) (q (w 0x70c01a832b0072 0x932195ca3b136e 0x2cc5bb43fb9486 0x5440978d1c8803) (w 0x13bc0b2440f8966 0x10761a78aa68833 0xb2c13a814502c5 0x7140b54163852a))) (q (q (w 0x1024297849a82d7 0xa8c26b427588b2 0x25469a8e66852b 0x107e6138be71992) (w 0x10ae31e81f51b05 0xc3205dc1f50175 0xc3619882f70726 0x259a198c7f30ca1)) (q (w 0x10ee5788439802e 0xba400c8c8b0105 0x44c1848a390d72 0x16c061819f060a) (w 0xa5c18f40838e16 0x258475388e4887f 0x1d2c43d444793fe 0x1d34451444b8e66))))))) (q (q (q (q (q (q (w 0x1f4138444d8e6a 0x1d4458d407d810a 0x113e3a28b1a84e3 0x2c6a228c7571635) (w 0x143c58d44558e6e 0x11d62818b1a88df 0x2c6a23bc5651635 0x143458d447b8b16)) (q (w 0x11fe27c8b1a88fb 0x122a0e3c1c71635 0x164c24344858b26 0x12262c98762890f) (w 0x15ca245c5930a29 0x164c2ba448d8b26 0x12862c985788937 0x144a0e6c5930399))) (q (q (w 0x164c3ae44a38b26 0x13362c9875a8993 0x1132267c5930ebd 0x1fc0ec444d8e9e) (w 0x9e19d802680ff 0x17820e2c1c50785 0x190436941d98bf6 0xcce3e783328787)) (q (w 0x136a146c6f90519 0x54403d44d38546 0x13962a2857680f7 0x3064b380db0181) (w 0xc5e35e83170bbd 0x259a274c03712cd 0x82c21a44ed81fa 0xc1a21acacf0eda)))) (q (q (q (w 0x1f3c3d144f58196 0x13ee3e787ac89f3 0x2d42281c7cf11a9 0x1f3c3b745058f9e) (w 0x143e3e78bc28a1b 0x1e2288c7cf0ee5 0x1f3c3c340798f9e 0xa7e3e7829e8a27)) (q (w 0x1fb228ac7cf0f1d 0x1f3c3f345178f9e 0x149e3e787708a4b 0x110a294c7cf0ecd) (w 0x1f3c53044438f9e 0x8363e7820c8a5b 0x1182297c7cf152d 0x1f3c41344618f9e))) (q (q (w 0x14ce3e78a5c8a63 0x2da22aec7cf1a05 0x1f3c6a945618f9e 0x15963e78d128ac7) (w 0x2ee22b9c7cf1b45 0x1f3c6b445758f9e 0x162e3e78dc28af3 0x28922c9c7cf1bf5)) (q (w 0x1f3c6c445c98f9e 0x17363e78bb68b97 0x27e22e9c7cf12c5 0x1f3c47c45d58f9e) (w 0x17663e7878c8baf 0x1aba2f0c7cf144d 0x1f3c26f45e38f9e 0x85e3e7821689bf))))) (q (q (q (q (w 0x28ba129c7cf04a5 0x1f3c18745e58f9e 0x9a63e78268861f 0x194a2f3c7cf18a9) (w 0x1f3c63a45eb8f9e 0x12963e784a48bdb 0x1032056c7cf0159 0x1f3c1e4440d8f9e)) (q (w 0x17de3e788888793 0x107a168c7cf05a1 0x1f3c05d441f8f9e 0xcc63e783308177) (w 0x1002233c7cf08cd 0x117c031440187f2 0x10f40814015802a 0x40e3c9840880c7))) (q (q (w 0x143a21eccd9009d 0x1806204845f8faa 0x1ea30ec397180d 0x1ba203dc12f0966) (w 0x2eb2237c6d108de 0xc12029c053049a 0x16ec17586c10156 0x26413446458906)) (q (w 0x1e2a04cc3d107a6 0x14a43fd42698c96 0x1ad474946518ab2 0x3132329c63d0e26) (w 0x38a0a8c12f02a2 0x109c13a46579bda 0x171c35680970036 0x19040f882b10482)))) (q (q (q (w 0x4f42f242758c06 0x1e4c2b9413b8276 0x126400d86b50812 0x31042e384950926) (w 0x9d413f86ad0482 0xac40f886030c82 0x10243eb8816827b 0x1254249801b0b12)) (q (w 0x90464e8cab0b8e 0x190413a86ad0d52 0x2dfc15881f10c06 0x15fc53d847a884f) (w 0x196e17b8b0288f7 0xcc232ec207020d 0x1bbc23183030bee 0x1c5c61f871b1682))) (q (q (w 0xc22330cc271992 0x1ac2011c0230042 0x154428b46638a4a 0x2f42608a290a7e) (w 0x322435d85b1003e 0xffc2e08e110b8e 0x1fc56f45518c12 0x349a03fc7c101f6)) (q (w 0x1c6a332c48f0d3a 0x314404446678c96 0x376a044c6e3049a 0x19a61d38b7b1ce2) (w 0x82c27d8d5b0ac1 0x90411e82ab057a 0x10c32a466d995a 0x13ec6af85128cab)))))) (q (q (q (q (q (w 0x8fc0f282ab0cdf 0x195470e8cad0cda 0x98c2f5466d8c0e 0x31ac0848c6904d6) (w 0x17ae3368607046e 0x14c435680770d51 0x1dc0848c6880ef 0x79471d866d0caa)) (q (w 0x181c70e85eb0476 0x4260fb8b3e80ef 0x17041dc84050bc9 0x169410287130d6a) (w 0xbbc10581de83ef 0x77e51e85d503ca 0x33c20384c70771 0x77c0ee89828773))) (q (q (w 0x7dc324850f0bca 0x82c3b441dd8b4a 0x336c5d1831901da 0x35dc68b846683bf) (w 0x7de6c186370606 0x168204dc09b0b39 0x2bc2047c08f0122 0x131e30e809181be)) (q (w 0x141c09b45d590aa 0x26c2cf45eb80ae 0x97612e88f28137 0x21e2054c3f50151) (w 0x26c45518883068a 0x151442a466d9556 0x19fe3ee850e8ce3 0x205224fc49f1119)))) (q (q (q (w 0x178207fc0ff0952 0x11d426944a9850e 0xacc152850c8bc3 0x79c51e82a587a2) (w 0x2e7a344cb6519e6 0x5b602a84b902da 0x158a330c5450cc1 0x1c5431b81f70c8a)) (q (w 0x7de38b86090a92 0x10ca0d8c33f0361 0xc9427582070afe 0x1b1c19f87f901f6) (w 0x144126803d0d9a 0x15c4c081b10bf2 0x17441cc86768867 0x2de4604862b162a))) (q (q (w 0x113c39c80130de6 0xa8c55f84331732 0xbec55582850536 0x144126811d07ce) (w 0x3b1c338411d867e 0x4c37987f90e2e 0x2aac08e844d1982 0x90c167411d85f6)) (q (w 0x18aa08ec6c7023a 0x2afc48888f31b76 0xa8c2e782d305be 0x15da121c2f70362) (w 0x90c12842cf8aa6 0x1fe208ec33f023a 0xf6c19f811d175a 0x27bc39889e48487))))) (q (q (q (q (w 0x9c3fc43db93d2 0xf46aa87f8804f 0xfee1fd83e68867 0x158e121811f067e) (w 0xb7404484330945 0x6c419f80270ac6 0x6c2013c6e5023a 0xfcc103898507b6)) (q (w 0x11f4660844f08fe 0x90c1fd802708ea 0x268a013c11f067e 0xcfc01383290dae) (w 0xcbc1284027823a 0xcfc01380f70242 0x9341ef8a42804f 0x922013c33f004e))) (q (q (w 0x1fe207bc33f07e6 0x30d409a80510112 0x8841ad811d067e 0x268a013c02701ee) (w 0x11f409a40898e96 0x128435140f780ae 0x47614d812d050a 0x2ef208fc02712cd)) (q (w 0x2eb40df86cd007a 0x93a090c0fb067e 0x309c14e80130d12 0x2aac151862b0ace) (w 0x21541f486291222 0x1fe410c8ec7174a 0x2e6c09041b1823e 0x2152090c33f09fe)))) (q (q (q (w 0x167a121c7f91d8e 0x3acc2ba80511a92 0xe442c78a290166 0x2e646f08a4103d6) (w 0xfb40aa81050022 0x2d4c0bc83230afe 0x13f44c0824307fe 0x1b342ef8413177a)) (q (w 0x3b1c2db85dd175a 0xcfc1928207023e 0x4844d185f10b5a 0x6c43fc80fb037e) (w 0x4863fc82191222 0x2eb4090847f1d19 0x4d2090c7f9067e 0x55a028c051038e))) (q (q (w 0x36407b8189007a 0x88451d805115be 0xcfc23f8e8d0522 0x4843fc86e301f6) (w 0xfd414b8bbc80a3 0x1b2416640f78ff2 0x4d63fc86e30d9a 0x4d4275847b1731)) (q (w 0x13cc25d80fb0dc6 0x151c08f87f901ee 0x292c4fe411f80a2 0x8a45558f2d0166) (w 0x47c2428b151312 0x14419f8855025a 0x13ac0c480f709e6 0x1fe407d86e3026a))))))))) (q (q (q (q (q (q (q (q (w 0xdaa028c3f50242 0x41a07bc3650d72 0x11cc38f40fb8cf2 0xcd432d8b98820f) (w 0x397406f88ac823f 0x75c45f411f823e 0x55e6ed8842826b 0x1aa20bcc0af0961)) (q (w 0x8c0d94189845e 0x35dc6a082e905d6 0xa3c10d40238606 0x1a9a0d8c5db0bbe) (w 0x1a0469585c10846 0x196451d41b38b5a 0x70c19341bf840e 0x70e4db8a3b0672))) (q (q (w 0x19a20e3c09d0b91 0xbec1f2830b0526 0x185452a41d7905a 0x8a611783188433) (w 0x71e35481c70d4d 0x1b02121c60906f9 0x1bc42874249897a 0x117c20542518dde)) (q (w 0xa4e3dd850c8523 0x28f42bc803f0859 0x38ec18c841705de 0x143c147868b0fba) (w 0x182423585810e4e 0x1a9c14485c885bb 0xc8e37981f68617 0x2d92008c0550021)))) (q (q (q (w 0x29c51e80d503a2 0x26fc26084c30042 0x32a428687950f3a 0x17aa053c0550996) (w 0x44a06ac0df0696 0xc9620480210036 0x3bc0b8858502e9 0x8d611a8bda81df)) (q (w 0x2baa194c1ad0b21 0x262c3b48b331552 0x12640bd84a686cb 0xafe04582bf035a) (w 0x187a1b5c3590bc9 0x2742f343918c42 0x180c668871487b7 0x1c1c28743df8c7a))) (q (q (w 0xc0c61786450b76 0x1bb45ad86370c92 0x68c0c985c887cb 0x10540ef87da8327) (w 0x67c5e241a39716 0x3be0cb80ee83bf 0x384a1f9c0450b91 0x102e2e583fb8196)) (q (w 0xdca209c27112cd 0x11ce07084338ade 0x34bc1d78a390775 0x113425b8abf0c5e) (w 0x122c5258aab0e06 0x108414b8b99063e 0x259c39c84130ade 0x259c3a580dd0166))))) (q (q (q (q (w 0x104e14b84d8875f 0x10ca0b0c161048d 0x11cc4884247875e 0xbec1f14247848e) (w 0x75e19c81d7074e 0x143a123c24710a9 0x18d43238ce91a12 0x2742498564875f)) (q (w 0x1f741d78b3b0d52 0x2d7204ec681082a 0x4f421342b7856e 0xebe04b804a827b) (w 0xf8e256853f0981 0x1be41b4820f0275 0x2d3c3bf87bc841f 0x12b42f244338362))) (q (q (w 0x1302239c4c1095e 0x29142e2447b8a6e 0xf5223ec5ad0c12 0x198a1eac5170ba6) (w 0x192c57c879f056a 0x14ba15ac2650b6e 0xacc34785590256 0x149c1ea88130ffe)) (q (w 0x24c04f412b8a4a 0x23c15981ad092e 0x200467985870a26 0x2bc1c8408f82aa) (w 0x108c0d88cdb1746 0x20243dd85870b3a 0x1da434385150a1a 0x33cc6e3815507d6)))) (q (q (q (w 0x7a404787d30ab2 0x4ac34384030f16 0xfac1ff83fd056a 0x18242d6815508fa) (w 0x55409586390d22 0xff415a83ff0b5a 0x1a44304847d07d6 0x6640d68512811f)) (q (w 0x6c628c85a08257 0x6640d687df02fd 0x554047844107a6 0x254434886090b5a) (w 0x5fe2c08d08811f 0xad6291851d0b39 0x76e0ed8cdb0435 0x86e290851b0b39))) (q (q (w 0x16740cc85d31d31 0x1bbc37a85590b46 0xad63e982b50a4a 0x18e43138de70f15) (w 0x1b0410d852507ab 0xabc2ee840303b6 0x176c21182b5084a 0xfac1ff83fd011e)) (q (w 0x18242d6815508fa 0x86e2d683d483b7 0x14320d8c1b10b45 0x145c0d88199035a) (w 0x76c3dd87bf0436 0xffc1f58155056a 0x23c2ed842307fa 0x23e304847d0b5a)))))) (q (q (q (q (q (w 0xf5c67982b30a25 0x18240aa808f0256 0x1492047c5550b5a 0x355446c41ad8722) (w 0xdbc04741db80a2 0x10dc0968148811f 0xbec3818b7b03ae 0x5263fc8339074e)) (q (w 0x17320ebc7dd0bd9 0x86e2d683ff080a 0xdda157c39b11e5 0xe0447942b3877e) (w 0xb6616c88f2856b 0x327a1c0c2ed1691 0x386439543918a92 0x10c42df8a3f0d3e))) (q (q (w 0x18c430884950092 0x355c2ec439b8c7e 0xf5671a864f0c76 0x1232211c60f1865) (w 0x472220c285025a 0x12e4189856909a2 0xe4c1a484510882 0xa1409684a0823b)) (q (w 0x1b9c1518bf888fb 0x12e41cf80e10ad2 0x103a070c8f308fa 0x389c555439f89de) (w 0x11fe1c5862a88fb 0x32a40b8845302e9 0x33a40ec41718b0a 0x161429985b308d6)))) (q (q (q (w 0x1a0424a84990926 0x5d6340872b0bf6 0x1bbc23180210521 0x1c5c38d8c3f0aee) (w 0xa2435341d99992 0x30f427b42898d5a 0x7ec0114291880a 0x262229c5f1011e)) (q (w 0xab4286409985da 0x122e7438cf307a2 0x267a0a4c3850291 0x392460043858c82) (w 0x12363bd804d0a26 0x105a249c0d30271 0x126416041d783ae 0x1f342f686a70d52))) (q (q (w 0x105404e87e10fba 0x1a046958a1702fe 0x1f1c315409d8b5a 0x1e603c82c68583) (w 0x1682160c38b0581 0x1b6c5cc42c78fee 0x15140bc81ac892f 0x6c440188010a92)) (q (w 0x328a0d6c2c70b46 0x3b1c46c42c78dea 0x12de02888d70947 0x35a13dc27b11e5) (w 0xa3c40a44bd8f32 0x132e279839c8983 0xd4404281b70699 0xd361cc8e80836f))))) (q (q (q (q (w 0x7221cccd2311e5 0xaa412041c9874e 0x1df42d1812b009a 0x179c2df84070a4a) (w 0x30fc6a58cc908ce 0x16941488e4f0e36 0x33240ee44678a8a 0x7761dc82cf017a)) (q (w 0x23ca167c39311e5 0xb5c479438d871a 0xb5616a88f285af 0x23ca1c3c38711e5) (w 0x9f447942838506 0x19e03388f284fb 0x23ca130c26504c1 0xe94479426585a6))) (q (q (w 0xe4e32f88f285a7 0x23ca12fc25f11e5 0x19447942db85b6 0xe963bb88f280cb) (w 0x23ca268caff11e5 0x1ea447944f7983a 0x49e09388f289ff 0x23ca072c0e511e5)) (q (w 0xb2c479426d84da 0x145644788f28597 0x23ca28cc8e711e5 0xd7c479451b99ae) (w 0x14764a688f286bf 0x23ca290c79111e5 0x156c47943898712 0x14ce5a688f28a47)))) (q (q (q (w 0x23ca285c50b11e5 0xe8c47942c98592 0xc3618688f28747 0x23ca0b1c16311e5) (w 0x19cc479453f9bea 0x5760ae88f28aab 0x23ca2accad511e5 0xd34479411d823a)) (q (w 0x114437284ec869b 0x1b94018455b9732 0x156a2b1c9670063 0x12744b345699b5a) (w 0x18f4515449d95e2 0x4d465e88b70adf 0x38454045779b36 0x10741a785090742))) (q (q (w 0x22622bcc56901be 0x1b942bc873304aa 0x5c048837284ab 0x15e600b8af08123) (w 0x95438780e10121 0xe4c73440918ad2 0x3f40488b9881c3 0x1fe2048c9670dca)) (q (w 0x53c366831f09e2 0x2443a58091023a 0xc3c2d884728123 0x171c5d985c50c7e) (w 0x1cec2bb411d98d6 0x2aac01885691816 0xdbc09a414f870e 0x16dc2b48d9b029e))))))) (q (q (q (q (q (q (w 0x1544978af0826b 0x24bc43c4135826a 0x101c10d414f9826 0x4d609a89668437) (w 0x215212ac09110a9 0x261209ac091026a 0x3f436880911776 0x27fa187c34f0dca)) (q (w 0xe8418788b714d2 0xc3e1c38aab1b36 0xc3a2bbc73b1731 0x95402a814f026a) (w 0x95402a8af112ce 0x26ac452414f92ce 0x4d4315814f12ce 0xd241678312826b))) (q (q (w 0x37643154135826a 0x2e6400985450b9e 0x3046cf873f0e96 0x38c6f685790546) (w 0x41409a80910ad2 0x21540788012829f 0x4d4048874b1bd6 0x159c00940f1829e)) (q (w 0x259c01887330ad2 0x2a24048885501e2 0x24dc02a887e8063 0x30407140f19256) (w 0xc41a78349026a 0xd3c32b40c18122 0x24409a80310182 0x24624284ea8063)))) (q (q (q (w 0x182c2f881b91561 0x2aac04084348183 0x38e38f8523173e 0x45c35486650d59) (w 0x3a4c2e681650452 0x38c3178c5d040a 0x130c35f86bb095e 0x2b0c203840517d2)) (q (w 0x151c0598421020a 0x2743f740e389fa 0x29f431483e912ce 0x6e426889eb0afe) (w 0x2ac4285834b157e 0x139400983a101c6 0x2c9c1c5862b0182 0x2c543fc84fd177a))) (q (q (w 0x37c06d88550936 0xfd414b84210166 0xa8c31483e9025a 0x30601889a3050a) (w 0x46206dca5f1561 0xaec5d886790b36 0x81c0538abf10c6 0x2e6418c831b0e6a)) (q (w 0x259c274836d06de 0xd1c17186c7128e 0x28418983111556 0x36c31483e907ea) (w 0x268c1d08e57164e 0x93c31580c10062 0xa8c0608cf710aa 0x2bd455540a7852e))))) (q (q (q (q (w 0x33dc42a85450142 0x4c14b82a30182 0xd1c23e40a7814e 0x29c4c040c192ce) (w 0x12bc05e84c2814f 0x2ae0558784817b 0x208441a81211051 0x20f4013882881b7)) (q (w 0x2782071c821106a 0x143a08bc89900aa 0x14449c41218962 0x3f43aa8966826b) (w 0x9420a7c6e50aee 0x2c9a0b2c58b1bfe 0x1e8428941b998c6 0x84c084413f827e))) (q (q (w 0xcaa0d1c60b0346 0x217a114c2df0672 0x2e6212ac02f1716 0xbec0b542df8e86) (w 0x1814468416b84da 0x20ea187c5c31d26 0x221c39483310eea 0x1592188c7df0a1e)) (q (w 0x46459d82bd0c7e 0x1a0439881750422 0x2cc71341758be2 0xcae37d88468423) (w 0xcc61568d1f1a31 0xd26305805508cd 0xd3e30189d91c21 0x383a1c5c4b30831)))) (q (q (q (w 0x7a43e8441987f2 0x10d62e185c103fa 0x119e283834b17e9 0x205223ec2e707c9) (w 0x126e26086a9050e 0xf341a88aa31189 0x814066821e8963 0x7c42228c9d1956)) (q (w 0x23d458a40cd8c82 0x11160688c68843f 0x2c52261c5191b6d 0xce42f444e588ee) (w 0x3b2c0958bc48a17 0x18cc6ab852503b2 0x7662a28e350c86 0x146671a863d0cc1))) (q (q (w 0x18c431f857508e5 0x126c679850c8acb 0x120c514856516be 0x180c520811d03d6) (w 0x8722b2c2e502fa 0x20542ba841506b2 0x14343f087b90d1a 0xb942418a290ed2)) (q (w 0x3b2c2f1435983d6 0x15a6172830319e6 0x44a1bfc4fd06fd 0x2fc227ec1a9012e) (w 0x43a2bbc1a9012e 0x15dc27d810f89f2 0x102c2e581eb0936 0xd5c237440b85c2)))))) (q (q (q (q (q (w 0xa061408b1486af 0x136a237c6431bf9 0x162e29a854d1cb6 0x18f437683f90e26) (w 0x18f42d685ef0b82 0xa6c262862a8b1f 0x2b8458a80dd052e 0x53c55f40dd9732)) (q (w 0x163c4c78a76898b 0x53c26783551732 0x53c55f80dd0e1e 0x3ba42b1845110aa) (w 0x3f44b3874b0026 0x1fa06ecb990dca 0x1bb41e5405380a6 0x3745cc855b0026))) (q (q (w 0x1b9407e8b2f08fe 0x1fe0a78abf1732 0x36b403f40dd8e7e 0x1b84371805286ab) (w 0x6545cc405385ee 0x24dc0388940832b 0x11d418f40719256 0x98403e431f88ee)) (q (w 0x38cc2758485010a 0x1b1c39084e90ff2 0xa6c1fa812d0d9a 0xbe448882fb164e) (w 0x259c613856880fb 0x4c03e8b990e72 0x2c9c31483e90bee 0xb8c17c891105f6)))) (q (q (q (w 0x2162268abe80fb 0xb8c2fb801300fa 0xbe4488862907d2 0x309c765835880fb) (w 0x101c1ff86030606 0x259c30182bf0aca 0x93c39c8abf0c56 0x18a41f482a30e6a)) (q (w 0x7643304261845a 0xeb41a641d98a32 0x98400981d912ce 0x2c9c36586c705c6) (w 0xfa417c891105f6 0x2420ecc07d0c52 0x1b1c1a68e330756 0x4b417d8b270d9a))) (q (q (w 0x24617c891107ea 0x1fe404882d112cd 0x18a41f4807d03b2 0xbe448882fb164e) (w 0x18a41f482d080fb 0x15f478684d68123 0x1b3403e812d90aa 0x1b34096407d8546)) (q (w 0x58c072412d8546 0x3961e680e70bee 0x2e6455f84e302ed 0xa6c1fa87390e9e) (w 0x4c03e8ab10d8e 0x2c9c0de812d01ca 0x24441f4862905f6 0x18aa03ec2e305f2))))) (q (q (q (q (w 0x39e15181f5049e 0x259c17d8091164d 0x1f617c891100fa 0x1fc048c7330025) (w 0x107a096c07d1346 0x53c55f862907d2 0x15f428484d682c7 0x4b20bbc2a310aa)) (q (w 0x244417d8b2702c6 0x1f44d1817705f2 0x334c051412d8d9a 0x2440a78abf0546) (w 0x4b45588bef1302 0x1f44d1807f02ee 0x1f615183f50d9a 0x1f40d7407f86aa))) (q (q (w 0x12940f580a28123 0x34c5f380951a6a 0xa8c1718091060a 0xbec593862907d2) (w 0xc7c42a82f91222 0x4a048c07d0d9a 0x24603e809108aa 0x28e009827109d1)) (q (w 0x18a41f482e301c9 0x1b3418f8855163a 0x1f405182f91222 0x1fc4d180911732) (w 0x1fc25d896680ff 0xc7c42a80911732 0x244203ec6cd00fa 0xfc10b407f8182)))) (q (q (q (w 0x28e0138ab08123 0x170a060cbe3164d 0x832072c5af0c72 0x4b61ff8405080e) (w 0x58e4ba801113b5 0x25a20bbc01110a9 0x58c008890d07f6 0x45e08b897a8023)) (q (w 0x14ba0b1c55f1629 0x2c520d7c3d10552 0x4fc1b441bd8a42 0x91c58a413f851a) (w 0x8f20ecc0c30196 0x2e62106c029005a 0x8dc16242179986 0x5be0b78a9a846f))) (q (q (w 0x872123c25d0565 0xe3458a424f8526 0xc64143812a84c3 0x1984488428d970a) (w 0x175a149c1990a06 0xef402880db180a 0x208441c85b50606 0x149414682931062)) (q (w 0xfac23183d307a2 0x38d461f86b90dde 0x1542b387171aae 0x215425d8b990a8a) (w 0x3640bd87aa81b7 0x2afc39a801282f7 0xa3642a84bb1732 0x78c149c0511561)))))))) (q (q (q (q (q (q (q (w 0x78e02a8af116ca 0x1ecc46685971761 0x144602848b147a 0x309c02a8af103c6) (w 0x3ca43d941e3853a 0xc6462b893c8553 0x1a2451e848303a2 0x78c2da848b0552)) (q (w 0x309c14e828d0026 0x78e42a82e716ca 0x79c146cc570c55 0x79e174830303d6) (w 0xcc2154c61b1731 0x14dc2c342b38982 0x144c14f8365100a 0x12fc2df8aea857f))) (q (q (w 0xacc15f832916be 0xace0b986030aca 0xa3215fc2d313ad 0x215415487210566) (w 0x91c27b817a851b 0x252c03e80b30a6a 0xa344428c7b0f66 0xb4c59382e50b6a)) (q (w 0x79c2268abf1422 0x78c6078b1500aa 0x2444154816d01b6 0x14d41af417b90aa) (w 0x31ec3d9894b0166 0xaec4e58ab083cf 0xef409284a70446 0x1a6c36e885105f6)))) (q (q (q (w 0x2ec402888c88447 0x165415f86030446 0x5b42bf85350b2e 0xaa402a8af105a6) (w 0x88e42a8c0f162a 0xab4286829d1ad5 0x19e40928aaa848f 0x168c0cc82470232)) (q (w 0x303c58a81e70afe 0xf4a092c98b0652 0x2bc411181250b32 0x78c154817b00aa) (w 0x49642a891101b6 0xbec1de84ff0a55 0x49415f85711556 0x1b740b680db03c6))) (q (q (w 0x2c5416982a902f6 0x49642a8911181e 0x4920ccc0511809 0x5ec57881991422) (w 0x4c042885500aa 0x36c009408581b6 0xc0c44382a4824b 0x232403e82cc82f7)) (q (w 0x1a240bd81ed00a2 0x2bc40b68c0f162a 0x3e402a82a90dba 0x2544466407d984e) (w 0x154578807d00a2 0x14411c882880fb 0x1f207cc029005a 0x15457880f919e6))))) (q (q (q (q (w 0x144578407d90aa 0x2ac207cc85500aa 0x49407c807d01ce 0x82459940e79222) (w 0x14b4288857518d2 0x13424687790f02 0x8ec0d380930926 0xa4c63580550576)) (q (w 0x2afc30181990666 0x33cc0b68735057e 0x1545788b6503ce 0x303c58a807d0552) (w 0x824288409390aa 0x1343bd87790ed2 0x184415d823b0482 0x13602a8199092a))) (q (q (w 0x2afc62e83891555 0x34c0288ab1009a 0x26c2ce898b17c2 0x2d940f380930a6a) (w 0x2bc403e8cf301ce 0x2146078b1500aa 0x244409282a902da 0x2f9c593404d90aa)) (q (w 0xafc2b28abe80fb 0x2c5429a84bf0e6a 0x2154154816d181e 0x13403e89108127) (w 0x1e74079881a80fb 0x33cc39a8abf0916 0x154420800d125a 0x28e2006c8550552)))) (q (q (q (w 0x2c9c17285b50126 0x2444092804d001a 0xd9414c812a8127 0xb942da881503a2) (w 0x340498b270b3e 0x21544888125010a 0x20d2006c07d009a 0x136015802d17fa)) (q (w 0xaa4006873504b1 0x6ba006c855024a 0x2e6203ecdff1aae 0x15ac2aa408588aa) (w 0x225c0a788948127 0x363c679807c8137 0x26ec0a789b880fb 0x3ce01889a281cf))) (q (q (w 0x7200ac08d0029 0x1bb4393401d8056 0x6e00d843c811b 0x11ea02cc2cf00b1) (w 0x181c1c240f9895a 0x14e19a805282db 0x2f1a0bdc3eb0c01 0x153c14841998c1e)) (q (w 0xce3088032835f 0x11ca0f1c6ff1745 0x184411a41e78f66 0x82636e8b9883db) (w 0x2e620a3c1471731 0xef45cc42238e6a 0x1ae0358b98846b 0x2e6211cc3b31731)))))) (q (q (q (q (q (w 0xed45cc42418b1a 0x9661db8b98848f 0x2e62146c3c11731 0x113c5cc4291877e) (w 0xa6639086988527 0x132214ec7210909 0x1c8426642a58e42 0x54e0a98b148553)) (q (w 0x2c520a2c1451629 0x19c58a42b38ada 0xafe1ca8b1480cf 0x2c52162c3831629) (w 0x70458a41bb8376 0x56e0ad8b148383 0x2c520acc1591629 0x6d458a406580ca))) (q (q (w 0xb361698b14836b 0x2c52169cd9b1629 0x534250415f82be 0x5360a681cc85cf) (w 0xc0c06982e90bc9 0x61c14e41cd8612 0x38f214ec4e7030f 0x1f7c23042e980ca)) (q (w 0x182c32082b1190e 0x41c2084319991a 0x1c0c7578af0820f 0x17c1fe8468863f) (w 0x1ea02fc64d0a96 0x2a20c3c38b030e 0x259a054c06b028e 0x37c2fe433182ee)))) (q (q (q (w 0x96412380d8869b 0x21e43e3806a848f 0x15633c805502ee 0x11d406f82970529) (w 0xa56079891084b3 0x13bc1ce8151030d 0xde01b801282a3 0x103a1acc603157d)) (q (w 0x4a1afc4ef06e2 0x13cc67e436589d2 0xe0e22c817a86e3 0x37521c2c2c507cd) (w 0x55e17d822102ae 0x17a110c25d06ed 0x79411e405f8922 0x10c076872d0416))) (q (q (w 0x167a11ec29f1c1a 0x19406c429f833e 0x205425483d086ef 0x5141bc43899aa2) (w 0xb4c72b437984c2 0x3a5c1488220871b 0x3a5c14683788443 0xa461ec8312851b)) (q (w 0x4421cac1c101b1 0x1ed4713439d9d06 0x73c0a280d88757 0xeb60e083e6839f) (w 0xace15980671c79 0x1aa1d9c2f90441 0x3832035c6790582 0xb0629785e501da))))) (q (q (q (q (w 0x158411f862500f1 0x2ddc283810680f3 0x99419c83e6847f 0xdd40a9827a876b) (w 0x38f20a9c0d904ba 0x54a1dbc0650882 0x52a0a9c1c1036a 0x52e71e815f02c6)) (q (w 0x7e20afc2090e45 0x11742f34163846a 0x355c38b85a30dde 0x6942a680c71a96) (w 0xef62158ab083f3 0xa3411083771c79 0xecc14680d886ef 0x7d448843b385a6))) (q (q (w 0x14a43d88200877f 0x322400f85b10792 0x182470985c70b82 0x18fc0f343c187fe) (w 0xf260a3865c83cf 0x26e00b842b0135 0x32ca1fdcc611221 0x349212bc96704ae)) (q (w 0x26c4884297852e 0x95e12b8ab0881f 0xc4e3b08aa30625 0x17921d9c2f90765) (w 0x1c4c20381e90de2 0x386c6658b950b4a 0x942208c1af0c96 0x35045bc80950906)))) (q (q (q (w 0x180c583804d184e 0x6f204ac9110c7a 0x88406c441f8696 0x2b3a110c261051a) (w 0xa364b083d108da 0x1c6a04ac41f0129 0x18f402880950aa6 0x268c42a8217157e)) (q (w 0x644289409586aa 0x14944e08ecb07a6 0x15441f186310c7e 0x64643789a507fe) (w 0x21bc20f82d11249 0xa321e8c945134a 0x6444de805714a2 0xf4426f89250696))) (q (q (w 0x26944a28217157e 0xd544d1809510de 0x95c4b3885500a2 0x268a04ac49d0c56) (w 0x268a0c8c25706ae 0x28446594217898a 0x9cc4a7425792ce 0x21412b8094851b)) (q (w 0x6460c8843a812b 0x136a12bc2590129 0xfe435c853517b2 0x32cc1ef8b79101a) (w 0x25423a81910c56 0x2bc412b89110026 0x244204ac967002e 0x21404a41918786))))))) (q (q (q (w 0x2566d889a2810b 0x1fd212bcc610c55 0x2a212cc553018a 0x39b41ba43558be2) (w 0xd561aa8abe86af 0x18aa1bac0a9157d 0xa4c042435986b2 0x18ac1de8012810b)) (q (w 0x352c03e4293898a 0x238c6308942877b 0x2141498967024a 0x4ca149c9110c56) (w 0x4ac5d843d18c0e 0x14943be81ed051e 0x1e7c19486a904a2 0x30143d985a507ba))) (q (w 0x334c31e80f3035e 0xaec303854507a2 0xedc3b08af083db 0x2b3a147c2d30766) (w 0xca64b0836d0792 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(6,954862085170012225),(8,37887298245940127326781880411114610713),(9,2064508),(10,1207009233309114377),(11,532505),(13,25390246441303525526994953),(14,14647012050794031783949),(17,31435797930625202546573318),(18,3726571090403085459461),(19,106115154387097),(24,16711589932),(25,4464621033075992010793),(26,6789226074625289551974),(27,8523841601),(30,13423403111),(35,3837359656632314044433),(37,9740061028098951421956),(38,12214247431),(39,9740205152083120300036),(40,12282306713),(41,7933005281335363149977),(42,40047841433480600601822103225074458679),(44,959372835649953836),(45,436878302859436054),(46,6752319071826200821812),(47,3726679194389281349661),(48,10323059698186064803007398237336947566836132839428),(49,544758907138968248728580948104),(50,79724055724060),(51,112709404557340),(52,14362927207),(53,1085498910291976233),(54,100617462030484),(56,8855392024066918441014),(59,153824413319315171358536629050878386708486),(60,95042914136994543177102967229228160879327468043943940),(61,999917329072070758),(62,309515538777255961723381350406),(63,6936664903825934991412),(64,572024229395660831),(65,4685909880173521772569),(66,15301853280),(67,9224218816401005355167),(68,16980123768),(70,8523849838),(71,36573806527538610280341549),(72,255037713424214246810292715529),(73,9335178518315622957100),(74,12953043064),(75,508966138500227081),(76,37783064226396087712546822),(77,45943793371861821010911273),(78,1416251145018596117159293068839778130143281158),(80,102816485113900),(81,106115154255912),(82,72845197015620544632070284),(83,815235651703734316),(84,16174268518),(85,1801489334609272853),(86,562986241667588151),(88,382836206641291283),(93,37782658402526766255284230),(94,50583239368723),(96,819710661075738644),(99,68726725287965),(102,2555863418060517845855463002185769),(106,7859218298442515480729),(108,11678236816),(109,7822230203913374277697),(110,16711688345),(112,626473226818993890659621290028),(113,288260065650212871),(114,481942341511651364),(115,109959216758856),(117,382823562593116179),(119,572010482681241625),(120,954868686333870134),(121,12147687468),(122,1252030385236402194),(123,3959767066),(124,53332421550148),(125,135251071197286),(126,8523808833),(127,3914978003123850668616323414024245),(128,40878101776515385891140230363672150119),(129,14499519186090680950788),(131,76473782489603824818888892),(132,3837377653436489867269),(133,68725986992196),(135,1460447394036899638902293786656772),(139,1135023667216056444),(140,4464621033075522535472),(141,4464612024227000295492),(142,153824911860972945420415869905207971332100),(143,824258248282677313),(144,32039855012068944381493266),(145,1139516821147656361),(146,9298113875234784026689),(147,132503030710316),(149,14462684238689358585862),(150,20272877121229046041751966401144438790),(151,16577650790),(153,563007134804320297),(154,117659086823478),(156,3837377677625946963973),(157,2150123604822501335320604474130436),(158,299615645388086775297392058374),(159,21103969109904225558156954662923796486),(161,46857153055948558150017808277369405452),(162,102815008776220),(163,16576921702),(164,1139516821147672745),(165,527419283112003342909922443292),(166,7084274890715557535773),(167,2040049),(168,7933059328925179363425),(169,477902286077406522609798316060),(170,57181517660167),(171,470474041341877438548746248344),(172,121506840551452),(173,121508719763484),(174,8892235968219517755436),(175,1121513417485787262),(176,6789194548878142144614),(177,6899911046515263520870),(178,1783494178694242370),(180,563016480653156393),(181,7121285486197787639852),(182,508962288599146537),(183,405339361438269463),(184,572010485164466207),(185,52230493741087),(186,2576165635309224094177177962356742),(187,125358553686081),(188,1787978535727161367),(189,32039855012065095822385156),(190,454910295165779973),(191,69826371133531),(192,3726625148994528288776),(193,1071974922304405606),(194,968384433085554790),(195,65894390228326215200850017),(196,34156213174255427399245861),(197,14832083003),(199,247715023881969684),(200,810714460964298797),(201,1967552202690279148712435183230982),(202,132504439734374),(204,4464621025926817808392),(205,184663529318678545),(206,94019519832167),(208,83022322073625),(209,2454426608217978483318062189846534),(211,3837377660034230853640),(213,1121513416546263142),(214,20937876509664889581294347249791516695),(215,68726255427661),(216,53332421509152),(217,38387564223371075929284681),(218,106113677910044),(219,65289927228429318027944084),(220,139101174407222),(221,88520954880028),(222,828761847506501660),(223,6752269531131325251685),(224,106113677795356),(225,869299193969451110),(226,7674714822310257369228),(227,18777576772944821306855459870476582918),(228,5071211525749853627533933331939431),(229,130854166012006),(230,2150158272886626302564679173685254),(231,619028357250304586020564369436),(233,563012082338209821),(235,34156176253744036237074498),(236,9334381299257760227349),(237,959375584563241000),(238,20771297054829786653587788177007157254),(239,4169401060404647665689),(240,1121506820281802854),(241,1769950941131489284),(243,18777556485582551836872125558686793732),(246,30077191158966300807508238662816309272),(247,74960485212607560323104916),(249,1139531116745236628),(251,2535603294399777158315204120322054),(252,309518863323286924102742646813),(257,102266795630643),(258,486445941138989091),(260,16577388670),(262,57177356402695),(263,21103644556690361983755324076689768452),(264,846779546632364053),(266,544996034964398150),(267,983152),(268,4464440851153048338457),(269,18777455066106893084544300493750681606),(270,10847144907794660253730),(271,106115020038172),(272,6899884003474337529884),(273,16980516990),(274,71939019177761330239701044),(275,106113677860892),(276,72844901899245507049627668),(277,563006585048506409),(280,16624574878776449472577556),(281,1338767792904755858476653420265476),(282,105015911309438),(283,465520165231902134497039351833),(284,106115691372670),(286,4471440986553500054219538997919391415128866820),(287,42041906533666034313052397567325970580),(288,122610245099646),(289,4464566979983315640356),(290,534841180249096177520994607154),(291,106115691053182),(292,4501446953482488004629),(294,106115691372688),(295,252553672137058329290873110534),(296,1783494180170465346),(297,2109620689871344523598971118075908),(298,1026877343580626951),(299,125348016988201),(300,4612194980716322463769),(302,102816082649132),(303,129205167022124),(304,103916398542876),(305,436879402505281556),(306,106114751733804),(308,4612231010613926928420),(309,454916894383251476),(310,7121285486198257819692),(311,9298019303495060914296),(312,16980123744),(313,68726255214637),(314,36574175462419535453593641),(315,106115691405438),(316,68725181423645),(317,846773498378551340),(318,1062952877965000748),(319,572019278774394921),(320,106115556016156),(321,1062952877964754988),(322,205),(324,508966138500743215),(325,1139513522411446420),(326,7379535367740766879789),(327,41874982201105108640195194467903569944),(328,842274297535954972),(329,623990696393833970861060980862),(330,8053489708),(331,65289853238757501162004578),(332,1080995317913337983),(333,235),(334,4990024949650259334720143267717217),(335,436900847075696665),(337,197),(338,1135043458425151585),(339,4169459613798752444461),(340,1135043461646377057),(343,139101174472748),(345,64382863906313925277614108),(346,106115557187628),(347,4169450606599229251601),(348,120960574709908),(351,106115557138460),(352,9683530055973641664594801196180394825181676224516),(354,106115557187612),(355,8523751531),(356,6936818041063719665708),(357,106114751643692),(358,139100904849436),(359,106115557138476),(360,297273313225777158),(361,103915995889692),(362,132503030800428),(363,106114751537196),(364,132504104607788),(365,132503030603820),(366,95043827765128660506175959378509330815428954809303046),(367,16174817406),(368,454892702778204165),(371,9298154428527721324573),(372,66497856775233633371127836),(377,18610835004355367077211853694760435716),(382,619044377214654560521313239220),(389,153825576535775970380410001822637191462918),(390,869295345544364076),(391,60452489595706363444215844),(392,6378283304795117762904640362045308482955399617404741609373700),(393,6936791007364280287260),(395,3837386676579804274711),(396,21103948884452559168876066526892204038),(399,1139548704635002909),(400,32439284318230),(401,2535600812474921807438678954778630),(402,97926090784102505085403161),(404,76171108123639531998470185),(405,481940690969255986),(406,8117540287062321045652),(407,106114751733918),(408,125358554218623),(409,299612018463058492315960377350),(411,144131132672335880),(416,973051398690409051113929097220),(420,20771641883030450122164926454576783366),(422,68916741670850389626757273),(423,3813548622129329018237192285888585),(426,567520081019215973),(427,65893467778524845343752221),(428,131956697145449),(429,106114550341785),(431,7933059328928870899814),(432,869294245227429932),(433,139104731226293),(434,12885942396),(435,4612231016111485255716),(437,153824911901520430747159908271533569654788),(438,56628808704041),(439,6510092317),(440,68916704777367740839305364),(441,14765695124),(442,8456634470),(443,4462595634781988624783224567332892),(444,75564874330933330572574748),(445,153825244086829875345467957825136062767110),(446,3837377681477190885412),(447,118210990252185),(448,69822948237354),(449,32039855012067844601454596),(450,58337681401428164509696028),(451,103916399665196),(452,277318215873874482381063323654),(453,968391031363125350),(454,6752323566632821948444),(455,1026887243077804068),(456,563017031214702669),(457,139104127639596),(458,869290396399943708),(460,106115154485292),(461,172883549261455172962130883881838143807494),(462,57430765657764004335132680),(463,7933059328928870760550),(464,139100905971756),(465,9334921798841734996012),(466,9224218816401341014060),(468,563012082606710820),(469,7859159754946901352476),(470,58337681405931764136943644),(471,653666496882050014695275962372),(473,6899897514273219641372),(474,58337681405931213911490604),(475,5111692163522295094674888774221852),(476,31435797966661145585754117),(477,12550823990),(478,37782658542145503140061190),(479,98962824831013),(480,164714612216423537548925493369577270476806),(481,544997684097228845),(482,3837359656632313913361),(483,990910129817165977),(484,130850340257831),(485,4612235519711112863829),(487,905324141758062694),(490,37782510914149717935235078),(492,103916399665180),(493,277330608654923735874344075313),(494,563017030879158357),(495,563016481458921540),(497,50033483874333),(498,38388006913682753490141190),(500,67),(503,116558433640501),(505,12130503657084019167540846190651318278),(506,199),(507,1108016363505238055),(509,98962824945705),(512,1139531116542730261),(516,11953868503918762827780),(517,6076927245670044356540441148437234196095125328890348204883974),(518,309519166071412811203846094894),(519,54407270255872651462975529),(520,2535558722513401691111789877731334),(521,120960574849172),(522,21878079559),(523,21878325319),(524,8117526762519073554501),(525,14362935495),(526,1121513417821560985),(527,815244451554623516),(529,4464621031975742414896),(531,311997464075378242211016974377),(533,563012082606710825),(537,141574580437413033154937683940890032406532),(538,17946687563788653775548177312645267462),(539,7932955736791659724959),(540,1572889),(541,1573016),(543,14765719765),(545,1824016129241743426),(546,436899197338689565),(547,9298185936130511175733),(549,2072825),(550,2072817),(553,2454426608218900901592039323705350),(555,76471421103678956757155880),(557,53332622811168),(559,1463728159052103746),(560,172882219932034959418422668585538846703622),(563,7859218306689658069145),(565,2576128492272046993798200480104454),(567,68727060832333),(570,119311307055200),(572,69827377856604),(574,38388006913682753892818950),(576,459406197741830160),(577,119989614136321549866778630),(579,1080978823225868385),(580,1135043461646909537),(585,3837377677626752442373),(587,16577650814),(589,4169450606596410744879),(591,6899897518668447449112),(593,959367337219399720),(600,869296443176157224),(602,436900846605951005),(603,100615582285864),(606,123615764234714201433718788),(608,61026586763311),(609,334869920529725104909323113924153736101932),(610,2039920),(611,9335011874132683202584),(613,120960709206169),(616,1139511872942653484),(617,120960776315028),(622,508960090381066257),(626,121510329843740),(628,16980115583),(630,12885942392),(634,382835108740366361),(636,21762362033678585266511876),(637,163424709612943488351884935172),(638,34156139369260884686962705),(640,57179973951495),(642,1338775221149491351533018375421956),(645,75264709028467767009157222),(646,1783450743219552262),(647,1783483732595408962),(649,1765436344710070278),(650,58337681405923516726059052),(651,1837526928123854914),(653,959369537115070508),(654,1139511323186765868),(655,1416251145018555525099057819221079660219727878),(657,1139540462862295084),(658,1769972933713297474),(659,1806001730732261442),(660,1751958535203815490),(662,973055026870090689722576289828),(663,262470491963644309505084358662),(664,153825742628452979832212521878988984991748),(665,1139511323186634796),(669,572010485097168925),(670,50583642480660),(671,102816484261909),(672,8389353501),(680,299614134230816770507564883974),(683,102266796236867),(684,6789226074075533738028),(686,153824911901540234764920378877012189773828),(688,163424709428498568361369796612),(691,68725986992187),(695,68727060865083),(697,118479416344720865287602182),(699,279807093712985200343161970705),(700,1245249),(701,549493036313698323),(708,13503584176538450182190),(709,65289853454955023696666717),(713,2576175535202539399792578196013062),(722,68726658211932),(723,3800358068347996520473),(724,564565947767651419570452988041),(725,8187830322),(730,12214222855),(740,158471136067117589551607054342),(741,2292182186669716159834600509743110),(746,9334921795542260023320),(748,262472608100382516163746570246),(752,990909026278735968),(754,262470491963644302907209203716),(755,277330608654923735874344075280),(757,64382716314351885700243604),(758,14610330273066020192322),(761,486445391383535689),(762,486445391383207977),(767,1139510222869700636),(774,3726656680789190975524),(777,4169419070954866581545),(780,12214247444),(782,1139516820744904852),(788,7),(789,1867876),(790,4464621033075656900646),(802,982961267451935292378220634118),(808,307041169708493863709141647388),(809,4612194980716792324132),(810,4169432557562143907857),(819,68726255484973),(821,486445941139071012),(822,9334867688017851908120),(823,115706971999730732094931335204995917201412),(831,1472735358306844738),(833,9224425999028509573298),(850,869298094457921684),(857,1085498366040080493),(901,3556974611),(908,4612172464368527310916),(919,31435650392684366317953041),(920,572019281996062758),(931,106115490046133),(944,99516071190556),(946,14351864145614343290884),(948,14499438098204019703812),(950,3959873558),(954,414377898519330841),(958,3252489),(964,21103969166863673719611631572235714566),(965,544994935452770340),(970,3252501),(974,3252503),(975,68726725288027),(985,6174711875),(986,117110136283164),(987,3350821),(989,3252519),(991,3350823),(993,1677885447),(996,2109623169076116712805080313872400),(997,9076798001593969721415),(998,3350833),(1002,3252549),(1004,2576145822525718156970339017555974),(1006,3252551),(1007,8523620443),(1010,88859811125193400740282402),(1012,7121298999747529670705),(1015,16980123774),(1016,2147688455),(1020,214),(1022,4612194980717128228884),(1030,68727060865116),(1032,2150158272886626212480041504374800),(1036,563012082607071317),(1038,990909029164671124),(1042,4169450606599229218833),(1053,1416263395516071695166875080784786096824303620),(1066,1736788),(1069,314456719431451236076594831366),(1081,2048733844862700471540044466937860),(1091,14647012061241271173124),(1093,163421989087109479419942584324),(1102,102261359812649),(1104,851283138406875164),(1107,508960088569225245),(1111,10201342017),(1120,9297978738107293810717),(1160,1474612),(1187,32439284391977),(1192,4362444841),(1193,69827377766485),(1198,55529028624429),(1203,1572928),(1206,436895898602283033),(1209,8523595835),(1216,1638472),(1221,50583239565331),(1223,16712130662),(1225,3691323427),(1227,7010591510958326489190),(1233,2031736),(1240,139100771778741),(1243,16577388646),(1255,314470925601220898813535977478),(1257,35736879603729),(1258,4169401049959085973529),(1280,83418980732527781374738439),(1288,7583834157),(1289,968380035307593881),(1290,508960089374457885),(1291,4169432591651031146543),(1294,61026586738735),(1301,8389492795),(1307,10133889074),(1309,100616656707686),(1310,14647012050793696116740),(1312,46733808017427),(1318,55528894382121),(1330,727940178934492593807220350984),(1333,9076798001594171441305),(1343,116010826244244),(1345,1139516820946329748),(1346,9335011874132884627609),(1359,414377899526119462),(1365,1523770),(1367,106115422945461),(1368,1376296),(1375,1966192),(1377,436895897662758932),(1381,508963389520060457),(1383,3959873574),(1391,74355727132375418508853392),(1392,69827377766429),(1396,544992186539212836),(1397,30240126828564),(1400,1245208),(1402,8389361723),(1404,69827377799213),(1410,131945757745184),(1411,59380608049219),(1417,4169419070954866581540),(1425,21103786620226387650127486045204455430),(1427,1490998),(1431,16980582464),(1440,8389361715),(1442,37782658542155949037494313),(1447,653663775507530689626870317060),(1453,8523849836),(1456,436871705521192977),(1457,4612194981816908029993),(1458,3959857188),(1462,905324691983769753),(1463,1085478024068276377),(1464,463926291855884326),(1467,1139531116543770772),(1468,68727664943205),(1469,9224241334949502181530),(1470,46732801245209),(1471,4169428086949006385193),(1472,8389492835),(1474,3691397127),(1475,68727060521005),(1479,4169432588350818664456),(1481,554002134774620196),(1482,4612172464368527310884),(1483,3837377657284981891077),(1487,16980598910),(1488,382851052867067929),(1493,3578997135614385790996),(1496,62126769381408),(1497,3837377677627759034388),(1498,3726679198787327729684),(1503,32439150026777),(1504,4362313753),(1506,508960090381426720),(1510,53330676416541),(1512,76471310360148176395403288),(1514,7859159753297432559769),(1515,35737148137504),(1517,4464620998986635198472),(1520,414377898519330836),(1521,454893802491289620),(1523,3691421732),(1524,67626139820052),(1530,7969952814327645249689),(1531,116011094679700),(1538,756671265435557895),(1539,869298094323605652),(1555,5704687635),(1559,8523849820),(1561,4169450606599229481008),(1571,8523726907),(1574,9076793500193768792262),(1580,14832099453),(1581,3837377677628765667349),(1584,55529028624425),(1585,139101174423733),(1587,4685981960310971211824),(1588,53332421550100),(1589,508965588745101348),(1590,56628540252201),(1591,572024230469492830),(1595,96768365756455),(1596,792726452277010485),(1597,5704802324),(1602,32439284260889),(1603,69826572148783),(1604,486447590608248900),(1606,69825498406943),(1620,53332488216599),(1621,481942341511651369),(1622,436879402505281544),(1632,16174817376),(1637,3984965149814021595204),(1638,3984951634066867298345),(1641,4612194980717128228937),(1649,184665178854596613),(1650,68916889258322026468835528),(1652,38387305919409498479984711),(1657,6510092319),(1660,990910679572963476),(1667,3578997142212260896793),(1680,508960090515644448),(1685,572019281996062790),(1686,136903627808952),(1687,4685981960860659884105),(1688,2576145827663652890332513010057222),(1689,1121531561441304760),(1693,4169419053361002782758),(1694,3984965149812410720297),(1695,563003283292266521),(1696,486445941139087396),(1701,53330676359185),(1703,572025878663110689),(1707,8389402715),(1710,118780098020886115820675078),(1713,103366240133141),(1720,8389484589),(1723,468429891147571236),(1727,468430992672432175),(1728,68725651185700),(1729,68726724927524),(1730,68726255165485),(1733,3984965149813551693844),(1735,8389484645),(1736,454892702174224403),(1752,16711688318),(1757,508963389520125997),(1762,436900845800628241),(1763,436899746289295377),(1764,68916889244808478203642004),(1765,12148170810),(1766,103366442524730),(1770,9076640358562769789097),(1771,1067415241476603984),(1774,1121502422638190758),(1784,12148170806),(1791,68726255525965),(1797,103366240927802),(1801,4464598510128509558804),(1802,4685981961410013003867),(1806,3837377677625947004933),(1808,3984965149811403948052),(1818,68726725288021),(1820,16980582526),(1821,30239120105491),(1822,8117414157133011845148),(1826,3837377660033761067016),(1827,3984965149813551734820),(1830,563005484933226569),(1831,563005485268770889),(1837,117108257234972),(1847,3984965149811403989012),(1854,1338767792904755849467804898082820),(1861,139103053717532),(1867,16845856894),(1875,55529297059881),(1879,102258138390553),(1881,57430765657765662059315344),(1885,995357646566006816),(1887,4169459609948582846505),(1925,125357748953229),(1926,14564368537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264464836f051d 0x20a447288c707aa 0x2dfc0f04099919a 0x7b44de8117128a) (w 0x2ac40188abf0c26 0x16d21e8c855029e 0x7763d981dd1682 0xa3c1eac8390691)) (q (w 0x182c2b387b303ba 0x199c2a2869b01e6 0xd244a141dd8a8a 0x1a6c0ee8835125a) (w 0xffc1178a9e83bb 0x1014179422f8c1a 0x8bc3598ccb040a 0x1a6c4e983d70542))) (q (q (w 0x2f40d289a510de 0x8be24785470772 0x215404281dd0025 0x122434d80990c56) (w 0x18ac42a808507a2 0x29204cc29312ce 0xde4110812700ca 0x131450382791d2e)) (q (w 0x2aac17d82350136 0x2d1407381f516ca 0x26e2a286670856 0xbec19382071a75) (w 0x28241a1820904de 0xaec2238a0d029e 0x45c506814f1412 0x2154042862b0136)))) (q (q (q (w 0x199a04dc09912ce 0x39e07980a58a8a 0x184c4de8acb03c1 0x45c506814f157e) (w 0x26c48880f301ce 0x26e42a80850c56 0xf5400681f9051d 0x159c0b4810b07fe)) (q (w 0x340f685450f66 0xcd41b781bc81cf 0x39c08b89510217 0x214315809b001a) (w 0x2ac404c896710aa 0x250c0a789408133 0xa5404dc42b18c2 0x150472685e681cf))) (q (q (w 0x49e2d2808b0376 0xe1c1d980870299 0xf54043ce9705f2 0x1ecc0d780a5024e) (w 0x6342a285a30ace 0x1c6c16d86b283bb 0x22040788055010e 0x159c2d1848f03ba)) (q (w 0x39c00681ed157e 0x21540428545014a 0x259c04c818d0c56 0x39e0c68b0480ab) (w 0x6ec2a3822f0b45 0x1ac305818d010e 0x45c073806b0652 0x283442a894507f6))))) (q (q (q (q (w 0x25141fd83d117ae 0x18ac042896700aa 0x88202ac099031a 0xbec13c806b8376) (w 0x244420785671556 0xe32043c0a501b6 0x49c56f814d022a 0xbdc1048335023e)) (q (w 0x15142d187b3035e 0x21c0f68af1031a 0x2822043c855014a 0x494506814f1762) (w 0x42c08b40db810a 0x18ac04380db17ae 0x259c04c818d010a 0x244202acab100aa))) (q (q (w 0xfa403e40878136 0x4cc110808b0c52 0x1f2043c0870c16 0x16d46a58a4d121e) (w 0xdbc043407d85c6 0x3a9c494407d80fa 0x1f603e83fb1212 0x12f2043c15f1345)) (q (w 0x841f585170a9a 0x35dc6ab82eb1682 0x18dc3248a4d0612 0x26630581f51b06) (w 0x18ac25c80871222 0x2642074087810a 0x18ac03e808710fa 0x259c02a84b9010a)))) (q (q (q (w 0x1e7c6ff85d880fb 0x2684435864b1ae2 0x192c06383d9083a 0x2665158aaa810f) (w 0x21e079864b010e 0x26e41c894b0779 0x3c2c71e81290379 0x2fdc19684d90a0e)) (q (w 0x26a06dc2d301be 0x36c29a809b95ea 0x39e315808502d2 0x146c073854d0135) (w 0x214315808702d2 0x2bc403e896700aa 0xc9202acab10026 0x170c2a485af08be))) (q (q (w 0x1f63cf8b950b8e 0x168c2d283830e31 0x10e402a40878f3e 0x1ae035837680ab) (w 0x26e068854717c1 0x34073ce391345 0x259c02a80850972 0x18bc61980a681e3)) (q (w 0x79a085c2bb0c16 0x66408d804103ca 0xffc1be8ccd1d7e 0x1c7c29a80a70c16) (w 0x259c60283a10216 0x3c40798223157e 0x18ac0428055173e 0x8ea020c9670af2)))))) (q (q (q (q (q (w 0xefc305878b0792 0xaec30586a90cf2 0x88c31780e7157e 0x18ac1668e8b0e3e) (w 0x229c04240e7973e 0x42e1118abe81e3 0x21544b380e701e2 0x7ba073c0550082)) (q (w 0xc474587b501b6 0x2154073836f0742 0x259c02a80850082 0x39ba018c96712a2) (w 0x1063058d3d0802 0x592018c0311561 0xc2c35640558c8a 0x39e38881f681b7))) (q (q (w 0x18f4078ce3510a9 0x14242d68296822b 0xf4a08bc62b0356 0x11bc6c785250256) (w 0x46e156863d0f3e 0x1aa08bc1171345 0x47e1308e5b19f2 0x18ac31e81170061)) (q (w 0x18ac04281151cb6 0x18f408d86ac822b 0x4545784117892a 0x18ac042863d018e) (w 0x21540d589a2822b 0x17bc01880851032 0x259c2bc862b022a 0x35c0048116822b)))) (q (q (q (w 0x9440bd83050f2a 0xfac0ff86b90dde 0x1c542a4854d0a72 0x206440683df0752) (w 0x244208bc6030c7a 0x1534406411b883e 0x21fa08bc1170236 0x127c0368881015a)) (q (w 0x1b625c88850f6a 0x18ac08a811715e1 0x2b64b380850062 0x2f342d18d5707b5) (w 0x4562a287b3034a 0x220414180650765 0x393c08a841f05a6 0x192455f82d50ace))) (q (q (w 0x494078862f0c6e 0xb42078c21710aa 0x4d418a8b07009a 0x17041fc858b09e6) (w 0x107c38d89111702 0xe2208acaf1018e 0x88208bccf3170a 0x98414180650776)) (q (w 0x49c0288928824f 0x2bd45a0811705aa 0x1466e3862f157e 0xb945c285ab01cd) (w 0x16fc18441298e22 0x40048b4f01ae 0x39c3be8795005e 0xe401a400182ca))))) (q (q (q (q (w 0x24b42168433067e 0x1c00783eb07e2 0x144094800107da 0x2afc16a822d1222) (w 0xdbc20f81150972 0x220408b81268003 0x39c1918b411b8e 0x2084442836f0c5e)) (q (w 0x26036887c800f 0x4541b78001000e 0x1702000cabf05aa 0x14e435a86ef02f6) (w 0x1c6c38a81ff0a92 0x31c08d40079b06 0x1b2007c4b9000e 0x1c007887d018e))) (q (q (w 0x2e1416840078972 0x564122400f9682 0x15c141811f0496 0x25fc4a588a10a0e) (w 0x2bd472d82d5001e 0x18bc20f89111682 0xcfc0ae4035800e 0xd40938929129e)) (q (w 0x1c31782d515ea 0x2e142d58054806b 0x2802028c2e517ce 0xc0c011830905d6) (w 0x21240aa83ce80ab 0x1542dd8645009a 0x2db202ac1650f2a 0x1544bf892d067e)))) (q (q (q (w 0x244401a871100a2 0x1c25c82d5083e 0x2afc10b800106de 0x22040078126806b) (w 0x59432286f30e22 0x2084442862f0046 0xd41b784b90012 0x2afc16a8001000e)) (q (w 0x1aa000c0f1042e 0xd5410b40078572 0x21431580ad0002 0x5c00989670062) (w 0x1de41d7400192ce 0x7ac24187650bda 0xccc52080f90332 0x332a004c60307fe))) (q (q (w 0x17b42a1800f880a 0xc0c0f584830bca 0x102a00bc17d184e 0x180c1728aeb04c6) (w 0x17b414440358196 0x11420b84810fba 0x125407c81990852 0x268a028c60307fe)) (q (w 0x150c1e040558896 0x1ae1ff80f91996 0x7ca003ce5b000d 0x396c00382fd047e) (w 0x1c7c1c98093083e 0x1e1668b9f1d16 0x2ddc40e868309b1 0x1c1e7810680db))))))) (q (q (q (q (q (q (w 0xfe42e085ad028e 0x1c7c317839300da 0x3474580931cb6 0xb345cf8085083e) (w 0x268c30185790c56 0x4018862b0896 0x6c2e0400792ce 0x2141b78006801b)) (q (w 0x6000810b12ce 0x1e0008a1112cd 0x85a036c76106e1 0x56c5ea40ad800e) (w 0x35428384d51be2 0x3c64ae891081af 0x28ec5b2816312c1 0x114c0788945067e))) (q (q (w 0x12e40fd8d8510de 0x652078c1251222 0xa34036808f0836 0x29442a8a7f0522) (w 0x259c07887610696 0x40568007157e 0x1e018862b010a 0x28ac0ad8dcb17a9)) (q (w 0x15c06a850700c6 0x21543258315000e 0x3c43b0834b014a 0x21400080ad12ce) (w 0x1a02bc0310c56 0x215453f805701ae 0x3c41a58761014a 0x21400080ad12ce)))) (q (q (q (w 0x22bc00980310c56 0x154003c08512ce 0x15e111800680ab 0x2afa031c50709a5) (w 0x431580570322 0x1c01885ff00aa 0x98c08740018876 0x144c0278cac800f)) (q (w 0x15740038d5d0ef6 0x13e43374031942e 0x2141b7800080ab 0x192c063400192ce) (w 0x1b610d896c80af 0x1b421a801b066d 0x7a42e08a15056e 0x180c320819f0f16))) (q (q (w 0xafc189406d8b5a 0xf346dd8911011f 0x29611682df157e 0x2056ce5b0bd5) (w 0x25400040c796de 0x2afc6dd8910812b 0x206ac62b018e 0x10541b540d78fde)) (q (w 0x1f6c28984b50b06 0x2f420284dd0ed2 0x26944a28ccb142e 0x15c0f481fd10de) (w 0x19042d685470f16 0x108401388550bde 0x2940638abf01ae 0x254042862b0002))))) (q (q (q (q (w 0x2941518466814b 0xb7c00040a581aa 0x268a06acabf018f 0x29455840f181ba) (w 0x17d43258012814b 0x431580a50fde 0x3e63528b26814b 0x2083c2770709)) (q (w 0xb7c55f40f181e2 0x43e16f8a088217 0x242c2588227020d 0x2e1c56580570542) (w 0x36ec48989250846 0x3c406b810b0c82 0x29400080850c56 0x2fd423882e681e3))) (q (q (w 0x13cc1e38a6b0482 0x41a38085092e 0x23e1e6808e820f 0x2944de80570002) (w 0x21431580d701e2 0x278408389ec822b 0x4542f9808f00ae 0x2140638abf0c82)) (q (w 0x407880a5007a 0x2052c62b01ae 0x8ac50640c79b62 0x2b2c134810e81e3) (w 0x7c406380f1020f 0x18ac00080d7014a 0x5540ec8022814b 0x7ec5788b7d0612)))) (q (q (q (w 0x24442f885ad079a 0x431580a5012a 0x36ec6c2810e818f 0x16b4669803081e3) (w 0x152400d40318be2 0x144a087c0870222 0x31dc5b8411583c6 0xcbc0878039084a)) (q (w 0x4540b38197195a 0x450b855d0062 0x17c42d685c1010a 0xeb2018cabf0c56) (w 0xbec0a281cf065e 0x82419c8dd516f6 0x43e16282771d2e 0x18ac06380f11221))) (q (q (w 0x151420840c78002 0x22343da8c0681e3 0x45e15f88791c6a 0x16b40aa80311561) (w 0x2140008117160e 0x2552018c62b0be2 0x38d459387b5021e 0xc455882bf180e)) (q (w 0x9cc0f481fd056e 0x19042f8801304d2 0x31c06b82df157e 0x2543158001014a) (w 0x4ec07b4031810a 0x1ab44b0867b04ce 0x7a402f8aaf0d4e 0xd143c58495004a)))))) (q (q (q (q (q (w 0x22644d288e500da 0x15c32085f110de 0x21416f8abf0062 0x35c06380a50002) (w 0x41a012c0950c56 0x35c04a802503e2 0x2a4012c0010c56 0x1d3c1e18abe8063)) (q (w 0x15e04a862b0002 0x4a02fc031157d 0x15e02b862b1b0a 0x1f2036c1b50729) (w 0x144a052cb950b36 0xe4429281970512 0x2e4c072807d014a 0x3c432582b70f3e))) (q (q (w 0x363c237817a80fb 0x1e7c03e81fd07be 0x244203ec0f10c96 0x109c066405780ae) (w 0x192c32985450066 0x2462052c60b03e2 0x15a054c0e90716 0x20e2063c001011e)) (q (w 0x1a9a066c8530756 0x1f424a8289081a 0x45c5158b07019a 0x190406380131c6a) (w 0xafc16f8abf06b2 0x18ac04a80d7010a 0x40128057068a 0xcbc0b0835a80af)))) (q (q (q (w 0x13cc2d481b7026e 0x2afc0e9801280fb 0x15c06b80850062 0x35c00940319562) (w 0x9402f80a500af 0xc404a862b010a 0xc60268034804b 0x17e02882070449)) (q (w 0x26a052c0650505 0x2f8c315409b83ea 0x12640d885ec818f 0x3b427d8a3d09fa) (w 0x13ec00340cd821a 0x31aa003c0cd0352 0x31a440884fb0462 0xeda06bcb6104d6))) (q (q (w 0x203455f40e58382 0x2142a280f185be 0x3de31580570002 0x41e00083511561) (w 0x43e13b828102a5 0x712083c10715e1 0x91c159848700ca 0x2b628a8e5b015a)) (q (w 0x235c4aa82770a29 0x89c14080ac822f 0x89c14081171562 0xf9a056cabf0ade) (w 0x43e1408277021e 0x994087856f1101 0xb7c55f80ad10f2 0x21431580f7020e))))) (q (q (q (q (w 0x2b602b80250002 0x18ac078c54d01e1 0x2b402b8001010a 0x2c9c6368374815b) (w 0x3de05680010676 0x125415585890d4d 0x1f5401084090846 0x149428783071026)) (q (w 0x170c3cf85490d7a 0x194c5b18c6b071e 0x3dc40c863d06ce 0x254305808503ea) (w 0x24443158057015a 0x91c3f440f795e2 0x38f40bd80650846 0x1af418380b30042))) (q (q (w 0x1e7c2e185350a92 0x18f4329836718d6 0x182c113810b1032 0x86578828103ea) (w 0x7d4010854d1b01 0x2b404a80f71222 0x9400080850c56 0xcf44d1402180ae)) (q (w 0x20a419c804c815b 0x257c17d822081ef 0x452083c2d705b2 0x6b4088411589f6) (w 0x4540d48499012e 0x6c1ef4115838e 0x65c656845b1a42 0x7ac08a806f02e6)))) (q (q (q (w 0x80c24d82e11a82 0x2c1c40c856f1252 0x45200dc63d0c06 0x1be0b38b270936) (w 0x9f4033829b0ce9 0x1bc06c825d0592 0xb8c1708d4103d6 0x1a6c140870f0442)) (q (w 0x99431e8603160e 0x41e680570036 0x19e012862b010a 0x9ec12f82850ce9) (w 0x6c03380650506 0x1c3c1e6835d04ca 0x1a6c3728281020a 0x4012810b01ee))) (q (q (w 0x21402b8021012a 0xce455840678c56 0x42c215800100ce 0x19e02b862b0002) (w 0x59c26082e50229 0x99416586a9118e 0x43c02683cd0542 0x6c1d481ff03d6)) (q (w 0x18f458383cd009a 0x156200dc2df157e 0x70406c8eb30342 0x23241da818d036a) (w 0x130a037c56f0502 0xbec5bd82210382 0x82411c806f1d2e 0xa040828abf0036)))))))) (q (q (q (q (q (q (q (w 0x10c2b0401b85be 0x69c5cb8167164e 0xa8416581070476 0xb7c4ce895f021e) (w 0x36445b283a903ea 0xb7c1ac801b03ea 0x4042809500ce 0x843158057004a)) (q (w 0x8404280571a7e 0x6a42cd80da8037 0x6c4884021832e 0x144c0818c888037) (w 0x1ed41b040678a5e 0x23c43c888d00df 0x36e1a381bc81b3 0x2bc207bc7b50619))) (q (q (w 0x9400d800101b6 0x18ac02b808501e2 0xd1455840db8002 0x18f4557809881e3) (w 0x18ac07882df157e 0x266000801b00ae 0x2152072c0e50765 0x3c605987b50ffa)) (q (w 0x18f437983dd10a9 0x40c07289548207 0x18f471a82cf0e1e 0x106464440e581e2) (w 0x1c4c2da852f0a6a 0xbb44a38c850722 0x18f43cf8b070de6 0x18f44128e0b062a)))) (q (q (q (w 0xb3c07880e50c16 0x39407880f881cb 0x9400d82cf01aa 0x26431580570002) (w 0x6e06d8085012a 0x18f412c8bc5010d 0x15340cf8ce30216 0x26404a860b0036)) (q (w 0x214000805701b6 0xcf469940018c56 0xd94000401b931e 0x15e3a78012804b) (w 0x18aa042cabf004a 0x256000808795f2 0x19340074085810a 0x55c036400f8a86))) (q (q (w 0x25940418af080db 0x269404188988133 0x356311820e8107 0x1fe2058c1410161) (w 0x311a06dc98106fe 0x356176838101aa 0x37c53f807d13d9 0x239454288d680fb)) (q (w 0xe7c4dc40e5868e 0x11d41a640f193d2 0x35c0cb850481f3 0x3f607e8b2e81af) (w 0x40e4d180130002 0x43768b790c55 0x25604a8102820f 0x14b43c480750ae5))))) (q (q (q (q (w 0xadc0078b9318d6 0xd640008b070fbe 0x18ac04286410d36 0xf0c3154075812a) (w 0x1e2a081c095010a 0x21404a862b0c82 0x40e08189108217 0x231c49b835f1271)) (q (w 0x25403a813c821f 0x45631581f1010a 0x11ac12d84b500c1 0x101c3e286851a62) (w 0x110c01982b702da 0xc641028cab0b8e 0xd6432087df001e 0x7c400080950d36))) (q (q (w 0xce04282b10c56 0x12a030c66b09e9 0x1794218877d0172 0x384c0f481fd0a1e) (w 0x391c3ef800f07fe 0x1a9c33e816d056e 0xd6424a862b0c82 0x214000869b012a)) (q (w 0x45e23589ce8097 0x7f4336800f01a9 0x20a410f80e500ea 0x18ac08280db119a) (w 0xdc042869b06b2 0x40c0128001012a 0x3bc28f800681ab 0x7f45418af10166)))) (q (q (q (w 0x40c03a87df03d2 0x2c1c00780d5004a 0x2541ac8001056e 0x21431586410d36) (w 0x20e410887c281b7 0xac01688210642 0xd1406a839701b6 0x93a06dc103004a)) (q (w 0x255208dcacf190e 0x26c408d894f06be 0x3bc2e182b70b62 0xd64315864115e2) (w 0x21400080950d36 0x42e0858345062a 0x1c08dc685054d 0x2a0c0598af10aae))) (q (q (w 0x42c0f481fd1362 0x25434d83590c56 0xd1418a80850002 0x40c06d87f90c52) (w 0x152003c0d5004a 0x7a40fe8d31054e 0x235c03a87df001e 0x27407782b7073e)) (q (w 0x233441488d910f2 0x190406a800711a2 0x21434d83590c56 0x404a8315006e) (w 0x318c46340078026 0x40c0dc8024801f 0x2152003c013000e 0x25c4019c03302a2)))))) (q (q (q (q (q (w 0xdc4b2883d12d2 0x18ac04280011596 0xb45ed4055800e 0xac404a81150052) (w 0x1d66318b27010a 0x26944de803313d9 0x2b2c02a807510de 0x214000862b000e)) (q (w 0x4c01282710206 0xce1388012800f 0xd6431586410365 0x21400080950d36) (w 0x1eec10e8e3a80ab 0x1d6289850d0ed2 0x1a6c1ac811b0c55 0x3560428001012a))) (q (q (w 0xd3c07281050ba9 0x940818347072e 0x2143208095000e 0x1f442a40db8c56) (w 0x36c43788e50096 0x18ac3208055160e 0x21404a869b06b2 0x940818347000e)) (q (w 0x1f62a8808e8097 0x269403e80f913c1 0xd1c02580db10de 0x21404a862b0c82) (w 0x9400384210206 0x3bc3e481168097 0x35415b8b0700aa 0xd6400086a70cfa)))) (q (q (q (w 0x190424a869b012a 0x215203ec62b010a 0x40c1cb8345069e 0x18ac0428641000e) (w 0x72c593408f812a 0x15404784c700fa 0xd6424a86a70cf2 0x190400381030d36)) (q (w 0x1f604a862b010a 0x19042d881e9061d 0x1d401f842e811f 0x21e428080ef0902) (w 0x140403e808f001e 0x15458382b701aa 0xd643158641092a 0x21400080950d36))) (q (q (w 0x9400384210206 0x4c01282710096 0x9d424a816c801f 0x1c00781f11626) (w 0x21c04280950c56 0x1ed41b940078002 0x12e5ad8000801f 0x268c26280558c7a)) (q (w 0x34c4393407d8c56 0x21e4a98000810b 0x5dc55f805712cd 0xa7427040578002) (w 0x15a04acc4d011f 0xd844884087810e 0x36e6608abe81ab 0xc12072c2e507c9))))) (q (q (q (q (w 0x13a400040f990b6 0x18ac02a80328207 0x18ac05980c08067 0x1e2c0c4873080ab) (w 0x18ac30580010d02 0xce01980da8183 0xc3206dc00701e5 0x244206fc91101be)) (q (w 0x9202cc00700b2 0xcc4b340258066 0x462c843e8217 0x39144184025804a) (w 0x42a08ac029005a 0x9423a8af11782 0x42e2bc810a804b 0x13940858e5b0bc1))) (q (q (w 0x960008331004a 0x3ac085c2c70bc9 0x1a0450b81c681d7 0x1c000862b0b5a) (w 0x185c14c8182822f 0x262c29e85e512e2 0x208dc83d12ca 0x33c09c410b8216)) (q (w 0x99407f8514823f 0x79408540ff86a2 0x2f41f1863f04a6 0x182c1dc83ff0aa2) (w 0x18c410241258c56 0x182c085818f0f12 0x40cd87c30c56 0x960198024824f)))) (q (q (q (w 0x2df2019c7030749 0x172c35f8ba10b7e 0x29412641298c56 0x18ac1e58086814b) (w 0x437684b9004a 0x4ae6318910810f 0x1d2c099c0870025 0x12e40bb89671346)) (q (w 0x10140e641358002 0xe3c3ef8c6b023a 0x4d4000862b0c06 0x2fc1834139804a) (w 0x13409c813b85d6 0x18ac30181f50926 0x2fc09c413d826a 0x92464440d381a6))) (q (q (w 0x5c2f685af0dea 0x9430187df0906 0x2fc00081350c56 0x89c07f40178602) (w 0x24b44668557110a 0x4cc16680d3002e 0x409e804d000e 0x4b408e40178c32)) (q (w 0x25a205fcc6b18b6 0x5f44b8800906fe 0x232c578807105ca 0x4f4026801712ca) (w 0x9434d84b902ee 0x2600081350c56 0x24441a387610515 0x240998af11556))))))) (q (q (q (q (q (q (w 0x425c817712ce 0x16040b783688013 0x1be417689730eda 0x2c9c00480250002) (w 0x24641bf89128013 0x75c2144017918a 0x180c00383ff00d6 0x1c609a862b004a)) (q (w 0x124c09d820d0271 0x4d4315860303ea 0x2bc400480a301a7 0x425c817712ce) (w 0xa043a389108147 0x259c00380a30012 0x2600084b902ee 0x26e315809b0049))) (q (q (w 0x13743d9804d0109 0x2fa4040826b088a 0x94000854701a2 0x212051c62b0012) (w 0x26c051831501c6 0x3441358be90102 0x1ecc25c8177088a 0x94004854709ba)) (q (w 0x222a042c0010c56 0x24244c9817104fe 0x47c04284dd017a 0x180c00485470f66) (w 0x9409a80010c56 0x26c09280a68137 0x242a387b3000e 0x20e204dc135004a)))) (q (q (q (w 0x954190812f06c6 0x21bc42b88351062 0x21c04d802b005a 0x18b204dcaf1010a) (w 0x33c2d686810466 0x12545da80710486 0x1f7c04280bd000e 0x18ac00485470f66)) (q (w 0x1c601281350002 0x12c40388dcd002d 0x21404d8133055e 0x18fc2924017800e) (w 0x17242898c6708c2 0x1f7c00b8c87191a 0x1ecc25c8177000e 0x180c004854709ba))) (q (q (w 0x409a862b004a 0xc8433640178136 0xac01680e31062 0x12e40bb8133002e) (w 0x259c04d80850002 0x2bc400084b902ee 0x1c61a0852c802f 0x1ecc05e87df0a26)) (q (w 0x321c08f854709ba 0x18ac0128603191a 0x212204dc001026a 0x215c418818100a6) (w 0x2aac04d802f0052 0x18ac00381330746 0x259c00b80850012 0x2bc400084b902ee))))) (q (q (q (q (w 0x9c29988c48013 0x5c04280070266 0x12e40bb89670012 0x2f4443c40538002) (w 0x5c00480531132 0x260438007010a 0x158451e85ed1049 0x5e10580250c56)) (q (w 0x5c05c82f101ad 0x3bc13f80770416 0x26944a280538fbe 0x2470e808710de) (w 0x4d431580250c06 0x14c48440858002 0x180c0048e1d121e 0x409a862b004a))) (q (q (w 0x2c400b405381a6 0x9fc11e80770f4a 0x1f7c0048e1d01de 0x4d431586030002) (w 0x5a03bcb27004a 0x3874567876d01da 0x180c64687df0012 0x409a862b004a)) (q (w 0x10c15e8a64802f 0x2042021c7b90a26 0xbd4412832b04d6 0x79429884af0172) (w 0x5c021852d00e2 0x1f7c70e8c87191a 0x94301800902ea 0x5e00081350c56)))) (q (q (q (w 0x16143cd812701e9 0x1c40868a1517d2 0x2f40cf80c5053e 0x1f7c00b80770a8e) (w 0x9430180091c3a 0x5e00081350c56 0x5c2ab853f18f5 0x5e000800700a6)) (q (w 0x1f0c4188d630b69 0x2400382af002e 0x5dc4b3808501a6 0x200bc0010972) (w 0x4d437280250552 0x34c34d812b0087 0x12e40bb8967002e 0xd459340178002))) (q (q (w 0x18ac0048025026a 0x14e4888035802e 0x2aac038c1231561 0x14e099801700a6) (w 0x246433c868100bd 0x244848c47159e 0x4d43158025191a 0x5c558405f8002)) (q (w 0x19e434083f680ef 0x311c56786c707ea 0x1dc1a28b2709a2 0x4003805300be) (w 0x243a01ac0350266 0x26942ab83ef00e2 0x41400080870972 0x20c2029c0170012)))))) (q (q (q (q (q (w 0xc84018883900e2 0xac016886f106a 0x940438053006a 0x5c00481350c56) (w 0x425c817712ce 0xc634d8042805b 0x61201ac1491561 0x71c35489571afe)) (q (w 0xb425c81771a62 0x1ac4a788c90fbe 0x4d40008603002e 0x10e3158025000e) (w 0x1f7c004819701d5 0x18ac000802504d6 0x10c64381c680a7 0x16f401a80531a62))) (q (q (w 0x1846c581eb03fe 0x32c094826b0aee 0x2425c8177000e 0x43ef802d002e) (w 0x9409a862b0c06 0x1c422b40438062 0x1f7c05f405f9222 0x9409a862b0c06)) (q (w 0x2e406480010df2 0x14402e406b8012 0x1ac73e81d10e62 0x323400480c90172) (w 0x1c016803100be 0x409a862b004a 0x1760218017118a 0x16e4035c57b01e9)))) (q (q (q (w 0x1e6c0d484fd021a 0x31ac2968bb31022 0x1f7c01683150012 0x9ac6468c870df2) (w 0x409a80250c06 0x319c29740778c56 0x12e40bb80070b92 0x323464387df002e)) (q (w 0x4d431580250c06 0x1e7403540858002 0x13f408685ed0b76 0x9ac03b80850352) (w 0x1f7c18a800900ba 0x10c02f8c8d0df2 0x1c00b802d0062 0x4d431580250c06))) (q (q (w 0xb40188c630002 0x61402888488063 0x1cc41488571a56 0x18ac0128031005e) (w 0x5c0048001026a 0x1474487402f805a 0xc64d288cd07de 0x1aa42ca8d7f0235)) (q (w 0x1f6435381c7037e 0x252402980331a62 0x2140f581ff0b7a 0x15dc03080111b16) (w 0x1f7c34d82cd0252 0x2434065826b107a 0x5dc4bd88cb0a3a 0x5c0168031005e))))) (q (q (q (q (w 0x1c25c8087020a 0x4d401286030012 0x21ca008c62b0002 0x16c3ba84071952) (w 0x442a3896d1586 0x25ec28e890d0196 0xc54018802f1196 0x240828017005a)) (q (w 0x12e40bb862b000e 0x15c0128001010e 0x2afa004c4b9010e 0x2442a40118e9e) (w 0x12cc0978094802f 0x941fa87f909e6 0x3c34269402d8002 0xb600b8e5b005a))) (q (q (w 0x2bc2017cc2f0001 0xff433f402d805a 0x18ac2178199082e 0x18a018c025092a) (w 0x104a019ce5b1d16 0x396c71e80331e16 0x3a2c0038281044e 0xec4032814a8067)) (q (w 0xaa416c83e7049a 0xce01980168087 0x31b4593405195e2 0x2c9c1b6807e80a7) (w 0x1c14083cd00a6 0x14e00b802d1cb6 0xc6c3ef80af0241 0x14d423c85a50c92)))) (q (q (q (w 0x18ac01280010012 0x372472d806280af 0xb9436084ab00ae 0xa0472d82b30b5a) (w 0x1bb43158007044e 0x16a409b40578002 0x12c448c84f30966 0x16e72d8227118a)) (q (w 0xd442798a370261 0x15c17288e513da 0x14c06c8b2700b6 0x1c00482271cb6) (w 0xcc578802d002e 0x396c021402d95e2 0xcec136801701ba 0xa040128001044e))) (q (q (w 0x144578802d000e 0xce03e8012805b 0x10e3158c61164d 0x1461b98535005d) (w 0x144029c7b51221 0x192418840438086 0x1bb400384790b4a 0x1463158001004a)) (q (w 0x2c9c31580e50001 0x3b418d4057809a 0x18ac2e282530d7a 0x2c0ea883a80b7) (w 0x24003805b0402 0x4012862b0dda 0x27c00e81128017 0x874161803b063a))))))))) (q (q (q (q (q (q (q (w 0x18ac07780070b26 0x160028001004a 0x40028a1d0119 0x7600f8112800b) (w 0x1435e85c50032 0x1bb431587290016 0x1efc3db850f0002 0xb72002c5170f9a)) (q (w 0x105c0028325078a 0x16542cb87d50fba 0x12c31b87290a1e 0x431586ed0012) (w 0x9401785390a92 0x353c0004005820e 0x2ac086400b804a 0x354558401f82f2))) (q (q (w 0x43405489128077 0x165c01d80b30f6a 0xbc00286090e52 0x9431586ed000e) (w 0xb402180570002 0x640884005879a 0x1054192831715d2 0x6631585f10012)) (q (w 0x100c01f801d15d1 0xbbc1788a3d0032 0x1f74005801f0d82 0x24293850f0faa) (w 0x18ac2d680010dda 0x2e01285490a72 0xba00ccd8f0c55 0xb400280190016)))) (q (q (q (w 0x20a40378830800b 0x2c0028b268017 0x4c003804300ae 0xed2002c033002e) (w 0xce414083a700da 0x1c1cc89108033 0xba200fc005003b 0x8a412683e10166)) (q (w 0x1c14082a90386 0xce00080250dca 0x1c01dc0191555 0x1423e8ab1020a) (w 0x4016801f0c56 0xcc0c58838807f 0x1c01f88290032 0x660168005020a))) (q (q (w 0x39c28786450045 0x1bb4004862b0c6e 0x942a485390002 0x11f4082803a8067) (w 0x1c2d685f102aa 0x2ac43158001005a 0x66002801f0032 0x7e48c807b1225)) (q (w 0xee00380f71221 0x7d410680331a81 0x422019c62b0c16 0x1f7c2978b97050e) (w 0x20439780510c92 0xea401987130b4a 0xec0fa8d91041a 0x18ac00280190c16))))) (q (q (q (q (w 0x4376802d004a 0x4c03e8013002e 0x6636b850a800b 0x119431887df0ca1) (w 0x94008870f0012 0xce00280010c56 0x187201dc0711221 0xec464890b0f6a)) (q (w 0x11841f980308077 0x25cc2bf8581003e 0x321c0e3867d0d02 0x180c0128007191a) (w 0x2ac200fc0010c56 0xec00f87b506c2 0x4400383cd0016 0x18aa00fc005005a))) (q (q (w 0x1ee43f2403f9a82 0x126c06680b70ed2 0x7fc0f580250c06 0x3bc08b80438c56) (w 0x1341e6803f164e 0x9400280110c06 0x12e000862b005a 0x146004810f1261)) (q (w 0x7c02680210095 0x180c1e680070066 0xb401280050022 0xdec29740218c56) (w 0x323431f86311c2a 0x2c01d801f190e 0x940028011000e 0x84000862b005a)))) (q (q (q (w 0xb84385883a8017 0x2c8c10186eb0e4a 0x18fc31885230e3e 0x1c14080090c5e) (w 0x9402680051d16 0x7e000862b005a 0x2c9c24d811700e9 0x7ac0ff81a9032e)) (q (w 0x1341e6803f0096 0x18ac01680250c06 0x44010800b003e 0x255a005c017000a) (w 0xe6c0ba894f030e 0x18ac012883912be 0x1944591401f8002 0x244b98c470b02))) (q (q (w 0x18fc00080250e1e 0x20d2010c62b0c62 0x84015c02b0eda 0x1c7c380801f157e) (w 0x2c140862f0a46 0x1c745874f005a 0x284488401f800a 0x253a010c00700a6)) (q (w 0x255c24084ef13aa 0x9fc07787b5065a 0x30401089291216 0x3a2c3a78abf104a) (w 0x182c0038281000a 0x4016862b0016 0xfa010c01f004a 0x2c305802103ea)))))) (q (q (q (q (q (w 0x12010c01f0c56 0x3b409f40338022 0x25cc176876d0b02 0x40128c8d0df2) (w 0xec00789088077 0x147458033104a 0x84015860b003e 0xb4005862b004a)) (q (w 0x24c070871e801f 0x136440e86c50d92 0x10402a8d3d07f2 0xa04745801f001e) (w 0x2c3058005000e 0x1404480170c56 0x2c01a8aaa8017 0xce44cb400f800a))) (q (q (w 0x1b2c5588265014a 0x2c00382810e3e 0xe7200bc0051d16 0x22c0d48097049a) (w 0x1c07d81c6803f 0x5445c788488043 0x1204010802910ae 0xf3419c8a3b003e)) (q (w 0xd646468011190e 0x401680250e9e 0x5c317800b136e 0xc200bc005001e) (w 0x5c558401f812e 0x19440d48bc4802f 0x18fc3188ce908d6 0x31bc0aa817f038e)))) (q (q (q (w 0x5c2d68681042a 0x3c37c8c87191a 0x1c3c1e680090022 0x14003874f06b2) (w 0x4315802d004a 0xfc1cd8022801f 0x4ac55f81f5041a 0x143a783590012)) (q (w 0x3c000862b004a 0x2442a800b005a 0x2c04480048017 0xa94012400587d2) (w 0x13a400286e50002 0x427680050002 0x15340174005800a 0x4c005c005004a))) (q (q (w 0x1bac0228788801f 0x18bc318871f0062 0x77c29a80010c56 0x7a008c005004a) (w 0x443538d310cfa 0x1d3c04e8abe8023 0x18ac2f88001004a 0x26041af87f88027)) (q (w 0x23441cf88d8802f 0x12540084017802e 0xd6455f8a15002e 0x14ec00382af0e9e) (w 0x40128005033e 0x44c02280908023 0xd8426880b305c6 0x140cf8007068a))))) (q (q (q (q (w 0x440098ab1004a 0x1fc44888b2701de 0x940008005033e 0x1a9a008caf1001e) (w 0x82c32a40138cfa 0x19a00bc52f0582 0x285400b8631104a 0x2407780f104fe)) (q (w 0x14ec3f88ce30c16 0x43158005033e 0xe7c49c4017804a 0x1f2a00bc0171262) (w 0x4bc6e280470afe 0x182c00389e900f2 0x2eac05a87f119c6 0x67c024811101d2))) (q (q (w 0x9431580ef000a 0x814085401f8002 0x182c00f8a150736 0x67c29d87f119c6) (w 0x943158bab016a 0xc200fc0050002 0x25041cd84950026 0x1240598bf7003e)) (q (w 0xabc3a780171756 0x14ec3f8860b000e 0x43158005033e 0x68c3154013804a) (w 0x86417c8236803f 0x84c00f895f0b4e 0x5d43a7894106da 0x67c3f889110026)))) (q (q (q (w 0x1c00782af000a 0x4012862b0022 0x40c007401195e2 0x7400488550022) (w 0xe463c401192ce 0x34fc0898be311ca 0x30c012819f0c56 0x2f8c4728265000a)) (q (w 0x1c69f80c3128a 0x4e012862b000a 0x140098ae11131 0x50a009c0250002) (w 0x32a402780150006 0x1e943c184dd0b46 0x149c294877d0a6a 0x18bc31885ed0e3e))) (q (q (w 0x285429d862b000e 0xe0128001000a 0xc710804300a1 0x4345df804d0c56) (w 0x2afc1ac80c30226 0x94002819f089a 0x34c46eb8522802b 0x2f1402285850a6a)) (q (w 0x14ec00384951a42 0x140cf8001142a 0x16b4006401d804a 0x74001801509fa) (w 0x18ac0048abf142a 0x44c0868bbf009a 0x11341ac819f0186 0xe00280251d5e))))))) (q (q (q (q (q (w 0x2eac4a08175002d 0xc7c226800317c6 0x431580c3009a 0x4c1578005004a) (w 0x26457880070022 0x4400280250002 0x9457080828007 0x3aba006c0050002)) (q (w 0x345788005006a 0x221c2f68abe8027 0x338c29d8e6f060e 0x4540fa819f0186) (w 0x18ac22682ff0c16 0x2bc40128001000a 0xc04c800d0026 0x4400280250002))) (q (q (w 0x164001c00910aa 0x254265400d92ce 0x12cc279812f07ea 0xc3fc80250002) (w 0x1c07c8b648023 0x148a009c00105ca 0x46431781931d76 0x285c04e84951a5e)) (q (w 0x2aac2268abf0d02 0x16b42f8804d0026 0x18ac00280070022 0x3400780250002) (w 0x2c9c0068257164e 0x3e00380de801b 0x1c0b5889d0945 0x3400780270c56)))) (q (q (q (w 0x227425b40118006 0x4e004862b1426 0x76c4f688570175 0x4c03480050c56) (w 0x227446c4015801e 0x4400980150746 0x18ac0038027001e 0x21544b3800d0006)) (q (w 0x2b8401b40038012 0x360128001000a 0xe00683e90005 0xc4d1400d81b6) (w 0xd4c69689ec801f 0x400184ed11ca 0x400180fc8023 0x2c00780110027))) (q (q (w 0x226406180c68023 0xc27680dd000a 0x44007874b0002 0xc48884ed0016) (w 0x2302006c001001a 0x13b400280250e96 0x3400189430002 0x2ac2006c00910aa)) (q (w 0xc27689a30032 0x112467240118002 0x13c42598095011e 0x4699803d13da) (w 0x440098ae1004a 0x944d180ad0dae 0xc00084ed000a 0x3cc44e89108023))))) (q (q (q (w 0x443158003000e 0x341c4c04015801a 0x3c06e801b15e2 0x3cc4888005004a) (w 0xc003800109da 0xd5a00bc00d0022 0x72421b819d0e1a 0xad413782fb1bba)) (q (w 0x13b419e8005000e 0x227436b80010006 0x16005822d0c56 0x5415a826f0201) (w 0x3cc488800b000a 0x5c008822d000e 0x13b436b833d01ba 0x3400780010006))) (q (w 0x2442a800f0026 0x2a30b9e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h43 h44 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z885,Z4157,Z885,Z885⟩,Z1727,Z2657⟩,⟨⟨(R u71 Z327 71),Z3944,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1127 u82 82),(R u37 (R u7 Z1971 7) 37),Z2811⟩,⟨⟨(R Z541 u73 73),Z4012,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1296,Z2261,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z745 71),Z4080,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1528,Z2385,Z3359⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3895,(R u1 Z44 1),(R u1 Z44 1)⟩,Z948,Z1818,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z365 71),Z3962,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,Z2055,Z2866⟩,⟨⟨Z581,Z4030,Z581,Z581⟩,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u37 Z2287 37),Z3211⟩,⟨⟨Z772,Z4097,Z772,Z772⟩,Z1544,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3443⟩⟩,⟨⟨⟨Z157,Z3911,Z157,Z157⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1885 37),Z2766⟩,⟨⟨Z451,Z3979,Z451,Z451⟩,Z1203,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z623 u5 5),Z4046,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1429,Z2339,(R u128 Z3298 128)⟩,⟨⟨Z798,Z4114,Z798,Z798⟩,Z1595,(R (R Z2562 u58 58) u178 178),Z3519⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3928,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1072 u69 69) u81 81),(R u37 Z1910 37),Z2790⟩,⟨⟨Z485,Z3995,Z485,Z485⟩,Z1227,Z2217,(R u121 Z3040 121)⟩,⟨⟨Z701,Z4063,Z701,Z701⟩,Z1446,Z2365,(R u128 Z3315 128)⟩,⟨⟨Z865,Z4138,Z865,Z865⟩,(R u128 Z1642 128),(R (R Z2619 u59 59) u179 179),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3757,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z918,Z4163,Z918,Z918⟩,Z1734,Z2661⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3949,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1997 71) 101),Z2821⟩,⟨⟨Z548,Z4017,Z548,Z548⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2265,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z751 71),Z4085,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1532,(R Z2408 u43 43),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3899,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z964 u81 81),(R (R Z1839 u44 44) u164 164),(R u101 Z2729 101)⟩,⟨⟨(R u1 Z392 1),Z3966,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1187,Z2061,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z591,Z4034,Z591,Z591⟩,Z1390,(R u101 Z2307 101),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨⟨Z776,Z4101,Z776,Z776⟩,Z1581,(R u128 Z2475 128),Z3469⟩⟩,⟨⟨⟨Z161,Z3915,Z161,Z161⟩,(R (R Z1018 u82 82) u116 116),(R u101 Z1891 101),Z2770⟩,⟨⟨Z455,Z3983,Z455,Z455⟩,Z1209,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4050,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1433,Z2343,(R u128 Z3302 128)⟩,⟨⟨Z803,Z4120,Z803,Z803⟩,Z1604,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3548⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3932,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1080,(R Z1931 u166 166),Z2794⟩,⟨⟨Z493,Z3999,Z493,Z493⟩,(R u57 Z1244 57),Z2221,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u7 Z707 7),Z4067,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1470 u30 30) u31 31) u157 157),Z2371,Z3319⟩,⟨⟨Z871,(R Z4143 u43 43),Z871,Z871⟩,Z1659,(R (R Z2644 u113 113) u116 116),Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3816,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z924,(R Z1761 u66 66),Z2665⟩,⟨⟨(R u7 Z338 7),Z3954,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1161 71),Z2022,Z2832⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4021,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R Z1339 u82 82) u122 122),Z2269,Z3166⟩,⟨⟨Z761,Z4089,Z761,Z761⟩,Z1536,Z2432,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3903,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z973,(R (R Z1844 u44 44) u164 164),Z2754⟩,⟨⟨(R Z410 u137 137),Z3971,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1195,(R Z2086 u43 43),(R u128 Z2900 128)⟩,⟨⟨Z595,Z4038,Z595,Z595⟩,Z1421,(R u101 Z2317 101),Z3263⟩,⟨⟨Z782,(R Z4106 u43 43),Z782,Z782⟩,Z1585,(R u57 Z2497 57),Z3488⟩⟩,⟨⟨⟨Z184,Z3920,Z184,Z184⟩,(R (R Z1022 u82 82) u116 116),(R u101 Z1899 101),Z2776⟩,⟨⟨Z459,Z3987,Z459,Z459⟩,Z1215,Z2156,(R u121 Z3026 121)⟩,⟨⟨(R Z674 u142 142),Z4054,(R Z674 u142 142),(R Z674 u142 142)⟩,Z1437,Z2347,(R u128 Z3306 128)⟩,⟨⟨(R u1 Z814 1),Z4128,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3632⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3936,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1101 u30 30) u150 150),(R u101 Z1936 101),Z2798⟩,⟨⟨Z505,Z4003,Z505,Z505⟩,(R u57 Z1251 57),Z2252,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z720 7),(R Z4071 u43 43),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1487,Z2375,Z3324⟩,⟨⟨Z877,Z4147,Z877,Z877⟩,(R u37 (R u1 Z1678 1) 37),Z2649,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,Z935,Z1799,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z342 7),Z3958,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1172 71),Z2031,Z2856⟩,⟨⟨Z575,(R Z4026 u43 43),Z575,Z575⟩,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R u37 Z2278 37),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨Z768,Z4093,Z768,Z768⟩,Z1540,Z2444,Z3420⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,(R (R Z991 u28 28) u148 148),Z1866,Z2760⟩,⟨⟨Z444,Z3975,Z444,Z444⟩,Z1199,Z2117,(R u57 Z2925 57)⟩,⟨⟨Z599,(R Z4042 u43 43),Z599,Z599⟩,Z1425,Z2332,(R u128 Z3294 128)⟩,⟨⟨Z791,Z4110,Z791,Z791⟩,Z1590,Z2547,Z3500⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z3924 u43 43),(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1046 u5 5),(R u37 Z1906 37),Z2783⟩,⟨⟨Z465,(R Z3991 u43 43),Z465,Z465⟩,Z1223,(R Z2168 u122 122),(R u121 Z3036 121)⟩,⟨⟨Z693,Z4058,Z693,Z693⟩,Z1441,Z2354,(R u128 Z3310 128)⟩,⟨⟨(R u1 Z823 1),Z4133,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2607,Z3641⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3940,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1112,(R u101 Z1940 101),Z2806⟩,⟨⟨Z526,Z4008,Z526,Z526⟩,(R u121 Z1268 121),Z2256,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z736 71),Z4075,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1496,Z2379,Z3351⟩,⟨⟨Z881,Z4152,Z881,Z881⟩,Z1712,Z2653,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,Z4158,Z887,Z887⟩,Z1728,Z2658⟩,⟨⟨(R u71 Z328 71),Z3945,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1128 u82 82),(R u37 (R u7 Z1973 7) 37),Z2813⟩,⟨⟨(R Z545 u73 73),Z4013,(R Z545 u73 73),(R Z545 u73 73)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2262,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z746 71),Z4082,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1529,Z2386,Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3896,(R u1 Z45 1),(R u1 Z45 1)⟩,Z950,Z1819,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z366 71),Z3963,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1183,Z2056,Z2869⟩,⟨⟨Z582,Z4031,Z582,Z582⟩,Z1381,(R u37 Z2290 37),Z3225⟩,⟨⟨Z773,Z4098,Z773,Z773⟩,Z1545,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3445⟩⟩,⟨⟨⟨Z158,Z3912,Z158,Z158⟩,Z1002,(R u37 (R Z1888 u5 5) 37),Z2767⟩,⟨⟨Z452,Z3980,Z452,Z452⟩,Z1204,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨(R Z625 u5 5),Z4047,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1430,Z2340,(R u128 Z3299 128)⟩,⟨⟨Z800,Z4115,Z800,Z800⟩,Z1597,(R (R Z2563 u58 58) u178 178),Z3522⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3929,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1075 u69 69) u81 81),(R u37 Z1911 37),Z2791⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3996,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1235,Z2218,(R u121 Z3041 121)⟩,⟨⟨Z702,Z4064,Z702,Z702⟩,Z1447,Z2367,(R u128 Z3316 128)⟩,⟨⟨Z866,(R Z4140 u43 43),Z866,Z866⟩,(R u128 Z1650 128),(R (R Z2641 u113 113) u116 116),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3767,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z919,Z4164,Z919,Z919⟩,Z1735,Z2662⟩,⟨⟨Z334,Z3950,Z334,Z334⟩,(R u7 Z1141 7),(R u101 (R u71 Z1999 71) 101),Z2824⟩,⟨⟨Z557,Z4018,Z557,Z557⟩,(R (R Z1336 u82 82) u122 122),Z2266,(R u121 Z3149 121)⟩,⟨⟨Z754,Z4086,Z754,Z754⟩,Z1533,Z2414,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3900,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z966 u81 81),(R (R Z1840 u44 44) u164 164),(R u101 Z2736 101)⟩,⟨⟨(R u1 Z396 1),Z3967,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1189,Z2064,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z592,Z4035,Z592,Z592⟩,Z1391,(R u101 Z2310 101),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨⟨Z777,Z4102,Z777,Z777⟩,Z1582,Z2483,Z3470⟩⟩,⟨⟨⟨Z162,Z3916,Z162,Z162⟩,(R (R Z1019 u82 82) u116 116),(R u101 Z1892 101),Z2771⟩,⟨⟨Z456,Z3984,Z456,Z456⟩,Z1210,Z2144,(R u121 Z2941 121)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4051,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1434,Z2344,(R u128 Z3303 128)⟩,⟨⟨Z806,Z4122,Z806,Z806⟩,Z1605,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3550⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3933,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1089,(R u101 Z1932 101),Z2795⟩,⟨⟨Z494,Z4000,Z494,Z494⟩,(R u57 Z1245 57),Z2222,Z3105⟩,⟨⟨(R u7 Z710 7),Z4068,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z1471 u30 30) u31 31) u157 157),Z2372,Z3321⟩,⟨⟨Z873,(R Z4144 u43 43),Z873,Z873⟩,(R u37 (R u1 Z1666 1) 37),(R Z2645 u116 116),Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3820,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,Z926,Z1765,Z2666⟩,⟨⟨(R u7 Z339 7),Z3955,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1167 71),Z2025,Z2837⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4022,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R Z1340 u82 82) u122 122),Z2270,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z762,Z4090,Z762,Z762⟩,Z1537,Z2435,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3904,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z976,Z1848,Z2755⟩,⟨⟨Z440,(R Z3972 u43 43),Z440,Z440⟩,Z1196,(R u121 Z2093 121),(R Z2908 u116 116)⟩,⟨⟨Z596,Z4039,Z596,Z596⟩,Z1422,Z2325,(R u128 Z3291 128)⟩,⟨⟨Z785,Z4107,Z785,Z785⟩,Z1586,(R u57 Z2499 57),Z3491⟩⟩,⟨⟨⟨Z185,Z3921,Z185,Z185⟩,Z1028,(R u101 Z1901 101),Z2778⟩,⟨⟨Z460,Z3988,Z460,Z460⟩,Z1219,(R Z2164 u122 122),(R u121 Z3027 121)⟩,⟨⟨Z680,Z4055,Z680,Z680⟩,Z1438,Z2348,(R u128 Z3307 128)⟩,⟨⟨(R u1 Z817 1),Z4130,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3633⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3937,(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R Z1102 u30 30) u150 150),(R u101 Z1937 101),Z2799⟩,⟨⟨(R Z515 u43 43),Z4004,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u57 Z1253 57),Z2253,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z723 7),Z4072,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1493,Z2376,Z3325⟩,⟨⟨Z878,Z4148,Z878,Z878⟩,(R u101 (R u65 Z1692 65) 101),Z2650,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,Z938,Z1813,(R u37 Z2706 37)⟩,⟨⟨(R u7 Z343 7),Z3959,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1174 71),Z2033,Z2859⟩,⟨⟨Z576,Z4027,Z576,Z576⟩,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R u37 Z2281 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z769,Z4094,Z769,Z769⟩,Z1541,Z2450,Z3424⟩⟩,⟨⟨⟨Z152,Z3908,Z152,Z152⟩,(R (R Z992 u28 28) u148 148),(R Z1867 u116 116),Z2762⟩,⟨⟨Z446,Z3976,Z446,Z446⟩,Z1200,Z2124,(R u57 Z2926 57)⟩,⟨⟨Z605,Z4043,Z605,Z605⟩,Z1426,Z2333,(R u128 Z3295 128)⟩,⟨⟨Z795,Z4111,Z795,Z795⟩,Z1591,Z2548,Z3501⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3925,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1049 u5 5),(R u37 Z1907 37),Z2784⟩,⟨⟨Z478,Z3992,Z478,Z478⟩,Z1224,(R Z2169 u122 122),(R u121 Z3037 121)⟩,⟨⟨Z694,Z4059,Z694,Z694⟩,Z1442,Z2359,(R u128 Z3311 128)⟩,⟨⟨(R u1 Z825 1),Z4134,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u128 Z1636 128),(R (R Z2615 u59 59) u179 179),Z3644⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3941,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1123 u82 82),(R u101 Z1941 101),Z2807⟩,⟨⟨Z529,(R Z4009 u43 43),Z529,Z529⟩,(R u121 Z1274 121),Z2257,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z739 71),Z4077,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1497,Z2380,Z3352⟩,⟨⟨Z882,Z4153,Z882,Z882⟩,Z1723,Z2654,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z889,Z4160,Z889,Z889⟩,Z1729,Z2659⟩,⟨⟨(R u71 Z330 71),Z3946,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1132 7),(R u37 (R u7 Z1974 7) 37),Z2815⟩,⟨⟨Z546,Z4015,Z546,Z546⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2263,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z748 71),Z4083,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1530,Z2392,Z3382⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3897,(R Z61 u130 130),(R Z61 u130 130)⟩,Z952,Z1822,(R u37 Z2719 37)⟩,⟨⟨Z386,Z3964,Z386,Z386⟩,Z1184,Z2058,Z2875⟩,⟨⟨Z587,Z4032,Z587,Z587⟩,Z1388,(R Z2299 u173 173),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z774,Z4099,Z774,Z774⟩,Z1546,(R u128 Z2464 128),Z3446⟩⟩,⟨⟨⟨Z159,Z3913,Z159,Z159⟩,Z1004,(R u101 Z1889 101),Z2768⟩,⟨⟨Z453,Z3981,Z453,Z453⟩,Z1205,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨Z628,Z4048,Z628,Z628⟩,Z1431,Z2341,(R u128 Z3300 128)⟩,⟨⟨Z801,(R Z4116 u43 43),Z801,Z801⟩,Z1598,(R (R Z2565 u58 58) u178 178),Z3524⟩⟩,⟨⟨⟨Z287,Z3930,Z287,Z287⟩,Z1076,(R u37 Z1913 37),Z2792⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3997,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u57 Z1239 57),Z2219,Z3052⟩,⟨⟨Z704,Z4065,Z704,Z704⟩,(R (R (R Z1468 u30 30) u31 31) u157 157),Z2368,Z3317⟩,⟨⟨Z868,(R Z4141 u43 43),Z868,Z868⟩,(R u128 Z1652 128),(R (R Z2642 u113 113) u116 116),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3769,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z921,Z4165,Z921,Z921⟩,Z1755,Z2663⟩,⟨⟨(R u7 Z335 7),Z3951,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1145 7),(R u101 (R u71 Z2000 71) 101),Z2829⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4019,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R Z1337 u122 122),Z2267,(R u121 Z3150 121)⟩,⟨⟨Z758,(R Z4087 u43 43),Z758,Z758⟩,Z1534,Z2420,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3901,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z970,(R (R Z1842 u44 44) u164 164),(R u101 Z2742 101)⟩,⟨⟨(R u1 Z398 1),Z3968,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1191,(R u57 Z2070 57),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z593,Z4036,Z593,Z593⟩,Z1392,(R u101 Z2311 101),(R u128 Z3246 128)⟩,⟨⟨Z778,Z4103,Z778,Z778⟩,Z1583,(R u57 Z2490 57),Z3472⟩⟩,⟨⟨⟨Z163,Z3918,Z163,Z163⟩,(R (R Z1020 u82 82) u116 116),(R u101 Z1895 101),Z2772⟩,⟨⟨Z457,Z3985,Z457,Z457⟩,Z1212,Z2148,(R u121 Z2944 121)⟩,⟨⟨Z652,Z4052,Z652,Z652⟩,Z1435,Z2345,(R u128 Z3304 128)⟩,⟨⟨Z808,Z4124,Z808,Z808⟩,Z1606,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3551⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3934,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1099 u150 150),(R u101 Z1933 101),Z2796⟩,⟨⟨Z496,Z4001,Z496,Z496⟩,(R u57 Z1248 57),Z2250,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z714 7),Z4069,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1472 u30 30) u157 157),Z2373,Z3322⟩,⟨⟨Z875,(R Z4145 u43 43),Z875,Z875⟩,(R u37 (R u1 Z1672 1) 37),(R Z2646 u113 113),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,Z928,(R Z1787 u43 43),Z2667⟩,⟨⟨(R u7 Z340 7),Z3956,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1169 71),Z2028,Z2843⟩,⟨⟨Z573,Z4023,Z573,Z573⟩,Z1341,Z2274,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z764,Z4091,Z764,Z764⟩,Z1538,Z2437,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3905,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z980,Z1851,Z2757⟩,⟨⟨Z441,Z3973,Z441,Z441⟩,Z1197,(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨⟨Z597,Z4040,Z597,Z597⟩,Z1423,Z2329,(R u128 Z3292 128)⟩,⟨⟨Z787,Z4108,Z787,Z787⟩,Z1588,Z2511,Z3495⟩⟩,⟨⟨⟨Z186,Z3922,Z186,Z186⟩,Z1034,(R u101 (R Z1904 u69 69) 101),Z2780⟩,⟨⟨Z461,Z3989,Z461,Z461⟩,Z1221,(R Z2166 u122 122),(R u121 Z3028 121)⟩,⟨⟨Z685,Z4056,Z685,Z685⟩,Z1439,Z2349,(R u128 Z3308 128)⟩,⟨⟨(R u1 Z819 1),Z4131,(R u1 Z819 1),(R u1 Z819 1)⟩,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z2594,Z3635⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3938,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1105,(R u101 Z1938 101),Z2800⟩,⟨⟨(R Z519 u43 43),Z4005,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u57 Z1254 57),Z2254,(R u57 Z3116 57)⟩,⟨⟨(R (R Z728 u31 31) u143 143),Z4073,(R (R Z728 u31 31) u143 143),(R (R Z728 u31 31) u143 143)⟩,Z1494,Z2377,Z3327⟩,⟨⟨Z879,Z4149,Z879,Z879⟩,(R u101 (R u65 Z1698 65) 101),Z2651,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,Z940,Z1814,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z344 7),Z3960,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1175 71),Z2034,Z2862⟩,⟨⟨Z577,Z4028,Z577,Z577⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2284 37),(R u128 Z3188 128)⟩,⟨⟨Z770,Z4095,Z770,Z770⟩,Z1542,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3425⟩⟩,⟨⟨⟨Z155,Z3909,Z155,Z155⟩,(R (R Z994 u28 28) u148 148),(R Z1868 u116 116),Z2764⟩,⟨⟨Z447,Z3977,Z447,Z447⟩,Z1201,Z2126,(R u57 Z2927 57)⟩,⟨⟨Z609,Z4044,Z609,Z609⟩,Z1427,Z2335,(R u128 Z3296 128)⟩,⟨⟨Z796,Z4112,Z796,Z796⟩,Z1592,Z2551,Z3505⟩⟩,⟨⟨⟨Z264,Z3926,Z264,Z264⟩,Z1051,(R u37 Z1908 37),Z2786⟩,⟨⟨Z479,Z3993,Z479,Z479⟩,Z1225,Z2198,(R u121 Z3038 121)⟩,⟨⟨Z696,Z4060,Z696,Z696⟩,Z1444,Z2361,(R u128 Z3313 128)⟩,⟨⟨(R u1 Z828 1),Z4135,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u128 Z1639 128),(R (R Z2616 u59 59) u179 179),Z3645⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3942,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1124 u82 82),Z1958,Z2808⟩,⟨⟨Z538,Z4010,Z538,Z538⟩,(R (R Z1282 u73 73) u81 81),Z2258,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z740 71),Z4078,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1498,Z2381,Z3353⟩,⟨⟨Z883,Z4154,Z883,Z883⟩,Z1724,Z2655,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z4162,Z917,Z917⟩,Z1732,Z2660⟩,⟨⟨(R u71 Z331 71),Z3947,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1988 71) 101),Z2817⟩,⟨⟨Z547,Z4016,Z547,Z547⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2264,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z749 71),Z4084,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1531,(R Z2404 u43 43),Z3384⟩⟩,⟨⟨⟨Z88,Z3898,Z88,Z88⟩,Z961,Z1831,(R Z2722 u181 181)⟩,⟨⟨(R u1 Z389 1),Z3965,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1186,Z2060,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z588,Z4033,Z588,Z588⟩,Z1389,(R u101 Z2304 101),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨⟨Z775,Z4100,Z775,Z775⟩,Z1580,(R u128 Z2473 128),Z3449⟩⟩,⟨⟨⟨Z160,Z3914,Z160,Z160⟩,(R Z1017 u82 82),(R u101 Z1890 101),Z2769⟩,⟨⟨Z454,Z3982,Z454,Z454⟩,Z1206,(R (R Z2142 u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨Z635,Z4049,Z635,Z635⟩,Z1432,Z2342,(R u128 Z3301 128)⟩,⟨⟨Z802,Z4118,Z802,Z802⟩,Z1603,(R (R Z2567 u58 58) u178 178),Z3545⟩⟩,⟨⟨⟨Z293,Z3931,Z293,Z293⟩,Z1077,(R u37 Z1914 37),Z2793⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3998,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R u57 Z1242 57),Z2220,(R u128 Z3097 128)⟩,⟨⟨Z705,Z4066,Z705,Z705⟩,(R (R (R Z1469 u30 30) u31 31) u157 157),Z2370,Z3318⟩,⟨⟨Z869,(R Z4142 u43 43),Z869,Z869⟩,Z1653,(R (R Z2643 u113 113) u116 116),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3811,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z922,Z4167,Z922,Z922⟩,(R Z1760 u66 66),Z2664⟩,⟨⟨(R u7 Z336 7),Z3953,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1148 7),Z2011,Z2830⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4020,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R (R Z1338 u82 82) u122 122),Z2268,Z3158⟩,⟨⟨Z759,(R Z4088 u43 43),Z759,Z759⟩,Z1535,Z2427,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3902,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z971,(R (R Z1843 u44 44) u164 164),Z2753⟩,⟨⟨(R u1 Z402 1),Z3969,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1193,(R u57 Z2074 57),(R u128 Z2887 128)⟩,⟨⟨Z594,Z4037,Z594,Z594⟩,Z1393,(R u101 Z2313 101),(R u128 Z3247 128)⟩,⟨⟨Z780,Z4105,Z780,Z780⟩,Z1584,(R u57 Z2493 57),Z3475⟩⟩,⟨⟨⟨Z164,Z3919,Z164,Z164⟩,(R Z1021 u116 116),(R u101 Z1898 101),Z2773⟩,⟨⟨Z458,Z3986,Z458,Z458⟩,Z1213,Z2154,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z656,Z4053,Z656,Z656⟩,Z1436,Z2346,(R u128 Z3305 128)⟩,⟨⟨Z809,Z4125,Z809,Z809⟩,(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3613⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3935,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1100 u30 30) u150 150),(R u101 Z1934 101),Z2797⟩,⟨⟨Z499,Z4002,Z499,Z499⟩,(R u57 Z1250 57),Z2251,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z716 7),Z4070,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1473 u31 31) u157 157),Z2374,Z3323⟩,⟨⟨Z876,(R Z4146 u43 43),Z876,Z876⟩,(R u37 (R u1 Z1677 1) 37),Z2648,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,Z932,(R Z1791 u43 43),Z2700⟩,⟨⟨(R u7 Z341 7),Z3957,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1171 71),Z2029,Z2855⟩,⟨⟨Z574,Z4025,Z574,Z574⟩,Z1355,Z2275,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z765,Z4092,Z765,Z765⟩,Z1539,Z2439,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3906,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z982,(R Z1865 u116 116),Z2758⟩,⟨⟨Z443,Z3974,Z443,Z443⟩,Z1198,(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨⟨Z598,Z4041,Z598,Z598⟩,Z1424,Z2330,(R u128 Z3293 128)⟩,⟨⟨Z790,Z4109,Z790,Z790⟩,Z1589,Z2541,Z3496⟩⟩,⟨⟨⟨Z187,(R Z3923 u43 43),Z187,Z187⟩,Z1041,Z1905,Z2781⟩,⟨⟨Z462,Z3990,Z462,Z462⟩,Z1222,(R Z2167 u122 122),(R u121 Z3029 121)⟩,⟨⟨Z687,(R Z4057 u43 43),Z687,Z687⟩,Z1440,Z2353,(R u128 Z3309 128)⟩,⟨⟨(R u1 Z821 1),(R Z4132 u43 43),(R u1 Z821 1),(R u1 Z821 1)⟩,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2601,Z3639⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3939,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1106,(R u101 Z1939 101),Z2803⟩,⟨⟨Z525,Z4006,Z525,Z525⟩,(R u121 Z1265 121),Z2255,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z733 71),Z4074,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1495,Z2378,Z3328⟩,⟨⟨Z880,Z4151,Z880,Z880⟩,(R u101 (R u65 Z1703 65) 101),Z2652,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,Z943,Z1817,(R u37 Z2712 37)⟩,⟨⟨(R Z360 u136 136),Z3961,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1177,Z2054,Z2863⟩,⟨⟨Z579,Z4029,Z579,Z579⟩,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u37 Z2285 37),(R Z3209 u122 122)⟩,⟨⟨Z771,Z4096,Z771,Z771⟩,Z1543,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3427⟩⟩,⟨⟨⟨Z156,Z3910,Z156,Z156⟩,(R (R Z995 u28 28) u148 148),(R Z1869 u116 116),Z2765⟩,⟨⟨Z450,Z3978,Z450,Z450⟩,Z1202,Z2135,(R u57 Z2928 57)⟩,⟨⟨(R Z621 u5 5),Z4045,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1428,Z2336,(R u128 Z3297 128)⟩,⟨⟨Z797,Z4113,Z797,Z797⟩,Z1594,Z2560,Z3506⟩⟩,⟨⟨⟨Z267,Z3927,Z267,Z267⟩,Z1058,(R u37 Z1909 37),Z2788⟩,⟨⟨Z482,Z3994,Z482,Z482⟩,Z1226,Z2205,(R u121 Z3039 121)⟩,⟨⟨Z699,Z4061,Z699,Z699⟩,Z1445,Z2362,(R u128 Z3314 128)⟩,⟨⟨(R Z833 u145 145),Z4136,(R Z833 u145 145),(R Z833 u145 145)⟩,(R u128 Z1641 128),(R (R Z2618 u59 59) u179 179),Z3647⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3943,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1126,(R u37 (R u7 Z1962 7) 37),Z2810⟩,⟨⟨(R Z540 u73 73),Z4011,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1288,Z2259,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z742 71),Z4079,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1527,Z2382,Z3357⟩,⟨⟨Z884,Z4156,Z884,Z884⟩,Z1726,Z2656,Z3746⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
