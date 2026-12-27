import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2401356 : Store4 := (node (node (node (node (node (lf 155653) (lf 11745452199) (lf 69825498701915) (lf 1711438235534458972)) (node (lf 1812127763) (lf 69823216705591) (lf 13134568226422339960868) (lf 3162395)) (node (lf 50031738724379) (lf 1513262256791060496) (lf 68727060930667) (lf 3244369)) (node (lf 125905692565637) (lf 1549291054346960920) (lf 132507124990184) (lf 3375485))) (node (node (lf 10000343173) (lf 417811) (lf 140202699612319) (lf 1148555360443678942)) (node (lf 46731190509587) (lf 14295801989) (lf 108203214782563847118569510) (lf 3522857)) (node (lf 6375596059) (lf 5839151123) (lf 139104396091627) (lf 3211609)) (node (lf 127005875298467) (lf 14832853203) (lf 2056439) (lf 100066027552796))) (node (node (lf 11342520453) (lf 1499191) (lf 106390194929471084095537184) (lf 3260675)) (node (lf 702645114753925252) (lf 1044953874766020804) (lf 62129454243941) (lf 3522869)) (node (lf 10625756950164884619280) (lf 119311307530437) (lf 62129856929895) (lf 3342691)) (node (lf 10920940892388331913224) (lf 53332555767885) (lf 7986798647) (lf 131955623329876))) (node (node (lf 1433745) (lf 11585104751532957909034) (lf 6913024035) (lf 3162383)) (node (lf 118209782145171) (lf 5167947789) (lf 1080992019110461608) (lf 3227973)) (node (lf 55528088969251) (lf 103367511432038939215052822) (lf 1080995317913796782) (lf 3162479)) (node (lf 59926672416811) (lf 139103053766813) (lf 8255266875) (lf 59926672416811)))) (node (node (node (lf 1335429) (lf 26941189365801) (lf 69825364418591) (lf 139105000063196)) (node (lf 10403094675) (lf 69823216672799) (lf 1044961022799544484) (lf 3490077)) (node (lf 981871590655615122) (lf 132506252353741) (lf 68726792478765) (lf 3277139)) (node (lf 56627600613411) (lf 15101272279) (lf 132506990739664) (lf 3473789))) (node (node (lf 13221601413) (lf 3959840787) (lf 1144037465621446814) (lf 140204243271902)) (node (lf 1677893637) (lf 125908377182341) (lf 128108608413863) (lf 3326251)) (node (lf 86441664369572614550798358) (lf 14295916691) (lf 139104396091621) (lf 3211615)) (node (lf 1384489) (lf 16846151899) (lf 2056419) (lf 1277980))) (node (node (lf 756688309946753156) (lf 11437512784544503578662) (lf 123710025212121) (lf 3350935)) (node (lf 47830433718291) (lf 1044953874766020744) (lf 1621357445551800420) (lf 3506487)) (node (lf 2886000675) (lf 990910679573217476) (lf 69826572574767) (lf 3457381)) (node (lf 32438613270563) (lf 53332555702301) (lf 17114783927) (lf 139652339056726))) (node (node (lf 1140957193) (lf 1532077) (lf 15369789603) (lf 3293455)) (node (lf 1253401) (lf 14027432133) (lf 7449960547) (lf 3211591)) (node (lf 24741763391493) (lf 9076798002144061571270) (lf 70926084202605) (lf 3375473)) (node (lf 11068532859376786243596) (lf 139103322218701) (lf 16980599003) (lf 11068532859376786243596)))) (node (node (node (lf 1409359877) (lf 62125695672361) (lf 123710025195735) (lf 69826438225983)) (node (lf 12013723795) (lf 55531042086981) (lf 57731273482311) (lf 3359011)) (node (lf 51129237069837) (lf 15101206673) (lf 68727060930637) (lf 3490133)) (node (lf 30239724199971) (lf 14564368537) (lf 974899) (lf 3383707))) (node (node (lf 1122313) (lf 12550824099) (lf 53332690018337) (lf 70927023743073)) (node (lf 46731190509573) (lf 21878325319) (lf 131407143297191) (lf 3359023)) (node (lf 122056462254230) (lf 981902380739747986) (lf 132507057627309) (lf 3375457)) (node (lf 57727649128487) (lf 9224371956933029675162) (lf 1859763) (lf 102266795671606))) (node (node (lf 9887797112474236461060) (lf 12282290327) (lf 123709958095056) (lf 3514795)) (node (lf 30238650327059) (lf 1794253) (lf 128108608659625) (lf 3440955)) (node (lf 11476967587) (lf 990910679573102740) (lf 132507192090855) (lf 3408231)) (node (lf 10994736874783114616866) (lf 68725718556701) (lf 2056315) (lf 1966192))) (node (node (lf 3288473609) (lf 16980074669) (lf 1876069) (lf 3211543)) (node (lf 10330573015638421454856) (lf 15906480325) (lf 15906726115) (lf 3342663)) (node (lf 55528088969221) (lf 9076798002144061472918) (lf 62129722695761) (lf 3482023)) (node (lf 4228259887) (lf 121510330736797) (lf 17114816699) (lf 4228259887)))) (node (node (node (lf 2483200005) (lf 1466419) (lf 123710025162911) (lf 115457138711704186097745982)) (node (lf 15944596496403) (lf 1459221259950268420) (lf 56631493189671) (lf 3227943)) (node (lf 10537312397) (lf 5839167571) (lf 68726792429613) (lf 3424599)) (node (lf 10847144912193109418018) (lf 6376104027) (lf 811091) (lf 3539327))) (node (node (lf 1188963496839159812) (lf 20669939732) (lf 53332555735073) (lf 3187075)) (node (lf 117108525670547) (lf 14564253893) (lf 9076843046387410583718) (lf 3391797)) (node (lf 53328528777241) (lf 12544200349672429731860) (lf 8855504637150434525356) (lf 3514795)) (node (lf 10920688686960707141640) (lf 53332555816989) (lf 8523800679) (lf 1490998))) (node (node (lf 112711552966797) (lf 1384601) (lf 6913040483) (lf 3227913)) (node (lf 10256777044239291965458) (lf 1679437) (lf 16175145189) (lf 3350935)) (node (lf 8338730055520019054755) (lf 52232641470487) (lf 140203907735727) (lf 3211625)) (node (lf 837765199746654370) (lf 139103322218715) (lf 8389615675) (lf 837765199746654370))) (node (node (lf 114358941221000) (lf 16979959965) (lf 13134568226422340206660) (lf 3375385)) (node (lf 972861642219094152) (lf 8707854109071898083468) (lf 16040943787) (lf 3260747)) (node (lf 125905424130211) (lf 48934106603545) (lf 111225898279995991998988336) (lf 3252619)) (node (lf 4228243495) (lf 9298167940976811278492) (lf 14020102025499227553884) (lf 4228243495))))) (node (node (node (node (lf 286725) (lf 16040452267) (lf 69825498701911) (lf 16980599021)) (node (lf 5570224147) (lf 69823216705583) (lf 130307497435301) (lf 3195163)) (node (lf 50029859659795) (lf 1513271052884082704) (lf 62129722712109) (lf 3293521)) (node (lf 774711505958748292) (lf 123709622509781) (lf 1085498367919587536) (lf 3391869))) (node (node (lf 11074084997) (lf 3959873587) (lf 140202699579551) (lf 140204511772910)) (node (lf 5704425491) (lf 15369543813) (lf 108203214782563297027211302) (lf 3195179)) (node (lf 4228112407) (lf 12470404365078758055954) (lf 132507057873069) (lf 3227993)) (node (lf 127005875364007) (lf 16846135515) (lf 2023651) (lf 102265050841116))) (node (node (lf 10268844169) (lf 34638307680295) (lf 106390194929471084095471648) (lf 3285391)) (node (lf 1237015) (lf 972891882010476680) (lf 57731273498665) (lf 3359031)) (node (lf 1335331) (lf 119311307530389) (lf 69826572574827) (lf 3375461)) (node (lf 1400875) (lf 68725987057749) (lf 7986667575) (lf 1736788))) (node (node (lf 1433759) (lf 11585104751532957909018) (lf 13060772241828668530722) (lf 3211535)) (node (lf 118209782210711) (lf 7315628109) (lf 1925227) (lf 3260741)) (node (lf 3020202019) (lf 103367511432038389123694614) (lf 1144046262788374702) (lf 3211631)) (node (lf 59926403964941) (lf 123709890928845) (lf 8255135803) (lf 59926403964941)))) (node (node (node (lf 1335443) (lf 62125695688749) (lf 12913153249393756520478) (lf 2089087)) (node (lf 12013707411) (lf 11732412989545260630046) (lf 1062975421309026468) (lf 3440927)) (node (lf 981886983952621714) (lf 123709085556881) (lf 68727060930661) (lf 3375445)) (node (lf 30239724216359) (lf 14564384921) (lf 1007735) (lf 3506557))) (node (node (lf 11074183301) (lf 12550856883) (lf 1144036915530088606) (lf 1148555360443678942)) (node (lf 46730922074117) (lf 1026937276964839556) (lf 131407143526599) (lf 3440941)) (node (lf 10671579287) (lf 14698602707) (lf 132507057823949) (lf 3244383)) (node (lf 22542605918217) (lf 14967070875) (lf 2056403) (lf 125355600674856))) (node (node (lf 24740957921293) (lf 11437512784544503578646) (lf 123710025212113) (lf 3449251)) (node (lf 30238650343447) (lf 1044953874766004360) (lf 1621357445551783976) (lf 3522871)) (node (lf 6644097059) (lf 990910679573217428) (lf 13503521126143666995246) (lf 3506533)) (node (lf 58826892337187) (lf 68725987057693) (lf 16577781975) (lf 1835104))) (node (node (lf 3288473613) (lf 1532061) (lf 15772475619) (lf 3326223)) (node (lf 48929945346057) (lf 14832771277) (lf 7449960491) (lf 3227975)) (node (lf 55528357437477) (lf 8191327264458147414166) (lf 62129856913489) (lf 3408241)) (node (lf 11611234469) (lf 123709890863261) (lf 16980598971) (lf 11611234469)))) (node (node (node (lf 2483101701) (lf 62125695672337) (lf 140202833862875) (lf 115457138711704186634747998)) (node (lf 14161207443) (lf 55530505150469) (lf 61029942616135) (lf 3457315)) (node (lf 10478164982626875818004) (lf 16174948497) (lf 68727060930605) (lf 3539285)) (node (lf 56628540137507) (lf 15101272217) (lf 1007715) (lf 3408255))) (node (node (lf 22541129293829) (lf 12550824083) (lf 53332689952801) (lf 70926889525345)) (node (lf 5704491029) (lf 15503909063) (lf 9076870068535266394310) (lf 3408175)) (node (lf 18144022470681) (lf 1744981) (lf 139104127590605) (lf 3408225)) (node (lf 57727112241161) (lf 1810525) (lf 1728691) (lf 116560447045686))) (node (node (lf 9887797121270329483268) (lf 1107986125593821334) (lf 123709958062288) (lf 3547567)) (node (lf 47832446984211) (lf 1925325) (lf 16175145191) (lf 3522875)) (node (lf 12013838499) (lf 1761367) (lf 140203907735787) (lf 3457383)) (node (lf 10994736881380318601250) (lf 68725718491165) (lf 8523849851) (lf 2064508))) (node (node (lf 5435957257) (lf 1417373) (lf 57731139264581) (lf 3227927)) (node (lf 10330573015638421438472) (lf 13758931085) (lf 16846266603) (lf 3162443)) (node (lf 3020201989) (lf 9076798001593970114710) (lf 62129454063665) (lf 3359091)) (node (lf 7449485359) (lf 139103053717661) (lf 16846250171) (lf 7449485359)))) (node (node (node (lf 4630683653) (lf 450611) (lf 140202833862815) (lf 115457138711701987074490430)) (node (lf 1677893651) (lf 14295867589) (lf 108203214782563847118798918) (lf 3309863)) (node (lf 990878240020267148) (lf 6107603027) (lf 59930162339885) (lf 3473751)) (node (lf 127004935774371) (lf 6241869907) (lf 811059) (lf 3211649))) (node (node (lf 1188972292932182020) (lf 169328146415636) (lf 70925010313249) (lf 3195139)) (node (lf 117108525703317) (lf 13356277897) (lf 9076870068535266164902) (lf 3424565)) (node (lf 53328528777233) (lf 12544182333624451366932) (lf 9298240007368015970476) (lf 3539297)) (node (lf 10920940892388331929636) (lf 68725718605909) (lf 8523800663) (lf 116560715481146))) (node (node (lf 385041) (lf 12215189656) (lf 7181475939) (lf 3293449)) (node (lf 118207768879251) (lf 5436448837) (lf 132506789388457) (lf 3547567)) (node (lf 1351717) (lf 103367511432038939215151174) (lf 140203773485287) (lf 3228009)) (node (lf 1053937981860438178) (lf 123709890977949) (lf 8523833451) (lf 1053937981860438178))) (node (node (lf 1204243) (lf 138550948757660) (lf 13134568226422340206628) (lf 3408153)) (node (lf 1269787) (lf 1712209) (lf 9224444023324234498218) (lf 3293515)) (node (lf 125905692565667) (lf 53332287348761) (lf 111225898279994892218925104) (lf 3449251)) (node (lf 7449468967) (lf 9298154428528259072156) (lf 1711438235534573676) (lf 7449468967))))) (node (node (node (node (lf 141839281831940) (lf 16040452263) (lf 53332690001951) (lf 16980599005)) (node (lf 82814444134824463330082835) (lf 69823216705567) (lf 1062977070778040516) (lf 3326235)) (node (lf 10404368998033204142098) (lf 15101206733) (lf 68726792478821) (lf 3342673)) (node (lf 1368103) (lf 14564384981) (lf 132507124990160) (lf 3416479))) (node (node (lf 13221568645) (lf 3691405331) (lf 1008928926708973726) (lf 140204511772894)) (node (lf 1946361877) (lf 125908377247941) (lf 131407277777095) (lf 3244331)) (node (lf 6375596055) (lf 14430150867) (lf 139104127639781) (lf 3359067)) (node (lf 819750800968704162) (lf 14832853147) (lf 2023635) (lf 117658213859356))) (node (node (lf 11342585993) (lf 34638307581975) (lf 106390194929471083827036192) (lf 3293443)) (node (lf 17044108140563) (lf 1044949476048404616) (lf 62129454243881) (lf 3408183)) (node (lf 2617548835) (lf 121510330785941) (lf 69826572574823) (lf 3391845)) (node (lf 25841543503907) (lf 53332555767837) (lf 17114783975) (lf 131955757547606))) (node (node (lf 11678236816) (lf 11585104749883086422042) (lf 15504023779) (lf 3244303)) (node (lf 819742003801809042) (lf 6241755149) (lf 7449976939) (lf 3342661)) (node (lf 6778298403) (lf 122610110881943) (lf 1144045712696983726) (lf 3285391)) (node (lf 11068532859376786292772) (lf 139103322218709) (lf 17114833147) (lf 11068532859376786292772)))) (node (node (node (lf 10872832132) (lf 62125695688745) (lf 12913288357932669026334) (lf 70927023726655)) (node (lf 14161191059) (lf 11732696719070832476190) (lf 1062977070777794724) (lf 3178785)) (node (lf 1286173) (lf 132505178579089) (lf 62129722662989) (lf 3391829)) (node (lf 56628003282983) (lf 15101272277) (lf 974947) (lf 3539325))) (node (node (lf 13221666949) (lf 12282388643) (lf 1843297) (lf 70927023841393)) (node (lf 5704458261) (lf 1630279) (lf 131407143526567) (lf 3457325)) (node (lf 14966579355) (lf 14430134419) (lf 132507057823917) (lf 3277151)) (node (lf 57727112241189) (lf 14698569883) (lf 2056371) (lf 1376296))) (node (node (lf 24740957888517) (lf 11437512780695877238806) (lf 1013431976714764496) (lf 3457285)) (node (lf 47830836387863) (lf 876621) (lf 132506789404901) (lf 3359035)) (node (lf 87650737709102135901454371) (lf 972894631594852500) (lf 13503584177088541573166) (lf 3539301)) (node (lf 58827831877675) (lf 68725718556749) (lf 16577781943) (lf 1867876))) (node (node (lf 5435957261) (lf 2072763) (lf 15504007331) (lf 3358995)) (node (lf 10330573015638421454868) (lf 15906513101) (lf 109412288176133265261609002) (lf 3260743)) (node (lf 2751766533) (lf 9076798002144061571222) (lf 62129856913457) (lf 3441009)) (node (lf 11611185293) (lf 139103322218653) (lf 17114816747) (lf 11611185293)))) (node (node (node (lf 4630585349) (lf 62125695639569) (lf 123710025195679) (lf 115457138711704186634747966)) (node (lf 14161240211) (lf 55531042021381) (lf 61029942616103) (lf 3162407)) (node (lf 10478164980977407000588) (lf 1080987069898653840) (lf 62129722466349) (lf 3359063)) (node (lf 56628540203047) (lf 1008925627905638552) (lf 1007699) (lf 3441023))) (node (node (lf 22541666164741) (lf 837769598262853778) (lf 70925010329633) (lf 1729453183866896480)) (node (lf 5704425477) (lf 15436792007) (lf 9076870068535266394278) (lf 3309873)) (node (lf 53328528793625) (lf 48933972369477) (lf 139104127590573) (lf 3440993)) (node (lf 57727112224777) (lf 53332555817045) (lf 1126035161941164210) (lf 117659958689846))) (node (node (lf 112710479126669) (lf 1499305) (lf 123709823844560) (lf 3178761)) (node (lf 47832447049751) (lf 1925339) (lf 132506789404841) (lf 3244351)) (node (lf 11476983971) (lf 52232775720983) (lf 140203907735783) (lf 3539303)) (node (lf 129204227498147) (lf 105181121531399715726917660) (lf 8389615723) (lf 2080894))) (node (node (lf 5436088337) (lf 2072749) (lf 57731139018789) (lf 3277079)) (node (lf 10268893321) (lf 15906611405) (lf 15906726059) (lf 3195211)) (node (lf 6778363941) (lf 1777753) (lf 111225898279995991999184944) (lf 3391859)) (node (lf 3154468903) (lf 139103053652125) (lf 16846119099) (lf 3154468903)))) (node (node (node (lf 4630814725) (lf 483379) (lf 140202699612375) (lf 115457101795695841518534718)) (node (lf 46730922074131) (lf 15369609413) (lf 108203214782563847118798886) (lf 3408169)) (node (lf 4228128799) (lf 5704933395) (lf 68726792233005) (lf 3490135)) (node (lf 127005338443943) (lf 104576584825608357357961242) (lf 679987) (lf 116558433779736))) (node (node (lf 9731907717) (lf 169328146415636) (lf 106390194929471084095537232) (lf 3227907)) (node (lf 117108257235077) (lf 14564335815) (lf 9076870067985174806694) (lf 3473717)) (node (lf 53328528744465) (lf 12544200348022960848916) (lf 9298226494919463764140) (lf 3228003)) (node (lf 10920940888539839889416) (lf 51133398294557) (lf 8523800631) (lf 1523770))) (node (node (lf 148437157003280) (lf 1531963) (lf 6778806307) (lf 3178765)) (node (lf 118208171548823) (lf 6241755205) (lf 15638241449) (lf 3178821)) (node (lf 24741763391523) (lf 103367511432038939215151126) (lf 140203773485231) (lf 3359083)) (node (lf 1053944578930204834) (lf 139103053766869) (lf 8523833435) (lf 1053944578930204834))) (node (node (lf 1543675923) (lf 34638576148527) (lf 13134550210374361710628) (lf 3490073)) (node (lf 32437673631771) (lf 62128917192781) (lf 1941613) (lf 3342667)) (node (lf 125905692598437) (lf 53332287332377) (lf 132507192107217) (lf 3187075)) (node (lf 7449600047) (lf 1826911) (lf 1711438235534573660) (lf 7449600047))))) (node (node (node (node (lf 1204357) (lf 130853629149350) (lf 69825498701855) (lf 16980484317)) (node (lf 10134659219) (lf 69823216672815) (lf 1062977070778040484) (lf 3440925)) (node (lf 10404369013426501148690) (lf 16174948557) (lf 59930565189677) (lf 3227987)) (node (lf 30239321546787) (lf 119311441764505) (lf 132507124957392) (lf 3441021))) (node (node (lf 11074117765) (lf 3959840803) (lf 1144037465621479582) (lf 140204511707358)) (node (lf 46731190542357) (lf 117111747289221) (lf 131407277777063) (lf 3309867)) (node (lf 6375858207) (lf 14698586323) (lf 130307900350637) (lf 3277149)) (node (lf 1035923583082487970) (lf 14967070931) (lf 2023603) (lf 131951865233436))) (node (node (lf 11342651529) (lf 65425170161703) (lf 106390194929469984315408416) (lf 3326211)) (node (lf 30238247673875) (lf 1044953874094915720) (lf 62129454227497) (lf 3424567)) (node (lf 2885984291) (lf 119311307415701) (lf 62129856897071) (lf 3424613)) (node (lf 32438747504683) (lf 68725987057741) (lf 17114783959) (lf 1753174))) (node (node (lf 1187857) (lf 1126002723126591642) (lf 15772459235) (lf 3260687)) (node (lf 963857191877664914) (lf 7315496973) (lf 7315742763) (lf 3162439)) (node (lf 3020234789) (lf 122609976533143) (lf 1974385) (lf 3309935)) (node (lf 11068532857727317475340) (lf 123709890928797) (lf 16980599019) (lf 11068532857727317475340)))) (node (node (node (lf 1089541) (lf 26941055115281) (lf 12913288357382577635358) (lf 69827243663423)) (node (lf 10403111059) (lf 1613893) (lf 1892455) (lf 3244321)) (node (lf 15944730714125) (lf 16175079633) (lf 62129722662957) (lf 3424597)) (node (lf 56628540153895) (lf 123709622493337) (lf 974931) (lf 3359103))) (node (node (lf 13221798021) (lf 12282388627) (lf 53332690051105) (lf 70927023841377)) (node (lf 1946329093) (lf 21878194247) (lf 135805726941383) (lf 3522861)) (node (lf 14966579351) (lf 14698569875) (lf 139104396091597) (lf 3318163)) (node (lf 26940786663433) (lf 16846119067) (lf 1859795) (lf 1409068))) (node (node (lf 42334217805837) (lf 12282388647) (lf 123709958095064) (lf 3482023)) (node (lf 47832447000599) (lf 181426532859980) (lf 15638257893) (lf 3391803)) (node (lf 11208532131) (lf 990909030104334484) (lf 13503584176538450182190) (lf 3359079)) (node (lf 32438747488291) (lf 51132995575837) (lf 16577650871) (lf 1884262))) (node (node (lf 2214731785) (lf 12550774941) (lf 15772442787) (lf 3490067)) (node (lf 10330573011789929414664) (lf 14832738501) (lf 16040960235) (lf 3293511)) (node (lf 6778331173) (lf 9076770979996205891734) (lf 70926084202545) (lf 3457393)) (node (lf 3288719399) (lf 139103053717709) (lf 17114816731) (lf 3288719399)))) (node (node (node (lf 4630618117) (lf 11216124826914795126800) (lf 140202833862871) (lf 115457138711704186634616894)) (node (lf 1220629) (lf 1459212463857246212) (lf 61029808365639) (lf 3211559)) (node (lf 10478164982626875768844) (lf 1728595) (lf 68726792429645) (lf 3408215)) (node (lf 10847144907794660253730) (lf 1794139) (lf 1007667) (lf 3506559))) (node (node (lf 22541666230281) (lf 20669939748) (lf 70925010313305) (lf 3162371)) (node (lf 117108257235091) (lf 14027382981) (lf 8781695141208057757862) (lf 3375413)) (node (lf 18143888220177) (lf 12544200349672429731908) (lf 130307497500845) (lf 3490145)) (node (lf 57727649128457) (lf 68725987057755) (lf 2023543) (lf 131953610063926))) (node (node (lf 112711552868493) (lf 1499289) (lf 1859683) (lf 3211529)) (node (lf 10256777031044749778962) (lf 15705260236) (lf 15638257833) (lf 3277119)) (node (lf 12013854883) (lf 48934106488855) (lf 132507192058031) (lf 3178857)) (node (lf 129205167038635) (lf 123709890978005) (lf 8389615707) (lf 129205167038635))) (node (node (lf 14026940553) (lf 2072733) (lf 59930162274341) (lf 3326231)) (node (lf 14563877013) (lf 15906480269) (lf 16846282987) (lf 3244363)) (node (lf 6778298373) (lf 53332287348821) (lf 111225344864161882050265136) (lf 3539315)) (node (lf 7449468971) (lf 8265136760400524181660) (lf 2072701) (lf 7449468971)))) (node (node (node (lf 78582687194285503361908741) (lf 417827) (lf 122610245099679) (lf 140204578824415)) (node (lf 1946329107) (lf 15369674949) (lf 108203214755541699262988326) (lf 3457321)) (node (lf 2080595991) (lf 6107619411) (lf 132507057873125) (lf 3539287)) (node (lf 127005338427555) (lf 14967087323) (lf 13651140118577370775602) (lf 1245208))) (node (node (lf 10268778629) (lf 20669825044) (lf 106389051217826615441096736) (lf 3252619)) (node (lf 117108525670533) (lf 15638143185) (lf 1908841) (lf 3506485)) (node (lf 10625756950164884652048) (lf 12544200349672429617172) (lf 1957999) (lf 3309923)) (node (lf 10920940892388331929608) (lf 68725718605853) (lf 7986798679) (lf 117661971955796))) (node (node (lf 1302673) (lf 34638576050203) (lf 7181492323) (lf 3244301)) (node (lf 118209782161559) (lf 7315497029) (lf 16175145129) (lf 3195205)) (node (lf 2751766563) (lf 103367511405016791359471638) (lf 140203773452463) (lf 3441003)) (node (lf 1417261) (lf 121510733455517) (lf 8523833403) (lf 1417261))) (node (node (lf 1812111379) (lf 34638576148511) (lf 13134568224772871192612) (lf 3522841)) (node (lf 32437539397651) (lf 62128917192721) (lf 62129722712165) (lf 3178833)) (node (lf 125905424130181) (lf 1549291054346977304) (lf 1085498367919587536) (lf 3219847)) (node (lf 91277957943850287122169894) (lf 53332690034775) (lf 1711436586065690716) (lf 91277957943850287122169894))))))
set_option maxRecDepth 524288 in
private def p2401356 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a63c88668829b1e440a640858f2202122cfc7770b3d1a463ba859e89db1d7c276468b8eba13b2231c73f08c519be39e8462873b1c941ce43238e0e0c8a336c70906450b3e37d82ce83ff1acc0ff46698d6207fa0a6c69102991996349814c82531a2c09440858cda0212330c66f01090176334805c8c9b198402e46458cca017200fc64d003d001632280048c83190400246478c8e0012470c37911c122262e58888912718c444948e5864e239243fc22310fd23f610188fc927b116424e493b8b960acc25948e18632033c1ae489185662382333c66700b919c600288910ce10dc61e883709273088410f816d0c791b5e36b828a8c7718ec00249378f0e17ea369c6db0da524d613186b70d9b1e44366493388d20562498c59b08f5214642882528ee71e443b94741800a118c32386d90e811bd6167854b0dea1dfc3b1492f874624b61cf8624908f211c11c492b8ab21612494c7110bf9249e2a98622924b14b4246492382ae16d2346c05d0cc21df434649218a5a05f4246491f8ab6188a1b8c0b30ef50dae1b585a506e124762e985fc9237172c1598370923318e436e4917841a0854146c28d0daf1b5c02e46678eca199a457c21b115d245608683fa922708ec488c69f0375243e18c83388d77174c35d490d8b0e162417a890b89de0b5a484c3a1073e0da2483c2ef05d60b02411c53f10452416471864b046d1eae0ba81670f5518a610d88048c4f18a42d0862692070c641af490189b2121247fc5910b1e23da3bdc2390d771aec3bd85fc91fb13e40ed48fb843a08f239ac31f07fe0d6a31bc77d0c6e0012370c7790dc119663bc86588e331cd438c48f98a5e182247bc23911eb204419c48f3879617f237ec6fd059d23c61be80ad11d523be0b784c7038123b60ed82669187116426188ab118611ea475c0f30d7208e2474c21b0499239e2d2834891cb0f741d848e38b2e166c2ff87498e9211ea470c047058d237e22f84610fc923761e1833891b7165419c48d9843608da46bc0cb018e18fa46ac16f11a7086c11d48d18476211e2ce83388d3f211c34f48cf8bfe1c463888338919b17ec413857a909f033c2e1824a8e93213c3a4467f8a1617ea329c6530cfd198e331805c91971ae407940f78b560d2407b834e919304b4085464f8c9e1a7a463c3070b11231626684868def1bdc16748c38e8a1a72460c5e50fa910be21780ec917f11f42cc833a89a3134424348bd815a0cea37cc4df0b1105a60b481c08c870b3c32186f89177061424f48b9831609f412448b78b560a6c1c283488cfb1ce433e47e78b52119c3f38608916b0a8c244464b8d761af4325864f0f0e1d242ff859308f522ce10e8804916311942e582b3099e12e2457c5c1031e0922456c47b0b2617ea455c4c3031e06ea453c3dd114d22a6056823e8e2b1e4438a46d78cce1d9436b48a7864e0d3a452c465053e133c24448a382fe0aa424448a18a4215fa44fc55108d612ca44ec41106560da244dc3270691226628f889788ce121244ac0bd069921762d486228de7179442e46398c721bcc16748938a8a100c30c48918efe18ea447c5d30bf5223610e823d11171ff42fd477b8ef61e1a444c2b310b216bc25c461b86320d7230cc61b0b161862443c5df04c122162c885970c2d220e23e88818fda08da429c16f0f991c463c3870f8ef61c3a328c6bb0d7e192c32887870e22214a43fc5bd0502092a43ec5970bf921ee14f848490f30acc1b948778dea0b3a344c6510d1121d620b85c70c4921ce2d5836c87e70fcc192834a8c9319dc16786490df921c6201861690df16bc1a5486d860a1152435c5e70bd20b5a434c8110675219e408823c90cb119424248638a52121a430c2f105de182242fc5e50c1121762aa86228ddb1d94376485b8be2099a42cc2b30b960dba42bc5d30a3217ea42ac5d90bf9214e19e85950bf92146258862a908b07a442285fa909f1dc43c4484d853e1222425c5c90c45212611d87ed08f9211e32786bc908b1e24356c7710d59210e3b587458f0a1d12420c32706951cd63258734907f0f2c08b48318b5e11a4418834c907b0c6419d483b84b21e7a41cc3d10bfd1a0e3bf8682906f1aec3bd86aa8d471dfc351483584b21eb2419c3910f8520c605b800c8e8f1dec3a3482f87161f1a416c2810c2d1b0e36187910cf120ae02e82cf0cc61dfc37a43418b5e0d04244482987ca0d2a39bc7390e6d1e0e22087830f0a1cca413c7f70ed51b2e32986ca8f1f1e443c748258256023c072482387fa184a410c32506d9207e3ca86c78ef61b1a40ec79510371dec38c481984721b0632986c0902f0c941b4481581de1ae635c87850cf5204e27e85fa90231fec35f480f816e0ca41a5480d87a217f23b9c7730b3d202e02e803b0cc21df432a48098de219ae02e86490cd5201e1e58440900b059c11b480382ea08da400c16f046d1ffe10e85ff04721ff63f087868ff7194438847f9843a08e23fbc7850f051fd619785b48e9f1e443a747f38f221b0a3f8c1170226013407f80fd0c7f001402e863b0efe198a31ec0050c7e18f23f7c47b0fdb1af43f5c7710e911fa610d82388e1b1e1438647e787b20fa416b47e5800a0b3c31e87790ded1f8e1f286088fc3192c35d47df8bb217ea3eec7850d711f6e2e180cf06f60d7a3ecc2fd0792111a3ebc29f0691) (ReplayFast.packedGroup 6 0x2b4406c8dd102208e2388c0a707a21c4440649ef8dd20aba4f6c30705f127ae0bb823a93d3004c00a88690475279e15789e58dd61bda404c49d0936063440482ae8e731ce41778770936f141c4db49e3863e0c843f249e1845a08bc006463f819a032431f49df882e114a4eec29f0912276e2d7834c904f223c413857493b3272c28c87eb0f1217ea4ebc5bb0806184a4eac50b02de274e2fd89d18ffa08da4b6c5bb0e2a1e3c1ad896d0c25273e4c489cd8ffa21524e5c51912c9272610281a48d0b098c04084e784c2098c2738105820a1a1437e48cd8a26084446649c781c20cb442c483d86f220f24e2c379121d270e07e81330225270615984b30972257c10282d50ac526fe140822312b6207c42749bd86fa23724ddc27f04fa19124dcc30f071211524dbc45b12c926d6015800c9367047412549b183f607cc0dd480d8bb2203245cc2231171264e11180cb132526be37b845d0c79268620b89a0935b134c4d5c5cd08da068425a49a982be18ea35ac2810c29085e35a8216934f04d406580f0934b047c13147278e4e0a620b0c45d02c1268e23284cf090d26861c4844e933f0cac2da48798b9621e24cec541093505a601a8168933705740c381ba93330abc24f499788d2122a4cac03502e207024c9c27f04951f664c087d90a1a1bea4c8c50d09fe11dc37e8647063a027419d498f8a5218224c6c20f0381262e01b813701e5262610e8876930b0a24143866282c3058423d44478276111a4c1c1bb002606fa39ec6fd0c72191c36e82270e7a0a62393c035003a070216ec33905ba0cea1eac6430e4e0f524bec31b02020ef44bd839c92ab172c267895492f70c6c1cc8338876b0c6c1da84010739258e18c831d0ce319c406c468d8c9a198c36e863b063a0ce419d82dd053104fe346813e929b177c203897c8fcf177c14185490c291f664c0848105221bea2cfc7ad0b3e1f4a382c6990331167e4a687c30f3e1ef43dc821d0fb21f442cf87d511821724312862307fa154c4b187cb082623e416b459f8fb21e7c3e180ad043a08e43e8827504ee1ebc3d487050f96167c3e685290fce18242f385e912020b5a2cfc6bf0ff61adc3c786c10bbe1f4410e80ad061e114422a83fd06ea0e243e383190b7622f419c859f0c2e184c16e83bd08b2116c14186f48e0b09dc3d480ad04721afc39b87fb0d1219f41be8963128a257409c83c50806101c18e80ed022e1c1422347d9843a1e7c3e180ad0f721f643ea88c10b9218941fe827504ee258c3d787a9042225ec3e689850c11258e1be80ad04ee08e43d486bf0272258a3ecc79f0f861f644c187cb0bbe0874056827504ee08e43d787a90d6e1e3c4bd87cd130a1f9c30485e70bd20b5c182897908a21f3c1fe89878a8a16e4309498589fa14cc29280c5072e0b5a4bdc2390d7a1ac43f586ad02ce131c287848108f615ec472829108b211744bd83010e061a6a3ecc7d9130708444a447d98f861e7c1be821d015a09d413b82390f5e1ea435f8139078a19f434487fb0e6e1f640768113067225fc07e80ff0632031406c85030c91260627f845b08f525fe18d83b5067125f6142861692f708ec35e86b10aea244c0fd819892030a744804979853a133c2424705809e0c0c06c86770e0925de2dd87c692eb00c4079497381fe0992062c16711521af435686bf11ca07a40f2804f009a0312330c1e903ca01440e686390cb9042e085811a818b02b410e81c9038e073437b86fd0c7a19ac18e80ff018a19824b8c29912df1b8432f495f92be0dba4b6c2ad0a7e12ca4b5c6eb0eb60abc11d849b0d271a4c35e496988b2130c23d49678fd611ea4b2c16b08f5258e1e287370881258638a86789087210c2ba495f81c6109c1b4495d86fa029c1e2833892b7177c4384959854612124abc4b3097208142b149558566119445884b3040a158c0d284ef029e121a4a9c613103a0d6a438c5bb10e125462dc85450c29253e32286eb056110be067831906fa1adc35f87150cfa1fec38e842f06712536120825a929709dc3d4494984ea1eba4a3c401080e20aa4a2c037027a03ca4a1c1c908c205324a0c035037924fe18e80c701092396107804b03d123862de818b0a920924446c81f0c2921de056823890b713ac002c0050d4e07423bbc27d0eed1e460e3863e8f0b1b24359835e8eff13f423d477d89de158a3bcc5bd04911dde111818b038e09242c582608eeb17142ad84b28ee316ac1a5476f84361cbc11c87658fba1b123b0c4670b691d7e115885a8ebb08cc118800c8eb7087c110863c8ea70bd4178834e8e7f116c3b9473d88ba1dca39cc5ab06991cbe10d824a8e4b086c12444b7896e168c25d47238bb2223238ec5c311c11b662f488e48c8f1b6432346a98db21aa2342c6d90d0919de36c8676859f1cbc167405d8e5e0172002c72f00091c0e39787028cb71cbc32d46ef8e5e1bba320c7650c811b8e3b286e28cdf1de433743238ef20c8a384c7790eb51c1e3bc87228d331de434c46738ef219ca375c7790dd51bee3bf88768c771dfc31d46df8efe1b7a326c77d0c991b9e3be87608d2b1df434a46818efa1a0236dc77d0dcd1a8636d86a08d5f1b6c35746918f0a1a42367c7850d9d198639c86608d671ce438e46658ee2199200fc771003d1ac63b8876e8d271dc43a9468b8f221a2a1cec7910739)) (q (ReplayFast.packedGroup 6 0x16ec1c487c69033029440c4303860600b44e382b30536003444e82d7045a11b44fa4ae784561ef24afc4d3061e0b02378c7cf0f8e1ee41b387c305661bc440b895f07520e7c2da8349069600b44f04ae58a5a2312571c7cf0f8e22c43e64ae1853e0d424e0c7cf0f8e1ee41b387c3070a1bc44e04adf87ba2b761f782d694c7163453146f188da16bc159838510b2205c4af839f15111b1e20186c6888f0bfc22346478c8e1bc2519c3c3146528160678a0495b714443004ad98a220f4c3004ad78a2617ea55bcab7047d1a6634c819895ab16544c34ad388ba053235cc0ef0d7223520aac15503492b460b3823e959f00e432c86448ef3088c3bc4a438b8e290a566c16f03792b2e03e824c959305bc44089689087143c54384c110852b1e09180ec957b131c0b88295157922b635e87e10fd61e1c4564a8385662a0a468c0ad07860df42fc878d0f0e1b0438788d08cab1ae40764637807218dc32a4ac5815a1e7a561c7cd0fa2142c3e948718ba621c255fc527157d2b0610d884e957f14dc16b4abd8a16120255dc29b07e20d2255cc58b0bf51de6140877890fb1f743fb887d04712ade057875a956b1ae411f4165815a27ac0b2823a95670f0c4e74ab18b0e0bb42c049d193a2223a49ac17512692abe1e1833e908b14640b58844955b185c0fe8612955704f401b80f0955301743b349278bda249a535c70d0fee29aa553c4bf0b012a9638688d09547147c2434aa18bb223ec3fe85fe953f199c33a80d8953b145c1e38600953705b40af863c945b171425b84b30b5211b44258a650349075e0eb85230aa213ea4edc3c501660c641bb88f689eb17cc27a8266927f16bc242482993b612123a2c87b053e0e444ed46ff87ba1822326c4c70e89027604e893e86070c944144075878618bc2e985fd0f021e3c4eb83770e2a0c642dd840306b61e1c38783370f161cdc43881fd0c36048c220843d00ea191437582b105b6193437f8545060528562678a2c9047172c41149c18b9e27024f4c5c3142925f605a89e8904f18b441345e38bc625f24a9c5bb12a52a262d78a8892bf173c4af4a55899e2952513c37d144d250e1138942927f089449f48c588ca23121dac5dd076925e62328978920314ac4804a858b9e2a1252cc4d314b129762948a5c8eeb11ac3ba499d86360c74323899c834f05540d3499d8de21bf4157899c940f086c0568a06953301bc40548f581660f1447a823c9107130c22c821b02de220a54bc6330c012a56067837b13f926a611c8237015e26a2549c5950fb52a4627e8600951f1ff43004a8d853e0d321b3c7c3064a1f1a1b2c36706ca0b0a545c0bf0019279e201840113cd225e26e848488ef0a7c26e889682cb059423b4a8986920d2c016808700192a1e0ba850f14fd29f653e87928d1707343454a85865a03841b9499193220b8a2b2c5890aca161a2a0c541039a13b2541c3310b6929ee0ba823c811f023c53d4823856624ec411836892b70a044ad4a818b7a261433184070c2d29fe22c84c108f51596277856494fb1fdc42b4a7b8256039a53cc0bb07220d42414c383105129de20985ef0c49009601282aa94eb0f444e2479d816602943ce478387961e0a479c5d311e529ce1d988f694e316543094935843a176449a823694df149429982d694db14bc29082d68977172c26b82b30975267e2f785c7133d022619780890761291e523824c94d7236c2fc4a6982de088404d823a9323175428285fa88ef11dc4c8831b067526be22d89ae94cb17145324a35877e28d2533c6370dba0a5a532c55f0c45298e23e847b05be0a5a34cc6990c891bce2e286f294c3011c1644a5f813e08e252ec4cd10c9296e0b7848094b31544235893a94af154423584b494ab119445889c91275294e03880730af529462aa85c50c45293e039806f088929362c985fe9497175428485fa902b0de4067821b015a205443b440d8e521032524c0cf0ca61b2c078811d109d291e0d580ee81cb04bc0724a458fe61d3c126849f01860ab41b74a43882e0da42d5862494830e7c4864a3f81de28f604e80ab0c7522362de84b90966061429f888d0e49230e0b788c294771e3c4eb4a398b4a0d3251bc3b7146b175c2fe42e38bfa17ec17183b70ded1c6638c843c87ff10141ff882a8e8b142c0b788ef0d3a1f743a28931926208da519c0ad14661e343c386c10e1e211a519c0ad10fa17f443b859511e928c6316888e945f131c0b781ba945b11944d1848502b60a3c434823e945714042ea85fa945315242a1882a927308fc49c8238944f0c6405688dc8f071e0c2fe48078272201a38cc71906b5289611685cd0342094a509c36f06d204bc04380e48d8f1b2436386b30f2a284a32ec64d0cba014250fc5db143d288e18c835a94430c941a44a1f8bba20aa50ec46b0b69286e1ee834a943317743094a178542225250ac0cf06f6213c2ce835c92d305bc4b44a1386ba16544384a11855a0d82507c50f0ae9200610d88008d87093436180ee941b0f14505c31906720d6c38687169413063c4894a07847e1d941264a05815a1dba501c7730d6d2806154802b091927fe1ae896101d927f609c80ec93f705ec0c0800c93f316cc1a549f79182263a4fac5e70b69218e26d886293e70e441a6410984ce09ac0844641849a092432081230cea035a4f8c37d0436) (q (ReplayFast.packedGroup 6 0xb5c08587cf0b7e1f1c20b838905ee0bac22942f7860a1132085c7e300a62bc41c180ad00aa17b42f782d70b1e1644085841713420ecc17588f706ea114a085c7e300a62bc41c180ad00aa17c43de87f90d7e1fec2f685ef05ae16a42c787c70b860de44e2883d0f7220641d9828f0f52133c1828a150912114429b82f70836187c4d58183000e00ac0854055870602b4238858f0b2216dc43a8a770c4a188c3e3841b0b7e0de43e7881914ca15542ad87a900ca1f4416b83eb00ce015418582d9053a0be427e85370f5e059c11b82110d7e1af43fd86ad117a07a400b897100a10e0e3e1884b0f8e0e0c43a85ed0bde0b5c15283e31441212e3e185b714ee212c2d585ed05ae0a941f1838d0691212e2db85c30f7229dc2df87cf1096156c16b886d8f860f8c1c6886c9033163c2c88a628fc7014c57887e30fa61f342f2881915c927de35e87eb14e520662df87cf0bca170c3dc889d0fa2164413b8a730f5220643a647e3805a1f543e985e50fc61f0c13b87a913ee0de4572c8750f8d27de056802d0faa27dc47f87d107660ef442f84fd0a6a09b43d787bd04220312531c3d111ed27061e385f8854b0a9416b489d8aaa212a406c55b10951ce62c6889c80a71f2c39c80528ef7252c3e9473986fa02b4378c58f0b221bc440687d28de323fc2c5c3c51295014e3e587c300a61dea181c4690b69015e15285370919014e3e18325005a1f542c68591070a0c0c3e9858b0fa227043e68853145a1f3c26180530be217b42f786f10f7a0b5c1d983f105b21ce43d48ac9046e025c09c85050d7e1af434487eb107e044c572847c80a700b43ea85c10f721f0c2db83030b161f444e087cd0986214c3e9858d0b22212c57786250aa6019c1898ac9046e107416b84fd0a2e146435f86bd05361ebc34487eb00ae11f417c83f10f52029409c883f002e014c4b78a62945b0acc2aa84d3145927062db832509b227044978af315de16a42f68af792020b5a579c31312190c0e1928385005a1f542c885e515e60c0c3e6885304761af43f58a730fa21bcc3e785c109861ee4378884b07de0f742a982d694e726f44a4477b8f961f1c539877a93ab0f7c1f882d68ef700b43ea87c70b861ee42df87cf0f96162c3e8855509a6212c2f685ef15620b5a2c5c7d30b161644319877b13aa1f32539c02d0faa170c3dc85bf0f9e0dec2c886f30fa209d413b87af0f52201405281390d7e1af433e87eb01da26f406187cd144a119445284cf053e060c43d802b114e29ba4fbc58f0b2229cc4fb48ad915a08da521c2b314851f8e2f285b70fc629dc537477b8666162c2c8829f15ee1f3c2df87c706ce0e144e0834d0766025c3bd4af78b1616442678465114a21ec0ad84fd13a52bd629783070afd2bce2db8325070a0a7c4e08af3069a0fbc1ee87cf05ae29bc2e084670ec21ee424589b5845a08bc4da4af3899e119443d8a6f064e0f743eb4af1805a1f52577c6250c46108c2ac806495db0e7c3104aeb829e0692574c55509692b9600b81011232298a332c1890cc90396072836892bf0c944e048b788ca14b443d47ef8fde08da44ec16f0a1611ea153c2a706a100b62de87b9005a0fce12a87ac8607025c05283f30f5100b62dd895f0f8e0e1401683030fa216ec4af87c70b721f3c2db884994b2134c1598817120e0e7c16b402d8b6e257c2dc87cf0b761f1c2de87b906660d9c18187d1070a29644e382b3102e0d2c1a4802d0536278400682d708da0ea61d485b4860722743e6858b0b220c0c31689d4860716ec4af85bd0b72182c2db83028de316342c8834910920d2a181c7d306660d9c3dc87c70f9e0e1437883e506060d2235dc6bb046d075e23585f303ad212604b828f109122764af85b90b161f3c23288b70f7a227457483b315d61f442668ae50fc21e1c2ff84fd10f52b962c888b3046e1ebc0ad8ae495d72ba41d988b70f7a22742dc87cf12be164431688550f1a1b0411b815b11492ba62dd895f06660d9c3e389c1870a1f5a44ec5bb0f8e257c19985bd0b72182c2db87d3113a0f941c286f0913b16f43dc85bb0b721f3c4af84710b6e2ba43e889c1113a1f2a574ca5d131e0a9443549c1885a16e43e784cf0ace16e44af83330b7616f430585b7138122de2dc87cf08ca16ec4af833306ce16f43dc87c70b1616442db822b0b6a17ac2f985f50fa60b5c15288b707660f8c1f882f50f961ea424280a5099a08e43e887e10f0e18c42fe49b98b1a16440b784c70a161fbc11d495f8b1e16443e180ad13721f4c4af87cb15d21ebc0b3823b0d7e1fec4ae894a937b16344de4ae98f8626e413a87d293eb131c23d495f93721f4c4a480ad0b22059c11d89b90fa616f43dc85bb0f8e16e43e785b70d7a1fac4af889d8f9a1f1c3e78ae305660e2426781a1113a271c0068a6f054621924afc58d0b6e257c3e889bd8a1e131c4b249b9815a16ec3e385b90f9e163c2c885b710ee1afc3fd89bd0f9626e431687d112bf0acc1c48a59113a257c16b82ef10d926e62c780ad0b2221dc35f87fb137a1f2c3f087870bee16ec3e3888f123a0ecc4fa89b9158527d64fa858f015a164443b86bf0ff626f43e587e10f0e24741d9888f09fa16f43dc85bb0f8e16e43e7847115c626e44e384cf03421f44006851305461ebc0c0848c93eb163c056859110ee1afc3fd89bd0f96) (ReplayFast.packedGroup 6 0x235a58dc59b08fd2c661a784690b7d212642487ce8d8f033c1bd84030d8d2c5e1a482c785360b5a035c06b022d01de14f82c7058201dc0248023004227724f4c8f3014a2bf2442c5d30cfd20762ef80fd080e22141314119854a0be408c834e8d8f1b1c427881d13d12c262d585e70bd22c2258ac0a51197232c11f482586e620941d84b138a56123237ec51d0a121bf2588c52b09092c3e2fa85b4961b02943b745318a6216221ccc399063e0d6a551c4671545277e05b89de956f0a7c26e880f909a2adc4ee42a98552203c00642a9855202f41a84b0b88ca1334462848505ee00be017800c96130a941a449a190021d94457499d8a261802494c11f01022a7a04ac0951341163e18c858e8f0718bc3c14849870a21223fac5bd0fe9150601689288a07140c2a0493d8b8224f244ec377113922561bb88949123135c448458f8b1e26724b5c02d12d521462e488509093172c42448e1850e238240fc5b9103d1fd614087f492530ddc49445418bc215023b7c02d0edd24f6261893c91e718bc47948958b762252448c38b112128162e18a04940f00b450348b78722285a438c4cd116d1cbe31788708e4b00b439746f3805a1c92070c5cf01c1173611586f28617172418542f78b9a0bda0aac20102a92c1e2cc833c960b17343e740a381460886110823881c7038c0324b03879e013c08a4877843621da580c4fd111d2bfe147833c95fb1ff411f48bb855a22ea57dc3bb0bf92be62898545104d2bc622c84c312c9207640e888495cb02ac57240e1865a03841b64961920625840774add90561b5c56e897e95df07e424e4a4f949e03c2572c03501e52b7638986c111a52b56148833e9577119c2434aa58fba2a9250ac22114292ae63ad8236951f200c28c8a8e956f02f44184a8b92061ba4158459188ce164250dc8030ffa215a4f5c3271435065e0a2819690d302d414a886913d529de05a829513d629ce408833e942b028c53949eb816a27aa421c5451085207e2a28a1481af0c6418e80d68feb177c3bc881f0c2d08ce11987f494e70c7447b493d831e24f2532c18f0ef128b60b88a2c921f0acc2e584cf08ca2554521890e94bf02cc3f446478c8e0ac2000c00101ad290e25c84b3029e2722516c29508f928860ba823e943b0ddc3e14a158e9e1e3c24e8593130d283656a835c808f011c4fbc29f09ba0b1a4efc0bd00191fbe2cb85930fdd272e23384fa93730c4c16449a582460d724d0c3ad066121b6436822114bd21f61e5887c92ef116426189ca92e30a7c26c82c08e8b13643a2435f864201f41af49298166283248fc0750fa51ce61e88738908f1f743868846834f08040d3490f8a521364243489d878a02cc487486d953621b244ac403144521b655b823690332ab437a86128f07174c3c147398166174c1b8859d12511bce2e681a304a51bc6408823e8d0b269434245e58bce287217bc46d05ed055e011802f058903d64bb87d480a70aa444a402d805a1e7c44e802d0f3e095c3dc85c3105e00b43cf82570f72170c3e382590f5a1bc43ea81570fa6014c3e688010d7a1fac39c85e480a716dc37887d50de600b43cf82570f72170c3e3805305ae206407a84cf05660a7416340538bde014a40cc5b70de21f54379802d0f3e095c3dc85c304b2119423887c7091e2b8c267885914aa053c1958489053a0b5a379c5ed123d1bc601688190f3d055e016879f12e21ee42e1882f02ad179651687d082af17943e1802d0f3e21b40ab82590f5a25c43dc87cd0de61f4437889f711a91bc6059894a8bcb21b42f289710f72170c3e385b7123e1bc20abc97102ad267e28a804f03d1055e016879f10da1ee42e187c704b2055a4b8c02d11ff095c3cf489d8f9e17044064739898e1ce23a4c7490bf521d6154886f8302122a436c02d0f3e1f5440cc5bd101b095c3dc47e389aa1602291c7af0a62148c16b477f8a56147c16b46f18bca0c9456f83490566218440c88168c3f05fc1c3c1790019055e2328a551162055c0a7899f14de268a05dc35307861f0c1b3838701750bde0d084b88087010c03240bb87660f2c1a5805581761ea2029c41d0c4900b602982f700aa00b43ea80530c3e0e2452145bf81722a2a02ac0550f8602b43e5837d0de10fd61f083f505ad1646292848a80ab015402982f78f9e17042c8410b8f8e16fc3e740558efe2bc43e5880d00a6042c3f187b901d216dc02a84d50aaa0c941c282b314260bda02ac7d300a61f44561863315721e3436087e9012e02943d48325070a0acc26b805506961dd4425c3df05ad20362db80e90fc6203240cc41d05ad2036192838505660a7c509834c8fc70954029410b80a603a42db825502151dfe029861f8f8e170c2c8c2550f7116362f6876087070d2c15c834e861708ac12942f7870a24ec424886e82170c941c282b309ae0da45098775083a2b741a54055864a0e1455d40538f5a014c3f1805515e20bdc3e68853076616dc53b810b0f8e21d42f682d707c60bac3e180ad11fe0dd44ef42f780a62bc42db8a7700aa1f8c3e6885302161f1c20b88750bda0b5c1c482f6821716dc53b85bf0b861f3c3dc810b06160b5c056886c861717b4406410b8b861ee42df87cf0b6e29dc2c68591137208ec3e886bd0aaa22743f585ed05ae0c245588585097e1dfa02ac7e300a62bc402a85ed0bde)))) (q (q (ReplayFast.packedGroup 6 0x172c15984b88d272004349893c8d3f1a7c5ac4b8989b22ae443d4b87843208742da85f50f792dee259895709de219255cc29f072220c245dc5cf010e022c12988bb06dd24e628584c702de1d2205ac939153602d455c48e391c62dea509c5cb0566284a03ec21d0bb200b442a8b3d0d761e043f986cd0f1e01f2380c4d910990b6e16d82970e020c025c2c53f09792e0e26e88b496af088c5ab4b8183fa153255bc2ef05d60b2a023c29f156e011c0bc817f056a003419280b70699298e0598a6296ff13342328ae886830a7c4ee8341069d2df623285b48c030f443004b7b8c9608f206dc2b301b52de629488c496ef15543104b75870a216258bcadf162d2dce14f8a5c96e3179c235855109f52dbe292847696db2c840a2438787220e1a5b5c46d160a08b42da4b5984222d62567c26d0f79293e01580c0929f063c10d802d049a22bc09188ab159a07c40388ace8f07100c3c146c788061b1c067828705120d84527894e96d32c141294b67864a172c2da42a785ea0a9a1b4c38506d127f605289fc808b137c189804496cb02943f440e581ca0dba171c5d305c5291e1e880b3119e08f435f87e10ff61e1c46dc8db0bfd233e2cb859d119d15961088910891f123c2b24561891e15823e7ca470f9d134626887ce834f123c0d34a8395061f3a574cae90f9d218643087ce913f227c3e74b0b96161f3a521ca430f9d243e48787ce8b9b17343e745e58bca1f3a085c48f02151f8e3f187ce90a321443e742f785ee1f3a448c8910f9d246e48d87ce90e321c43e741d783ae1f3a43cc8790f9d208e41187ce897712ec3e7488d911a1f3a49dc93b0f9d255e4ab87ce90cb21943e74a25944a1f3a52aca550f9d296652c87ce94af295c3e748c5918a1f3a52eca5d0f9d294652887ce92db25b43e749c7938e1f3a4bcc9790f9d268e4d187ce935b26b43e749ab93561f3a3bac7750f9d25564aa87ce914b22943e7488991121f3a458c8b10f9d216642c87ce833f067c3e741a383461f3a0cec19d0f9d12c625887ce895312a43e7419b83361f3a0d0c1a10f9d0ace15987ce8aaf155c3e744a7894e1f3a2afc55f0f9d156e2ad87ce8aa315443e744ab89561f3a236c46d0f9d129625287ce8b8b17143e745cb8b961f3a26ac4d50f9d135e26b87ce899f133c3e744d389a61f3a25ec4bd0f9d12de25b87ce896b12d43e744b989721f3a259c4b30f9d15562aa87ce895f12bc3e744ad895a1f3a235c46b0f9d119623287ce856b123c15a44e1891e1382266c4cd0f9d1fb640187ed150d2d8e28f857e965f0eec5974a4f827a293a599c7fb06790c2e0ba830a95af146432588e310090a9e05e82a68f17176456b4005846e177c002421585fe08542bd474b8f161d2c5994b618ff6236a023c391008d2d7e51487250ae92cde10e8236963b204447d42e385c62cdc0548b1c9523025c05e823f10621f8424287871521203e14f8391101d2d7626c887a96b708440b4482d8bbe20b258ac7f31172191431e809d81fe0272563c0cb026603b2545c6310d8d2076142881c932f2afc4cb464786ba0d6c064864694fb04e458a4a7980360a62523c4d30aa21602464c3f1053629e2110c09b0441134623284d085e7032454542ab87562322014c02905e60aaa42dc0cf015a086c016870b0e261fcc36086531582093411d80ef01da2b1c0fc8a4700262a6241bc02d043a177c3b9479182ce084411e883703d1036e19680db06dd051e1e58633133905162ef8263110e03f407f879080ff18bc53e872e800b07dc00c888704c61854275814700fe001203ec1f700320a0443f8779110e185403e814510b5228e3d88236870f2adc26e88a3070d2c360678b0c941b13bc31146e5830a1bca354c29703a61aa437241ab8a3607a41708480832f06ac0cb48ad8b761c543c78a0c8e9322b43f7859b0e91151e2a3818d09411ad62ef86b496b3059c0dd4b578bb21dca5aac62f14352a560528a9486cb04bc1b280e68acb018418985648f0704e43c14b53842a083441547018dc21c025a8c3130b0d2d3e2f985b4969b100c1b0491182ce086c0c78911046d048614282630242185a58dca4b0c020f1c37b475f843a200a185c51910ae1e343c386c10e8e2c6c11b41a78ebe069c1854a3386fa28ca541c00b08da2a0a0fbc28304c207dc30a4ae98b8a2ba25a5c23d0e8e166c4fa453d85a20b5429e4b4986ba0d6c06a894e965b08445964b4784360dc2392c6130c3207c450f42e394960b8a092c1250e492d1626c89b8968705bc0e04aa99552153255dc52715752d062ec87bc8cab19543f44b3f89be05f414f892496230a945884b3d90aa1ff43fc4b3b85d6243259cc2f50a752cde3ad82390136058a593cb270fd12cd6195841d06d92cce2fc859313e92b560c4814c94eb029c53a46f986261be2173c11705ce17fa1e0c3c115a91ec610d821d0f6119a60e38668808b01141624a038bb2280a598c21d11ed2186430853310c9158627c82030ac12cbe18d8338965b131c0b581ba82bb0574595c189128514c61e28112861b0c342984ac7823a2b1a594c0ad10ee0de4593c0cf0ca92c9635b87150e392c8e55f87ae95b70f3456d4afb8bae2bea590c2270392221a58fc04500f1280e10e8a030ff12c760b9823e82c718f43ad8163046d2c4e14e8b128493092412581950326) (q (ReplayFast.packedGroup 6 0x76410084b4978b02945104a198c7a0354322440188022862577c1fd15dd2f0e2ef8263164229925d8c17917611b1e1bd86b70d7e1c5433e87370d8d2f061f987b8977f05d42404bbd92fe1f92221c80b050e092209dc2ff0276110a5ddc3ab025a109251fc44f08aa106c51f4b9b87ca2792181c5cb0605274623288a510f6056c27e89d096fb0e345cd47a3871a1e8a588c3ff16212b2e14b801b002a03ca315c55b0c5508c623482310b6900662ea85d70ded00460088019037908961128aca902f03045be4303864a0e1440b422d845a0c0a5dbcad9176d2ee611585c904ce04240968624976f28d44368a2b0ded2ed6231877291db039c047806311d90d3614f832512be0d341d98097167906860d0846d09a62e2a5d9c3fd08060f941c6830f0899066e26b819a976311a45624b4f960a2d3a40bc2b310b22ec440b4b4f88d62d3a5d8c12f084d2ebe13587bc975b063c474489b87ba226a3e5c7fd152d0c8e18c8377080625b2036c7cb0f021e343c386af0e8e01b2041c083019e0c8a5d5c04d00962ea61118b6c974f0b2c1c282b4974b01345d24b1f86262c7a5d2c04f14c91e0e1bd8782876304ac1d84867913a02cc4334ba1914e14f24bdc41307b21142206c2dd12f61bec2064b99820203f44154b958806207a5c1c50b152d2dde4ef87c296c71f5431687d296c31f4431887d4868313741a04b4d87c61f5a584c329001928fe188806492370c4422a419b88da066c5c54495830a12fc29f84950b9628fa05ecb8b1236061406188e8807f02f401f80f893cb0e3418784548c1f0c3c228457f95361912274c30f0afd125e3c784970562275c37485db0df5125e3078773092e13a44f282b0960f0e443eb4a1182fe2e0a122c185048a284425b454b88ca121a272c4e50a95125e3c78715080616641ad8593092e275a468c1cd038e20aa146c24503f202943f486bf0cfa2b1c077865500de0a322a7c54f0aed02c60588295160e28b2325c64b10011d2e319837d078602b40b7850b0e962d84468417182e2250251fc465096923a601688e891af235c51f8662958b1374426401d803a006c11f4aa387ca18224ecc633127115ee35887eb09020b6c2bd49bd80660702444c18501862222413c48505d215fa2f5c4130bd5106620c84528cbb137c48642eb889e0bac229414587d21822036c78f0d9a174c316850f02d6084426388cd13b221144de89b702c206ac24088270b36166403687e7002e0484514865d028a29941df86110739299607f81010fc9263e2e582b3121124661c4844c912f03044c7436b8c5e0daa3ffc5d90ffd147e26f8b4886d70f2c35d419f88ca154455188990a3e17cc27d81d7057e054401740df833e0e4c06f88b105660dac0d18b98875f119414f87a31202226416b419f89a60e4c1878a590b960acc5ce88b114aa0b2414e819f05ae010c48483ae8f770c3c269838905662e7422a82c9120e00923d1c32707ae1f5a1b4c3250b960acc1b484d31729026607f809902251bc609a882a8c0b15445b145eb8b8a2dda2cfc5cb064a2d321b2c919052d04fe016821d04721adc3f98993085e213c594881504fa01bc09f4309890a121c147815b0de20cfa152ca650f7107b656287c281830a940608ba103da056c46085e90bce17ac13b82d70f7a1f0c3d4821d016608f435b87f306121ee453289788613095c06085eb0f7a08740f6815b04ee1ea43e180b3047a1af432782750f5e179c2f482a503520b5c15f8605174223042d085ad0b5217dc2cf829d120212143e884bf04222d6431881c1030a0c14018825306ca114217cc30908a9046611b823f043a0462152c2a50f590afe003800b03050a964358ba10b520a7444b41ed8bd216a4537886b053a122a08cc7bb01661e8a060c5e70bd20a942d48ba51742179c2f482a50b52122c17c85ab03da002c16b83ef16120d3c1c882bf0232030217cc5e90bce16ac01582d707de0d3a0f6c5e90bce16a4152848b174e21ac1f78b09057e0be40f68182974f13742f385e9054a16a45d2cba109092e8e08680c0974317a453743af882a11321d4c3a707510eb61d683af0b692e7e1888452973b0acc1c482c097370c3c1604b9987161064032804306220b225cbc3e308a92e56187838d08220acc52c82c705812e4e1cf83a706912e46267846510f52d36159836896930c3c2c44b1787261152124c5c1049104661f881189623170c5a44ad782ce2b5a3a5c50b0e9507de2ef81f68243177c0904a8b8b7a2a2a501c2d1162124860168a02808f0e440234547898a151a442c5bb1699036e1c580da8d6b16f435a482d8b7a20b23e5c62d1109136e1c68b16885b136c4904395885a0e521fcc42d07f10fde21683f6862b10b418a4427885a109a212c42d084910a6216842888a7114c3e5445188a21f2a227c44f0f95113622687ca88ab11543e5441188221f2a1edc3db0f950f661ec87ca87af0f5c3e5438987121f2a1c9c3930f950c4618887ca861f0c3c3e5444b88961f2a20cc4190f95106e20d87ca882b10543e5441388261f2a20bc4170f950c2618487ca87c70f8c3e543eb87d61f2a1f4c3e90f950c1618287ca87cf0f9c3e543ed87da1f2a224c4490f950e3e1c787ca87cb0f943e5438d871a1f2a450c55111412e3e292887a971b14cc4bc4b178b56179c2f48b169717) (ReplayFast.packedGroup 6 0x88c2388b3713a21f843e18787063228ac177433784360daa08cc3af0232063c06a81ad07c20cdc3de87a70f7a1f542e983ff0f461f0c10d82370fc21e1c41c840584d61ea21ffc567072e0ffa19bc1ad066e03543ea83e1075e04640c781b1035a12fc0c3818b080a121c3d7852d1691121e3f9887f0d9a0a0411185670ba60e5c23885bd110e098c0e6811f166e1af435684870a3a07a417285fe890f1e3c37b86f50c8619bc30e872d106e0d642054405835a1adc59b43e181aa1f541d78119035a0f821ffc4710a12147437b870909910fb65d581e887c3086c1b587a9046e0e5c5d787e10f0e1adc36687f3043618bc2e9828110aa1f7c43f83c70d090ebe08c82d5031e06b40c287d3075e225c56f83d907c2086c4588486875f11c408c80d50faa063c0c28ae3075e1f0c3e887d30182063c12083ff04da09d427e87bd0f5e09dc111828111661ea435b80b30d9a2eac3c843af8fa60b543ea85bd0f460c9c56f829f16c209d41a78b070f5e090e04b879f0d8e2b4208cc4bf031e090c1d781190fa629bc5c843af88ca1dfc43d4119823203543ea862f0ba6090c0d6818f0fa22e4455f87af06c3086c2184243835a03543ea81190f860d841e1862f0ba616f403a85fd0f8e1e0424a878f0c2a090c35d43618fa6063c2388119035a0614571821b06a6101208cc47101aa1f540d684bf031e06141b087c3075e2b8c18c85970fa6030453788650c1209b414783b307da1ea408c80b316661afa2cbc21b0ba618b42188b4708831ebc21cc2730f510bbe2e9821b0b7a01f459b83cd07760bbc35b44318a26274a1d7c465097e1f4457b830f0c090d8606a84bf031e0d843e8838d075d0d863ea84bf172229bc10d87d316c62742177c2cf1769092e19387d682f705ec3d740f1951a2b84193824a81ab063c25f85c5030a170423284b50ab62dfc23881ad15c60d4c078879f05de03541b087d308620c9c56f8b068863086c202c277090d0ffe218860886c31f4425f85f70c660b441e1836306c21eba1b1c5130f9623621b0c3c304d21ef41afc9cd166d0cde3c686c1166d0b4616884650f8620cc5c8884d064e14ec546817b16ed03560c784bf0b8a06142e08465096a2dfc3e880f10f3e0bbc2388ae30ab614fc25c81b1035a061c0c582d7053a2e343e9863306be03543e18b9111920bd43d48ae107962a4206acb8d0fa618cc16c85c3055a11c4199831906ee0f0c06a836106c62e343e983c306ee18cc16c82ad066d0d7e5c687d30c660b643cf85c3055a11c41ba8833078603541ff833785fe0cdc27e8978866f0c642bc87690ed61c5438687f714d60cdc2fc835f003618f400c40d587860c6431985c301aa101448187190e3e1c5c38a85710d961fdc39885f90882165c4d943ff8f3e20cc1e1831907220dd4319836106c7198c1ff86df0baa14042fc87870e1e237453c833686c318cc3e18a1d06320f0c51187190e2e15c43fb8a9685df157c2ad85c5072628fc1b082d7060a0bbc229841b00850d862f784130c4903c60c285c108e2063c57185c3097e171423284b50abe156c25c82ad036603c41b0885d0f850d865c8838d0f4628fc125c2f505ad03c60c285c108e2063c5bf87d115c6033c2e184bf0b8a119425a855b09720ab40d981ad06f6092c3ed8903062e16543e18b9109fa03c433d87dd0fee0d841c1809711a50d861d98adf0fa618cc2fc40f181e203bc09c80970f520e0c3a9884a849706142e08471031e2dfc3e88ae306f6092c12180cf097e171423284b50a7e06cc0d8818703161c7c38b871b0ca629243fb86b101e203bc5558663027228f43d487c304ee2e443e984fd0c6615e421c8a968497092c0c285c108e2063c57180cf0b8612fc2e28465096a156c25c82ad07fa0d8c1bd86c906c10d8e1fe841305ae0d8c364c71f0d962b021b1c0cf0b861c741b083630f860dd418b8b4c8497063c2e084bf0b8a061423284b509720ab42388ae3019e170c2ad86250ba217c42f787bd05ae088c16c897905da0bd429b824b0f5e1b1436486cf0cfa1acc13081cd08a2033c2e181b303160dec4d38735155620aa2e0c18f0f9a061425f84c70b821f4242ec0cf015a0de44b045c18b8a2ba42aa885c8b772a540528ab488eb1704522442f843a276a0b2c0ad08060c642dd837d0c622a2c067871d0436216c217828913fe1c6c40d823b06760b740b2897f027a1ac43ca847516bd12961088af882fb05f43d742ef85de2adc25282c28f93106c229450388be140a08ec405023a1112376c4051349125e201878f0e2a275c20086190b2e165424b835a8ceb088c140888688c30364338867508c2062437689988f8b24943d747c190de1eba3dfc46516f51ede4ab84ef09651ed61e185f88f670fbc47c47a784d21eba138c2710f5d0c3618687ae8f4b0ddc19b47a18c62275a243c7a90f86219c3e34431886217144974431899e0b54232843112aa24ec5c5819d0ac510c613a87af08ca133c243815b10ca0a3c13683dd07b20f841d987bd0f4e1e843da87c90f4a1efc1118631050202cc11e86b70d7e1b343c786890ff62eac416833f0862045a3d0c465099e121c0ad826d07ba0f641f087b70f421ecc3d888668f6f1194267848702b60f741ec83e104461f0c43387a88f4f1e9c3db87c10f8a088c4334201861e134c5ce41d991fa))) (q (ReplayFast.packedGroup 6 0x271414889af0f8e1f943dd81c9029a19740c487ac89b70874059846710c6136c11e433985b214842f38aa30f8602cc19c87cd1292119c4cc88fb10c7056c0b388630f5926662f385210c120ecc26dc6bf0ff60cfc1f4c28f09b2226219cc2d90a42179c55184e3129211c410e87c3016605d411e86b70d7e1af43fd87eb061e0fd42f188bf07661974148829501420ce43d686f70c7a26bc18c81c9029a1f1c0c487ba85b329b416b83e907ea0fa444b87cd04da1ef410e894902ea09dc3d482d907c21f543cf80a5047a1adc35f86bd0d9a19f43fd87eb132e136c3e189990156178c5e186fb05020a0c14287b90cc6262c1f9499987d20dd417c44db89b62a8a4cbc45b0a0e11ea4bdc0a70bc524ae1308263038e2e623e4c27711ba1fa21f0c3e10f92104c53647c98f92266422847c987c20f6453643e1861e25ec3e483e10892217a1f0c99707c211423e4c30f1256267c3e48064933f0c3c4cb8061147e25ec1f049998c4e15f442f49978aa6189c2a985210b0a1484225885e919f02b41bc8319119e23da4c8c50b0c661af43f087eb0f0e27d42c987b4931b0c941c28a8c92c30a7c3d186f48cd71764368878704c2098c2ff81c7020203f4335433b8b3211cc19d480982ea20224aac6c111f5254e16786a6927b08743f6492f81662882051c6b70f02028a492c3b3079601541a848fd8a220f1c54b416d8f021e343f986c102d923e609e8a5301e523b600a8acc912303540b6488b854622421c3c29f070e02dc19489f284df09bc3d440b58b9602d21f3c3e70f5108e62ce8595111608e246ec0a50f51236e10e85d9086123263fb80a291630f4405988e28c831f7432041eb88ce14a458284cd16f215445b8819f135607640f545758422059c4cf44978f7a05bc59b41fb819a28a424b41f1841a06620f7c1fb0aea07bc0f886f291432c244f9488788be231206dc32516e902d60cd80db0019028e0518afb15b628ac05a86f68e7f062c58845e18bc21cfa43ec21b14351bd60bd86f490eb2c9443b487185022682437c1670d7521563178ab2909f18bc519484b962a258a418c62f0e3e1c5c36087f705c5204605683d1067e204443b466b8cd61bf2324c0cf0c52063c324413f815a04fa00cc991153a0062414c45f0f8a1214414802b106121260188b42904f145c14883cd149a11fa404c519148d1f6e052887c8023130c008442f885e1ef23e5c3c311b51ebe59b87bc8f0b0dec3b5c0a5164d11be23781d509f5028618e80a1067102ae14a80ab117d0bc650682d683bf0bc417a834883b3077c0ec476983be23b23aac1df17411c7643a87ae857f077c15f41d783ae1eba38dc8710f5d1c660ef8b388a7b077c29e470f95761eba216c42d0f5d1c3659f87ae80af015c3d746ed93f61eba0eac1d50f5d14ee0ef853a8a4f149c3d7453983be14e213cc2790f5d060e0ef818283b7077c0ed405980b21eba29bc5370f5d07760ef81dc84f7077c13d45358a6a1eba0c0c1810f5d07ae0f587ae84e709cc3d7426f84de1eba34fc037131919a63a789b10412063457786688c931adc3f988e884fb0c640538223164e2c3440a8137026609f44be880a83f707ec0fe86f2824b049c09242758422083c55440d78636192406b416d843605b40af8236844b09d4376869f0f5d05b610d82370fd205b41124709861e13642c446a18b5e22dc55c4011831e24f40b787550d821b2c35088d50022253a37ac9970f5d1bb613a88050f5d085e02e82168c831fdc5db4225844a1902367c2b312ad18563f9878f0ef218540c28b848d93084450746c7842607a235cc18f098a2d6434e87dd0c51168636287dd14bd14ae29588268a5b0e343eb445f8a5a1eba0c8c27d03221bca200c5a10b4e168c5b387c685fb13142a282ff05fa18c438a874f0f1e100422f881f0c32184c0c685930b2a176c50f849b0df61bb44f7445f898a151417f82fd0806101c404845f128e279c2a34361861e0e4c1fa839f08a506b64dc806482330c642e9862f08060ddc4a940d581aa06b425f81a90faa04643e684c70fa20d843d785c10f3e09d43e984390d6b0c3c1c983f51482114a21cc21b0f5e0dac21c45c18482165e074825a892b0c64067884f06f21e1221ac375067d01fe140807e87eb0c3c58b43ed8aa20b5a1d7c5d30a3217fa1b0c1190f9a131c3e880d50faa06c40d684bf031e061410d83610fa60ebc3e38b8b056629642d484b70a7e121c3e187bb07da0ecc1fa87a9100602cc35b86bf0d9a1e3c3448acf0b7a0a042ef8bab0d6a187421a811687db182413b826d09fa20043d487bd0d6e1af414086cd0d5a0fb2243c46d0b5e0e145ba884915110ebe0c780d50faa04643e684c70fa20d843e9821b0b7a06c40d6818b075e1f0c13b8bb30f5209b440187bd0d6e1af414085df0d9a1e3c35682610c3a098c5d581cd020207a428d86f4875f03543ea81190f9a131c3e8818f097e0d843e9821b03660ebc24389db1295121e1878393114211541ffc3d907c30fa416b43af86661e7c0f680cf06f21ae21b0c7cd0436174c50d8519100618bc35b87e1061e1c543c385ff0766279422a84510f861eec1c9826987fa1f1c38e879e823303543ea81ad031e061c0c28471075e17dc2e981190fa22d8c571836104d10bbe2e98b4684d31f442fb8b630faa12fc3d782690f7a) (q (ReplayFast.packedGroup 6 0x2032029c32707221194452871b0496014c08ec1830746054c2da405984ce1ef201ec3910566167c243893b083e155c02181ac803308e403f84bf03520064193805905660e142cf848712762e2c20f855700ca0c4c164803d023a002c4e381a4823b0acc07281a10019016625f87d500fe06dc3e982390f3e0b441f082e280330d243cf8239036e1f4c03f87d5097e0c0c07a87c707c2016439887330f1e1fdc2e9862f13ae14fc2c1830705ae138c20182d10f9a159c00c831f1032145c4e0405986f6100c31788070f52016416b855103ae227c2c187bd057a0adc17d89bf087a1ee41d989ab0b7e0d4202cc29b00b1006608e837b08060b443e6862f06b60ac43758018823b0dec201862f0ba61c5440d87310f2a185c55689d70a7e160c17d8307088a10f408e82d7027a0edc1e384e310550f863e387d501ea06dc3e984bf00fe08e416887cd0a320dec201862f0ba60f821a4c1b70fa612fc3ea807f04721e7c16887cd0c5e174c27e8349060603d43e3840306f6148c1f0cb55061620c42ce821f0bf6191c3c686c100390d2625f87d500fe06dc3e982390f3e0b4429e82e390a627a422042d18c5e11945c8877f064e2e1c4e842398faa06dc3e9862f00fe12fc3e884c70f9a0a7c4528b910f7e056c27e82ad056603d43e382e30b5613cc168879f047217d41d187bd069e025c391423986f6100c27e862f16460b5c3a98097047220c41ad42d197220ccc1c882d103be0b5a171c7d50fa2131c3e684bf00fe0a7c3df82b30f8e2e4427e81b70fa618bc1a48b2305c61e7c447878d0d8218a440642e388ca18bc2e983e10b6a0c5c2f186b70f020b8a1f0c21909f507660a985bf03b10d2623287d3064e16d410c89d0836f01fc25f81b70fa2131c3e6829f08ca22945c880c1171e29bc56f8277064e229c58385b503b3022c52741b780fe12fc4a4826d04ee1ef43d483490f662dcc3e681d9030a035452b87b90ebe0b5c35f86bd07c20c9c33e86ad13c222dc15081b70f3d07665b987cd097e252413b83490f661ea413687bd00fe1f542d284010b6216cc3dc8b6b13c2076445b82a10f3e1d7c35f86bd0cfa1ab40db8a6d16e20b5a0dbc0a50272059c1cb83dd113618241ba838509fa232c4c589fd036e1f1a2d2c26d0f7a01fc3ea87cd08021ee424b83e1897e0d241f082430f8d0f862438b668693180c463886a848709dc3d4826d0f7a252425f87b3048616bc1938a6d05ae15445b889ab03b1090e35e87eb0d5a1afc33e87cd02ce0ccc2f28b6b0b6a0b5c56f8457072e182427e88e508fe0a3c3aa8349012e2ddc1ba879f0272232c4fe81b7836e03341f0407f8faa12fc30a8b050f72035412187cd098e1f441f4807f0fa609b43de840190021d943bc407f8f9a2c143dc84010ba618bc2d2807f0a321ef413587a9079617e43c686c10c5116de18985888b4b100458287b9088218bc47987810f1e256c29ac7a70f790fa618789e507ae2432121c401160a1f5414f88a51722056c27e82430f4629bc1f487d284872e4414f8b050f7210042db85a50b461f5434787d314ba2e3c29a8a6f16c22b7c4538b0704851a3e5c888a5053e2c1420084fd02b60fa230ac5a50b461f5425f84c3098a1f343e8829f10f62134294877f02b61f4c3d1862f0c2a2c1c1c889f307662a4230ac7a30b4621340ad887b09fa16943ea81a90f3e18543eb807707be0ad43d485cf066e1ee230ac7d50f46056c1c287c70c5e1e0c44787a90f1a09ac2f5c6c10f5d178e201837b12d917862e984fa8a43149c38e44fb82ce10c226dc15509f50fa63dc85d311b21adc3f087f30f0e23a444785ff019e18bc1d9879f071e239a1f0c1e903ca013c46843cf902623121bfc5cb0d9d037e18782b30712037c16484550092263c579405987e201644f6433984562c3a19ac3df0f510b662d285af0bbe185212fc2a30f81081e26785cb05661dd43df41eb8016039c51241d184c2098c0e8810112a5077619c8b36838702943cf4163844208fc054816282831f540b788010d6e1af43f9864f124e1714261818f110623b44a740fd8bde17aa00fc3e10faa03f43cf8b9b0f86007c1ec826d0f7a262435f87fb0d6e177c0f688970f9a0e5c1878715043a00b422a845106ea0e241fe87c7063220f430d80c905ba21a42f0873c822b077410341118822246207ec01f07b20fd2055c1c9039a1f92037c2850c39007e536801f097e2d2200fc277003e1ea2019c2851255007e16c85210156007c28f87ac803f04443e683e90a42179c55187c3016604444a4816704da1ef447d86bd0c9e1afc3fd86890d6e1b3410e860907661f3427183e10faa0cf42cc831906360c7400f806f16da00cc1418285160620aa037c167041e012c08b806f038100ce07e86cd043a059c0d48b6d05020a0c12f87b90c8a07ac56a863c803f013400f8115022e00d401980fd02820dfc383868e822314842f38aa30f8602cc01684e307c21f540b7826d0f7a177c10e88fb0d6e1afc35e86cd0ff61fac19a859908b211745b881c304c209941418285020203fc26d833d079e0444532882b0066007a26dc291052a1cf219ac837066a11f2055c0ab159d0ce635b86cd0ce902ae16c85210bce0ce43cf821d15461f0c05984e30c1225241d984db0f9a05d411e86b70d7e1af43fd87eb061e02ac2f188bf0142) (ReplayFast.packedGroup 6 0x1f1c18c879f03da0de407a87d314de0e5c0738067159e084410e8b31116603143c882e50d7a1ab433040e78fa213f4232848902b607b407a87d3171a068c5828065049e039c18a8395059503d657e8a3081cf29bc20a83ad04a204c204ac4bf023a119458280930f6e13f43e8800700321f0c11c87c7063203d43ea84b109de158c0318203012a12240ad8119001a060410882570f3e07b4073837916d2173410c87bd04762cc435b86bd0fc2075c3c882e50e2a1ab43c3839903ca28c406281cd07a90466031825703d5025615189e1090624cc0064093800e12fc08e8239160a119423880190faa159c26487590eae1b7c36d86e70562024c25982f7161615f400681571169024e23289010f8e1f0c04a809307420e9c08c85290fa601d4307411990ca0adc2c440958efe0b5c2a588650aa226b40174093960a1f0c23283390f7a025400f83610fa604642d6809282331f0c3cf837906322c1423284710b6a278403f800f08be07b45988167079a0a6407c40958ace2c1423281190b6a01fc294891e800f12fc08e82390f8e2c1400c87c308ca11c43ea822f012a0ab4003856709921d5c37381fb065e16d408c809283f71194480877f05ae219415b86048233225440d87950e2e1fdc2e880c10fa604641e1862f0e5e07f427285f881271194480830f0c0a0b5c1d483a308a1001e11784bf023a08e43e38b0500321f0c23287d50fa2001c19783390b6a1ef406087d316c623fc18c83790e221ea45c3800b8bc209ca003c00b000e12fc08e84650352024c14e897904961222049c4bf023a08e43e3801905ae024c2f984f30f7a152c432815b051e095c07cc7c30f3e07b458e883c812712fc08e81a9012629bc168854a81271f5408e8465160a1f4425f80190fa608bc2da8093011a0b5c04a81fb13461c3c24484fd05720aec0b380f9146207b457e41fb823a119425f8239012a002c00381a903f62194125c183164507ee3e887d5160a1f1c00c87c30fa608bc2da808d16c6024c0d482b9057603e43cf83790549025611784bf023a08e43e380f5160a00643e184650faa06a425984b90a7e068c12587d10f7e255c14e82d509de13e427b854b0b6a056c04a82d10fa62d8c2e981fb07fa184c3cc82670bd507ee3ea8b050fa200643e187d303f608bc2da809305360c44098806485a30afc4a4429b960a1f4400c87c30faa06a43e98b6303f60a6c2268375054b0afc39c844085371f4c00c87c307660fec13587bd139e23fa125c4bf08ca12cc29f84710ace240444f84c905ae1d5c19783a90db616d415880c107461f4c08c860e84732c1423282b312760bdc11c800d13c20cb454285b5075213dc57b837e8473119449d82b305461efc43284890afa055a0fdc3c30ba618c425f837708060c8c3988781087a15c43da41d788060c64318837d015a00b435b86bf0e2a178c33e87fb0c3617744a282dd03f506d610d80d5015a033c1bc8a07036a1b0a0d6c3890822114a08ec019098a1f443e187d50b7212fc08e85d3035a03a40eb83c30c5e01d42fe87810f1a095c3f986c111221ee20ebc30f07260fd4229839f0efe16220d6c019098a1f443e187d50b7212fc3cf81ed035a1f1c18c83790472075c3de821d1312248447b86b709220ecc38a835b07fa183a11cc3790ba616e41e1862f0806289c505870b092628ea0ebc3790e1213f422f8167148e10120d6c79f0faa06b43de87d50ba6213c187826b0f5216241e884fd08be17fc3fe8ad0835b1e7c2e989890fc21e1c42a8389061e162427e877f0bfe10441d9844c823b1f0c3ea87d3003e225c4a483b304da09dc0b387bd0f5208740598867047a1adc35f87f30d9a19f434482a50482095c3cf805306fa04e44a289c315ca28545b68283153d01fe2d8895913c1014e3cf837d13f9006625f807f0032130c26287cd0fa20a7c44c8053023a1f4c56f8896823b0a7c0db87d5066606b44af82b50f8e25c4419838d0f3e1e0c3d4811d16ba24fc58c411d88be04743bf41ad8faa0a7c0d4848f03ae01241c88b8910521dfc0d687a283af0a7c01080230f8a27740d6838c836f2e9c16241ad853e22640b3811d0efe0b5c5ae83f10d421ea44f4879e834327543d440538032130c3e684bf098a1f443ea807f053e226418382d7061e00f43e9811d08be1f145ae815b03022ae4029879e823b0c9c0d4816700a61e7c350880f116e047458340538c5e0c9c14f89e90f520f7c1a780970b7e08fc23487e110f61e1c580403d87ba225a00cc7d5097e0064029879f034200f418783050fa20b5c263846b0f9a22945c88b23171e056c27e87d316c6236c2e985fb0f7a1e34360826b11ba08fa0d0c7a307ae1f34263806193ca1f4201ec019097e068401e805300320e3425f81a90fa2131c3e6829f114a2e4459182cb057e008c0068049135601843be403d80321f5425f87b903421f4426387cd007a2e420d0c90d13c9014e00c84bf07d2095c3dc80190faa1f4426387cd17221e8c01eca6f16461f4c5b1821b0bc100660db87d300a61f5400c803d047218bc0d687cd0342215a0d6c77f1721014e00c8239036e1f4c38d87d504ae214c21c87b8807b12fc11c8019007a1f1c0db87d30faa01fc0d48053035a100c3ea862f04ae1ee406a87f50a6906b63e987cd034b146431785d30bf606863c686c11002))))) (q (q (q (ReplayFast.packedGroup 6 0x9c6016885c84d718c45ca419f899a067a133c37910b5008e1e2802284a30da43dd41b58b8606d2103ca59040d093e26386c8846717d4119424b84562d3a01fc391007d08e626686048453119c5c742038bce080a113c4670a41080e29289ca80c713143dc87c30166018a0ffc6a1070d05b6016816c83f71f7446441eb87a60b9a0edc4130fa9076617d843e83af1f0c0f683c30ffd055e2cc859b129209dc0ba88f50f51054e0898153022d00ce10e802d003e1e7c0528139023a1adc35f86bd0d9a2cac344864f0fd6055c44b87cd098611644db8ac90a361a7c33484fd0fe2217c30483b90faa1744019882a82af0ecc56f8113022e138c5d24153809a29920a8c45908f611fc25f828f16f903ee0ba88d90ffa0eba031c21b02ce084450440058f1e1b3410e802d000a1fe2011c0a70272045a00cc25704b21ee431487ac800f001c00c87d1098a0a7c23285c51722229401182d5064e17bc3d185b502a607ac3d4803d069e229c4f983b30e321f4c3cf81810c66029459e875d0f7900f60a9833316ee0762011c0190fa213144528b91000e171423284bf14de2c8c011814f096a156c29d871905da00f402cc38d08a900f600c87d1098a2e445918a6f000e12fc23285c5114a008c0a784b50ab614ec176871908e22b8c0a8814303520afc10887d302b613f414f8633007a025c39187bd0be208c41a182cb006208fc35e87e10c9e1ab43c381b903ca28dc58d80d503ea1c1201ec7d114de1f4c3198b23066600f457085ab10661e7c46d87bd177203ea011c0190fa213145c88b23114a056c00385c5097e06a40c18023005600f42d580591722171414f838d01e20b2c570855b0896188202cc1a9000e00643e884c50b8a2e44452815b1646060c015803d0b5616cc4c682bf14de0ccc02c8833054e0bc202cc7d30fa2056c31988db0f7a1f1c00384c5097e1e7c02c853b0ed20bb40ab806310a203ee3dc826b0b761ea2031c4251776018c0ed826680b317143158bbb09e900f653787d316460a7c3e88a8d069e0e341d987190c660d8c2c688db15ce1ee200cc4bf03520a7c44c805900321194234803d05ae0c1c58981b70046060c1868048807b006423484650b5e168c22b80590f3e0a7c0d88007097e00f43e980fb091a056c0eb8181001a07ac3d48139079602940fd823f0f8e1afc1bd867d0e6e29f44fe80310f4e06dc3de82fb12420d6421f41fb931a0e140438b3483d716fc1ef834e83af0a7c25f80fb091a006423485af0b52168c0d48183140207ac1a741a78b761ee207dc01908ca01643cf845f03ae0e143e380fb0c921ee207dc01908ca075c1ba803d0fa6117c0b384fd08d216bc2d485a300b21e7c14f81b1000e06a40f5834f012e16fc11f87a90d7e04e41e5867d0d12044c3ff89fd01f61ef406181a683d724b400341d7803216a42d1829f000e2e4c3124019897e0a7c44c8007035206cc5ae870105ae13f400c845e80b312fc14f88990666001c0d486a11066203c0d98b5d10520b5c27e80198a521f4c02c81d70031016600385ef0b4e17242e387b90f8e03543dc8327053e0ccc31486b70fe623a4067879f13e62c1c04b8b7707660e943ff815100b1075e2f783270b6a054c0c185ef064e008c01581b7069e15f457641b385a6280a0d8c7a3071a0a7c26c889905ae280c2d78b4c8263105c3ea411d814a2b4208cc7e90f7103f60b5845d0392089c0b0814d0362079207ac645105618f40e6822912e503ce193838f07ae0d2a049c7d50fa203f42914019800e17bc528400b80520b12003c0930f52002c3cf80070f9a131c3e880190f861f5405982570f72035446a80e70fc21ef43c380f311e609b43e940f3803e0fd43d387d307660eba06ec0d50801024e13587bd00161e7c00387d504ae1ee406a82570f7210043e6400b81d2001c3e684c70fa2130c00c87c303da05bc005801f0f761f4c3e3831906f2024c3de892108e603e2049c7a710121012005c7d500321f0c07481ed109e1f4c049827104ee1ea456886bf0ff600643e1889d0015024e00387cd0faa00643e180e903da0df40b7802d0f7a177c10e823b0d6e1afc3fd833b0ee60c64005c00b0f8d01be3c785df01260374415894700dd037610481c7050607fa049c5070d15002e00c87c306fa001c3e6816f01d207b401687d506a6213c3e9800b048209b43de85df043a08ec35b86bf0cfa1a243fd894506761dcc13b87a9078a27f409c8a7701e6044c4e1884b036624a40e78ad2801706a412d40078126001c3dc80d500321f0c06e87a904ee002a06ec7b90faa03740738ace8017086c3e887d50fa62d8c00540e78b421de206ec7d10faa1f4c5b182ee8127001c3dc80d5023a119423880190faa12fc0d4856709921d5c36d82b10126039c3e38ae3105e0acc49d8a59040a2bac58982d70656216406e8043168a0192073c7c30d6a225438f86cb08061ee42a08779012b2ebc3d44093823a1f5400387b90b7a00643e184bf0f3e024c0da87c681271f540d48a55121e00243e980df109e1e7a03fc51301e9001e08e8b0508ca006425f8007012601fc3db82ad012901fe11c8b050a96219403f802f05ee26ac08c856305aa13dc54140958126001c25f811d04722c1400c84650faa02544d584b5001a003c15184890302008c12b84650912056c27e87d10f86) (ReplayFast.packedGroup 6 0xbc43f142b989d6153215bc393061a0d0c03283ff12350a8632d803880b7195c3b1803900b601cc2a7429380ca0c7c04542838576022a139c59308e909c6043844c84a70c3c1fd808708a9090e4398368846b13540ce421985da0b2a0fcc4f109de24ea05ec389026202f20ecc193128506be0568267138906b65d58022834f17a437f41a383b6017a0cec2f11562065e17780290259055e0988368825f0bbc1a182e309b612f2096c2f106b104ae1968a11001902d644580b4822b02b418c80cf04e6240c138871f12fa1b04365829911a6093436e81f90d2a065a06dc0c301b504360968386804b241c01240e385022ea4149892a81bb1f843a38930811f05d4482408b85a20d62044c7e915a22f02043c01f0fa613f41d9830f010e1dfc0d883610f861e7c46781ad0f8d021e00f87d309fa0ecc04383d70a7a0d840f687ff0a69021e3e6801f0fa60c3c17a84fd0766148c16b817509de241425f858680f30bbc1ac406f87ae0b5a033c4df061e161a02fc2d106d1010e3e383790f3d00a6173800f85c60b5a005c00b05e20bbc46083588017134c086800b15ea003c53682d70bce1822007c00b021a225c4a5894904da134c16a800f082a161c03280290086021c25b8185033a1002021c01f0086067425d84168087134c00f8417056612dc0c284008053068c4d68114801f17a4086894b04da007c014812f0256003c36c832b082d00a60218327065600a2021c5e90016043444b894b129209b4269805f0052182427e804300ce0ab41c1809700de007c3e687bd0f8e1eb43cf8175043a0dec53e803500f1021e15b82bd113501be1c8889b056e161a021c2590085019e00584d3096e06142f4810d00be00a430484fd112e252c4a4826d003e1f343e387ad02ea100458284b308ae16c412b879f178a1af4121896680bf107c43c4029929609b420b801e801f04bc1d8400b821a154400583070afa108416b400b8aa2043444b894b1292134c00f81d90a5e180c005802900ce01bc1c2800f010e017c04487c70f56069c3cf4089960a0bdc584834f058e278404785b5095a094a02fc385068e2e8c16282d70112012402f83a0810f0a8416b82c50042229a007c00b003e134c4a5810d0aa2076429786030052019c037838506ea13f444b894904da0ab416b84af09560ae419388a70b6a025c10c808b1746003c3cf807982721eac11f88cb0d6e1af43e687bd0f8e1eb401b86cd0e2a1ab43f58b6d110a03f4141863e80df0b5c4f5889b05422e8c04480870116036c1d0805f00920b2412d84af0962094a033c0290016076429784fd0aa2043444b826d07220b5c44d828f04ae1ec43e687bd0f5a1ee406e83f88053002c0ec86030a5e04344a5826d09a600a4021839114c1010e12a801f008601161c283a2808706a408688971296252400f87cd0f8e2f043cf81750b7500a612a855105ae12bc255832704b20e0c2da808b1746002411a400b929609b400f842500160764301852f0aae1544086889709a6007c012802904b2038c16b4029808a00a458f400b83b2180c29784fd0aae154429f810d112e252c13684d3003e0b5c1cb839500ce109c01283750016252c4a4826d003e1f343e187bd0f5a1e7c5e280b302ae087401680c502721adc35f87dd11e206bc3fd83c100dd002e02f8043001601e2213c01f12960ab415987c30f8e100c2a04395872a10961598416872b0094071838b082d038e03283950b960cac20f80e3104910862f4860883b3134c2c4410d821a0f741f786070f9e0b5a086c94b04da007c0ec8b8d16f22974086815b051e0ecc3e187bd043a02cc47d88670d7e1f1c3fd85cb056610d448441d98766252c4a4826d09a6007c21085cb056610941c583750f3e1f343e187bd027202944c4821d02ea2cc44758aa50d7e0c5c018867b0e661fec076833f01860a3c43c82c507fa0762212c909120e0432211c975058910863e3894b129209b400f87cd0f861ef410e817510cd107607387bc804b0b0401282c881c7038c43c441b88da248a20bc7c3085e1f1a200c7cd0f5a1ef420087b8882b134c5a8408f811e1b6409783a0854f0b4c09882a688270ff4061887887f7134c27443f982de220452d43f782de192a1f8c33510810d4602a83e706a10d765dd837e848b1e3c38a8631005a033c201837b048a0d7429f8a70848b1c543f980cf08062a2c12288e887470c9406d859f142604bc4f583a287d722b433c43e9907a102a1f0c3190f490f7e1fe836885e70de4056816f098e00b435b86bf0d7a1c543fd87eb165e25a44fa87d905e626ba1edc7810f1a1b0400243d586060d62086c10d07ed0ebe08683f884f7043413d411b82361ea213cc2790f510eb61f587a8874f0f6c3d440bf817e1ea205cc0b90f510e961f887a88747182c21343a18c1610a21ccc60b0ac50e1e305842a86ff18843ea43698c4a1f521acc6230fa90d2e31387d48693106c3ea43438ab61f52191c4210fa90c7e2ae87d4862b10743ea431388461f52186c55f0fa90c0e2ac87d485fb154c3ea42f18aaa1f52177c5c50fa90b9e2f787d485c717b43ea42d38b8e1f52168c5c90fa90aee2f887d4854f0e14410427d86f209f2152c16f129d0a6e2cc858e811b023445d42478b720bf2122c247048909de31685e084eb131425241f383e609d2139c5c30929)) (q (ReplayFast.packedGroup 6 0x130c0ba802d08b21e7c08e86b70d7a1fcc3a7864f0fd61a7c4db8965150e146c3e880c70f72022c29f849d03122b3c3cf811d0d7e1a2405281390066054c2c587c2818f26843498bad03fa048c554409b8f5a1f34008802502a2026c0ba84590fa61e7c0548519079604e405286bf0d7a1f8434487fb0fd61e1c08b826508fe17fc026804f06660982054c8d91781026e0ba84590f3e2f043e9851911b21adc35f86bd0fc219f43fd87eb0f0e11fc1328333018e026c05480950bb217fc1e381d914cd031e1388095005a1f7c5ab8aa107360f1c21d8655164e2b2c06386e30cd909c620287bd0fbe176421b85fe84cb07b43e1837d0f95054600880250f9a05443e88bc104361fb20f9cbc103da234a0a8c8c102ea1e7c5e0894b0b761f1c16981f302a20da20f9c8c107a9004612c87cd01d21eb440681750436200400889a10d6e1af456487f30c9e141c5d688ab024607ca12ec6c10031043e0f3810f04c901ce32b87290076103c039843e849b0c4c1b441af9016235a0bbc05507220fc41634151862a0c4c53686f900c901e6177832b062a0acc1b9405b861a01e2012c05b003e23043e687d102a209b43de8025127a0b52012c05b1182019c13680250352252c3de82590f3e09543e387b904fa1f0a0abc7bd0f8e1ee409f87c280b31f1c3dc81af0f85009602d801f1182055c12b808b00ce1e7c0a8894b04da1ef40128177154613bc29c82ed00b105de3e687ad0fa21f1c3e18bc50422143c1bc86b70d7e03143fd897a804b016c1f2805b004a06f41ff402580b6230402f844b0892019c00f84e1056a00920abc25b00b6054400f87cd0f5a1f443dc82110a1e230c15b41519292016e02d87d280cf0b4c0ab405b8506019c02d81a90f9a2f040a880a516ca1afc3fd81770f7a09343e38a750f860e341388ac30ffe0ecc227424d8f9a016c033828302a205dc3de80a505a60da417382e305ae0e241388305158611341d987fe82ef06a45e08b650d7a1fac35b87f3043600b412e82bb06d20b4c17787c7019e2c34126828d06ea09c43e88a870f4d054602d81a900ce2f0414182c50f8e10143de813f0f860f9c1c6844e80cf0a0c098805b07fa1f34033815102ee097413d41778f9a016c1fe813106920a0c0a881a91782088c2ec85190f8e170c06781db027e05d43af87c30d6e1af43f083e70fe61fac3c3824d030a0e3415389e500ca1f4453f82c882a314643e381a917821ef415d8875043605d43e188030d7a1fac16a82b5150e05443e8406782621f3402d82830f8e06a45e085c3019e0d240ed83fd0882029443a821b16ca1f0c35b86bd0fc21fcc3f58787049a06143d387bd0bb20e341538065059211640c98b570642019c3e88ac3098229fc3ff847902ee0f4c53340678606019a164c2ef09ae0b5418685a909690a9e18884550766197456185fe850720ec02d42618bae17541b241f18a1e05ac06e87ef0da21aac1308575039a24aa0dec2ef05c605c61a1835881270f8c17c40718de606ec0de827f00e101be1888b1680b7016c16487d300de024c0f887b90f9a14643d68333178a1af43f5896902e21f44178828304f507c63e68333054e07c216ac38d05de0d641b4830d06860d240ed82cb80ca0b5c1888b9683e31eb428c8bc5005a086c35b86bd0fe6193c3f5824d01aa2efc1fb82e5136e0efc1e982e8812701bc3e982c900b61e7c406879f071e0ccc3e685190f5a05ac10d82f315920b52037c7d305920ccc02d82cb063e024c27e8ac3071a0c3c2c282fd08aa0f8c03740938f5a214c052823f0d7a1fac3e6896902e21f4404982f1061e16120b8c7ad0f9a131c42980a5120a08fc1df83d30d7a193c3f58a5b02c2260437d869706ca05c40f88994854f030c06782a70f8d0c7e2e082cb8f3e203402d87d3005a0b243cf838f0f5a214c19987cd10021adc35e87f30e9e193c18f850b15860b2c22c818f1342130c5d688ab15de2b34091807180e2085a18fc7ad0f9a200435e87eb10a625a417987d105ca024c1788aa685e71eb43e688010d7a1fac4b486b70e2a00b426389f513020fdc2cc83b3077e0f4c22786fb07fa04c437487210f8e0ac41c0835a85d32d6c1b242e582de1d241fb847b0c6a0efc1e9845b0df61e6a164c05b0fa61f0c3d687cd10a6050405987d1059208fc35f830f0ff629d43e381310712114a164c79f0fa220343e683f5061e021c2c2853f00220bc20a0c16f098e142c458406185760da202dc05b07ce0ccc22087cd0f5a1f4c0a087b904ae1e7c03082978a3205d42638211011e037432686ab006e00d40f482e500a2197c370875b052e0fe20a0c7cd0a321eb412086290d7a1fac2cb83e70f3e0e3c1a88455089e0a3c17481db14b60b5c26381410fa1016e02d84410f9a05d43d687d30f861ee428c82570f3e07b445486bf0d7a1f8416287fb0fd61e1c3e38977104e20f414a82f3036b1f440cec4d30339016e22087cd02ea1eb43e987c30c521adc35f86bd0fe61fec3f582c50f8e0c6402d81b506f221d405682c880b7086c28c8ac90f3e0e4c02d82d58fa20b2e178825280b718a435e86b10fd6086c28c8ac902ea131c1088abd07ee265c32683bb0fb2016a164c997024a1032162c13105a60e24229844f060a0e9c007c00f06d10ade17788c106d20d641a482b684e30c3c138851e857b) (q (ReplayFast.packedGroup 6 0x234c35b86bf0d7a1fcc3c7867d0ff61fac358897f08f623e40f787d90b262a02021c7cd003a130426384bf002203a40ba802d0c62143c3e181ed178207cc3d6816506fa1adc35f86bd0fc21f1c3f9878f0cfa1fec39b87eb0d620acc1e0833b008611fc147829501c603d407b857905f610cc21140e386fa00b431880e301f615ac17f86130c32176c143828915b903ee1be897f0c6215e422285490a8604f437840f78a7e184437284ba81eb101c1be820b042615b44a381af143e072c27640e38c62084c2b9856d088a04d439240b187ea021c28f40838566010e3c787f3050220b443f82d9082500ce00880e30f99007600880330ba61f3428c801d0fa2020c05880430f3e2f143f087870bfe20e407a404380221f4400e8033010602c42e987cd04ae1ee410d80fb008603d61d989e50f85024e1c7809306c20fb412940b1802223cc3c686c1023a00643cf40838fa2004401985d30f9a00740ba8bc10436010c3e1836b01f60ecc4f240818a3e021c4f240438a3202cc41c87fd14f500ce02187d3003a1f340ba87d10f86002c13687bd010200cc041880c81371f340ba8969013625543a6409b813e02bc10e80110bbe1f340ba89690e861d34366815d0d5e043c31e88e5038e2db414286448107004443887cc81031f4c008804304da1ef410e85df0f9a1f440058459003e00745e08281106a1e7c05287c902721dbc35b86bf0d9a20dc34486751756098c0e6811702020f2404186f680871f4c00e87cd02ea1f4400f800b078a116402184c3125e1afc35e86890ff61fac57880b1136e146c040879f06fa008c4ae809b03c61674332408181d2095c07b87b880871f343e8801f003a004400583c5016605d43d68bc10436234c35b86bf0fe619f434482590f3e0df4563802314ee29f40258442803b010c3bd80810fa21f0c08287cd0a3205d4008862f10ae1e3436086af01ea1e7c534816316aa0c2c3af86a5043e007453382cd05c207a40f3820903a503d63e681a50021010e3bd8081036a004407a87b9029a0ccc2e987cd0a32054435b86bf0d7a1f843fd86ad0fd61e1c2ff83b3012a1c543e883330f9a00b407e83f504a21e7c0f687c70086183c41e831907fa0a5432341b581021dec07a87b906661f344bb874d0d8205460ba823f04ae07b20a6c011109e23fa07ac7d10f9a1464008862904362d5407d86b715920ecc1fa82510e2a09a430740818fa203d404087c3020b0f9c4f2408192961f4c5e080110f9a03ec1dd83cd012a1f340ba821b046e1adc3f98011050221fc0ee8935039a020408f810481eb252c3e980111782086c5aa87cc80e31f0c3e38367070a284a01dc2d305ce009618a83688023054407a8071002200943e6803b13b201c407a80a502a200941e581390f9a004401d816f047e1afc3448113107e1af43f586b70fa206d40ce88e308b2141428b847d002e14d43a7802d043a040453286fb031205340e787630572127201dc0a507960fcc01d850b152e02663c686c1023100ee05287d10f5a1ee408c86b70d7e1f8433e86890f0e2a5429a80a5027220fc1e58113043600b42ec80990ffe04040f584fd0a0a0af437d864308b2195c5ab866d06fa23c453b8069007502fe05f800c80e31e7c0c88151004a1f3412b87b901ea0f2c40087e10f0e2e0c3dc80110a6a1f440da80110f9a200435e864f0d6e1fcc0b7802d117201c40c7819c836b1f34261819c83330c0c2c04191906a1e7a0bbc2ef08d60d0c25a415182a21f4a0a9c16f005a1bcc45c80d5030e0fe423d87ef0522116c0e841518022252207bc0b30986235435b86bf0d7a1fcc3fd864f0fd602c415240f580221102054c96b0ded029e2d582e705c60b5c16383a5069d023e15d8358802302a405380f50fa600941e587cd0a32004404784c7036903d605480a70f9a05d4008802500161f4428784c701ea1e7c09c80a5178a037435f86bd0d0e1aac3fd864f0fd615d45ad816113ea2efc4db859904da25743de83650772054a07ac0e9014e1f34008800b0fa2131c108850f118202a40ba82ef004a037435588e503d20794026826d0f7a125c0e481c701ea1af43278b2d11de0664150869a81eb143c0ba86290d7a1fac4fa85990c9e2cb40c584c7136e08444cd86b70436037435581e9009a15d447286d10fde07c4532827f06d203d41fe83b9073902a605387cd002200944a580a905de1f4c3cf80f70f7a0aec09687d10e960a5a07bc5190f3e075c1998297036902a64a580a70fa6004417780250f9a02a43de82bb025a27643e840a98f9a009400881750a32006405487c30fc21e1c17785d90fbe17fc31983b30fa20bc40de835902ee03da054c7e10f0e0bbc4c883c30fa217fc17885d106b1029e05480a70f9a00943e98bc10796086c0a88a8e8153029c3e6817501521f4c3f085190f0e05443ef809482a31f4c0088025018f18cc0da40a79782252c3e68175106a1e7c01280a70f8616ec1b387c70022230417781bd06d22b7c18a860905ae0e140ef40a7978a1afc39b87fb0d1219f435b87f302ea16ec10d80a502720f141be80230a6223c450a8a77158e25fc025807310161a0c31d8191020d028611189bb0491026e1e280a701422ef2008c0250f9a026c2618011018e1f4c1e58ad6818f1f4c28c8ac9043a0252008c09b002200943e6894b1182) (ReplayFast.packedGroup 6 0xa8e2e9862d086108c602e82690c5e2c02095c1f102fa096a08ac5f5046100460958010816b02d4008401d803a0452150c3cf002106ce0d98010853f2d340084227844e004206fc0df0021097e12f80108407080c0084207840e0042003c00700210a76443801083ff07fc0084299803a1d0214bc98d00210a564b0801083030604008417d82fa0042148cb6f00210a36350801085131bb400842878e12004202bc057002105ee0bd801081e303c400842858a5a0042141ca8d002109fe30f8010845b08b400842318462004213dcbb1002109c640b801084d32e440084265869a0042060c0c100210986295801084a71e8c0084251958a004211cc2390021093e1a0801084930c24008419f833e0042114c2290021088e5088010808f011c008421f9132004210bcb5d0021084e380801084172e34008420989a20042102c465002107f6432801083f3218400841f5934600420f9c4cf002107c6452801083df295400841e795c200420f1c6f50021077e462801083bb1dfc00841d9961600420e9ca910021073e4bc801083972c8c00841c78e1e00420dac42d002106c6386801080ef01dc00841af855200420d5c9f7002106964b8801083471d1400841978b2200420c5c95f002105fe00e8ae282f311dc008417594de00420b7c87b002105ae500801082cb24040084163803a1c9a0b0c01d0d19054e00e866e82a30074231414d8f8a00420a4c761002105063eb8010827b149c00841378a4a0042099c489002104a60bc8010824b05fc008411789b20042087c2a30021043600e8298820b14dc00841038a66004207ec485002103ee245801081ef123400840e3803a132a06ec4690021036e233801081a3117c00840bf8a52004205cc29d002102be14f801081531374008409f8022133414f8b9107222264078409b85ce068a041c327067101760d880108073004423284cd0366065a00ec4710023020c47f80830f9a007400883f302de027c01c89e900b9024e1bd8403152a033c1f540838f72007402e87cd0022027c01c88f30f1a1b044008b65032101ae04187c68087270c23040398072010c3e14039815e007422080390f7a026c3e684970d6e1af43f986cd0fd6203404d801d043a1f34008828100d6054c3e98093003e1f4204dc835007101ae3e680b314be0f4435b87ff0d9a141428b806a80730074220801d0f4e1f343de809b00720f440598141092e1ffc3cf86b70d7e1af427e85050a2e1fec3f58a7500221f340b787d10f8e094418784590986161451688370a7e0c6c054409b8f9a00e41e880b30ff21ffc35b85050a2e1b340358bc081271f3428684ff00d7087400885df003a0a04073867503ea02e2021c06b04ae01ac021801d00ba026c3e8885301d21f343dc88010d6e1af43f9864f0fd6024c22c84c3031e0a94476847c817305240e8409b8022026c3e6406b80d6027e00e844080d7027c3e8801d013e1e9c3de80430f3e1f340b780a5047e1af43f5864f0d7e1a2435b874f005a0e3418789e507660f5c043890d0b0a12fc269853f08b2126c24e847d055a063414782c300d62122057c01d0f4d01ae4e18217026e01aa04fc7cd008600e4008809b8c5a24e2040c0d3143101b61d5810c8087010c00e80110f9a2f0402e850b0c5a1e9c3de87df05020f6a02ec9490fa5012e05c80be80871eb404087d080731f4c00e894880670a042ef85bd0d6e1af4366878f0d5a2eac416861d0ade07a200ec0f70f9a007428780110066174c316867f0f1a1e1c3c486af0e8e1ac40218333007205ac10884c700da0584127884503ca26dc24081ab0a9201343544043806600442e9801d0f9a03dc316867f0f121ac43c387470f1a1abc3c0850f0f8600e40b58211098e01b446688e5157a058412781e50356265c2a481d30d4a1a9c31e870300ba0b3c08183b5060100e607d803380861f4c07b8039066600cc3dc809b04da1ef402580a511fd012e10e87cd003a131c108816b0a1e004406d88fb0f221b443b686bd009a012c5b687eb0af6296c30682db0aed026e02180390fa62b3c00e82110f9a0044318884301ee0ccc019802d098e05ac287821d01361e7c0528bc5122603743c886bd0da21e5402587eb103a1f9c0b08698813703dc199880d00671f3400e84c7042205ac2878629043600cc06e83f90d7a02bc04f86ab0c9e15d44cd8a66807303dc02187d30f86026c56780f7016600cc3e6801d0a1e05ac10880db0d5607a402681e511ca1b44008821d11f6071c0e48b6d0d7a0a143278699145d00ce3e6801d0a1e05ac10880db0d5607a402681e511ca15d436884c7002218a410d89130fde0fe435b86bd0316061c3f9864f0fd623bc4db803303a61a9435386a30cb218f402e82cf130a00e4068810302660494094409b803a1f34287809b159d036e3f08b4a8087010c5e087d301ee004400e87cd043609b43de82810fda06440528b0d0ede036c3e340438fa61eb400e87cd01ee2f0410d81750f8602cc11e86bd0fd62a1c26b86b70fe600440c8804301c61f1c1c48acf01ce222443f40e3843600443e6831910ea281440a8b2906f221a420482871531010e3e1804301c503de008801d0ef61f3407b877b01f72f0400e80110c5a21f43e640f780da025207ac93b03f22e2c102839881c702b41be87cd02ea004400e86310a1e)))) (q (q (ReplayFast.packedGroup 6 0x262450286b70fe61de40c2817e80df1ee43d6821b016200243e88039040a0c3c11c816505ad00263dc87ad0436174c00c87c3072e01bc3de8281001218b413b80a306e201f43f986cd000a037e1e6887f0fc21a1449b40098f7a00e43e883610f720a0400c87c300721e7c50280090f8d01be3dc87ad043601bc058c2770f4d01be01c87d106c2096a035c7d300de18b43dc821b0ba616f400c87c3016209643cf83710f4e1ef44c4813f00d61ada058c06f035200643e187d30f72144c518878d0d8221dc0c8406f8fa200e43dc80190f860c3c14380b1010e07743cf845102220ff443a87c6808b011403784a9068605dc0aa8202817703040818144816f030426b81f905de03041b481bd03b60b5a004c1f3001102d60c3815f037500260f7800901bd024618780d10b1101e61028389104500e605d82ef016e030400c820503e6082c072812b00f2105c49d803906860b5a03cc0e5025600643e180b3078a1ee410d80bb016e02d40948175082e08141118079022a066c048800c816b00643e1837706fa1f1c05a879e807307cc159832b007104ae4a580b68253135c10481fd02b60a3c539823c822b172c1958270817702ec3dc821b003202dc00587d10c621f0c10281f301ca1ef414085df022a1f1c2e582b3111904562ef82810b7a0c644ad87990f261e5c36986910d6619d45908895039a0ac4377815081cb09b405b40bb929202de05b87ad00321f0c3e983c30f72081405d82ef01ca059c1b187d105e2134c0968261005103963e980bb00321f0c1e1819d0fa218cc22080b3167a14d205dc0b70f5a1ee410d80190f861f4c1e1862f10de1f4c3dc862f00321f0c1e1807d0f7a174c5a3826e816f1f4c05b819d0fa218cc0d480190f8628cc0c840b78fa600643e1884f1075029e05c80f680b7016c10281f301e9027e1b7809101c9016e2e5820503e60acc52181f4808b081409b812e8073081425c841b0255006600c8039015e0e440f9820b0452226c16b4019814e02ec00c804500b61f4a037c1f302ed016e13481f109fa056c45187e10f0e016c1d98b410bfd016e01c838f050a01bc22785ab0692016c0324045803202ec102803905de0e3c08a82bb037a0da402d83490595006605b80bb0fa601143de809f0fa218cc3c5878d0d82006401c409f85de00e410282f109a612d40ff81f1013e053c0158182808b1f4c05d80450fa204a43198142808b0bbc01c8205025201141c8811482870bbc01c8205015e0e4413481f303e224940ad8a4303a60acc14180f10b66056205bc0bb016d04561938233022a285c006412b840a12e44e484b2816f00e41c881f303e206bc0bd8181064e003405b82828253096401c4045840a134c0d98044817702ec053c2570071020e0ef82bf03b100e601c8b05014e020c01c87d30f3e04ac0a1809b037a04a4134414384822f040b38b0502861f4431988db0f7a067c3c681470809067e360811d0809056615d834306ba13d20a1c1d505ce04b2095c03901062c14102826903960c9c17385b513c206040f8412980ba0e3416b871905da1152041c039160a029c041412582b603ea041c03904821f4c5e0879f0106059c09281290c5a01fc46d80a5012904a602e87d0824b09045e081670c5e27a413484fd111e1e3436088b30129020e01c879f0fa6020c13482530395020e1208bc1000e00b458282050c5e09a427e81cb01a2020c3e887bd0fbe1e043c687890f1e1b0435887e7129a2cdc11082150afd01160cf82d6807300e402282ef0fa6029e057826903e205d419388a7007a09c2022c0bb014e02ec00587d10f3e1ee4057826903e607c4022817502b61f1c4538245012e1adc11f40a784d2094c1058071826e0b5a01cc5f703e201c409580bb02b61ee446c86bd0c9e06f405387ad0072001c3e88211038200c4057826903e60e3410c853a814f0814094812509ae08d4584816f0e320a12038c7b9043602ec17782050f3e07c40ad80a7012e00ac01e823b0d6e1af43f087150c9e1e1c03881430096060c584814709ae16d43e881b30051050e0ad81430252053c3d68039000e1a7c3e8817f16b62d6431988fd14560dec4f1873e80e3056c3cf833302f6012c2dd8070814f056c3cf82ef040a056446c87e10f0e029c2dd81470f8e1f4426981b305e20754014831506fd029e0ac815b014e1e7a0eac20503a3077410b40a791b21adc38a87f304360bbc10281f3052e029c3e380cf11d204b40c287d1097218cc1568a93086105660ad879f02b216ec14b87c6835f05f410281cb01fa0b1c171834309b605da0acc18102f62c240578269069e041409e833505ad03ce07d813d05ad02ee3e9823101761ee414e87d1043603cc13b883481e70e3c3e8862d04360a84079815b02f61aec1d981ae81e718b410d85d304b21eb447080f3012e277c3f481430d6e1f84366878714562b643d387bd05020742079c38f040a03cc0e5825d01f60b1c0ac83b300fa14d20acc205035e27e43b881d502b2129c23742a1871e01541f381e6853b02ec3dc87d1043607c40ad83370546110212ec133038e0b1a05dc2310f72017410d85670ba600b4317825d02b610e446c86bb0d6e1f8405d83c7076e1e3c3c387c71496100c40c425d853a0a8412e878c84631f4c09581f102b61ee410d88d90fc21e1c15182310fa1) (q (ReplayFast.packedGroup 6 0x1b84394816307d1006e08b8090800b00143e9844104ae01143dc8835012a000c31486b70fe622bc5d681230186059c1e183630fa2015408b87e10f0e1af432786bf0ff61c54366802d01d217640ae87770bfe13f4284851d0b6e002406b8b5700ae0ddc1f080d3166201ac00d820f010101ae0018377031e059c10d802d122206e4248873512fa1f9202bc7c7105e0b4c1898242808b000c07487c3008a06443e8800704222444406405580060f0c0c780e90c5e174c03a816d0bf9011608b80af072201540d1821f01e1002e14480f28013066403240058006002c2028005048211043e9879f0f7a0fcc1e180ad06fa22cc5988a15108e1ffc35b831b063219ec284851d0dfa05743f28677006a2b94077813501b10016001840500160ccc00287d30f3e1ef43dc83c3015a0df401687b1146617640eb8989027e213c4f88847142a18cc284851d0d6e166418d86c50ea218e416786fb0d9a264c3ab87670dd2139c1578b810936128c06a80e2800b101400587d30f3e1ef4056837d000a1fe431986bf0fa21fec12d8009036900ce2d481648017002c3e1402f82fa02a408280a6803b17f42ff8633005d002e00587d307e6007406e844102ce01140198094808b0374319862f0fa2059410b81dd05a200a4193822c80672cdc3f087870bb2236c2fd802f8fa213f410b401d87e611040b3801d07660e9419a82d701b610143de835f0c6607443e8402784ea1f4200ec3f30882059c02580af080a0d3c3de85af064e2cdc0e887e10fa21e1c319878a8017002c12d401981b60b5a005c7d3001602a405780170032087c3e8401984f606a45e0804b002e004c06d83b304a2056c1b1401784f6012c0d08013815e093c1a7832904fd002e13d80a902fa015c0e382d7066a012c1274009851e2aba002c3c31679000e00b8009000a0fcc001800b003e1f4410880190f8609b43de801d09fa05d41cb80c500261e7a00ec00507e606a40048003003a07cc00580c1160a006410281f50c1203f41ec810f005e278454182f68017001412b8009000a0fcc001800b0fa208440b380190f860904102879f03da0df400b811d078a04e453e81f30d7e1af41248037006a19f434487fb0d5a13f4029853112ba22740f2811f12c6071449440179296000a004c9490007004c3e9800507e606a400c87c30f3e00242e8800302ce22a435f87e10ff61e1c00b8a7510721f1c27e85130566020c3e8401780061e7c00c87c3000a0fcc0b388a90fc21e1c35e86ad0d7e1fec35b87150ba216b403581ed005a01bc289821100fe17fc0f281e9080a00a416283b30f7a0c143e3801708a1000e2d5806b03e6001404880450fa21ef4001809b0052072c0e7401787fa072418c8379107a005c3234003803207b43fc87e10f0e1afc3fd86b70f1e176410e806b0f3e07cc01687c3146218b4280851100f22bec37b82cf0f8e1b8418c883d0ee60434001815080131f4c035800507e600640f681f30f860814036816700f62784117822b0066043c1d983d10266009c015811b0556017c03f80090fa101ee3e9806d0f3e00643e1800507e6059c45486bf0ff601ac0f681f3160a08142da831700f60f4453a833d0f8e0a3c10080fd040e2e74182853a80f70c5c3cf80190f8600141f9816711521af4356806b03da01bc289821100fe07940f4809b080a0b143de87c70662248407c81c9039a01ec00b829880df001458282050fa20c3c0b2823905ae0e9c1d4845080db01ac002801903da1e7c0f987c3160a081404887d100da27842da831708820f443d387bd12422cc4037837900ce1f1a037c00507e600640f687f90fc21e1c35e864f0d6e1e3c366821d0f3e00b43e1862d1462048457d8adb145607dc27e86f716a620ac0fa8153006e056c0a581b880db043c0c0813280d71e7c00c87c31466213c0634045800a2c1410283390496072c0e782d6807302243d3403393c208ac08787bd01fa13f43ff401d960a08bc15f827103ea0cbc0ba401384ae0012004c30f08aa11441c4806c800b00e400480050176030417780b7008a00cc16b40098fa6007401c8009000a0bbc00c820503e6016c009891501720bd407e405b85ce00ce0ed8368803b00e4004800505de0e4c0088013075a00a40b882d68027001401c8b17060a06f416b401183b60e9c22740098f3e00143dc8039040a07cc00480bd058a1b143ee8b64801307cc00c81ed0f3e1ee410d802d0f86001417782050f8e016418c8379019e099c1e688bd003a0ab415884b90dd2061436f8a070d86004c0864005807200140048949129600643e180b30f72086c00f87d103e60e4c12c87ad02ce2014008805b0d7e0ecc1ec87c70ff605d418c8aff03f900464a58949018209b4304844f0f7a13f41fe803280131e7c01c8005003e030400c820500120ecc02c85cb00b6066c15983890022027c2da400983e600e4002801f01821ee400c87c3040a09b430487bd01ea0a0450287c6800b1f4c2e980190f861ee410d806b0f5a002403787bd050202ac316827701460dc403e87f30d9a00141dd80de81571eb405887b90502086c2e980190f8600e43e884d301ca0f440598a5f01ce1ffc35b86bd0fc20354366864f0cea098c07f81010122059c335851d03c226f405540e580721f4418783f504720eb416b40b18f720a0400c87c30f3e) (ReplayFast.packedGroup 6 0x2452006c001001200142e9800f0f86002c3168b471019002e00180010fa2003400582b4801f000c057804704a6017414687ad0fa209d414a81cb13be097c450400d80020e4c00283f5061e045c4838453073e2452005c117061e1624043811103b900260058001000a003c3cf87c3014a0f4400487d10f8600343e383790632233c59885130a690036001838902620b4c03087bd0ff21ffc01d80670d6e13f428985a90b5600a43f9825f06da02e401780c303c61eb45d6800d01c21ee2004c00500161e7c05287c30002003c00d830f022e022435f87fb14ea1f1c1c4813108322e7c22680870011003e001800b000200142dc85d3001e0074316879f0f86029448e87810f1a1d3c3c786c112a2261c0088b65024e1314022837110da166c36a8aef051500762e9800b000200143cf87d10f86029400d80890fc21e1c41c84fd050d003e005800507a21f0a005c003001e0ad4000838d00ba094c0578005003a06a403b84bf004a00841d983e30fa21e7c01482d70f8e029406d800b068a009c07d813d09de084404589110f71009e001815b007a08fc0a486b705a21fcc3dc80cf1759002e001838d00ba094c0578283147216cc194800b0a261ffc3de8061011e0d242b081088017036c005402180020e3412980af000a0a1447381e70b5e16ac1948ba3004200ac16180fb060a242c1ac40258006003c15a8001003a017400285d30062009c1d981c30049009e001838d00ba094c057828503ce0ca45d1802105860c1416b8027044d0076001800f056a00040028033003a1eb400083e3071a094c05780a90582112c1a582d709de05e2019c0030002017400782b5000a174c018801d076617f43d6878d0d820e3413d81ab00822c241418097002100761c6828503ce16bc1948ba304461eb2007c00100ba003c01885d3052e025c0c583b3004a0072018c62d0fa100962fe8b3d0f1a1b045688534803b062c1d98297003a1f42007c38d064a0a7c129813105a6003a00ec0970c5a24743c686c100230fcc08c40018fa6000c00880050002042c15a87c7003a1f0c44e80b30e261b043f4880c803b095c0018835000e0a341e580e90f72063c10d801d00621f4431980030436063c1e58641004a1b143a88733175a22bc09180d306aa0d5c2a3849f0b2617f43c686c1135204ec3314031851a0e440578217034a07742be8b930695009600183cb0c821b1434e8733175a22bc223812301a6009410689170c8a2a6c1af40258006063c05a89830c6e06fa00ec0030c5e247420186bb0f02056c40f82130fa100063e98005002200943d6880d000600743e180b307960d4c074818f0fd205b435b88f30fe62eb445780c302460004319803b00ae1f440ee81170b6e0022000c0b30c0217f451a86510baa0b7c37b86e10ce60004086402584b2004200ec003071603a4023828d0f5a095c0018007052e025c19283cb06a61ee40c7816d04361fa4479801d0d6e0b4c13940238b6e093400440118fa600440028023004a1e7c3e187c7014a289c20b87130d8200e2012c003079602bc3cf87ad0f8e04e4052837b0f061dac3dc82d1004a18cc3e881170066059c08e88cb0d7e00c439b81b705f60c1c21f802907bd00ce08b80af043e03440b785890b0216dc2d48307060601941b4832305ad009605283cb0fb62cf439987bd100e0aec1fe805e8047001400881a90f3e2f043e3801582721e12008c0110fa5004e18d8023067e013402780730dbe0432008c01100261e7c3e18a33109e18cc01d87d103ba045c2db80090626017c019802880270044120800503160a5c1c2809704aa1e7c5e0801315a2059c3f089e90f0e051c3e8811700760ebc0ee8af3156e05ac0244013800a00441208bc1000e0e1400987d10c66099429a4013800600b414b8097070a02bc08b80d1029a05ac0b7815b1746115c11f86b70e9e0232008c003000a0f2c008879d0f3e1ee43e1813913e2046410d837d1022211c4788595063a0c6c35f87e10caa1b1400a86890f0e032c01181eb0226043403486dd0dc21a04050810680230a5c04b80050796096c02587d10c66004c012801113390096169818b000a05f40178251075e16a40124013852e025c00280130ba6012c3e8863301520a5c04b80af000a0f2c0be80f709fa02642fc404b81520a5c04b818b000a06c4009803b16760eba009c8f300231e343608088800b001400983930fa6012c00880510fa2110400182570f721ae441a404b8006110441a82750fa20fd41b0804a80a30fd4025c30f022e2432009c003000a1f4c3cf84410026059c02587d10a26084413a84c5058a24443e387b9013601543e181ed1152233c35f86bd079a1fec32786ad107a05a434f81e902c625bc0284055871a0f9c0a0844f08aa16ac1a4830506220a4c16b404b88821e7c0098167005a017418787c303da22a435b86bf0d7a1fec32784050f7a08742ec804b010e0a1a025c0030e2a1154228837507120ff459787c71446186c18c80c90ee60b7446f849109322502009c7ad17820fcc02a87d10a26004c3e188770fc21e1c5188405058a055a009c3e7002609ec025405587e61eb402e830f0a3e021c0ee8451082210140ab404580061fe43f087870d7e1fec10e84c5005a174c31689cf014607ec1dd83cd0d9a1e3c34e8121130e28ac5a986f70df6))) (q (ReplayFast.packedGroup 5 0x25243cf801f018202943e887c304da1ef410e800f07e6059c262821115a2089435b86bf0d7a1f840c681890e9e1a243fd864f0d5a140c5ad869f038215d414d8a650026270c1d983bd0c1213f4062401382c2198c07580850c75003e0018001001209b43de821d12962524016800b0f86007c3e8879f014a1ee4031811904fa1adc35e87e10f8e1fcc366878f013a1ab4281800f0ef2264c2a285df050206540c9861d1756098c080840b0e561ca4396863d0df6199c0b985150d8d003e00080c100cd002e00080bb0182094c0388aa2801300044a4894b00161e7c3e180a5078a00243e38059138a0fcc38986c10239002600180010012252c00587c3078a1e7c1be8949005a04e40528353001a1f44007824107e613140b3811d142a211c46586bf04da1d4433d80350d121ef402189fc801f000c3e183c50f3e0df409c80a50f72046403188470436195435f873311ee23c406586890ff6004a006c2d30002030405f81170045002e00180010012252c4a480050f3e1f4409c80a500161f1c1bd80151782001c0b3811d11961adc35f86bd04da00d401b867d0c9e1ef40768b5902ba063431f400b815e0304192818b052e0b4c56f8197007a0522004c0010012002c00687c70f3e1f0c1e2889d00b21c4c1f986c1023a2522005c00906a6002c120879f07e61f0c0f6800d00060f1409c837d000225241368ad102ce1ef44238a1511961adc35f867b006a05743448053138619c2006c94b0001002e0048001129209b44a5879f0f721f0c3de87c905021adc35f86cd0d1206b2004c00300020014004824100161f4431887c70f3e0fcc201837b129604e4052800d088a091c4a486b70239003600184c506f6100c31885450e621cec3c7826b115a194c44987a1031a03344c585df0dad002e05780c1064a062c14b85cf07ba0fbc00c82d70b6a26d40cb400980060014004800100161f443e3879f0f721eb40c784c50aca09ac13c86791529002e0018005001200043e8800b097e1ee43d685651291002e0c583ef07ba08a416b4005815e000408b8004801302bc00080a9052200143e88009000618c40d487c70f3e2f04049801680130a4456f818a800b030405f87b301fa069c00c40018fa6002412b80030012003400087c3001e1f1c18c800b000a00b43dc82590436297c3d68a630d6e1f84262818f0fe61d3c3c38bad06ae128424f859306e215a441c40018006002400080af008e094c14687ad04ae1ee410d801b0fba18a411b81cb0249006e00180470f5a063c02e87d1098a02bc362869d175a2d640618295007e00464ef88a0801f00041c9800502620b4c22782eb00b6) (q (ReplayFast.packedGroup 2 0x252a003c003000225243dc8009008e1eb40038564800b000400787b904361f444a58005001a1f0c4ed87c680230964004400f80061ee400787c30012000412c87ad129609b40c7841c801f000c0048001015e011c1c8828d000a1eb444d87d1000e05d407d8565030205ec00840098006002400580011296) (ReplayFast.packedGroup 1 0x2412b80030002001400f87d10016252c4a4801100c61eb2002c00904ae000c0008949000a001c00887ad00c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401356 : (runProg 6 (evenMask 217) (s2401356,get4 s2401356 0) p2401356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h32 h58 h60 h92 h94 h96 h100 h122 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u95 := (R u96 (R u94 (R u92 Z1633 92) 94) 96)
  have u88 := (R u96 (R u94 (R u92 Z1643 92) 94) 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2401356 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u71 Z1167 71),Z2385,(R (R Z3184 u30 30) u58 58)⟩,⟨(R u1 Z398 1),Z1566,(R Z2567 u58 58),Z3441⟩,⟨Z609,(R (R Z2033 u36 36) u39 39),Z2755,Z3691⟩,⟨Z909,(R (R Z2249 u36 36) u60 60),(R (R Z2907 u88 88) u128 128),Z3873⟩⟩,⟨⟨(R u65 Z63 65),(R u57 (R u26 Z1245 26) 57),Z2424,(R Z3258 u128 128)⟩,⟨Z447,(R u100 Z1753 100),Z2619,Z3515⟩,⟨(R u7 Z720 7),(R u57 Z2080 57),Z2781,Z3726⟩,⟨Z958,(R u101 Z2307 101),(R u121 Z2935 121),Z3963⟩⟩,⟨⟨(R u100 Z183 100),Z1341,Z2458,Z3323⟩,⟨(R Z487 u90 90),(R u100 Z1865 100),Z2648,Z3570⟩,⟨(R Z783 u32 32),Z2145,Z2807,Z3774⟩,⟨(R Z996 u28 28),Z2340,(R u57 Z3014 57),Z4136⟩⟩,⟨⟨(R u71 Z321 71),(R Z1469 u30 30),(R u57 Z2503 57),Z3382⟩,⟨Z535,(R u37 Z1912 37),(R Z2695 u124 124),Z3635⟩,⟨Z868,Z2195,(R Z2855 u103 103),Z3818⟩,⟨Z1080,Z2365,(R u57 Z3123 57),Z1080⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1183,Z2401,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u65 Z418 65),Z1572,(R Z2591 u122 122),Z3456⟩,⟨(R Z647 u69 69),Z2051,Z2762,Z3703⟩,⟨Z921,(R u100 Z2254 100),(R (R Z2911 u88 88) u128 128),Z3877⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1254 57),(R Z2433 u103 103),(R (R Z3262 u95 95) u128 128)⟩,⟨(R u26 Z454 26),Z1758,Z2630,Z3525⟩,⟨Z728,(R u121 Z2100 121),Z2790,Z3752⟩,⟨Z970,(R u101 Z2316 101),(R u121 Z2939 121),(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨(R Z188 u67 67),(R Z1363 u28 28),Z2462,Z3328⟩,⟨Z497,(R u100 Z1869 100),(R (R Z2668 u36 36) u60 60),Z3578⟩,⟨(R u1 Z823 1),(R Z2164 u122 122),Z2815,Z3780⟩,⟨Z1028,Z2344,(R u121 Z3038 121),Z4146⟩⟩,⟨⟨(R u7 Z335 7),(R u96 (R u94 Z1528 94) 96),(R u121 Z2523 121),Z3388⟩,⟨Z546,(R u101 Z1932 101),(R u37 Z2712 37),Z3644⟩,⟨Z876,Z2217,Z2861,Z3826⟩,⟨(R Z1102 u30 30),Z2369,(R u121 Z3137 121),(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1195,Z2409,Z3231⟩,⟨(R u65 Z427 65),Z1729,Z2597,Z3477⟩,⟨Z661,(R u100 Z2055 100),Z2767,Z3713⟩,⟨Z928,(R u100 Z2264 100),(R u57 Z2922 57),Z3881⟩⟩,⟨⟨Z141,(R u121 Z1279 121),Z2442,Z3272⟩,⟨Z458,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2639,Z3536⟩,⟨(R (R Z754 u80 80) u95 95),(R Z2112 u97 97),Z2795,Z3758⟩,⟨Z977,Z2325,(R u121 Z2943 121),Z4034⟩⟩,⟨⟨(R Z269 u5 5),(R u92 Z1375 92),(R (R Z2485 u80 80) u128 128),Z3337⟩,⟨Z505,(R u101 Z1891 101),Z2677,Z3593⟩,⟨(R u65 Z843 65),(R Z2169 u122 122),Z2833,Z3786⟩,⟨(R Z1046 u5 5),Z2348,Z3105,(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z340 7),(R u94 Z1535 94),Z2541,Z3424⟩,⟨(R Z571 u28 28),(R u101 Z1937 101),(R u101 Z2732 101),Z3651⟩,⟨Z880,Z2221,Z2871,Z3830⟩,⟨(R u7 Z1137 7),Z2373,(R u121 Z3144 121),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1235,Z2415,Z3235⟩,⟨Z441,(R (R Z1735 u33 33) u36 36),Z2610,Z3501⟩,⟨(R u94 Z695 94),(R u57 Z2067 57),Z2771,Z3719⟩,⟨(R Z943 u3 3),(R u37 Z2278 37),(R u57 Z2926 57),Z3886⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2450,Z3318⟩,⟨Z473,(R u100 Z1846 100),Z2644,Z3564⟩,⟨Z771,(R Z2140 u58 58),Z2802,Z3763⟩,⟨(R Z991 u28 28),Z2333,(R u57 Z3010 57),(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨Z293,(R u96 (R u92 Z1437 92) 96),(R u57 Z2490 57),Z3353⟩,⟨(R Z519 u3 3),Z1905,(R u100 Z2685 100),Z3613⟩,⟨Z859,Z2183,Z2841,Z3794⟩,⟨(R Z1070 u69 69),Z2358,(R u57 Z3112 57),(R Z1070 u69 69)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R u94 Z1546 94),(R Z2562 u58 58),Z3432⟩,⟨(R Z594 u80 80),Z1957,(R u101 Z2742 101),Z3666⟩,⟨Z894,Z2227,Z2883,Z3854⟩,⟨(R u7 Z1146 7),Z2379,(R Z3179 u58 58),(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1171 71),Z2388,(R u94 Z3193 94)⟩,⟨(R u1 Z402 1),Z1568,Z2586,Z3443⟩,⟨Z612,(R (R Z2034 u36 36) u39 39),Z2757,Z3694⟩,⟨(R Z911 u90 90),Z2250,(R Z2908 u88 88),Z3874⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1248 57),Z2427,(R (R Z3259 u95 95) u128 128)⟩,⟨(R u26 Z450 26),(R u100 Z1754 100),Z2620,Z3519⟩,⟨(R u7 Z722 7),(R Z2086 u33 33),Z2783,Z3727⟩,⟨Z961,(R u101 Z2310 101),(R u121 Z2936 121),Z3964⟩⟩,⟨⟨(R u100 Z185 100),Z1352,Z2459,Z3324⟩,⟨Z493,(R u100 Z1866 100),Z2651,Z3572⟩,⟨Z811,Z2147,Z2808,Z3775⟩,⟨Z1023,Z2341,(R u57 Z3015 57),(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1470 u30 30),(R Z2511 u33 33),Z3384⟩,⟨Z538,(R u37 Z1913 37),Z2700,Z3637⟩,⟨(R u26 Z869 26),Z2196,(R Z2856 u103 103),Z3820⟩,⟨Z1086,Z2366,(R u57 Z3124 57),Z1086⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1186,(R Z2404 u39 39),Z3211⟩,⟨(R u65 Z421 65),(R Z1574 u32 32),(R Z2592 u122 122),Z3463⟩,⟨(R Z651 u69 69),Z2052,Z2764,Z3707⟩,⟨Z922,(R u100 Z2258 100),(R u57 Z2919 57),Z3878⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1274 121),(R Z2434 u103 103),(R Z3263 u95 95)⟩,⟨Z455,(R Z1763 u97 97),Z2632,Z3530⟩,⟨(R u71 Z742 71),(R u121 Z2102 121),Z2791,Z3753⟩,⟨Z973,(R u101 Z2317 101),(R u121 Z2940 121),Z3993⟩⟩,⟨⟨Z261,(R Z1364 u28 28),Z2463,Z3333⟩,⟨Z499,(R u100 Z1870 100),(R (R Z2673 u36 36) u60 60),Z3579⟩,⟨(R u1 Z827 1),(R Z2166 u122 122),(R Z2829 u39 39),Z3782⟩,⟨Z1030,Z2345,(R u121 Z3039 121),(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z337 7),(R u96 (R u94 Z1529 94) 96),(R u121 Z2525 121),Z3390⟩,⟨Z555,(R u101 Z1933 101),(R u37 Z2716 37),Z3645⟩,⟨Z877,Z2218,Z2865,Z3827⟩,⟨(R u94 Z1107 94),Z2370,(R u121 Z3138 121),(R u94 Z1107 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1198,Z2411,Z3232⟩,⟨(R u65 Z428 65),Z1731,Z2600,Z3483⟩,⟨(R Z675 u30 30),(R u100 Z2056 100),Z2768,Z3715⟩,⟨Z932,(R u100 Z2267 100),(R u57 Z2923 57),Z3882⟩⟩,⟨⟨Z153,(R u121 Z1280 121),Z2444,Z3278⟩,⟨(R u26 Z459 26),(R u100 Z1799 100),Z2641,Z3538⟩,⟨Z759,Z2117,Z2796,Z3759⟩,⟨Z980,Z2329,(R u121 Z2944 121),Z4041⟩⟩,⟨⟨(R Z270 u5 5),(R Z1393 u95 95),(R (R Z2486 u80 80) u128 128),Z3339⟩,⟨Z509,(R u101 Z1892 101),(R u100 Z2679 100),Z3596⟩,⟨(R u65 Z845 65),Z2170,Z2834,Z3789⟩,⟨(R Z1049 u5 5),Z2349,(R u57 Z3106 57),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z341 7),(R u96 (R u94 Z1540 94) 96),Z2544,Z3425⟩,⟨(R Z572 u28 28),(R u101 Z1938 101),(R u101 Z2734 101),Z3661⟩,⟨(R u26 Z881 26),Z2222,Z2878,Z3833⟩,⟨(R u7 Z1139 7),Z2374,(R u121 Z3149 121),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 (R u26 Z1239 26) 57),Z2418,Z3236⟩,⟨(R u26 Z443 26),(R u100 Z1749 100),Z2615,Z3505⟩,⟨(R Z700 u80 80),(R u57 Z2070 57),Z2772,Z3721⟩,⟨Z947,(R u37 Z2281 37),(R u57 Z2927 57),Z3888⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R (R (R u26 Z1312 26) u28 28) u58 58),Z2451,Z3319⟩,⟨Z479,(R u100 Z1848 100),Z2645,Z3566⟩,⟨Z773,(R Z2141 u58 58),Z2803,Z3764⟩,⟨(R Z992 u28 28),Z2335,(R u57 Z3011 57),Z4056⟩⟩,⟨⟨(R u7 Z305 7),(R (R u92 (R Z1444 u90 90) 92) u124 124),(R u57 Z2493 57),Z3357⟩,⟨Z523,(R u37 Z1906 37),Z2686,Z3620⟩,⟨Z864,Z2191,Z2843,Z3795⟩,⟨(R Z1072 u69 69),Z2359,(R u57 Z3116 57),(R Z1072 u69 69)⟩⟩,⟨⟨Z387,(R u94 (R Z1551 u90 90) 94),(R Z2563 u58 58),Z3433⟩,⟨Z599,Z2011,Z2748,Z3668⟩,⟨Z897,Z2230,Z2885,Z3861⟩,⟨(R u7 Z1148 7),Z2380,(R (R Z3180 u30 30) u58 58),(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1174 71),Z2389,(R u94 Z3194 94)⟩,⟨Z410,Z1569,(R Z2588 u122 122),Z3449⟩,⟨(R Z621 u5 5),(R u100 Z2048 100),Z2758,Z3696⟩,⟨Z917,(R u100 Z2251 100),(R (R Z2909 u88 88) u128 128),Z3875⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1251 57),(R Z2430 u103 103),(R (R Z3260 u95 95) u128 128)⟩,⟨(R u26 Z452 26),Z1755,Z2626,Z3521⟩,⟨(R u7 Z723 7),(R u121 Z2093 121),Z2784,Z3733⟩,⟨(R Z964 u67 67),(R u101 Z2311 101),(R u121 Z2937 121),Z3972⟩⟩,⟨⟨(R u100 Z186 100),Z1358,Z2460,Z3325⟩,⟨Z494,(R u100 Z1867 100),Z2654,Z3574⟩,⟨(R u1 Z814 1),Z2150,Z2811,Z3776⟩,⟨Z1024,Z2342,(R u121 Z3036 121),Z4143⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1472 u30 30),(R u121 Z2516 121),Z3385⟩,⟨(R Z540 u67 67),(R u37 Z1914 37),(R u37 Z2703 37),Z3641⟩,⟨(R u26 Z873 26),Z2203,(R Z2858 u103 103),Z3823⟩,⟨(R Z1098 u30 30),Z2367,(R u121 Z3132 121),(R Z1098 u30 30)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1189,(R Z2406 u39 39),Z3220⟩,⟨(R u65 Z422 65),(R Z1577 u32 32),(R Z2593 u122 122),Z3469⟩,⟨Z652,Z2053,Z2765,Z3708⟩,⟨Z924,(R u100 Z2260 100),(R u57 Z2920 57),Z3879⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1276 121),Z2435,Z3266⟩,⟨(R u26 Z456 26),Z1765,Z2633,Z3531⟩,⟨(R u71 Z746 71),(R u121 Z2106 121),Z2792,Z3754⟩,⟨Z974,(R u101 Z2320 101),(R u121 Z2941 121),(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨Z264,(R Z1365 u28 28),(R Z2482 u128 128),Z3334⟩,⟨Z500,(R u37 Z1876 37),Z2674,Z3589⟩,⟨Z833,(R Z2167 u122 122),(R Z2830 u39 39),Z3783⟩,⟨Z1032,Z2346,(R u121 Z3040 121),(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z338 7),(R u96 (R u94 Z1530 94) 96),(R u121 Z2529 121),Z3401⟩,⟨(R Z569 u28 28),(R u101 Z1934 101),Z2722,Z3647⟩,⟨(R u26 Z878 26),Z2219,Z2866,Z3828⟩,⟨(R u94 Z1119 94),Z2371,(R u121 Z3142 121),(R u94 Z1119 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1201,Z2412,Z3233⟩,⟨(R u65 Z431 65),Z1732,Z2601,Z3498⟩,⟨(R Z677 u30 30),(R Z2061 u103 103),Z2769,Z3716⟩,⟨Z935,(R Z2272 u124 124),(R u57 Z2924 57),Z3883⟩⟩,⟨⟨Z155,(R Z1282 u90 90),Z2445,(R (R Z3289 u32 32) u60 60)⟩,⟨(R u26 Z460 26),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2642,Z3550⟩,⟨Z765,Z2119,Z2797,Z3760⟩,⟨Z986,Z2330,(R (R u121 Z2945 121) u122 122),Z4042⟩⟩,⟨⟨Z288,(R u96 (R u92 Z1425 92) 96),(R (R Z2487 u80 80) u128 128),Z3351⟩,⟨Z512,(R u101 Z1901 101),Z2680,Z3609⟩,⟨(R u65 Z849 65),Z2177,Z2837,Z3792⟩,⟨Z1056,Z2353,(R u57 Z3110 57),(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z343 7),(R u96 (R u94 Z1541 94) 96),Z2557,Z3427⟩,⟨(R u92 Z580 92),(R u101 Z1939 101),(R u101 Z2736 101),Z3663⟩,⟨(R u26 Z882 26),Z2223,Z2881,Z3835⟩,⟨(R u7 Z1141 7),Z2375,(R u121 Z3150 121),(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 (R u26 Z1242 26) 57),Z2420,Z3237⟩,⟨Z444,(R u100 Z1750 100),Z2616,Z3509⟩,⟨(R u7 Z713 7),(R u57 Z2074 57),Z2773,Z3722⟩,⟨Z950,Z2299,(R u57 Z2928 57),Z3951⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R u26 Z1313 26) u30 30) u58 58),Z2456,Z3321⟩,⟨Z481,(R u100 Z1849 100),Z2646,Z3568⟩,⟨Z776,(R Z2142 u58 58),Z2804,Z3769⟩,⟨(R Z994 u28 28),Z2336,(R u57 Z3012 57),(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1447,(R u57 Z2497 57),Z3372⟩,⟨Z526,(R u37 Z1910 37),(R u100 Z2689 100),Z3632⟩,⟨Z865,Z2193,Z2847,Z3801⟩,⟨(R Z1074 u69 69),Z2361,(R u57 Z3117 57),(R Z1074 u69 69)⟩⟩,⟨⟨(R u1 Z389 1),Z1564,(R Z2565 u58 58),Z3437⟩,⟨Z602,Z2025,Z2753,Z3670⟩,⟨Z903,Z2236,Z2888,Z3866⟩,⟨(R u7 Z1149 7),Z2382,(R (R Z3181 u30 30) u58 58),(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1177 u88 88) u95 95),Z2392,(R u94 Z3204 94)⟩,⟨(R u65 Z415 65),Z1571,(R Z2589 u122 122),Z3454⟩,⟨(R Z625 u5 5),(R u100 Z2049 100),Z2760,Z3701⟩,⟨Z919,Z2253,(R (R Z2910 u88 88) u128 128),Z3876⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1253 57),(R Z2432 u103 103),(R (R Z3261 u95 95) u128 128)⟩,⟨Z453,Z1756,Z2627,Z3524⟩,⟨(R u7 Z725 7),(R u121 Z2096 121),Z2786,Z3746⟩,⟨(R Z966 u67 67),(R u101 Z2313 101),(R u121 Z2938 121),Z3976⟩⟩,⟨⟨(R u100 Z187 100),Z1359,Z2461,Z3327⟩,⟨Z496,(R u100 Z1868 100),Z2660,Z3575⟩,⟨(R u1 Z817 1),Z2158,Z2813,Z3778⟩,⟨Z1025,Z2343,(R u121 Z3037 121),(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨Z334,(R Z1499 u95 95),(R u121 Z2519 121),Z3386⟩,⟨(R Z541 u67 67),(R u37 Z1915 37),(R u37 Z2710 37),Z3642⟩,⟨(R u26 Z875 26),Z2214,Z2859,Z3824⟩,⟨(R Z1101 u30 30),Z2368,(R u121 Z3136 121),(R Z1101 u30 30)⟩⟩⟩,⟨⟨⟨Z35,Z1194,(R Z2408 u39 39),Z3226⟩,⟨(R u65 Z424 65),Z1712,Z2594,Z3471⟩,⟨Z657,(R u100 Z2054 100),Z2766,Z3710⟩,⟨Z926,Z2262,(R u57 Z2921 57),Z3880⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1277 121),Z2439,Z3267⟩,⟨(R u26 Z457 26),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2637,Z3534⟩,⟨(R u71 Z749 71),(R u121 Z2109 121),Z2793,Z3756⟩,⟨Z976,(R u101 Z2322 101),(R u121 Z2942 121),(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨Z267,(R u92 Z1369 92),(R (R Z2484 u80 80) u128 128),Z3335⟩,⟨Z503,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u100 Z2676 100),Z3591⟩,⟨(R u65 Z840 65),(R Z2168 u122 122),(R Z2832 u39 39),Z3784⟩,⟨Z1034,Z2347,(R u121 Z3041 121),(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z339 7),(R u94 Z1534 94),(R u121 Z2532 121),Z3408⟩,⟨(R Z570 u28 28),(R u101 Z1936 101),(R u101 Z2729 101),Z3649⟩,⟨(R u26 Z879 26),Z2220,Z2868,Z3829⟩,⟨(R u7 Z1135 7),Z2372,(R u121 Z3143 121),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1206 u32 32),Z2414,Z3234⟩,⟨Z440,(R (R Z1734 u33 33) u36 36),Z2606,Z3500⟩,⟨(R Z678 u30 30),Z2064,Z2770,Z3718⟩,⟨(R Z940 u3 3),Z2276,(R u57 Z2925 57),Z3885⟩⟩,⟨⟨Z158,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2447,Z3317⟩,⟨Z470,(R u100 Z1845 100),Z2643,Z3563⟩,⟨Z769,(R Z2138 u58 58),Z2798,Z3762⟩,⟨Z989,Z2332,Z2999,Z4046⟩⟩,⟨⟨Z289,(R u96 (R u92 Z1426 92) 96),Z2488,Z3352⟩,⟨(R Z515 u3 3),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u100 Z2683 100),Z3610⟩,⟨(R u65 Z851 65),Z2179,Z2839,Z3793⟩,⟨Z1058,Z2356,(R u57 Z3111 57),Z1058⟩⟩,⟨⟨(R u71 Z367 71),(R u96 (R u94 Z1542 94) 96),Z2560,Z3430⟩,⟨(R u92 Z588 92),(R u101 Z1941 101),(R u101 Z2740 101),Z3665⟩,⟨(R u26 Z884 26),Z2224,Z2882,Z3841⟩,⟨(R u7 Z1145 7),Z2377,Z3158,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨Z61,(R u57 (R u26 Z1244 26) 57),Z2421,Z3251⟩,⟨(R u26 Z446 26),(R u100 Z1752 100),Z2618,Z3512⟩,⟨(R u7 Z716 7),(R u57 Z2076 57),Z2780,Z3724⟩,⟨Z956,(R u101 Z2304 101),(R (R u57 Z2929 57) u58 58),(R (R Z3957 u60 60) u124 124)⟩⟩,⟨⟨(R u100 Z182 100),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2457,Z3322⟩,⟨Z484,(R u100 Z1861 100),Z2647,Z3569⟩,⟨(R Z782 u32 32),(R Z2143 u58 58),Z2806,Z3773⟩,⟨(R Z995 u28 28),Z2339,(R u57 Z3013 57),Z4132⟩⟩,⟨⟨(R u71 Z320 71),Z1461,(R u57 Z2499 57),Z3375⟩,⟨Z529,(R u37 Z1911 37),(R u100 Z2692 100),Z3633⟩,⟨(R u26 Z866 26),Z2194,Z2850,Z3805⟩,⟨Z1076,Z2362,(R u57 Z3118 57),Z1076⟩⟩,⟨⟨(R u1 Z392 1),Z1565,(R Z2566 u58 58),Z3439⟩,⟨Z605,Z2031,Z2754,Z3689⟩,⟨Z906,(R (R Z2248 u36 36) u60 60),(R Z2906 u128 128),Z3868⟩,⟨Z1151,Z2383,(R (R Z3183 u30 30) u58 58),Z1151⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401356 ok2401356)
