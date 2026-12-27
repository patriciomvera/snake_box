import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2292840 : Store4 := (node (node (node (node (node (lf 57349) (lf 103365905588364) (lf 1761367) (lf 3293449)) (node (lf 10805715085) (lf 1556664) (lf 139103053766813) (lf 3178861)) (node (lf 7969822190145161576584) (lf 35738356162593) (lf 64878568857638) (lf 13892911144)) (node (lf 87046201075363972919820304) (lf 12175328519692063703106) (lf 1085498367919390896) (lf 14362001487))) (node (node (lf 22541129293829) (lf 16040468655) (lf 123709622509769) (lf 3326231)) (node (lf 46731190509587) (lf 12752224443) (lf 1826911) (lf 12885426183)) (node (lf 18143888187405) (lf 869298094524989600) (lf 68726792478765) (lf 123156845821996)) (node (lf 123708011454609) (lf 15906480325) (lf 8523849851) (lf 138552693194836))) (node (node (lf 109962438246537) (lf 62126769446929) (lf 6376087579) (lf 3326257)) (node (lf 1237015) (lf 1135012671898730668) (lf 140202699612375) (lf 10201096216)) (node (lf 6375596059) (lf 1630279) (lf 138554371571884) (lf 139650460008506)) (node (lf 1324114368627269638) (lf 62128917192781) (lf 16980476124) (lf 139654889193596))) (node (node (lf 1302673) (lf 132503030833297) (lf 68725987057741) (lf 3342667)) (node (lf 17593863946248) (lf 106115691405471) (lf 123710025113761) (lf 109961632350236)) (node (lf 53328528793629) (lf 110514274869385) (lf 62129856946257) (lf 15033172035)) (node (lf 1044936280432255112) (lf 6107619411) (lf 17114579134) (lf 1044936280432255112)))) (node (node (node (lf 1161964988953313284) (lf 1062952877965025420) (lf 531476438915366982) (lf 3162383)) (node (lf 14027071633) (lf 1556630) (lf 139103322218701) (lf 3244399)) (node (lf 32437539397651) (lf 35738289045536) (lf 16108036296) (lf 11275124776)) (node (lf 106113677910169) (lf 14631420108) (lf 974931) (lf 835663))) (node (node (lf 22541666230281) (lf 35737416622125) (lf 123709622493337) (lf 3277089)) (node (lf 46731190542357) (lf 12752216218) (lf 69825498701911) (lf 14227767303)) (node (lf 103914654638229) (lf 1613893) (lf 68727060930637) (lf 139649520484396)) (node (lf 8265006124671490523280) (lf 8707854109071898083468) (lf 8523833451) (lf 131955757547606))) (node (node (lf 42334217805837) (lf 91882494649641645491159056) (lf 14967070875) (lf 3350935)) (node (lf 47830836371475) (lf 1564735) (lf 9371954918371161129118) (lf 116558433779736)) (node (lf 10805829787) (lf 13826064583) (lf 69826572574823) (lf 13893107776)) (node (lf 26940786663433) (lf 101553901283135817486237712) (lf 139104060407996) (lf 26940786663433))) (node (node (lf 113261375897744) (lf 132504104607889) (lf 51132995575837) (lf 3342673)) (node (lf 101715094462613) (lf 17114341567) (lf 1013431976714698912) (lf 117658213859356)) (node (lf 18143888220177) (lf 119311039013061) (lf 62129789829200) (lf 17046683715)) (node (lf 1342130966160048171) (lf 51132995624981) (lf 3187075) (lf 1342130966160048171)))) (node (node (node (lf 2483200005) (lf 4228259887) (lf 122060287959238) (lf 3293455)) (node (lf 1812111379) (lf 106115288604825) (lf 121510330736797) (lf 3252619)) (node (lf 120407194837147) (lf 106115557171377) (lf 8255299691) (lf 102266124582956)) (node (lf 106113677893785) (lf 7315529805) (lf 679987) (lf 16912449615))) (node (node (lf 79790579942186610048679940) (lf 35737416605737) (lf 1008925627905540248) (lf 3309863)) (node (lf 46731190509573) (lf 103916399599773) (lf 69825364418591) (lf 16107044871)) (node (lf 8117414157133615939724) (lf 4899512325) (lf 7315497005) (lf 12482895930)) (node (lf 335909) (lf 778319) (lf 8255135803) (lf 131956428636256))) (node (node (lf 112710479126669) (lf 106114751783081) (lf 68725987057755) (lf 3211591)) (node (lf 14429659287) (lf 69823350956079) (lf 53332690051105) (lf 131951596797976)) (node (lf 10671579287) (lf 40136939708425) (lf 69826438291503) (lf 12885737536)) (node (lf 22542538801160) (lf 132505178579089) (lf 572024230805094494) (lf 22542538801160))) (node (node (lf 5435957261) (lf 3422855189) (lf 105181121531399715726917660) (lf 3195229)) (node (lf 119309428007061) (lf 12819325087) (lf 884804) (lf 138548935098396)) (node (lf 53328528777233) (lf 7969930299079227113608) (lf 62129655382064) (lf 117661166649416)) (node (lf 59926403964965) (lf 50583239802900) (lf 3260675) (lf 59926403964965)))) (node (node (node (lf 188423) (lf 4228243495) (lf 122060220711062) (lf 3326229)) (node (lf 1220629) (lf 549473243359494186) (lf 8265136760400524181660) (lf 10469212167)) (node (lf 119857371906203) (lf 869299194305118384) (lf 68727060930667) (lf 11543371820)) (node (lf 123708011454621) (lf 7315496973) (lf 974935) (lf 117661971955796))) (node (node (lf 110511187435657) (lf 62126769446957) (lf 8255152219) (lf 3178801)) (node (lf 117108525703317) (lf 139101174472877) (lf 123710025195735) (lf 92369177608216)) (node (lf 2214846487) (lf 117111747322053) (lf 139104396091565) (lf 123157785346106)) (node (lf 3020201989) (lf 1827023) (lf 8389607532) (lf 16912449638))) (node (node (lf 253969) (lf 97318390276241) (lf 68725718605853) (lf 3195211)) (node (lf 18143619768341) (lf 11732417495893935505438) (lf 53332622934048) (lf 94568469331996)) (node (lf 14966579351) (lf 43985364631560) (lf 140203907735727) (lf 13422362691)) (node (lf 101166882300040) (lf 132506252353681) (lf 572022031244836926) (lf 101166882300040))) (node (node (lf 3288604689) (lf 3355738132) (lf 139103322218715) (lf 3244383)) (node (lf 6789122479188201341064) (lf 17114325167) (lf 7248314404) (lf 105564391079976)) (node (lf 53330676293657) (lf 8560262142083443753096) (lf 132507191877809) (lf 138551887888456)) (node (lf 486415151055323172) (lf 990910679573102740) (lf 3350935) (lf 486415151055323172))))) (node (node (node (node (lf 155653) (lf 129754989985965) (lf 52232641470487) (lf 3326217)) (node (lf 11879456909) (lf 12752191638) (lf 123709890928845) (lf 3195245)) (node (lf 7969822190145161560200) (lf 4362584112) (lf 64878098825254) (lf 116559507521576)) (node (lf 88521357631641) (lf 1695949) (lf 1085498367650955440) (lf 14362992726))) (node (node (lf 22541666164741) (lf 16040583343) (lf 123709622509721) (lf 3244315)) (node (lf 5704425491) (lf 104466222637210) (lf 53332690034775) (lf 548871)) (node (lf 144131132739452940) (lf 565315) (lf 8389533805) (lf 11543560236)) (node (lf 7084274890716363292816) (lf 13758931085) (lf 8389615723) (lf 139652204838996))) (node (node (lf 109962438312073) (lf 91880723694654925561987088) (lf 4501428942933745877018) (lf 3244351)) (node (lf 17044108140563) (lf 1135012671898730652) (lf 140202699612319) (lf 109961363914776)) (node (lf 4228112407) (lf 56630687899719) (lf 1957999) (lf 12885450816)) (node (lf 1384489) (lf 62128917192777) (lf 16980476092) (lf 1384489))) (node (node (lf 1433745) (lf 106114751733905) (lf 53332555702301) (lf 3178833)) (node (lf 17593863929864) (lf 140200686117051) (lf 1013431976714764496) (lf 10469629980)) (node (lf 35736342749209) (lf 114912455614601) (lf 62129856946225) (lf 835651)) (node (lf 1044936280432255112) (lf 5839151123) (lf 140203706269886) (lf 1044936280432255112)))) (node (node (node (lf 1409359877) (lf 1433647) (lf 531476438915366934) (lf 3211535)) (node (lf 14027202705) (lf 12953526441) (lf 123709890863261) (lf 3285391)) (node (lf 10404368998033204142098) (lf 4362469408) (lf 15638003880) (lf 131952670539816)) (node (lf 123705863954585) (lf 1679437) (lf 974899) (lf 1695846))) (node (node (lf 40133852274697) (lf 35737416622121) (lf 119311307448473) (lf 3211559)) (node (lf 1677893637) (lf 106115557187757) (lf 53332690001951) (lf 14362001415)) (node (lf 6936696433977169445004) (lf 46734412161093) (lf 68727060930605) (lf 105565599039546)) (node (lf 3020234789) (lf 1695823) (lf 8523833435) (lf 138552827412566))) (node (node (lf 9887797112474236461060) (lf 97318524526761) (lf 122060556427418) (lf 3178821)) (node (lf 10256524826167014998022) (lf 35738356244527) (lf 9371950412022486253726) (lf 117657945423896)) (node (lf 10805829783) (lf 14362984647) (lf 62129856897071) (lf 116561118134336)) (node (lf 26940786647049) (lf 123709085556937) (lf 2089087) (lf 26940786647049))) (node (node (lf 1187857) (lf 483379) (lf 68725718556701) (lf 3227987)) (node (lf 119307280507029) (lf 140200686117039) (lf 1013431976446263456) (lf 123155772080156)) (node (lf 35736342732825) (lf 114912455598217) (lf 62129789829168) (lf 13422420040)) (node (lf 1342130966965370923) (lf 46734814781461) (lf 3195139) (lf 1342130966965370923)))) (node (node (node (lf 4630683653) (lf 7449485359) (lf 999917878962077846) (lf 3326223)) (node (lf 3422724115) (lf 105565532782744) (lf 139103053717661) (lf 3187075)) (node (lf 120409073885339) (lf 106115557171361) (lf 7449960491) (lf 105564659515436)) (node (lf 123705863938201) (lf 6241755205) (lf 67078128812082) (lf 16913129596))) (node (node (lf 79791760533807327459983364) (lf 26941055115281) (lf 1794139) (lf 3326247)) (node (lf 5704491029) (lf 139100906021037) (lf 105784551419033653416149022) (lf 16912449543)) (node (lf 8117414155484147122316) (lf 5704884293) (lf 68726792233005) (lf 13893058618)) (node (lf 2751766533) (lf 909391) (lf 2072701) (lf 138553498501216))) (node (node (lf 112711552868493) (lf 132503030849705) (lf 53332555816989) (lf 3260743)) (node (lf 14429708439) (lf 69823350956063) (lf 53332689952801) (lf 138548666662936)) (node (lf 12819095707) (lf 44535120437257) (lf 110620845065368920025317422) (lf 131954281152576)) (node (lf 26391030841352) (lf 132506252353737) (lf 572024230805094462) (lf 26391030841352))) (node (node (lf 2214731785) (lf 409636) (lf 105181121517887267174711324) (lf 3244381)) (node (lf 101715631349897) (lf 17114325179) (lf 884772) (lf 139648446742556)) (node (lf 53330676293661) (lf 8560226109437932765320) (lf 132507192107241) (lf 123158724870216)) (node (lf 26941055082509) (lf 46734747664404) (lf 3285391) (lf 26941055082509)))) (node (node (node (lf 319495) (lf 7449468967) (lf 123709622509781) (lf 3211543)) (node (lf 1677893651) (lf 549473243359494170) (lf 9298167940976811344028) (lf 11274616839)) (node (lf 119859250970779) (lf 869299194305118368) (lf 62129722712109) (lf 13892943916)) (node (lf 106113677861009) (lf 3984911095072614285324) (lf 8523800679) (lf 123159530176596))) (node (node (lf 110512261177481) (lf 35737416572945) (lf 6241869851) (lf 3244337)) (node (lf 10470228117) (lf 139101174472861) (lf 140202833862875) (lf 94568200896536)) (node (lf 4228128799) (lf 13691846853) (lf 132507057627309) (lf 12483084346)) (node (lf 303109) (lf 1958095) (lf 8389607516) (lf 17046683750))) (node (node (lf 253959) (lf 132503030833321) (lf 53332555767885) (lf 3244363)) (node (lf 144128933447761928) (lf 11732696719070832476190) (lf 53332622835744) (lf 102265050841116)) (node (lf 14966841503) (lf 43985364615176) (lf 131957436039342) (lf 1695811)) (node (lf 127555698294953) (lf 5839167571) (lf 140203773386943) (lf 127555698294953))) (node (node (lf 5436088337) (lf 294932) (lf 123709890977949) (lf 3277151)) (node (lf 7969714099905612644488) (lf 17114325151) (lf 7248314404) (lf 11274838056)) (node (lf 53330676293649) (lf 745549) (lf 1085498367919587536) (lf 139651399532616)) (node (lf 486415151055273996) (lf 120960776315028) (lf 3178761) (lf 486415151055273996))))) (node (node (node (node (lf 548869) (lf 1062952877965025420) (lf 47834326425623) (lf 3178765)) (node (lf 10805715081) (lf 1507478) (lf 139103322218709) (lf 3309933)) (node (lf 1269787) (lf 4362584096) (lf 531485236082032678) (lf 117659019165736)) (node (lf 106113677910173) (lf 1794253) (lf 1085497268139327664) (lf 15033172047))) (node (node (lf 40133852209157) (lf 1450033) (lf 119311441666201) (lf 3178785)) (node (lf 15944596496389) (lf 104466222637210) (lf 69825498701915) (lf 13422362631)) (node (lf 414348759850500116) (lf 581699) (lf 7584194637) (lf 131952938975276)) (node (lf 8265006124671624773784) (lf 15906611405) (lf 8389615707) (lf 123159664394326))) (node (node (lf 1155085) (lf 91882494582086001678942224) (lf 14967087323) (lf 3277119)) (node (lf 47830433718291) (lf 1135011022429847708) (lf 140202699579551) (lf 10201194520)) (node (lf 6375596055) (lf 98530627489893313900199942) (lf 62129856929895) (lf 109964048269376)) (node (lf 26940786663461) (lf 53331750363153) (lf 16980345020) (lf 26940786663461))) (node (node (lf 1695889) (lf 132504104607913) (lf 68725987057693) (lf 3211601)) (node (lf 88520954929301) (lf 12953575599) (lf 8302034753247350751392) (lf 13892812828)) (node (lf 53328528793625) (lf 119310502125705) (lf 62129856716849) (lf 16107044931)) (node (lf 32438747504683) (lf 102157552558725185994768402) (lf 140203706269886) (lf 32438747504683)))) (node (node (node (lf 2483101701) (lf 3288719403) (lf 531472590289027094) (lf 3244303)) (node (lf 7674638256168252833928) (lf 12953526425) (lf 139103322218653) (lf 3309935)) (node (lf 10404369013426501148690) (lf 106115691421873) (lf 7449976939) (lf 138549740404776)) (node (lf 123708011454623) (lf 5436448837) (lf 1007699) (lf 16107044943))) (node (node (lf 40134926016521) (lf 62125695688745) (lf 123709622395033) (lf 3227943)) (node (lf 5704458261) (lf 106115557187741) (lf 69825498701855) (lf 15033171975)) (node (lf 8117288054694580748428) (lf 5167980613) (lf 8389501005) (lf 12482797626)) (node (lf 3020234789) (lf 663631) (lf 8523833403) (lf 139652339056726))) (node (node (lf 9887797121270329483268) (lf 106114751783085) (lf 1810525) (lf 3227973)) (node (lf 10256777031044682629126) (lf 35738356244511) (lf 1843297) (lf 123155503644696)) (node (lf 12819112095) (lf 1646665) (lf 69826572574767) (lf 117660629778496)) (node (lf 216195324652584968) (lf 132505178579145) (lf 69827243663455) (lf 216195324652584968))) (node (node (lf 2214731789) (lf 417811) (lf 68725718491165) (lf 3293523)) (node (lf 88520954929289) (lf 140200686117023) (lf 1013430876934635680) (lf 10469818396)) (node (lf 53328528777241) (lf 128107668906181) (lf 508967238280806448) (lf 13893173320)) (node (lf 1417261) (lf 51132995510293) (lf 3227907) (lf 1417261)))) (node (node (node (lf 4630814725) (lf 4228243499) (lf 122060287959190) (lf 3178773)) (node (lf 5570207763) (lf 1531963) (lf 139103053652125) (lf 3219847)) (node (lf 120409073901723) (lf 106115557105825) (lf 1941613) (lf 11543273516)) (node (lf 106113677893777) (lf 7315497029) (lf 1040503) (lf 17046683727))) (node (node (lf 79791760605864921497911300) (lf 62125695672361) (lf 6376104027) (lf 3195179)) (node (lf 5704425477) (lf 139100906021021) (lf 105785658228184424664121374) (lf 17046683655)) (node (lf 8117414157133615890572) (lf 5704818693) (lf 110016824881924623630434348) (lf 116560715481146)) (node (lf 3020201989) (lf 1712335) (lf 68727732019293) (lf 139653010145376))) (node (node (lf 112711552966797) (lf 132504104607919) (lf 68725718605909) (lf 3342663)) (node (lf 117658348617879) (lf 69823216705583) (lf 53332555735073) (lf 139648178307096)) (node (lf 14966579355) (lf 43985364631620) (lf 110621361578709332567638062) (lf 138551351017536)) (node (lf 26391030824968) (lf 123709085524113) (lf 572024230804963390) (lf 26391030824968))) (node (node (lf 3288473609) (lf 409620) (lf 105181121531399715324264476) (lf 3277149)) (node (lf 119309428072601) (lf 140200551866543) (lf 7248314404) (lf 94569274638376)) (node (lf 35736342700049) (lf 8560262138234951729288) (lf 132507192107217) (lf 13422608456)) (node (lf 59926672416805) (lf 50583239688212) (lf 3293443) (lf 59926672416805)))) (node (node (node (lf 581639) (lf 7449600047) (lf 119311441764553) (lf 3227927)) (node (lf 46730922074131) (lf 549473243359428634) (lf 9298154428528259072156) (lf 11543085063)) (node (lf 1286173) (lf 869299194305052832) (lf 8389501035) (lf 116559775957036)) (node (lf 123705863905425) (lf 14027432133) (lf 8523800663) (lf 14227914836))) (node (node (lf 110512261243017) (lf 62126769446953) (lf 6376087635) (lf 3260721)) (node (lf 14228324501) (lf 139100905906333) (lf 140202833862871) (lf 102264782405656)) (node (lf 6375612447) (lf 14228717765) (lf 139104127393965) (lf 131953878499386)) (node (lf 56628003282983) (lf 1712209) (lf 68727664902236) (lf 138554572243056))) (node (node (lf 385055) (lf 106114751766673) (lf 68725987057749) (lf 3260747)) (node (lf 17593863946260) (lf 12953575611) (lf 53332488618016) (lf 105563585773596)) (node (lf 1318945) (lf 114912455614661) (lf 139654017433774) (lf 14227767363)) (node (lf 127555161366664) (lf 6107603027) (lf 17114710238) (lf 127555161366664))) (node (node (lf 5436219409) (lf 12819308695) (lf 139103053766869) (lf 3318163)) (node (lf 7969822190145161576596) (lf 9371810785588751483038) (lf 61029808136231) (lf 109962437656616)) (node (lf 87045020344130017658339344) (lf 876611) (lf 1085498367919587504) (lf 14227767375)) (node (lf 130304007577741) (lf 118761551593620) (lf 3211529) (lf 130304007577741))))) (node (node (node (node (lf 155655) (lf 129754989961356) (lf 52232641372183) (lf 3244301)) (node (lf 11879587985) (lf 12752191638) (lf 123709890928797) (lf 3211631)) (node (lf 32437673631771) (lf 35738289045536) (lf 132506789159081) (lf 123156577386536)) (node (lf 123705863954589) (lf 1794255) (lf 1007735) (lf 15034081376))) (node (node (lf 40134925950981) (lf 26941189365801) (lf 123709622493385) (lf 3244321)) (node (lf 1946361877) (lf 12617998490) (lf 53332690034719) (lf 1695751)) (node (lf 414348759850450956) (lf 680003) (lf 7584194605) (lf 138550008840236)) (node (lf 8265006124671624773776) (lf 14832738445) (lf 8389615675) (lf 14362132566))) (node (node (lf 24740957921293) (lf 91882494649641645491191824) (lf 14832853147) (lf 3326271)) (node (lf 47830836387863) (lf 1135012671898615964) (lf 8265145767599913156766) (lf 13892780056)) (node (lf 6375858207) (lf 98531217785703672605851654) (lf 69826572574827) (lf 12885549120)) (node (lf 22542605918217) (lf 62128917192721) (lf 139104060407996) (lf 22542605918217))) (node (node (lf 1433759) (lf 132503030800529) (lf 68725718556749) (lf 3244369)) (node (lf 84122774184073) (lf 12953575583) (lf 1013431976714764448) (lf 116558702215196)) (node (lf 53330676293663) (lf 128106595147913) (lf 62129722499121) (lf 16912449603)) (node (lf 58827831877675) (lf 1744981) (lf 3162371) (lf 58827831877675)))) (node (node (node (lf 4630585349) (lf 3288719399) (lf 531476438915268630) (lf 3260687)) (node (lf 1543675923) (lf 12416524441) (lf 139103053717709) (lf 3342703)) (node (lf 102815008792731) (lf 106115691389105) (lf 7315742763) (lf 139649252048936)) (node (lf 88521223381137) (lf 6241787981) (lf 1007667) (lf 16107823216))) (node (node (lf 40134926082057) (lf 62126769446959) (lf 1008925627905638600) (lf 3260711)) (node (lf 1946329093) (lf 139101174472891) (lf 69825364451415) (lf 835591)) (node (lf 8117414157133615939732) (lf 5704851525) (lf 8389500973) (lf 109963645616186)) (node (lf 2751766533) (lf 647239) (lf 8255266875) (lf 15033221216))) (node (node (lf 95118293082253) (lf 132503030849709) (lf 53332555817045) (lf 3342661)) (node (lf 10671562903) (lf 69823350956091) (lf 53332690051153) (lf 10201382936)) (node (lf 14966595743) (lf 44535120453701) (lf 69826438324327) (lf 123158187999296)) (node (lf 26391030841380) (lf 132506252353741) (lf 69826438225983) (lf 26391030841380))) (node (node (lf 3288473613) (lf 3959840787) (lf 105180088500219139439820828) (lf 3178845)) (node (lf 119307280507017) (lf 12819325103) (lf 7315431461) (lf 131951865233436)) (node (lf 35736342732817) (lf 128107668906121) (lf 62129789599792) (lf 116561655005256)) (node (lf 26941055131685) (lf 50583239802948) (lf 3252619) (lf 26941055131685)))) (node (node (node (lf 73735) (lf 7449468971) (lf 118761685827734) (lf 3227925)) (node (lf 3422740499) (lf 279255615845777434) (lf 9298167940976811344076) (lf 10200743943)) (node (lf 102265185861787) (lf 7121298999747529801888) (lf 7584194667) (lf 109962706092076)) (node (lf 123705863938193) (lf 7315628109) (lf 974951) (lf 17047347326))) (node (node (lf 92919001391241) (lf 35737416605713) (lf 6241869907) (lf 3309867)) (node (lf 83418980732527781374738436) (lf 106115557073053) (lf 105785658223678075989245982) (lf 85772107743256)) (node (lf 2214846491) (lf 97926090784102505085681668) (lf 139104396091597) (lf 117660227125306)) (node (lf 368677) (lf 1695943) (lf 68727664902236) (lf 16107044966))) (node (node (lf 139271) (lf 106114751766697) (lf 51133398294557) (lf 3162443)) (node (lf 1253401) (lf 69823216705567) (lf 53332622934096) (lf 92369446043676)) (node (lf 12819095703) (lf 40136872591368) (lf 110621361574202983892762670) (lf 139650862661696)) (node (lf 128105521160329) (lf 132505178546321) (lf 572024230268092478) (lf 128105521160329))) (node (node (lf 5435957257) (lf 3355738132) (lf 123709890978005) (lf 3211615)) (node (lf 119309428007049) (lf 140200551866527) (lf 557092) (lf 102265856147496)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 132507192107185) (lf 131954818023496)) (node (lf 216197523944275980) (lf 120960776315076) (lf 3326211) (lf 216197523944275980)))) (node (node (node (lf 1122313) (lf 12819243183) (lf 119311441764505) (lf 3277079)) (node (lf 1946329107) (lf 549471593488007194) (lf 9298167940976408625308) (lf 12482723847)) (node (lf 18143888236565) (lf 869299194036617376) (lf 7315742765) (lf 117659287601196)) (node (lf 123708011454617) (lf 14832738501) (lf 7986798679) (lf 131955623329876))) (node (node (lf 109961364504713) (lf 62125695639569) (lf 8255168603) (lf 3309873)) (node (lf 14228357269) (lf 864795044787617948) (lf 140202833862815) (lf 105563317338136)) (node (lf 4228112411) (lf 14228750533) (lf 131957301805228) (lf 138550948364346)) (node (lf 1324083581899038726) (lf 53331750395977) (lf 8389492828) (lf 139654083887216))) (node (node (lf 9961593105864873607174) (lf 132504104607917) (lf 53332555767837) (lf 3293515)) (node (lf 13745371906056) (lf 106115691405487) (lf 123710025212065) (lf 10469531676)) (node (lf 35736342749213) (lf 119310502125765) (lf 1974385) (lf 14362001475)) (node (lf 127555698237576) (lf 5704933395) (lf 17114710206) (lf 127555698237576))) (node (node (lf 2951695242168969035784) (lf 12752191638) (lf 121510733455517) (lf 3342687)) (node (lf 7969822186296669536392) (lf 1581121) (lf 64878568857670) (lf 11274936360)) (node (lf 87046200935750735069642768) (lf 876635) (lf 8892402629997261095088) (lf 14228774996)) (node (lf 130304812884109) (lf 120960574849172) (lf 3227913) (lf 130304812884109))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13623e1c2390605 0xe223e2c4530946 0x177a3e3c481092a 0x66418e47c98ab2) (w 0xcf41d447cb856e 0x1f361588204867b 0x1f3e30486930c71 0x17023e8c5a70b71)) (q (w 0x1a4432d47d3890a 0x1f5600483810bda 0x12241c447d78666 0x123c1c447d988f2) (w 0x9ac13947db88fa 0x17b62f785ec8fbb 0x1a5430545ef8012 0x1f7e004805f0bd6))) (q (q (w 0x7623f0c03703c5 0xf6427447e3806e 0x11dc24183888fcb 0x1fa613582748fcf) (w 0x9ca3f5c1790609 0x1fbe13587ed8362 0x1a23f8c32907e5 0xc723f9c18d0342)) (q (w 0x6dc13947f584be 0x1fe6027808c8fef 0x13623fdc1ab04e5 0x17e430947fd88ca) (w 0x1ffe32a861380be 0xa8a400c04f0411 0x1a4c2fd4803821e 0x201602f80350c12)))) (q (q (q (w 0x201e1328189063d 0x16ea404c19d00d1 0xba42f0480b88d6 0x203e2ba84e8901b) (w 0x2046245847b0711 0xa02409c4930b91 0x30414248158592 0x117c0b984d8902f)) (q (w 0x206e24283fa9033 0xff240ec4930b89 0x1a5432c481f8652 0x208602f83810c16) (w 0x18ba411c1550231 0x9942c1462f8d16 0x209e13281e0904b 0x20a637c819f0e0d))) (q (q (w 0x20ae216819f0201 0xdda416c3d309d9 0x95c0ec482f87a6 0x18d634a86349063) (w 0x20ce38982650e49 0x20cc12b825b0ea5 0x20d622f83f49067 0xcfa41bc3db07e5)) (q (w 0xdd61bb8375073a 0x1a21cec5390b85 0xb9413f483984a2 0x87c0a680689077) (w 0x20f61708068829b 0x177a41fc73300d1 0x92c0ec484185d2 0x211614782849087))))) (q (q (q (q (w 0x16e2423c5a70b75 0x212e2d088498a5e 0x194e30f868b0ca5 0x10943cd88370f49) (w 0x165c367484d885a 0xe841cf85c0909f 0x214612d81e2873f 0x214e12d85390b09)) (q (w 0x170a42ac2b90b89 0x40242bc5390572 0xa0a42cc42d0326 0xb7413f485b85e6) (w 0xbac176806890bb 0x218628381e090bf 0x13b2431c2c904fd 0x64c432c3d3085a))) (q (q (w 0x124c1fd4867891a 0x21ae15d85c490d3 0xf2c276486d8926 0x21c624685c490df) (w 0x7dc0fd850f03d5 0x7ee177827e83d7 0x1712439c2f50541 0xf9c05f4875856a)) (q (w 0x21de1258068817f 0x175243cc149054d 0xb7c41e487b8952 0xe042fc866085bf) (w 0x10ac42645f98c42 0x20f617882828c43 0x1782426c0b910d1 0xbdc034487d897a)))) (q (q (q (w 0x44c153487f85ea 0x220e25f85e09103 0xa82442c5150b81 0x43c034888785de) (w 0x19641c04889854e 0x22362a485689117 0x223e08782f10545 0x163c2dd489180d2)) (q (w 0x22562a785d09127 0x1d3a44bc19f0641 0x160a44cc1910326 0x175244dc55904a6) (w 0xa6244ec58b0b1e 0x161c2eb489f8b5a 0x16441f945d78bb2 0x1dc1aa45d984ea))) (q (q (w 0xf6c20548a186ae 0x55422484c89147 0x229e28684f0914b 0x6960d280610351) (w 0x15c20d4c5a10b71 0x17aa454c241078e 0x12a42eb48ab8d2a 0x195c1c048ad8a92)) (q (w 0x88403445e98bd2 0x14dc1c44221810e 0x9a412a80688caf 0x94e1298068915f) (w 0x13b2458c15d0609 0x1a4c30a48b3833e 0x185600480b70bce 0x16e245ac08700d1)))))) (q (q (q (q (q (w 0x1a2c32248b78a46 0x17c16d88b98c1e 0x98c148831e9177 0x111c08c48bd8336) (w 0x230616e82a2917f 0xffa461c0ad04f5 0x34414248c588fa 0x20260c58808918f)) (q (w 0x37a464c26b0ff5 0x15410448cb805e 0xe042f9865c919b 0x1eea32ec6750be7) (w 0x10b443748cf8b2e 0x234607681d890df 0xa0a469c0ad07e5 0x38a46ac0d1051e))) (q (q (w 0x23660b688d7805e 0xfd246dc0d10505 0xcbc41b48dd865e 0x238629384f291bf) (w 0x2376059845f11b9 0x105a471c17901b9 0x5ac18248e581a2 0x196e32d838091cf)) (q (w 0xfc2474c3c309b9 0x5cc18548eb87b6 0x23be29e88cc91db 0x17c33186930c11) (w 0x55408d48f18792 0x23d6118830a91e7 0x17a47bc34309fd 0x8e4185460b8c16)))) (q (q (q (w 0x1f3e3e7805e91f3 0x93403442438486 0xd0c28148fb84ba 0x23fe2c883f091fb) (w 0xcbc278490184ee 0x24162c683f09207 0x16f2483c45d07e1 0x2b407145bd8b1e)) (q (w 0x242e16482889213 0xd9620a83650831 0x112a486c3c506b1 0x52c13f490f88fa) (w 0x244e28a85c89223 0xe0248ac1b103a9 0x11942dd46618cc2 0x9d248cc5a7122f))) (q (q (w 0x246e05988ff91fe 0xc6248ec0b30f45 0xa2c41d491f84ae 0x248629b85c09077) (w 0x10322ffc6910bfd 0x1a4432649238182 0x1a4c2f380088c9b 0x13c0c781348bcf)) (q (w 0x249e2d085d4924b 0x24a61f084a30811 0x78213cc26b04f1 0x1052495c2670076) (w 0xbcc2f0492d8942 0x24c64498274925f 0xa02499c5a10b75 0xe1424d493585d2))))) (q (q (q (q (w 0x224c3fd449b893e 0x24de4498272893f 0xa1a49cc3c30ae1 0xf6c2064287819e) (w 0x16ec2c683ee9277 0x24fe15682a2927b 0xc7a4a0c1b709e5 0x6dc49b494385d2)) (q (w 0x160a4a3c44d128b 0x2324a4c3bb076a 0x165c3a8494b806e 0x253e1ea84ea929b) (w 0x254617c82fb00d1 0x23aa41cc2631071 0x204436b49538166 0x255e25e841092ab))) (q (q (w 0x1bda4acc5bd04e5 0xb94034495b85ba 0x1654467495d85ce 0x6440cf849a919f) (w 0x16141d2838892bf 0x141c01e882692c3 0x258e2268932904f 0xfba1f5c3eb09ed)) (q (w 0x93418e496587b6 0xc824b3c85f00d2 0x204436d49698522 0x25b6171831c92d7) (w 0x1fe24b7c53b0b01 0x12a439b47f987ae 0x125a4b8c7390e82 0xa8a4b9c383070e)))) (q (q (q (w 0xe9c1024975888e 0x25de2038502874f 0x17a307c68b0c1d 0x7c07d48b99172) (w 0xe0c1c3849c92f3 0x25f605987e892f7 0x25fe1dc83b509d5 0xadc03482df1005)) (q (w 0x18924c0c25d049a 0x5f44c1c6090d26 0xd3c204498580be 0x260c02f498789ae) (w 0x26262a185689307 0xb8c1568803115d 0xaac44189669007 0x12bc410488385c6))) (q (q (w 0xf743ea49678962 0x24041f881af07be 0xab4401896c9317 0x25b617982a09007) (w 0x211c395498d8562 0x2646226898d131f 0x1a43e6c04f0f99 0x125a4c9c2ef05e2)) (q (w 0x25cc4c98975119a 0x145415885b307ce 0x26443ab85a10b6e 0x93c4484991889a) (w 0xf9c4b9899104c2 0x224615887530b66 0xac44c8c04f0401 0x1134448898e9327))))))) (q (q (q (q (q (q (w 0x113429185b69123 0x26343ab85a11122 0x263615888889123 0x22462268891131d) (w 0x25d424b83a51199 0x16cc1f382b705ba 0x263e0568900892f 0x25cc4c8c99112b9)) (q (w 0x265615b85b307ce 0x1af24cbc0ad1261 0x14644c54999908e 0x26664cb89989317) (w 0x26624cdc0ad04e9 0x2654140899d851a 0x125e448844d092e 0x22224cac1b10d71))) (q (q (w 0x16cc1f38973056e 0xa1c4cc488984ba 0xa341434999933a 0x25744448998933b) (w 0xf9c4b9844d00d2 0x125c12e824d0b66 0x16842db44979122 0xf406888589113)) (q (w 0x25ce01e81029123 0x266624b87491021 0x26424b5c73312d5 0x211c16e82b70e66) (w 0x14a44c54991889a 0x1b1c38080ad1112 0x1a9c3ad878f0f2e 0x26443e5499f8756)))) (q (q (q (w 0xb9c423883e8f97 0x344209499185ba 0x268e146831a9343 0xeec4d185df133d) (w 0x9744c882b71022 0x1f2c12f8257049a 0x125c4cc844d0332 0x1f2e28a8202892f)) (q (w 0x24c2408c28f0501 0x34414449998166 0x125c4cc86dc933f 0x113449849a5889a) (w 0x1d024d4c0b3134f 0xba416e88471266 0x266437949ab889a 0xe9e1d283a6935b))) (q (q (w 0xf9c1558975093a 0x1b6a4d5c9ab0b66 0x26ac4d7c8471332 0x11142f049ab889a) (w 0x26ce14682829363 0x25ec146828700d1 0x934226825d1322 0x26d61f385b31356)) (q (w 0x1adc056898b1111 0x1b7c37186ef12aa 0x25ec24d844d0d32 0x113448d85b307ce) (w 0x255444189ac92ab 0x26444ba849d0716 0xaac226825f04ae 0x26ac126825d136a))))) (q (q (q (q (w 0x16cc1f3849b12f6 0x220e0698282893b 0x25ec24e818d00d1 0xf9c24d824d04ba) (w 0x26944d789ab0b66 0x1c4224bc44d092e 0x211a24dc2dd108e 0xc6c1568711089a)) (q (w 0xf9c2d9895f051a 0x269a24dc44d0936 0x126e24d86bb015a 0xc6c24ec18500d1) (w 0x10424aac26304a2 0x26a436c495f8942 0x251c24b87130936 0x18f43458628892f))) (q (q (w 0x10b41e984e48937 0x196434a86868c53 0x139231ec3810aa6 0x17b4311465987aa) (w 0x42e08585ed8012 0x1fe24a3c32907dd 0xac410147f98072 0x262e08982a492f7)) (q (w 0x1a24c8c2b10541 0x178a127c261049e 0x269625f84e90af2 0x16342db8515040d) (w 0x138a483c45d120e 0x12f44d3c3d30842 0x266623589989353 0x264c03449ab8dba)))) (q (q (q (w 0x1d244c882ef05e2 0xbbc14049939356 0x26be22e8846935b 0x9d44dac3e90b25) (w 0x41414d49b784d6 0x9ac13a8099025a 0x26e6164872b009e 0x169c4ddc26b0b25)) (q (w 0xfa6135827507d2 0x2536395894d108e 0x11ac42349939326 0x22664d788990dba) (w 0x1d3a4dec4bb0bc1 0x249c25084e9120e 0x20c04581350132 0xac43ab80690b2a))) (q (q (w 0x1d2424b82f305e2 0x241e4c9821f0592 0x26fe2ca83e91265 0x26e63a489b912a1) (w 0x26e439589bf0ead 0x241c39585a7092e 0x26ac4a689911356 0x22644c6872a920f)) (q (w 0x264c48380870e92 0x536043814c9133 0x1caa4a6c0871319 0x2b44a689918fd2) (w 0x264c3a488990d7e 0x240244cc9ab120e 0x12842f2490788ba 0xadc1468320929b)))))) (q (q (q (q (q (w 0xcbc1ab49939132 0x26e627287869357 0x224e0c099025d 0x2f409a45eb8bd6) (w 0x2f615b895d009e 0xb624e1c0ad0fd1 0x6bc2f748b99172 0xc724e3c26d138b)) (q (w 0xf9c24b8993017a 0xc7205ec899056e 0x226415b899385ba 0x272e17485e49393) (w 0x272439989bf0f2e 0x226405e83bb0772 0x24455861a817b 0x183e307805e9157))) (q (q (w 0x272644c82ab1325 0xc7c056828d0d6d 0x26fc37982e90fd2 0x14024dfc9990db6) (w 0x27244df49cd8a92 0x26e205ec899017a 0x229244cc3b9076a 0xeec2ae48a58772)) (q (w 0x131e1dc84c68abb 0x1322265c3b90995 0xeec2ad44c98772 0x8861dd82208ab7) (w 0x3324dcc2f30bc9 0x741a240cd8032 0xd1e00e8346868b 0xca018c0170061)))) (q (q (q (w 0x5c01a4033802e 0xcde1918336806b 0x12ca25ac3b10969 0xec425b44b38762) (w 0x155e1d98556896f 0xf222a9c3b30aa5 0xecc2aa43c9875a 0xf9619383e48aab)) (q (w 0x6fa065c0190195 0x6c0e041bf8036 0x24ae283892a8383 0x201a49fc2dd127d) (w 0x5c40248078522 0x18f61d9863c900b 0x224a4c94912c1 0x17c400445f78bee))) (q (q (w 0x262fa80088be3 0x17a2fac60d00bd 0x184402f46098c12 0xe0632f838080bf) (w 0xf92306c66b07c9 0x1a4c30443e58cda 0x184634a86708c13 0x17aa32fc6950d05)) (q (w 0x1a5444545eb8d2a 0x185e34886168cd7 0x18b230ec6910c39 0x1a44306462d8d22) (w 0x17c634585f08c1b 0x22300c67d0c01 0x19f402f40098cfa 0xe0633e838080bf))))) (q (q (q (q (w 0x180a1f2c67d07c9 0x192430c46038c92 0x18ce32486328c33 0x191a320c6490c81) (w 0x19242fb46478c92 0xd1619283448bef 0xd121a3c325068d 0xebc1a34345875e)) (q (w 0xd261db8348868f 0x196a1a5c3b70695 0x1b5a324c5ef0a5a 0x168c32d466d8362) (w 0x16fc2dc845908da 0x19f6291870a8ce3 0xa02341c4a50fa9 0x454460468b83ae))) (q (q (w 0x1a4613685ee822b 0x232349c113127d 0xc5a34ac03907ae 0x23ea445c2570522) (w 0xaac1468317050e 0x9640ec493f85ba 0x33c1778069006e 0x21da4b0c2850502)) (q (w 0x184c33f487784b2 0x4f421a84b300f2 0x249c18283030b76 0x146441049bf8b42) (w 0x1ab43ef49c9845e 0x1f7a4e7c7610f0a 0x7524e8c6ff0df6 0x145427949d3835a)))) (q (q (q (w 0x275e11c857093ab 0x13ca4ecc1ad11c1 0x7943ef49db835a 0x277625085e083cb) (w 0x7a24efc2310605 0x20824f0c0090c6e 0x1a342a949e38782 0x27024f2c51300be)) (q (w 0xf7c1f849c1820a 0x1c6c32b872493cf 0x27a601181d08caf 0x38a4f5c02f03a9) (w 0x20824f6c02902ee 0x4d24f7c4a5095a 0x14e42e34045808a 0x13da4f9c2b913e3))) (q (q (w 0x15242e949f5865e 0x167443d49f78b36 0x27e62a3866a90f7 0x27ee227845b0cc1) (w 0x27da4fec32909ed 0x16b443d49ff8b5a 0x5e40b586ea9403 0x16b4167887a9407)) (q (w 0xf242f48662940b 0xb4416985f4940f 0x282e0d5827a9413 0x13ca506c2bd0b89) (w 0x5c06f4a0f8362 0x14545074a118032 0x1f7a50ac5c11427 0xe22063c0c7018a)))))))) (q (q (q (q (q (q (q (w 0x3041444a178e92 0xc6c17388fa9433 0x29c3f44a1b8642 0xb242a185de943b) (w 0xb3c4734a1f8ad6 0x288e16b85d49443 0x28962b784d30bad 0x289e1ee844f07e1)) (q (w 0x136a514c51709e5 0x166c2e84a2b877a 0xb3c1814a2d8a92 0x28c60d889f4945f) (w 0x286a519c3c909b5 0x6ec27b4a1b8572 0x28de16789fe946b 0x196a51cc2cf0ba9))) (q (q (w 0x1c041c44a3b8a4a 0x13dc199866a947b 0x15342e94a3f9452 0x27e2520c5ad05aa) (w 0x27e62b8856b0782 0x290e2d684ad1445 0x1742522c3270b25 0x602523c3b30762)) (q (w 0x4f42ea41819306 0x5145114a498276 0x22ac0664a238b5a 0x29361ed83df1497) (w 0xf7422784a50885 0x293e25480cc8887 0x29461ee843507e1 0x294e0b1814501b9)))) (q (q (q (w 0x16b45248a2301b9 0x295633b84b29447 0x9ac52bc1b104ed 0x8ac165830294b3) (w 0x2976166830494b7 0x8f41854a5f82c6 0x298e0568a5894c3 0x2996193832307e5)) (q (w 0x164a533ca510965 0x17ac3154a6987b6 0xe4c2384a6b802a 0x12cc1ed883707e2) (w 0x1824307866f0cf6 0x19d42384a6d94a2 0xe4c1f94a6f8be6 0x116c26b4a7187e2))) (q (q (w 0xec426d4a738782 0x8f41844a75875a 0xe3c1c683f494ef 0xeb41d9856e94f3) (w 0x6400b80e094f7 0x29fe06680e094fb 0x742540c44f09b1 0xb3c4ef4a83805e)) (q (w 0x29be5388a6e950b 0x164a528ca5107e2 0xc12137c26f07be 0x9ac14d4a8782e6) (w 0x27e41e3860a9513 0x5c426e49f98ae2 0x7060e081d29517 0x9ea546c5ef1411))))) (q (q (q (q (w 0x2a460568a8f8362 0x9b4549c1af1519 0x2a5e0a180dc952b 0x1a4432d4a9982ca) (w 0x2a7650985c89537 0xc2a54fc2c90bbd 0x16644514aa182f2 0x2a963c783889547)) (q (w 0x38a553c5390a7a 0x1d4a0b4c02902d2 0x752554ca170a6e 0x265413942338466) (w 0x2aae54886bd04d6 0xc0a556c77f0711 0x2ac61678aaf847a 0x1b9a559c0a704e9))) (q (q (w 0x9d438e80a7057a 0x1b242e2826b1192 0xe22555caab0e6a 0x2741f94ab58f26) (w 0x13bc33085f707be 0x155a55bc5250a2e 0x30c06e45578d0e 0x1541d440c3813a)) (q (w 0x1e84531873e9573 0x13c2555caab0da6 0x6cc0ea47cb8f96 0xe640254abb8046) (w 0x2af60fc839983ee 0x17d255fca1901c1 0x26944574ac182ea 0x90418549a5863a)))) (q (q (q (w 0x2b162a284fe9587 0x1bdc38189c30d71 0x2643f84aab9556 0x1a7438a88208fe3) (w 0x29944104ac78e32 0x169c45b4ac99422 0xc9c19183ee9597 0xeb41d884d6959b)) (q (w 0x119c29485b6875b 0x197632e846e959f 0x220e18b888311f5 0xc2a568c5470ba5) (w 0xf22569c23b02ea 0xf741f746658cca 0x2b5e28e85b895ab 0x17aa56cc2cf124d))) (q (q (w 0x2b6e305809b0156 0x296c52f8ad30fd2 0x8540f44add8e96 0x196c21d829f0536) (w 0xe5c00485ef0c6e 0x211c2dc809b0156 0x9ac2d388c90fd2 0x18de22e893283d3)) (q (w 0x2b7e19a81b309ed 0xc0a570c21d1041 0x2f2571c22b05a2 0x84c31e4ae584be) (w 0x4de09b829a95cf 0x1fd2574c3bd09d9 0x148414c871d0592 0xc12287c5a70a1e)))))) (q (q (q (q (q (w 0x136209bc2cd026e 0x2b723fac139028a 0x270c354875d0efa 0x7a428c85b895bb) (w 0x1df43ae86a90b4e 0x143c15b86e695d7 0x1fa42dc871d014e 0x2bac3cf81e91192)) (q (w 0x1aa43ae877d04d6 0x2aac2d38add1386 0x211c42783e883d3 0x7a655581e90d92) (w 0x1af21f4c3df07e5 0x7a60f487351522 0x24ca287c45d0b75 0x714280484f88d6))) (q (q (w 0x1baa56ec59b0ad6 0xfc2575c721056e 0x14bc4ed4aed815a 0x19840d985f695df) (w 0x167425485d095e3 0x97c15b831c95e7 0x2bde2a184fe95eb 0x255a57cc5230b7d)) (q (w 0xf444b749578852 0x257418f496f84c2 0x2bee146819f0072 0x2bf61f083e30fa9) (w 0x38a57fc51f13b5 0x20aa052c023014a 0x2bee14680d115f6 0x2c0624183cf09d9)))) (q (q (q (w 0xd12581c33b07ed 0x17ac32847ff8ffe 0x145c3ea4b05868a 0x13fc0de87fe960f) (w 0x6bc3ef47ff8a02 0x94e13382529613 0x234a585c1bb04ed 0xf341d44b0d802a)) (q (w 0x2c3e32883448753 0xf6c1ef8b050a05 0x57408145898b12 0x59c1824b058132) (w 0x2bde57b85dc9623 0x17121cfc39f0675 0x5b406e4b13890a 0x171439987da962b))) (q (q (w 0x2c5e1a187368fb7 0x215258cc2230ab5 0x13da3ecc7330fb2 0x98c1904b1b8362) (w 0x11342e24b1d832a 0x2c8625484d6963f 0x15aa591c47d0b89 0xf0c2b74b258a4e)) (q (w 0x102c2c6887a964f 0x236605388d89653 0x17424f1c3c713c5 0x11f41fd4b2b8b56) (w 0x2cbe11281d8965b 0x2082598c69104ed 0x16a44f74b338b56 0x2cd62a489f70bae))))) (q (q (q (q (w 0x28ea59bc3310d21 0xf6c2044a3b8a2e 0x2cce2d48b329673 0x12e30486050095) (w 0x27e44f1839709ad 0x15342a385ab1042 0x175c43d816702f6 0xf0c26d46058612)) (q (w 0xe7e1cf83f68c13 0x13c24f1c8fb0631 0x148c0d44b3b8652 0x12a425588ba967b) (w 0x14462888592967f 0xfea5a0c0130c29 0x5e45304b438132 0x16742a488f6968b))) (q (q (w 0x2d261a488e4968f 0x166c5a5c54909fd 0x2d3e1a18358969b 0x15ba5a8c08f0195) (w 0x148c507454b8a96 0x2d561df882096a7 0x9d25abc3c31119 0x20825acc27b138e)) (q (w 0x16e25adc54d0a8e 0x27244108b5d8b46 0x14645ae4b5f845e 0x2d8619483fe96bb) (w 0x2d8e16882d31041 0x73a5b2c26d0bd5 0x147432d4b678362 0x6144ae89e296d3)))) (q (q (q (w 0x26c13a49e3832a 0x182c2fa85eb0d22 0x2db6055869096d7 0xfea5b7c27b04e6) (w 0x2bda5b8c099089a 0x128c4104af78942 0x57407c4b738956 0x2dde0bd830a96eb)) (q (w 0x5ec4104b798476 0xe5c228865a96f7 0x16ea5bec5bb0b72 0x2e062288b7f8b4a) (w 0x16ea5c1c51d0fa9 0x2d825b8c27516e2 0x19dc25a4b85889a 0x2e1e1a1840e896b))) (q (q (w 0x272612085291391 0x2e262d185210b71 0x17ac5c5c62b037d 0x446088844a971b) (w 0x2e3e03b807309b5 0xc6c18c89110441 0x6444b4422185d2 0x1d403b85709223)) (q (w 0x233612d88cc92d3 0x1cea5c8c7330f8d 0x65424e4b938b2e 0x125429b85c8893b) (w 0x2e5e0d884fa972b 0x9125ccc0b311bd 0x9d25cdc1b1036e 0x1a442f58b9d813e))))))) (q (q (q (q (q (q (w 0x83c2804b9f8376 0x1a445ce4ba18426 0x2e842fa85ef1747 0x165c182815f02de) (w 0x2e9e19785d8974b 0x1d41ad4ba98166 0x13c42b18b9b00fa 0x49c21d810c86b7)) (q (w 0x1640b7806f0246 0x49c21d865a9757 0x1340af85450246 0xcb45d5860b1736) (w 0x18c40df850106b6 0x17ac30386230c76 0x9d413686910012 0x2e840dd81b70362))) (q (q (w 0x140c4ab8b16809b 0x1d0430481bf0e72 0x57c5d282d3028e 0x1cb4398860b1736) (w 0x1cd40dd81b10d3e 0xd6e2cb8ba11752 0x1cdc2a2c41f11c9 0x1d41ac834312af)) (q (w 0x18fc318835b00fa 0x29c00485eb0d7a 0x1cb4398804d013e 0x1cd42cb81bb0d3e) (w 0x14e43e9404d9752 0x2c5e04f85ee86b7 0x8740df862d0be9 0x1cdc1a184ff0a06)))) (q (q (q (w 0x5bc35e842911ca 0xc2c181815f02d6 0x1ce42cb869f0e62 0x2ea439a804d11da) (w 0x1cbc0d8873b0692 0x1214449873e809b 0x2ea621483f9089a 0x29c19487350d7a)) (q (w 0x9ec27b80990166 0x134476873904e6 0x1f40a385f4975b 0x2ebe10884dd09b2) (w 0xc145d7844d07fd 0x1cc45d4873902e6 0x17bc39a86bd0d3e 0x2cc05380af0652))) (q (q (w 0x9ec27b826d0132 0x13434f872d04e6 0x26413d404d975a 0x12145d8c3fb175b) (w 0x2ea61948ba89767 0x13cc5dac395066d 0x179c32583e709ee 0x9cc13d826d015e)) (q (w 0x1341a6869f0e5a 0x40c0a580fe976f 0xa3c06781009773 0x2ef603a88ba9777) (w 0x2a64071807516d5 0x2efe1088173014e 0xc2c112828f03b1 0x2efc35e803d02e6))))) (q (q (q (q (w 0x1cc40b983050616 0x6ec026869f0e5a 0x2efe5db81b10dee 0x92c43b88091775) (w 0x109c399828f03b2 0x2e941814bc1807a 0x2dac0a180da974b 0x188c2fe8bab006a)) (q (w 0x9b43488ba10bd6 0x29c0b582750616 0x1ce45d28bc10d7a 0x1cb43988597177e) (w 0x6ec026834d0d3e 0x6dc38881b10dee 0x246a06dc73b176e 0xb244084bab88be))) (q (q (w 0xc2c03a8034976f 0x2edc35e816b01c6 0x1bdc5d285eb0bfa 0x9d40d881bb04da) (w 0x1a7c396873104f6 0x1cec059804d069a 0xfe2026c0db0e6a 0x2cc39a80db93fa)) (q (w 0x27f60d88a8f0132 0x27f25d2c52309e5 0x7c0ea49fd885a 0x34414682251056) (w 0x2cc475873715f6 0x24dc39f84850e6a 0x6c439989fd089a 0x24da415c04d0e56)))) (q (q (q (w 0x192c19b493788ca 0x2cc480464b8bce 0x2bc1ca864a93fb 0x9ec27984f7013e) (w 0xd3434f872d13fa 0x10ac5d849fd8362 0x27f4226845f0e6a 0x20ae41587390362)) (q (w 0x27f60d884291765 0xff2251c4a3130d 0x114c2518737083e 0xae43888aff0cb6) (w 0xca419685ef0b86 0x9b404c80af0a2a 0x13cc27b858b0b22 0x27f439c827304f6))) (q (q (w 0x1cac34f872d0e62 0x28c439a81b1009a 0x135a4c3c82b0e5e 0x2ea24fec453094a) (w 0x9cc13d84f70132 0x261c39f89370e72 0x20ac3978a310e6a 0x1bda415c6f70362)) (q (w 0x20ac35e80a7151e 0x261e22685c69057 0x9ec0db87d90e21 0x1f66026872b014e) (w 0xa4415c8257112d 0x1cd428a87d2912f 0x6dc13d80b309e6 0x1cac41588970e22)))))) (q (q (q (q (q (w 0x1f6435e4afb809a 0x163c2dc47d995f6 0x14bc5d4c27315f7 0x11b45b44bb3836e) (w 0x17bc5dfc5b908b2 0x27c057858f1126 0x2efa5e0c27b04e6 0x2efe2c788930d22)) (q (w 0x196c5bfc45916fd 0x17bc338852d0a3a 0x6ec5df8275013e 0x1cc43ec873f1782) (w 0x24c2338c69f0e5a 0x1ff23ecc465014e 0xba40ae85e10942 0x16ec2d087411286))) (q (q (w 0x1f6435e829108ca 0x13439586710e72 0x6dc4ac4bbf9056 0x95c39e87110a46) (w 0x1cac2328bbf04ca 0x19c439c882b009a 0x17b62f6810c92b3 0x104a5dfc5271281)) (q (w 0x1cdc25080d1083e 0x2f0e1e18b4f09ae 0x20ec13280ed063d 0x2f0c39e8807107e) (w 0xdc397834912ba 0xa44399801f007a 0xd24251895681db 0x192c2f7834d0cb6)))) (q (q (q (w 0x147c2c8826d015e 0x13dc139827b072a 0x1cb439881b709e6 0x1ce448d87350d3e) (w 0x20c438844a38ce2 0x246c39a80ed0946 0x20ac33887390522 0x3b639d804d0e56)) (q (w 0x6ec3fa84410bd9 0x37409284d904da 0x29c0b68ab304f6 0x1a7c39680ed0d7a) (w 0x3b65c986710e72 0x1c42092c09916c1 0x256439f81b710aa 0x1cfa026c04d0e56))) (q (q (w 0x110628a89590b82 0x13ca075c0eb0509 0x3b4226804d0882 0x3b61e184d6809b) (w 0x110622984a509b1 0x13bc55b83dd07e5 0x17b62d18ad68947 0x6c4136809b04ed)) (q (w 0x201e48285b68ce3 0x22d2415c4271059 0x121458141498292 0xd0c2ce84fe905b) (w 0x20fe37283889063 0x21563bd88dd0f45 0x1b2245ac5a1122d 0x4024abc0b3014e))))) (q (q (q (q (w 0x218c2ea49598082 0x206e20d881a956f 0x96055802501c5 0x1f7a06ac15101a9) (w 0x5ec1808299041a 0xeec1dc85dc95af 0x2e4e2cd89cc96c3 0x1f225e1c4ad0ba9)) (q (w 0xb7418c4bc585d6 0x2f263208660978f 0x2f2e3a582390e39 0xa025e6c3a1067d) (w 0x150c2b64bcf85e6 0x2f462d089f68adb 0x174a5e9c3a10b09 0x2f562cd82d10aa2))) (q (q (w 0xa0a5ebc2dd0501 0xbe41404bd981aa 0x2f7658c85dc97b7 0x23125efc1b704ed) (w 0xbcc2ef4be18676 0x2f962ae858297c7 0xa025f3c5a10ba1 0x10220abc28502ae)) (q (w 0x2fa6254887b0b1a 0x2fae19683310fa9 0x136a5f6c5ed16f9 0x5ec26e4bef878a) (w 0x255418c4bf1878a 0x247e15c891e92ab 0xaec5f9c4950b8d 0x257e4af84da97eb)))) (q (q (q (w 0x2fde4aa8b1d12b9 0x265a5fcc5151675 0x4405b4bfb88ba 0x2ffe3cb838897fb) (w 0x17aa51ac3311469 0xd52600c275015e 0x2c30a4c038786 0x301e22284ca980b)) (q (w 0xb2c604c17b0be9 0xe22605c3030616 0x1c6c1c44c0d8e66 0x195e5538656981f) (w 0x2332221c5ab0885 0x1a6c4e848cd8a76 0x2586147896093a3 0x2bf2526c0191499))) (q (q (w 0xc8c3254afd864e 0x2fde1458bf68c97 0x13fa608c28b17ad 0xec44f74c138b3e) (w 0x259e1d8896693df 0x2dca063c019018d 0xecc5ad4b738762 0x278e15b89e296b7)) (q (w 0x2fa259fc3b1167d 0xc8c5f54be98b3a 0x2ebe53a8bae97d7 0x29b2528c3b114a1) (w 0x9045af4a6d8762 0x305619187d496bf 0x1a0a302c4a90c09 0xc9c52646838762))))))))) (q (q (q (q (q (q (q (q (w 0x16261938588949b 0x294249ac28b1269 0x29143414a5194ca 0x305e23e85c08d07) (w 0x2ad260cc1130895 0xac41514c1b8a76 0x260e4c1817e983b 0x9ec1398b6d17d9)) (q (w 0x14b423085be96db 0x183c30f80cc983f 0x1a3602f868c9843 0x308e2ea821d0ba1) (w 0x16e2612c1b50d21 0x9ac14f827303e2 0xa7e17182a083e3 0x9da04ec09d13cd))) (q (q (w 0x128e0568b0b0946 0x1a42613c2b11101 0x30ae5048c29815e 0xc1413d82730476) (w 0xb44864c2d8616 0x170c1d285c4921b 0x30c6053827a985f 0xe22619c4910711)) (q (w 0x54c0344c358a7a 0x309c02a8388986f 0xac461981309873 0x168443d4c33984e) (w 0x1c1c11e87b09877 0x1c3c5e88708987b 0x2e943854c3f8e16 0x6c43854c418e1a)))) (q (q (q (w 0x6c418186f89887 0x30dc6194c458592 0x80412c814d043e 0x13ca619cc390562) (w 0x26041038515188a 0x30cc1588c39044a 0x30ce61c82b10402 0xa8261bc8770401)) (q (w 0x802619c2b11866 0x31161588c391302 0x311e386888f186d 0x2d405188ab16a1) (w 0xac461c82069157 0x28965128308840f 0x312656680a30bd5 0x311a625c2c90541))) (q (q (w 0x81c61a8515141e 0x81e1588c271872 0xe22623c4970e95 0x93c61f4c27984e) (w 0x16cc5078c40987f 0x8040d88c3e9883 0x2f443a94c3f8562 0x89418187510eae)) (q (w 0x30fc6208515040a 0x25b41038c450562 0xac461c888f186e 0x93c29d8204986f) (w 0x8146258c36840b 0xac461c8c27111e 0x309e22e85be840b 0x30de0ab89ad00d1))))) (q (q (q (q (w 0xab458e82df12a9 0xee42ee8796963b 0x120460c4c398776 0x124c576877e987f) (w 0x12342744aed889a 0x7e2622c1991883 0x2502626c2310356 0x9ac3fb4c4f8a2a)) (q (w 0x314e627871a98a3 0x208262ac16b0615 0x26e43cb4c57846e 0xeec2d385a1181a) (w 0x31661c383b90706 0x196a62dc5150b72 0x316c60d4b17962e 0x1e3c6298387154e))) (q (q (w 0x316e167830498a7 0x272a4bfc19f12fd 0x13ea4e5c3b90776 0x165461c44fb865e) (w 0x317616e831a9873 0xedc1dc80d10831 0x23245eb8c0c98bf 0x1c6c14683870706)) (q (w 0x314c1dd858104be 0x13a2630c78f076a 0x212c3cb4315862a 0x272e12f871b1396) (w 0xed41dc83150b8d 0x2a40d58900862b 0xc5422684850efe 0x272c3c98c45107e)))) (q (q (q (w 0x1b1c1c383b90706 0x160412f871b18c2 0x1e3c1da8c530776 0x7540d5871a862b) (w 0x2a6a4e5c22504be 0x1fec5c4845108c2 0x1d6c35383ab093e 0x318e10781d0893f)) (q (w 0x1e4c632c2af0b85 0x8c464849f181a 0x160412f89cb0e36 0xe1c1da83830776) (w 0x1e1c3638c530f1e 0xc563a48c61062a 0x1a442c980950c91 0x28d45f685ed0b72))) (q (q (w 0x165c3ad86a70756 0x1a4413a449f88a2 0x1d6c35383ab17da 0x1c0413285809397) (w 0xed41dd8749062a 0x24f218acc530f1e 0x5ec3094c61865e 0x31a6164830298cf)) (q (w 0xeec2c085e3044a 0x314c3c783b50772 0xc2c0ae84e898d7 0x31b61da83b9044a) (w 0x1a42637cc590b75 0x9cc13d84f70026 0x1a9c1d58bed0362 0x272a638c7870eb6)))))) (q (q (q (q (q (w 0x1e2c3b68a35093e 0x31bc63887010a0e 0x127e62c878f0f0e 0x19724e5c51d0cb9) (w 0x1a9c1d5851d162e 0x31c61f383970eb6 0x249c167897b1819 0x31c45bf8435107e)) (q (w 0x133462983870706 0x1e5c0d4844d18da 0x11545c14c7198d6 0xeac638877f0146) (w 0x6a41cb875b0d4e 0x2da25c1cc6b0f2e 0x20fa5b4c75b0756 0x1a445b48b7f12f6))) (q (q (w 0x2e0c3f48275181a 0x1d6c35383870706 0xe5c2268c6d18a6 0x2da663587970352) (w 0xee45c1c41b0821 0x3413d4c71876e 0x1b1c639c0ab01c6 0x1a3263ac15d0326)) (q (w 0xd0c012855302ea 0x109c20486c70eda 0x1e0c63a84e50852 0x17443bf82d318e2) (w 0x115441f89271846 0xdfc21b8b7f086a 0xe1c1da83b90706 0x30e422686a70756)))) (q (q (q (w 0x2bc4e54c718b42 0x31c40dd827b016a 0x1e5c0d4839716d2 0x127c2668c3918d6) (w 0xc543ad83ab18de 0x9e01381d4893f 0x127e24f8bb30e35 0x272e504823716ed)) (q (w 0x1a4432d84a50baa 0x147c4dc80130f2e 0x13cc60684f70a62 0x9cc13d87dd0b1e) (w 0xee41c183bb036e 0x1d6c35383ab070e 0x17fc2fa4b698f0e 0x2da438d4b778066))) (q (q (w 0x2b5a5b4c3151872 0x4418183050122 0x1fa416785ad0536 0xeac1358a430fba) (w 0x2082635c75b0d4e 0x314c2e14c6f80fa 0x1e5c6358c0d0566 0xe0c61c878716c2)) (q (w 0xc545b48793070e 0xad42e34b69893e 0x31b42c04c6b891a 0xed462983bb0f1e) (w 0x31b4226891a98db 0x1f4c3bf8c6b107e 0x2d843cb8a2f181a 0x160411283870706))))) (q (q (q (q (w 0xed462983bb0f1e 0xc5424f879316d2 0x127e6258302862b 0x15ea517c1bd03a5) (w 0x314c3c783b50776 0xee44d04315862a 0x173c27f478f876e 0x271e4e388c296d3)) (q (w 0xa82629c0c1081d 0xaf42e44c6d856a 0x1454291879318e3 0x16345164c75862a) (w 0xee41dd85e498ef 0x31ee557831498f3 0x9ec3fd816f1855 0x20fc38d81ab0616))) (q (q (w 0x1a9c1d582b50566 0x303418a823d0eb6 0x30ae1c38383059e 0xa82614cc2904f5) (w 0x1e5c1678c0d1856 0xe0c63d82c918f2 0x228a606c793070e 0x64418b4c2b8952)) (q (w 0xabc1504c7b851a 0x1e4c63fc2dd18fb 0x13ca640cc0d0e92 0x17d2641c1b118ea) (w 0x263c05689c513da 0x124c576877f07be 0x1e1c5218c83089a 0x232441f871b188a)))) (q (q (q (w 0xed41dc8383143a 0x1d6c35383ab070e 0x290460687490f26 0xc5464087330b2a) (w 0x254a4f6cb610f2e 0x13a43bf8783089a 0x25fc0cf84290846 0x30343a483b50772)) (q (w 0xf1c0b884da92ff 0x2904521860b0952 0x1dfc2a285eb0f06 0xeac059809f015e) (w 0xc543ad86a7076e 0x25fc3c387e90b2a 0x2d843cb8c810e66 0x1024bfc9ed0d8e))) (q (q (w 0x3443c780f9084a 0x1654534406580ca 0x17240fe81348f1f 0xc5c3c7877f0926) (w 0x1943c18a010592 0x296446480990e36 0x31140c8878704d6 0x1b1c146897f107e)) (q (w 0x2d843cb85ad13da 0xe1c1da83b90706 0x30343a487930386 0x1c6a032cc810e66) (w 0x1ccc03282b91192 0x30343a487931902 0x7f616e82a080cb 0x16fa1c3c5e50f2d))))))) (q (q (q (q (q (q (w 0x2c5a3c7c52908da 0x22dc18a497f96fe 0x19603289ed98b2 0x1022534c5290b7d) (w 0x10ec5af4aed8686 0xa6c18181370b76 0x1960328700962f 0x2f2380cc5f0d8d)) (q (w 0x2ac2fb4b6184ae 0xa2c1404c0d8136 0x222a62cc065188b 0x22b43c5488b8322) (w 0x27fc3c54c5f8f0e 0x316416482dd0e66 0xf1c545478b862a 0x1e2c17487969517))) (q (q (w 0x59c3ef478b98b2 0x9043ad86a70756 0xa6a62cc315045e 0x31043c34c818b5a) (w 0xc0c182815d18b2 0x27b43c983b50772 0x31e43cb4c418dca 0xb2463cc2cf18b3)) (q (w 0x4405980a31882 0x1e2c3a487dd0fd2 0x320e0bd8ac29883 0x1dfc6208c4b0e65) (w 0x17d45248796990b 0x90411789b90bde 0xc142c7826d002a 0xeec13a827b0606)))) (q (q (q (w 0x1d6c35383ab0772 0x321e3c58749062a 0xf6c620873307e6 0xdc42168c5e9913) (w 0x1e5c197876d007a 0xed41dc83bb1372 0x1ccc0328315076e 0xca405686c71882)) (q (w 0x145427843b79912 0xc0c11287ca98bf 0x32141db87c30e36 0x1dfc3c58749062a) (w 0x174c2b184f0876f 0xc0c13a8c870b1e 0x26e43cb878b0e92 0x1e5e18a83bb0772))) (q (q (w 0x1ccc3cb80ad0e01 0xedc3c1877f1882 0x1dfc62087331896 0x9b40da87de876f) (w 0xc2c13a827b02de 0x1c6c37282390166 0xb4c39982b3056a 0x1a9c1d582cf05a2)) (q (w 0x27b43c983150eb6 0x1b92353c2c918b2 0xacc15e873312fa 0xedc35387c30e36) (w 0xc544f687930efe 0x22621dbc78b0e92 0x1b1c3c38429090a 0xc140ae816b02e6))))) (q (q (q (q (w 0xcea353c9ed0f26 0xe0c08183f9007a 0xcec1ff470180ca 0x2e4380842b0eff) (w 0x124c0328383051e 0x27b43c986a70dca 0x1d24182815d076e 0x13a43c340658f16)) (q (w 0x57403286c702f2 0x124c1da83b9060a 0x1e2c3a486a70dca 0x1961db89ed0f26) (w 0x1e4a1dac3431805 0xaf41db89ed103a 0x31a353c9ed0f26 0x3740128241045e))) (q (q (w 0x1b1c053816b18aa 0xeac20d84290f06 0xe1a1d5c3150eb6 0xf0c30485690b9e) (w 0xeac1c3c78702e6 0xb241db83b90776 0x1e2c3a4831500ca 0xee41dd83868757)) (q (w 0xc543b680650592 0xeac416878b0e92 0x27b43c983b70706 0x250438d43878eda) (w 0xe1e1c386e50d4e 0x27b43c9849318e9 0xeae18a85270e36 0xb243c58c790e91)))) (q (q (q (w 0x5cc47443b980ca 0x172422684850f0e 0x1c6c1d586e50566 0xc541c385150a4e) (w 0x1d244f68793076e 0x1db41dc87330f16 0xeae21586c6870f 0x14fc1ddc2b30b89)) (q (w 0x27b43c9855f0706 0x5e447c4383862a 0xee41c187328d4f 0x5ac1d588988707) (w 0x8e4185815d02e6 0xad415986e50e36 0x1e4c18a83830b92 0x1ccc3c5874913da))) (q (q (w 0xe0e1db83870772 0x1c6c1c3c2b30541 0x1e1c0b9830b0472 0xe0c24984850dca) (w 0x19416483b90e66 0x1d244f68793076e 0x1722032c3150f16 0xad42e143158566)) (q (w 0xeae0df85008707 0x234a032cc3900c9 0x123c41f43b7865e 0x2ad21dcc49308fa) (w 0x1e84378849108fe 0x13641c784da8d8f 0x1c06060885c8dcb 0x207238dc09b0bed)))))) (q (q (q (q (q (w 0x2b44714733856a 0x1d6e19483f88e93 0x12045ff44f989f2 0x1e0e23c883e8edb) (w 0x4ac09a84470235 0x4ae03282048237 0xb7a034c06500d1 0x1944c6420580ca)) (q (w 0x1e1e03287f285bf 0x22ba3c5c0651011 0x194127479380ca 0x1e5e0328802849f) (w 0x21fa3e5c06510bd 0x1944a847f380ca 0x536032814c9007 0x24fa404c06512b9))) (q (q (w 0x1941c4482d80ca 0x217e03289808713 0x21da43fc06512c1 0x19447d487780ca) (w 0x22be0328a1a9133 0x220a471c0651349 0x194129488380ca 0x1276032849c84a7)) (q (w 0x2fda47dc06513c5 0x1944aa493f80ca 0x526032814892a3 0x81a4aac0651865) (w 0x1943f3420780ca 0x25760328c348fcf 0x30da41cc0651071 0x19458e496180ca)))) (q (q (q (w 0x19603287c69303 0x12da3e3cbaf0609 0x6c437a498d8cfe 0xaf440e49a5836e) (w 0x278e24783889373 0x13ca4f6c5c1182e 0x11f41cf4a1b934a 0x2fde2478a16963b)) (q (w 0x1c4a601c21116d5 0x50c0704c338256 0x30de2408a3c986b 0x30bc2e284811559) (w 0x1c74620c2bd1873 0x1bca63ac6e718b3 0x1b9a63cc7b5091a 0x2102642c79b091a))) (q (q (w 0x161c45b42218442 0x32262ac8068990f 0x200c2f085df098a 0x32362c582749917) (w 0x323e2cb85990f4d 0x323424980a70dd9 0x324e06080e09923 0x323264ac5ef17d9)) (q (w 0x2e0a64bc79d015a 0x4a405d4b83897a 0x121440d85c509ce 0x1fb2094c4bd0836) (w 0x206e2cb87090b16 0x2ffa64ccaf50e45 0x32762478c9b88fa 0xa8a64fc4810b89))))) (q (q (q (q (w 0x161c64a4ca1856a 0x328e19488c4992b 0x1b1e1f383b90d8d 0x13c2652c2f30511) (w 0x2012653c4db0ace 0x33421a80e111d2 0x183c33d861f096e 0x16641208ca7028e)) (q (w 0x8440bc8a7514fa 0x1bb2653c329060a 0x9d404c80a710d2 0x32a62cb858b083a) (w 0x26c2268ca707fd 0x23a418580990156 0x5e46548775191a 0x323c3dc87af0f6e))) (q (q (w 0x165c40d81c30b2a 0x32462cb8c90994f 0x170429c87f70e45 0x162c65387b91922) (w 0x32462cb87510b2e 0xd7e1fd835f07fd 0xd5a653c8b70f61 0x26c64a4ca9803e)) (q (w 0x1d8c3578c8d0156 0x165c3d785970f12 0x150c5f14c8d9922 0x233c49a881a9923) (w 0xaec49f4c8d991a 0x165c6468c96992b 0x1ee464387b6991b 0x323c2cb80d70252)))) (q (q (q (w 0x2522094cc8d119e 0xf4c12984e308ee 0xd2406981290a0e 0x206c20d8411082a) (w 0x32344678c8f097a 0x4a44cd879c8253 0x1782094c58b0b2e 0x14f45f9458b8982)) (q (w 0x249649282de919f 0x1aec5f9c12b0d79 0x14345734c878d6e 0x3236485830295cf) (w 0x1a2593c23d164d 0x59c56b4c978072 0x32ae401881095af 0x2492656c4810711))) (q (q (w 0x63c3fc49258562 0x1e2c4a747f984c2 0x104c17c88030692 0x104e25e842310fa) (w 0x104a4a7c23b1815 0x30dc36b441381a2 0x32be15985c2986f 0x1a2658c0910c29)) (q (w 0x1dac3ef4cb3831e 0x1a23efc6a50eb2 0x34442e4cb5806e 0x66c0c48068996f) (w 0x32ee26280689973 0xcae4e2832b0cb5 0x251a65ec18f01f5 0x113426c4947889a)))))))) (q (q (q (q (q (q (q (w 0x33066418820997f 0x2c9c5ae816715c1 0x2c9e5308aaf1906 0x1bc2661c28d0441) (w 0x2b5a662c727056e 0x6dc3904cc78122 0x32ee65d85e09993 0x332e1ab88a10061)) (q (w 0x231a666c7ed0e11 0x1b3c40d8ccf851e 0x4a62cb8c8f0252 0x2b5a40dc065025d) (w 0x1a441394ad78146 0xb4c0bd85f5191f 0x8c457183030616 0x18f42e84cd18356))) (q (q (w 0x12a440c4cd39846 0x335638287030dae 0x182a66bc16709b1 0x13440d78cd99892) (w 0x33443884cdb82f6 0x3376396869f0e62 0x5ec34e84d119b1 0x290c3f48a470baa)) (q (w 0x16b41678c5b13be 0x336656f8ae319ba 0x1f7414c81ef0605 0x1bd413585ad059e) (w 0x1d020f7ccd90dee 0x1c3c66cc7291192 0x7be15e82b503de 0x2b5a646c2311919)))) (q (q (q (w 0x1f743f48303035e 0x9ac2d682cf18b6 0x127e118849e95af 0x331a66fc81d0e05) (w 0x1fa414d8303035e 0x16b41678c5b0fba 0x1d74354873504d6 0x28143884ce18efa)) (q (w 0x9c66e4ce38e3e 0x232411881ab0e5e 0x3376670841f19c6 0x405b4cd999b2) (w 0x3386670870299cb 0x339e3d58a050e7d 0xb3c62d84d1124d 0x1b8c56b86da99d3))) (q (q (w 0x1bcc36b86df0d32 0x281436d4ceb9756 0x3446464ced8dd2 0x2eac21786d70db2) (w 0x30a41394cef87ce 0x33c631b86f09853 0x2c9c31e4cf39756 0x2c9e22884610a1a)) (q (w 0x1aaa67ac26d0195 0x33de00c801d1276 0x33e61928be90ebd 0x9d267dc4a91671) (w 0x33f65a880cb012e 0x33f2588c2d31621 0x33ec55183470ca6 0x330431e46538952))))) (q (q (q (q (w 0x330622884610a1a 0x2c445d586530dd1 0x1b94227866a8ca7 0x1e44c14cff89b2) (w 0x9b45ce4d018606 0x340e4e28c28973b 0x34160af816f0be9 0xc14683c23b1411)) (q (w 0x340c684cd050616 0x1852685c6eb173a 0xf8c13a8273035e 0x16ac2394d0d8b22) (w 0x18443078c230b42 0x343e67e861b0c3e 0x3004205861b16a1 0x2e742c7858d04ea))) (q (q (w 0x5c60b88bee9803 0x340c6008c230be9 0x446584d11973a 0x205e40b8aa29963) (w 0x338a689c45f12a5 0x1b6268acce71096 0xc0c182823102e6 0x1eac61587a09a2f)) (q (w 0x34662548aa29857 0x33760f782bd19b9 0x1b9a68dc8a50831 0x33ac39a4d1d99d6) (w 0x33ae68e8a87059e 0x44c09a80510711 0xbbc034881b00ca 0x347614482b5111e)))) (q (q (q (w 0x106620c88a51035 0x10941a48d1d19ba 0xa9a40dc0f501e2 0x33bc3734cdd9a36) (w 0x1c7268dc425083e 0x346c0b988f519de 0x206c6758cdd0566 0x206e2128349083e)) (q (w 0x2eac36b81ef0831 0xd2420f881b0e06 0xa1407a80f1084a 0x5ec30e8a0881eb) (w 0x23ac55184d916a2 0x7be1d682d30952 0x18121d6c49f0e39 0x277c38f4419847a))) (q (q (w 0x136c11d8a06893f 0x183a302c3090dca 0x175c182855102f6 0x8dc185481b9622) (w 0x18744e5881a940f 0x206e5888cfd0c3e 0x2d421d6c2b50759 0x2ccc3078a710c3e)) (q (w 0x59c0bd8ae319bb 0xebc55184190c0a 0x12a41ed85a90b56 0x33e424f887b17d2) (w 0x102a677c3ad19ee 0x12a41ed8d1b9036 0x1a6c38187050dea 0xb2467787090dfe)))))) (q (q (q (q (q (w 0xd3406b812b0512 0x2a8a68ec0f5085e 0x1cdc34f87351036 0x2a1439d873112e2) (w 0x17545ea8cda9a3f 0x1f745218c5b0fd2 0x1e643d387370b5a 0x337266dc6ab0f02)) (q (w 0x1814690c16702f6 0x16ac2a485511546 0x1a7c39a858d0b52 0x21ec2eb873b0e62) (w 0x33e466d84a9140a 0xd3406b890b1a47 0x28143824d25885e 0x34746928d278dee))) (q (q (w 0xd0c31e4d1d81ea 0xc2437286050456 0x1ccc66c4605875e 0x103a31ec42b07ce) (w 0x1bd41a184a91036 0x1bfc34d86fd0e0a 0x10ac4dc863d0e12 0x347607a80d71a3a)) (q (w 0x34963748bab0f31 0x2eac376881b0db1 0x33dc67d8aa3075e 0x23d2694cd250952) (w 0x1b9c38e8d2b82e6 0x34843024d299a52 0x175c2d485ab0aa2 0xf6c25488ad10f6)))) (q (q (q (w 0x312c690c3af064a 0x194c2548aa30566 0x34946758cf719f6 0x8ec68846539a52) (w 0x1d740b9830b1622 0x194c373877d0d52 0x10bc1a68d250952 0x1ba4695871e9a5b)) (q (w 0x34be0b88d109a57 0x1c5436c87170e32 0x1b7c6024d318952 0x23b413d81d504da) (w 0x34c411881ab0ff6 0x6400e840e9a63 0x34ac2548d311a67 0x341a698cd1705a6))) (q (q (w 0x2e7447683051a06 0x1e043af86e902e6 0xd0c3704d358d56 0x5cc69cc6ed1a6f) (w 0x16ac1d784190c0a 0x21ec5f485d70b52 0x102220cc4a919f2 0x1b8467cc3431a1a)) (q (w 0x34cc06b86ed0dbe 0x32c2074d3b8952 0x2824688861d064a 0x2e744768a750476) (w 0xb4c06b8d3b02e6 0x34d42548d330832 0x34b469dc3e70856 0x34b668e80f501ae))))) (q (q (q (q (w 0x1f14372854f15c1 0x5c44188b11060a 0x5cc254842b0dfa 0x1a6c36b870519aa) (w 0x34b438486ff0df6 0x7ba07ac0f51a3a 0x1a7c39a82bd163e 0x348c1678ce30e6e)) (q (w 0x2b862178d1f069a 0xf9c21589b919b1 0x1dea570c0d715c2 0x107c21287a31462) (w 0x22ea58fc0f50e1e 0x73c0b3817b037a 0x23244ef81ab11ea 0x6f45bb4cd98462))) (q (q (w 0x24545b384f7001e 0x8f453b81670362 0x35c03587f90f7e 0x1fe61a687950d6a) (w 0x28c4e281671811 0x1fa43ee8a5b060a 0x1da43fc82df0e82 0x1ad43ca8cd90e52)) (q (w 0x4d424a8bfe8ff3 0x63c027811301e2 0xaf416f8ca104fe 0x27144a785f481e3) (w 0x1f7416682cb0146 0xb2407887410fd2 0x26e421787a30ff2 0x1eec66c87290ed2)))) (q (q (q (w 0x2c7c35a87950e1e 0x50c5c340f181ea 0x17d43d6877b0956 0x8ec115841f0856) (w 0x340c18583050f46 0x1bcc0b98bab173a 0x1e5438787bb01e2 0x3c607a86b50ed2)) (q (w 0xc0a07acc8d0e0d 0x4dc4c182cf00f2 0x16b41358c5b14b6 0x4ac07a87208ff3) (w 0x253e039898281eb 0x23d457182d303aa 0x2c7e11889df0356 0x4743fc80f50e71))) (q (q (w 0x1c1c356878501ae 0x2b8c68440f58f6a 0x1bac5bbcb9d1a06 0x1ab438380f51813) (w 0x3c43da87850ec2 0xad46258cee81e3 0x3d468f8ce281eb 0x35c31e842f069a)) (q (w 0x25c455187348c7b 0x4ac69182cf0e6e 0x338e06b842f069a 0x3c4068873315c1) (w 0x344060863d19c6 0x2a8c66f463d81e2 0x1c1469384a9056a 0x3c406880c10c7a))))))) (q (q (q (q (q (q (w 0x4ac3f787408c7b 0x1eec66c8ae18e52 0x18f435a87950e1e 0xf9c2158d308c7b) (w 0x344266fc0d71a52 0xc941d786e71622 0x3494254840f1546 0x221c699806900d6)) (q (w 0x349467584a90566 0x33c06080d71a76 0x3c4068863d19be 0x10ac5c386fc99bf) (w 0x1c243828cd50952 0x3c406880c119be 0x12ac2074cdf8c7a 0x1dec68183430bea))) (q (q (w 0x1e8c11d822b0856 0x1bcc5d58b9d11da 0x1e5438787bb0f5a 0x18f466f86b50ed2) (w 0x3c607880d10182 0x2c7c39c812b0e41 0x1e1406b811d0ff2 0x302431ec7070d5a)) (q (w 0x1e143b086ad0e0e 0x3c607887b50ff3 0x10943a58a310e89 0x5f2604c6f9083e) (w 0x2d4403d861d0c4e 0x23ac26c84d70fea 0xcd41f68b3082fb 0x6ac57f84f70cb6)))) (q (q (q (w 0x116c35087430e8e 0x26ea313c74f089e 0x4ac39589bb8b5a 0x2a8c0be86270e26) (w 0x12a408e86f907b6 0xd520bec74f0eae 0x21ec194814316aa 0x153c2a8858d07fe)) (q (w 0x103c4948409121a 0x124c3a283431062 0x5f43a5842b0172 0x35c604874d0952) (w 0x1d4435087430e8e 0x3c43a787570df2 0x1d2c46e874496ab 0x1b743a7841f084a))) (q (q (w 0x183c30f80ca9813 0x16341f1887b0286 0x5c420784090aa2 0x10ac3a283431062) (w 0x1d342548d130e96 0x1d445aa86dd1812 0x1d1c35087570e9e 0x1de2078c0d701e2)) (q (w 0x18dc2128b559462 0xcac1394c0981e2 0x168c2d2893d0146 0x143c22e89310b1e) (w 0x1da43ca87c10ef6 0x10940788c090d6a 0x2e245bd88f48657 0x2dec095871c96f7))))) (q (q (q (q (w 0x2b8c588846108a2 0x1aa43ae893319c2 0xcac3d187a10efa 0x1c9a195c0f1083e) (w 0x12a440d8c098256 0x1eac3c88ce71856 0xf9c06b86370f72 0xe545784cdf99ee)) (q (w 0x25942df80a304e6 0x24c42c785a30b4a 0x1f043d6850f08ba 0x33dc66f87690f2a) (w 0x19ac30d8cfc8a1f 0x1144205854f15e3 0x34345888af308c2 0x1d742d089330952))) (q (q (w 0x1e743d087990efa 0x12a46868d1a99bf 0x338e3d587670e4e 0x1c5c677c4a919f1) (w 0x11442308b7b0e3e 0x12a42044cf99266 0x342619283270ebe 0x2b8c6848cf919c5)) (q (w 0x9c6684ce39622 0x1dd439182310356 0x1de2013cd0919c6 0x334668487ab19de) (w 0x6c411d8b8f03a9 0x338e5f3854f1042 0x1144671895512e1 0x2b8c588846119d2)))) (q (q (q (w 0x47406b8cd11266 0x2c9c5f34cd19a12 0x12a40d4893315c6 0x33443ba87a70f72) (w 0x337c2158d09004e 0x9e06b811d0a1e 0x1e043b5c8310ed5 0x10ac01383b30f12)) (q (w 0x143c08e80d719be 0x34ca013c0f10656 0xcac01386ab0952 0xc0c10e8504804f) (w 0x187c307822b037a 0x103448684ab19fa 0x10ac3bd83430812 0x1eec3d687a31a1a))) (q (q (w 0x9c35a87690f2a 0x47406b832b0a1e 0x187467e402781e2 0x103c282cb7d0657) (w 0x12a457983430a9e 0x107c21587050dfa 0x2c442d086370e06 0x1c2437f86fb0e1a)) (q (w 0x3c406b80270e1e 0x1b9c45a87a0804f 0x1bc469787788a1f 0x338c37648318952) (w 0x22d4499846108a2 0x34cc5718b111062 0x1dac3c448318952 0x35c69a88310766)))))) (q (q (q (q (q (w 0x143c215841f1a12 0x22d4386476b99e6 0x1f1a3b5c76b0dae 0x11944768b9d1a06) (w 0x1c3c3e086f302e6 0x9c3b586b50ed2 0x8ec4c1402781e2 0x1ed23b5c303060a)) (q (w 0x16845ea8d0b0c7a 0x1d8435687070f66 0x9c3da87af0f0a 0x1ec4c2402781e2) (w 0x308c26c84d71492 0x1d3467787448c7b 0x18dc3a5841f0856 0x1d3c3a88755116a))) (q (q (w 0x1d0c35087570df2 0x9e06b80f1004e 0x1db2078c12b0e45 0x1ee2418c5c5185e) (w 0x13441824b278c6e 0x33be1a18cfa99a3 0x1cec51cc5ad1471 0xf9c667842e99f3)) (q (w 0x346e5d586ec9a17 0x9a68ec5cd0a01 0x21140134d0b9a16 0x348e12981e09a3f) (w 0x34b601e8d298a0e 0x175c2d485ab16c5 0x1ea42a48a2d14e6 0x33dc55187811a5a)))) (q (q (q (w 0x1cda697c06b1a12 0x1a455189ad1472 0x289251cc28f1a5e 0x20542a4828f165e) (w 0xf41478d2d0f52 0x1e9a512ca390952 0x3045128a399a32 0x342c68f80cf084a)) (q (w 0x60c6594d0b804e 0x34be31b87aa9967 0x34c601b818f01f1 0x7ec69dc83d00d1) (w 0x7ec01b8d3a9a7b 0x22c407c4d3b851e 0xa3c431828f1a76 0x17442a786609a77))) (q (q (w 0x1ba459986130882 0x34fe3728a750d56 0xa3c05c8d311a79 0x350643183049a7b) (w 0x331c1814d4382e6 0xb3c2d6829b18b6 0x2082663c01104d6 0xb4403e8b33112a)) (q (w 0x16b42058736912b 0x2e1c39b4d458b1a 0x35142ea82cf0e5e 0x331c1394d4599f2) (w 0x1d7c663c26b04ea 0x25c41d884a90d56 0xb4469f4d479a8a 0x5cc0b88b11060a))))) (q (q (q (q (w 0x31ba69fc7710dd2 0x153c18584db0dca 0x17445ea817305a6 0xf841d78d390baa) (w 0x34cc205840f0b1a 0x17ba637cd091a7e 0x16445048275015e 0x2e74205830502e2)) (q (w 0x1dd43d386ed02e6 0x31bc35787630f12 0x1ba459788ec98df 0x351c3998c6f0952) (w 0x34a43cf4d49885e 0x12a4205858d145a 0x352421587990f3a 0x30406880cf01de))) (q (q (w 0x342c013828f1a3e 0x352e17880689a93 0x1144523854f0bf1 0x16845f38cfd072e) (w 0x339c58881a91266 0x17e66a28cf91a12 0x153c1a18b7d0ef1 0x16445798a470812)) (q (w 0x34ec04c82750b1e 0x2c4469f8cfd0c3a 0x1bb269dc0d71a12 0x31bc69d87b9116a) (w 0x17e606b85f91a7a 0x141c0bd8a2b0af5 0x153c3cf85151042 0x2f5458881a90a86)))) (q (q (q (w 0x11842288be7145a 0x1e8425485a11266 0x1e743be86a90eba 0x15ee212842b0f32) (w 0x153c410817b17dd 0x2f54588846108a2 0x1dc42d0893317ce 0x2fbe3c087ab0d56)) (q (w 0x9cc13a861717f9 0x17443bc854f16fa 0x16341f183af0686 0x2fbc205840f0b22) (w 0x308c6604bef9a12 0x24cc5f381a91622 0x1abc3c487b90b42 0x31bc08e8d0917de))) (q (q (w 0x2ff65db830497df 0x12a43d5893309a2 0x347c06080d117de 0x9c06b8d490af6) (w 0x153c579457b9a16 0x342e0c180689983 0x116c67f866509b5 0x16a466e87f50272)) (q (w 0x141c41e8d228ccb 0x2804456872b0ea6 0x2806431803d051e 0x2ade204858d156d) (w 0x1d1267fcaa30e99 0x33fc3a5842b170e 0x347c06080d10e9a 0x1d325c3c57b0ea2)))))))))) (q (w 0x15ec5c384a9118e 0x1fa22bdc027051e 0x9ac3ee829b1962 0x34f439c85ad059e) (w 0x1ab43b080d7023a 0xb8787ce 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1823994134176776196),(18,40134322102277),(19,76775054664260658004172918),(24,9740061028098951421956),(25,9740205143287027277828),(26,9740205152083120300036),(34,8117414157133615890445),(37,1582216129874555527191914881269764),(38,12482723869),(47,14942214005766452543494),(50,16980353181),(52,11678236816),(78,50583239335955),(82,184665178854596613),(94,6494033124650616791104),(95,10470203477),(97,382823562593116179),(99,215425143324316050159313223684),(101,1252017190694215698),(102,1252047977422446610),(106,117658147291287),(109,990910679572709412),(117,119309360898197),(118,508960090515800137),(120,102814874124332),(122,23112381108621666513092403552823755795032002863128),(133,222849155454322850919979466756),(136,999920078253449373),(138,986394433884217503),(141,56826376431345803499569292),(146,120960573808661),(148,119),(149,12550774941),(155,549474892626935839),(164,97318457319579),(166,12819243169),(171,1507487),(180,184663529318678545),(184,436900845800628241),(190,42207532601342052701689790070079881240),(192,1947304459941199242945950717706246),(210,1008911880453062808),(212,8523849836),(223,161631296618535),(224,10847144908894574551048),(242,12961311744027297408760744597151334404),(244,66498742336053757865033769),(245,90067113599800497725014028),(247,2576106207839887475061634506096646),(248,563017027590397978),(253,102816686661782),(254,12953551035),(258,106115691405456),(259,102815948316796),(272,140200686092472),(281,202684525636100104),(289,1582186420220897410657437207363590),(295,132503030833310),(297,132503030800542),(311,549504031429976083),(316,3959717908),(323,104465953972377),(335,140200686092475),(367,102815948316816),(394,1139540462862295213),(405,218255071576087),(411,11953868503918762827780),(414,71334740879533037481164940),(418,179226167279687),(419,179227241021511),(420,1638599),(421,1753287),(429,1139543211977121965),(431,990909029500379284),(434,999917328266346633),(442,8560262144282467025032),(448,14942340130748496445506),(449,139104060137629),(451,139100973129901),(452,1786060),(460,5435955659215982118030952747892740),(462,139104395690157),(463,1139531666501050568),(467,995408230208635053),(468,72846488485888830138253452),(469,10847217000577298186280),(470,626461739846698983465796771881),(474,4169428084752130842692),(475,46734747705369),(476,139103053717532),(477,139102986395821),(484,12396716465226405969936),(498,14942268070955837972498),(500,46733807747091),(501,46734814511125),(521,140202833797273),(524,35560905755442909165133237763103334406),(544,572010485097168925),(545,572010485097603098),(587,121504424173632),(589,2498849),(590,106114550341789),(591,7895981129966958395433),(593,279807395243378250361010855942),(601,12913153249393756520478),(602,14462814860124271362078),(603,12913288357382577635358),(611,1008928926708973726),(612,1144037465621479582),(613,1144036915530088606),(636,8117540287059636092964),(637,59379332751396),(642,2535603289866157675235511411867671),(647,9298113862041047146580),(648,531485786106380338),(674,118211795796121),(677,508963388110798895),(681,13503521126143666995246),(682,13503584177088541573166),(683,14462814868371346866222),(685,16108085422),(686,17047609518),(694,1076422440596930608),(701,628941247809623302122102505569),(708,31132976175407585912995844),(709,140202431144126),(734,68726725247027),(747,69826371108926),(748,5704810516),(755,1751936540138848260),(756,14352044320389790793794),(757,1769950938648330244),(758,1024107),(759,1787965337157812228),(760,1805979735667294212),(761,14794766178158820032578),(762,14610172612439680614406),(763,1842008532686258180),(764,2810185212115695127322320826820344198638321729),(767,3252489),(768,3318025),(769,3350793),(770,10231749296970681247706307921892605183819195424800),(772,508960090515644448),(773,14462598659850004201478),(774,14647120165776485146642),(775,14794640053176776130566),(776,3219805),(777,15089787958356128956422),(778,207993874909093293629307404292),(779,3252501),(780,3350805),(782,3252503),(784,8006792235634129403924),(787,67706929867025037136338985),(788,72846082666534654119772313),(790,3252519),(791,3285287),(793,3350823),(794,3219755),(795,69827377766485),(798,172883715516336981418125870601418957848582),(800,3350833),(803,3350847),(804,2535571103424878000931331295461380),(805,25390246441303524050518020),(806,3252549),(809,190088477312717881215824814706683157988441122245255192),(811,1139541012483276844),(812,68010268698602296885641361),(813,14610298737421724516418),(814,2150173130585465956269840052797468),(815,3219821),(816,15053020595190753755202),(818,778599784518577266406960920775345419311849799954206949382),(821,14499618272979467206722),(822,92369446019100),(824,2751668243),(830,1080956277935153192),(833,172883715516359265245638043606884773052420),(837,128105856704649),(838,13540261456164526620678),(840,1787965339372404740),(841,120409476784285),(842,72845197015620544632070284),(851,508960088569258009),(867,121510330073116),(882,53332622811168),(896,106115422945303),(909,15089733903615124357124),(921,139102516633757),(932,436895897461399574),(941,990910679572709445),(949,15952318138319020459727333958613139462),(950,9372085521659903320190),(959,990909029701714068),(961,9335065932722917834780),(963,123708011561121),(965,123706736386201),(967,68727060668445),(969,132504104607902),(971,9408924951217490362525),(993,62126769553453),(994,436899197472735261),(995,119687235224565491083509766),(996,140203907334319),(997,140200686117008),(998,8707705472689861009553),(999,11252865191024542220294),(1000,8389492795),(1001,139104060448981),(1002,262470492037476332790507159556),(1003,2150158272886700103058918511525892),(1004,68725986533401),(1005,1139527816331083834),(1006,483364),(1007,60448947519060149652291588),(1008,8560118009301034016913),(1009,828759099802067089),(1010,8892344075504718184593),(1011,15101305045),(1012,483348),(1013,53330676531225),(1014,409641),(1015,483369),(1016,108311895253074),(1017,140200551866512),(1018,53332488216599),(1019,409645),(1020,8264898033880440504385),(1021,3355811881),(1022,563003286043754525),(1023,19608344257925553685004196707114811398),(1024,8707709976289488380049),(1025,17114325136),(1026,193140408490553001469529890820),(1027,563009333223923732),(1028,12953575568),(1029,68727664713757),(1030,17114579137),(1031,72846599242925462586622112),(1032,12752068761),(1033,1139540462392541341),(1034,1507391),(1035,101161378701397),(1036,436900846606229533),(1037,21103583761463495860511154979960184838),(1038,139102516641949),(1039,118761551200325),(1040,2150158270771006118235229424582662),(1041,122610177507483),(1042,8892402627796627103913),(1043,8892235973168326844569),(1044,6198831172425498492968),(1045,8892344074404737130656),(1046,869297544030847129),(1047,72846340934460285912662152),(1048,1144053406190772350),(1049,797230050293841964),(1050,436895897662758932),(1051,47834460618772),(1052,106114751733918),(1053,106114617516182),(1054,102816686530710),(1055,119860458913820),(1056,17114710209),(1057,828758550314819720),(1058,11342651542),(1059,8389361723),(1060,8389607469),(1061,8523849773),(1062,1139529467276009625),(1063,69827377668125),(1064,8892375579808234807432),(1065,9335137996364538290345),(1066,9371900862525074055197),(1067,139104395731117),(1068,68009493773189175684808840),(1069,140200283406486),(1070,106115422945430),(1071,869297544299389085),(1072,8892235968219987648648),(1073,12349259839),(1074,8892344074403931488409),(1075,9335137992515777699993),(1076,1139529467276009620),(1077,139102986444957),(1078,139102516682909),(1079,8302025737800751775897),(1080,139103321948317),(1081,140200350539951),(1082,139102986395805),(1083,97318390276254),(1084,103366643687583),(1085,572024229395619902),(1086,140202833797310),(1087,102815948415129),(1088,120409141239965),(1089,64986884103286065670234272),(1090,16980344941),(1091,12617998511),(1092,69827377856604),(1093,58337681405925716353327257),(1094,572019282331623504),(1095,103366643671197),(1096,68010010358599277698326681),(1097,8389361715),(1098,95043462188996285612045540289354099378318620018065414),(1099,9335065917327674777753),(1100,106114751766686),(1101,9408924972659376513193),(1102,69825297104947),(1103,571991241496346666),(1104,40136872591377),(1105,531476438915391510),(1106,139653010940059),(1107,7449960516),(1108,508966138030858257),(1109,25692108772149784127643654),(1110,4685981958111478079550),(1111,1139516820946264224),(1112,10805059646),(1113,8302025743848535761049),(1114,69827377766429),(1115,8389607537),(1116,193137991266184144307630505990),(1117,311984466277949301900057903110),(1118,869299193029795985),(1119,121506639347867),(1120,106115490078874),(1121,5704548377),(1122,1139531116543770772),(1123,14429913241),(1124,3959791657),(1125,328785314464317460),(1126,8892253984817319059613),(1127,1139523418284466333),(1128,6789194545579070529687),(1129,46734747664409),(1130,118210252054681),(1131,328785314934104084),(1132,436889298781052953),(1133,118210252177561),(1134,53332018798621),(1135,47834460659732),(1136,7583670308),(1137,631422266118201452809273442464),(1138,118761685827737),(1139,35738288889881),(1140,508960090381426720),(1141,50583374045204),(1142,53330676416541),(1143,9334975842586549657757),(1144,2271830445472209030955562512285702),(1145,122610177753243),(1146,35737148137504),(1147,531485236082171977),(1148,62126769414176),(1149,869295894763413661),(1150,531481386717618214),(1151,6174711828),(1152,50583239426068),(1153,7248453705),(1154,67626139820052),(1155,563003285439807508),(1156,46731391868936),(1157,1228863),(1158,436889300727308305),(1159,1139532766214004890),(1160,7121289985950198505625),(1161,139102986403949),(1162,3221561352),(1163,68727664812061),(1164,68725986779165),(1165,6174711837),(1166,1144030862040604693),(1167,9334921800491069710505),(1168,139104395952333),(1169,680108420758126662),(1170,8117409660680814141588),(1171,572025880072405054),(1172,531478088451285062),(1173,1085478023464296593),(1174,118761685434463),(1175,17114579131),(1176,8389361684),(1177,8523849820),(1178,17114341545),(1179,68725986590749),(1180,508966138030923824),(1181,531472590490353686),(1182,68725651447876),(1183,106115489931421),(1184,884781),(1185,1148524020201029792),(1186,8389361709),(1187,121509256011858),(1188,8892375600152220139696),(1189,62870636635070971071570060),(1190,140203706007647),(1191,1947304454500553425822304320954374),(1192,7121298999747529744541),(1193,50583374045213),(1194,117110539133085),(1195,116558433329173),(1196,534850550051423522048869318800),(1197,869299742717722664),(1198,139104127500461),(1199,7969961822620572319776),(1200,12550865040),(1201,14832099453),(1202,50583374045252),(1203,2576128491667288936085706539925510),(1204,62129654865929),(1205,1013431424675954716),(1206,17114300603),(1207,1085498365838729361),(1208,9371954913421210411066),(1209,65289410679062857581273236),(1210,995415926924345531),(1211,4353895524389714444311),(1212,7969714099905612644361),(1213,1062952328209211549),(1214,5704736797),(1215,2535563667321644988449677518094340),(1216,869297544769118365),(1217,1947304454500553425822304321011718),(1218,1582186419313723367543556622385158),(1219,139104060145757),(1220,131399223705680),(1221,986392784616775837),(1222,15053110669932885622814),(1223,50583239426073),(1224,105565599039508),(1225,869298094726316192),(1226,92369177583640),(1227,68725651447833),(1228,8389304349),(1229,5704663065),(1230,106115624067225),(1231,14429962393),(1232,999917878962077849),(1233,869299194304921753),(1234,11544100901),(1235,8892344075504718635209),(1236,9408924968811891450057),(1237,46734143701000),(1238,12550865071),(1239,68725986992187),(1240,140202565394622),(1241,106115624018070),(1242,4501537029874155667477),(1243,549504031967060027),(1244,139102516519069),(1245,69826907881531),(1246,140202833830078),(1247,21104030026468862605362723652014292998),(1248,8117414157133614899221),(1249,5704736793),(1250,14647012054643261980678),(1251,119989023840510091917991942),(1252,20771479616322655426023469252228661254),(1253,980486898087813609005347348486),(1254,572022031446237222),(1255,67703387880463462759006212),(1256,50776581704429685593735172),(1257,26391299301384),(1258,1941540),(1259,508966136890007597),(1260,7583670313),(1261,7248125993),(1262,17114316895),(1263,35738289020969),(1264,262463237301822896465588043780),(1265,139103053758677),(1266,2271904729128194741340886767108102),(1267,50583239294995),(1268,184668477859241989),(1269,328789163828871193),(1270,16980476117),(1271,2576128492272046993798200480104454),(1272,1139543211641372845),(1273,1139543211641413805),(1274,5704851492),(1275,572024230469492798),(1276,172882219932017626141809767078320173989894),(1277,123314344747336099095494722),(1278,572010485097562141),(1279,572019281995743291),(1280,273618928208715199657635887779261344047168),(1281,1008892082800304153),(1282,572010484829003835),(1283,35737148063761),(1284,119688341966159519812812806),(1285,3020234772),(1286,139102986281117),(1287,884777),(1288,1677885447),(1289,1941545),(1290,16980344873),(1291,119860459208768),(1292,1556503),(1293,11544100972),(1294,3959660569),(1295,1148480034634719280),(1296,571992890763616281),(1297,4686004451915929427988),(1298,2386453351348927521190710957372311721428394006),(1299,53332421550100),(1300,7584178212),(1301,114905475432480),(1302,572024230469492830),(1303,463897153052680200),(1304,5704851497),(1305,831929559901816484800003047440),(1306,598021),(1307,572019281995767867),(1308,7895778476781967417366),(1309,14610330273065281896514),(1310,119860459012136),(1311,118781131146668675716104228),(1312,572022031445876783),(1313,572022030372134943),(1314,67078128689202),(1315,69827176611919),(1316,572024230804463647),(1317,25994340227052891329839108),(1318,382851600072499204),(1319,84025030373112842538901522),(1320,307041169819196846699693965332),(1321,427877700808679444),(1322,14462679751585358856222),(1323,3355779092),(1324,3959758868),(1325,35738087710761),(1326,35738087587871),(1327,35738087579673),(1328,62126769381408),(1329,46733203939353),(1330,5704802324),(1331,105784551419031454325391380),(1332,68727060791373),(1333,10883889788149290909702),(1334,20604981281222445425494349635869868038),(1335,168797668211071234014984479319514989953044),(1336,46734747738132),(1337,508960090515742797),(1338,6510207008),(1339,508942496181854240),(1340,46734680629268),(1341,7583948848),(1342,2147688455),(1343,84023517447329088113098760),(1344,436900847009046560),(1345,328785315336847385),(1346,571992890763747369),(1347,53330676531229),(1348,67074370527258),(1349,508960090381066257),(1350,2576059158259565047271822003847172),(1351,335892),(1352,5704589337),(1353,21103076624462356867354360192623050758),(1354,21103076624462356867399398389195079686),(1355,283744370790965268),(1356,436883800551792660),(1357,262470492037476332792721752068),(1358,139102986403881),(1359,17114710079),(1360,53330676416537),(1361,51682885672982),(1362,131956026736752),(1363,1139541012483776624),(1364,9335119974268373172288),(1365,8117522257819062173820),(1366,119860996178004),(1367,62126769553449),(1368,572019279445581865),(1369,3355680793),(1370,138553096503420),(1371,55616122297517085073006662),(1372,71334740861516989100040349),(1373,26391030734853),(1374,663550369827195340507324743684),(1375,104455752327176),(1376,980472087565787576298069237766),(1377,62126769307665),(1378,531486885618180166),(1379,425883413369146834369548369936),(1380,17614096571487847502423012084151386128),(1381,8389533755),(1382,6174711875),(1383,563017031214604365),(1384,4686022498755535527998),(1385,35736879570961),(1386,50583642480708),(1387,2576106205723935163774313490096134),(1388,4686036009553142227003),(1389,193138595101778540781050658822),(1390,38387564232380474206789669),(1391,5704589317),(1392,1144000625470963753),(1393,69823350825001),(1394,72844901854204564517593152),(1395,277332120513269112250800029745),(1396,1013430876934242385),(1397,8265010643660253265948),(1398,4353895523839958990921),(1399,8388976681),(1400,262470492037476332791312613399),(1401,572024230268117079),(1402,8892199942721302167709),(1403,1148482783078506566),(1404,8389533788),(1405,8389492787),(1406,32039744327098153717252100),(1407,7181017129),(1408,8892344072205713907872),(1409,990910679573168328),(1410,7969822186295729070101),(1411,2292182183344911946520479297224708),(1412,1582191371074175688496132072275974),(1413,3355607045),(1414,382851050786463749),(1415,215510050996295),(1416,69825498456095),(1417,139103322153148),(1418,436865108451442708),(1419,170161456479510378529542199666225619288070),(1420,16108085439),(1421,557097),(1422,1139531116745236680),(1423,2576103727727756698753457792942086),(1424,572010485164728400),(1425,139102919499964),(1426,62129789337645),(1427,1134976931931627605),(1428,38387748641266718491525142),(1429,572022031244836955),(1430,1139531116745236628),(1431,101166412267569),(1432,14647012051893341962244),(1433,2576170576490284032236265043787782),(1434,172882219830605574496700169146098136514566),(1435,14647043595235762790406),(1436,531476438915391558),(1437,1613932),(1438,8523849841),(1439,240189082819596848264240037894),(1440,207994783005428570251092705286),(1441,120960776314901),(1442,508960088569225241),(1443,572019281995948105),(1444,118761685844121),(1445,572022031446237254),(1446,69826572509254),(1447,463918595744276488),(1448,1252017190694215701),(1449,8389533737),(1450,1135017065582338089),(1451,4685981960860659884105),(1452,1787965338701430790),(1453,2576145827663652890332513010057222),(1454,8389533803),(1455,20771479569277307081933198623699615750),(1456,58337054131051667529572416),(1457,21103644591356310488466182758950109190),(1458,1769950940862922756),(1459,3221561382),(1460,4686004476109480575039),(1461,193138595101778540780715032580),(1462,309521885637862982271497347078),(1463,1787965338365927430),(1464,972894625889992754),(1465,2150175607069896720337866078683142),(1466,6789090952341407989793),(1467,38386272762113287273029638),(1468,53330676359185),(1469,1393928619421926439186030227534466506857627654),(1470,119688268377364150849486914),(1471,8389353501),(1472,8389402715),(1473,1148541614467752134),(1474,117107921231941),(1475,4543787164757618592451733628911681),(1476,8389484589),(1477,215507366379559),(1478,19948973304261589440970756),(1479,53332622319625),(1480,1139532214243139642),(1481,69826572509222),(1482,1139543210634739869),(1483,7248314409),(1484,47834460659741),(1485,11216124826914795069456),(1486,237587),(1487,14648484745465307570182),(1488,64878098653231),(1489,14647012048044984156164),(1490,8389533732),(1491,5704851476),(1492,8389492772),(1493,6510256157),(1494,1220644),(1495,119687235224564391571881990),(1496,120960776314916),(1497,1024045),(1498,11953981098307493601284),(1499,11342651455),(1500,7969822189595405746312),(1501,7969754636151153696904),(1502,2555776747748960694684870256959494),(1503,925741),(1504,4612037335484622675974),(1505,4686022498754461417503),(1506,140203907358895),(1507,869298094726381744),(1508,11252991316006586122306),(1509,7822284272946888998961),(1510,15906537669),(1511,17114292408),(1512,572025879736934462),(1513,8892375593004522053808),(1514,572024229798092847),(1515,12953542840),(1516,963874786211225752),(1517,17114267823),(1518,140203840487615),(1519,3355811860),(1520,9335038906727107461268),(1521,17114710203),(1522,9372031484511957418158),(1523,572025880072536158),(1524,572010484829044798),(1525,32039854985041848588976134),(1526,14610384323408105685058),(1527,343040186761989610837885122875768621432854),(1528,436899746289295377),(1529,779209057398898712),(1530,1139540461855711389),(1531,9335047916675745185856),(1532,1941701),(1533,68725986992153),(1534,92919000735776),(1535,139652608131198),(1536,2495028563511393603557069196296198),(1537,1582191376212405538235539112640516),(1538,207993874909093293629307428870),(1539,1144036915731415198),(1540,1135009920971669548),(1541,980477830443131674390876635142),(1542,1842008533156143110),(1543,119860459044908),(1544,12953542825),(1545,60480052453446),(1546,262470492037476334439774601220),(1547,139104060399829),(1548,999920078253678749),(1549,9298244510966569345148),(1550,855786745148711066),(1551,8389402701),(1552,212949262507803467967247810566),(1553,572024230804963375),(1554,14647012060141357146118),(1555,68726725288021),(1556,1787965338365960198),(1557,623986465153172553793171890198),(1558,2576059158259564948202526880276486),(1559,16980222140),(1560,2416156697),(1561,864793943328948268),(1562,283744370790965256),(1563,9335047908976142647324),(1564,1139527266575032404),(1565,572025878663061566),(1566,8855446054062535483441),(1567,1139532766213791901),(1568,1139527265568399444),(1569,131952670539813),(1570,12953567401),(1571,995412078767349824),(1572,14499555219832079171588),(1573,12617998399),(1574,486424496904159273),(1575,1941549),(1576,483373),(1577,680108421227929670),(1578,35737349365785),(1579,144294678971646624732516993322805295824902),(1580,1139527264494059564),(1581,69823350923296),(1582,869298094726381728),(1583,1941572),(1584,68725651447881),(1585,220702223016165384),(1586,139104060186811),(1587,1012664271464551554390421651462),(1588,12818325552),(1589,1139540463197839517),(1590,139100973129885),(1591,4340930878349964592278020116979734),(1592,1139540462862180509),(1593,2147688453),(1594,1139527259594784796),(1595,572019281996005459),(1596,9372085521654668328988),(1597,7121298999746992775321),(1598,139101174481083),(1599,16980123835),(1600,571991241496346650),(1601,62128917061649),(1602,9335047913369357680668),(1603,684579032150540312),(1604,1148550412170936464),(1605,140203907539088),(1606,82467734528041),(1607,1787965338365771780),(1608,17114292335),(1609,83015275585544),(1610,139101174309021),(1611,905319193217540233),(1612,72844901930765760330514476),(1613,9372085521660507684990),(1614,1144053408405823614),(1615,139102919295133),(1616,1139515171880018074),(1617,1139531116543377477),(1618,17114292374),(1619,1080987064260837472),(1620,75321446023236),(1621,140199075192976),(1622,139103053643933),(1623,139104060137645),(1625,95668317429913),(1626,783719254499467401),(1627,968380035307602073),(1628,106114550341785),(1629,1148536115231572112),(1630,65287787225962336526409864),(1631,121502545199136),(1632,4686022492707550404695),(1633,140200686092441),(1634,9298028311789867204636),(1635,38386973792431835131109382),(1636,123156845821989),(1637,79791797634489647120973828),(1638,11275124786),(1639,14429790361),(1640,436901396898914366),(1641,21103969179244888091607775611196112962),(1642,529902416081390973136862191656),(1643,436900847075991583),(1644,311992023318790572783564038150),(1645,35561149218634556117109440261214683177),(1646,1416264753155930477152367778976281307102969862),(1647,2810185211948060885661328366933544076216303622),(1648,64079931385045329109483585),(1649,778601281644383913571117294350218170265866663904598540294),(1650,83418980732527781374738439),(1651,76170222679924543696150593),(1652,38388006990260992270147643),(1653,628937619888358240922796564545),(1654,64684394240809448168235036),(1655,38387748668289965523378249),(1656,9297861644516982431772),(1657,1134992876527951957),(1658,1252028735968968727),(1659,117655663714311),(1660,6862760817450661167169),(1661,4686004472810408943686),(1662,152834129723415),(1664,15952318138319020459691305161594175494),(1665,14647012054642725109766),(1666,119686534126683053747314694),(1667,980486897386778786308777385990),(1668,963840147165290563),(1669,783714856385847440),(1670,215426957340324851398176079878),(1671,11601985118242379161646509199881280244083937378310),(1672,1416257949004074965689146942385597362561220614),(1673,53332153114653),(1674,76170222679949282909102145),(1675,6346382576228632084521),(1676,572010484829167638),(1677,85768752865365),(1678,4686027002354491711526),(1680,1416237532560520225133355185105758562333941766),(1681,8892375579807966281864),(1682,963886878959607894),(1683,64684394294852643696681000),(1684,8892235968219517796488),(1685,64683877731958890888175657),(1686,8892235968219517796505),(1687,9298122853295369928789),(1688,55616823408919120069165201),(1689,64877494984711),(1690,64683287305544142988779561),(1691,7379400247656378327068),(1692,900805693220118556),(1694,7859155241449857163414),(1696,101165136617504),(1697,828744801318346781),(1699,42207532655821086906755144914074869782),(1701,105015911235728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2292840,get4 s2292840 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2292840 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163c5ea8b8d0a05 0x2e7413d8273015e 0x33fe6988d0a9963 0x1a43e1892b0f61) (w 0x21fc16482f10e42 0x24ae14781fb04fe 0x1ec4685c25303b1 0x1dcc1a18c130a92)) (q (w 0x8a44c14d1f8f4a 0x34c6182830300f2 0x35c43f8721102a 0x1d3c3568785051e) (w 0x2f546804d3b823a 0x1ce42d682cf18b6 0x1e1406b811d1a76 0x48a680c74f0d5a))) (q (q (w 0x3414086830b00de 0x2f542f789cf0c46 0x9ec310858f002a 0x2cc5ce87e904ea) (w 0x12bc2588d010dd6 0x347c215879b1546 0x34406780ef0f4a 0x9c14788450182)) (q (w 0x1ab43b087850f5e 0x28b2037c57b0e9e 0x5746a0457b92ce 0xbf2310c28f01f2) (w 0xa3c43f81d90496 0x1efc112886085fb 0xbf439487c30606 0x33c14782810592)))) (q (q (q (w 0xbf63ab803d0c42 0x1efa43bc87703b1 0xbf2680c507177e 0xa3c1f3842f01d6) (w 0x3ae0378027199e 0xbf61f1808f0819 0x1f743f480150c2a 0x34f400f874106ae)) (q (w 0x1ad406b811d0c42 0x10be1a187a30ed2 0x10bc68fcd430de5 0x94c284442f851e) (w 0x33c07781d903be 0x3be3d1842b051e 0x3bc21780b91a3d 0x3ac3d1842b0ef6))) (q (q (w 0x333c3d687bb051e 0x1bc3ab87b5004e 0x1be3438554804f 0x3ae14482c90609) (w 0x9c06880fb02ba 0x3bc1b388e481df 0x2392077c0271692 0x14e42bf4d1f8682)) (q (w 0x277c5a587110e7a 0x18dc3ee86f70e7e 0xb2410f822305de 0x105c64b83630512) (w 0x82269ec0d1004e 0x28ac1bc4d3f8a72 0x12842648385067e 0x3ec0ae8183082a))))) (q (q (q (q (w 0x9c5a480d107ce 0x15fc5a58c42867f 0x1114096812f03fe 0xd944d288a50992) (w 0xd8c144821f0446 0x34420b8c971a7a 0x9c5a4833f01e6 0x8c40d581cc81e7)) (q (w 0x7361788288825b 0x3cc144815b0829 0x9c06880ef1a3e 0x1b64159820081df) (w 0x1bc436b8ceb11ea 0x2041f386371756 0x3ec0ae81a7010e 0x34420b834906ce))) (q (q (w 0x9c47240f3804e 0x8061f38cea83ff 0xd9c07d814f0829 0x9c07981ff0692) (w 0x19b469e40f381a2 0x9c20b83490682 0x34fa0ffcbab01a2 0x21c04086d90566)) (q (w 0x3ec0ae81a711ea 0x1b5c5a586ef03fe 0x18dc5d582010de2 0x34401384170682) (w 0x3bc10081cd01e6 0x1294540408181a2 0x3be485849e810f 0x1cda079ca310ee1)))) (q (q (q (w 0x23d462d871f0256 0xb3c39b41cd82ba 0x4ac07a41ff99b6 0x34940ff80d7069a) (w 0x2043828d2f01e6 0xcac504408187ce 0x3482079c2d30476 0x12a45518d331216)) (q (w 0xc2207ac0d719f6 0x57433284db00fa 0x22b42eb80fb0aa2 0x221c1648c9710f6) (w 0x1bdc15e8289111e 0x3d437e86f50e1a 0xf6c01380d71036 0x2a8c69984011a12))) (q (q (w 0xebc31b8a050952 0x3d60408cfb0686 0x2e3c66e8cc11041 0x3cc22d844f122a) (w 0x348416982d103de 0x34cc2008d0907b6 0x33ec1d784a91546 0xd0c32986d681e7)) (q (w 0xf9c6798cfb1032 0x35c07a84a90802 0x30420540f58102 0x20425483db01ea) (w 0x1a464b8cbc8103 0x175207ac2f105de 0x8ec2fa41ef925a 0x1d14677874c8403)))))) (q (q (q (q (q (w 0x87e01380f51692 0xfc43a6858d03dd 0x1b74059845f1a26 0xa2401382c9043e) (w 0x14d4507421f8102 0x116c22785e90d02 0x28b42e8863d0a9e 0x47435087430e8e)) (q (w 0x1d52195c92d0b66 0xcac3a6433f8c6e 0x1be401380d702fa 0x5f45d586dc82fb) (w 0x1cac2d688c9067e 0x5f604086f9043e 0x3040688d190e99 0x9da040c08102fa))) (q (q (w 0x7bc0bec58f134a 0x87e14482c90256 0xcae0958a0b0e4d 0x9c10f812b01dd) (w 0x3cc04080e90132 0x2fe04080bf01ae 0xb242ea8cd111fd 0x1b5c095828902fa)) (q (w 0x3a404c80bf1756 0x163c52b40bf8102 0x3cc0ff890b03de 0x2641f387e90dee) (w 0x3a401380d7017e 0x189c48040bf8102 0x26409587130356 0x5f60d8890081df)))) (q (q (q (w 0x26407786dd08be 0x296439541ef8df2 0x26405f86f903de 0x4ac1d640818102) (w 0xa2205fc027109a 0x338a07acb4901ea 0x16e41cb8451125a 0x1c6438a85a11266)) (q (w 0x2c4457187270d3a 0x87e0ae897883df 0x338a0f7cc8d03dd 0x16e4254839708a2) (w 0x1c6438f85a11266 0x2c4457187270d3a 0x87c0ea433f9a12 0x87e11881ab11ea))) (q (q (w 0x7be10f81ef067d 0x7ba1b2c6a919bd 0x20405f80270256 0x5cc4d28c2c817f) (w 0x1b6434e87190e2a 0x325c45880fa83df 0xb2417884170692 0x7bc15988870512)) (q (w 0x344411d830a83df 0x1c54254817305a6 0x1b6468b869d0e32 0x57407d43679a56) (w 0x325c2d485ab0c0a 0x21ec4568be90bae 0x12a416482f10832 0x127e1dc86e68833))))) (q (q (q (q (w 0x12a469984190511 0x221c0138d351a12 0x35c0f783670566 0x7be05f8027043e) (w 0x249c18281730de1 0x1054250890b0c0b 0x6bc5d18d028c4f 0x1d9c3598c2d1412)) (q (w 0xc2c11d88b50f22 0x338a329c173060a 0x114431386e90952 0x16842dc8933072e) (w 0x1b7c34c86e30de2 0x7bc5718b110ca6 0x301205fc027017e 0x75413d826d002e))) (q (q (w 0x7be11881ab0ff6 0xd940f78955067d 0x47406b8d09067f 0x1b9432d462798da) (w 0x343468181730ccb 0xf841f18af30a9e 0x103c20583af0b1a 0x34d468484a91a66)) (q (w 0x343420546818182 0x9f431386808e33 0x20406b80bf01a2 0x4ac0f7871c817f) (w 0x35c08e80b90eba 0x741928a9284fb 0x23b411d81c50a06 0x9d42c7826d148e)))) (q (q (q (w 0x7160b9830504f6 0x19b4075c17301d5 0x189e13e809904f6 0x2fe04080bf01d2) (w 0x1a06095884b0de9 0xc2c485c07d09b5 0x2c442a7882102f6 0x11842288bd517ce)) (q (w 0x24b62d084a91266 0x9c43486810e19 0x1a0604080bf0e06 0xff419c84451479) (w 0x105c1a4835f082a 0x1b943e2889486bf 0xc2c588830509b6 0xd7a44ac1730952))) (q (q (w 0x1b5c44a870501a2 0x1bec37f80270d02 0x20405f87030d36 0x2e407586d686bf) (w 0x2fc381835f01d2 0x53c07d40bf8102 0xff422283610992 0x105c1a4841507f6)) (q (w 0x1cb444a873681d3 0x5cc62d87310d3e 0x213407480eb99da 0x2fc040802719c2) (w 0x338442680ea86bf 0x9c1af80d101d7 0x1cda1afc0bf0102 0x33a434f872d125a))))))) (q (q (q (q (q (q (w 0x339c2d08933148e 0x3a606880e886c3 0xd860138ce106c2 0xd7e05f808106be) (w 0x1fa41fec04d0db5 0xd7c04c8ce10172 0x2c6a05fc081017e 0xe54325435f8652)) (q (w 0xad42498a9c8993 0x196c23187f48d03 0x16a42d58c010816 0x19924aac4a90b1a) (w 0xb642a781610882 0x2554611887b15e6 0x12a45ce8d030c86 0x199634084418dba))) (q (q (w 0x9c06b80e90e9a 0x1d2c35087430e8e 0xa5405f86f90102 0x103c1a183c88d03) (w 0x164524814309b6 0x17cc331864505b2 0x153c23084510bd2 0x2bcc6118a2d0c7a)) (q (w 0x3a43a684a91876 0x1d0c3a3802701ae 0x1d542d082950d42 0x1a0416cc755116a) (w 0x20605f80810e96 0x102a31ec49318e1 0x1fbc39546638952 0x2fc37c80810d03)))) (q (q (q (w 0x255604c8a8e8103 0x20605f86f90102 0x1c7c05fc23113a5 0x734081801f040e) (w 0x16cc06b80f31a4a 0x7ec64b41cd918e 0xd0c06086fd01fe 0x223c2548cfb1546)) (q (w 0x73436b8705056a 0x7360138081118e 0x1c0c37382070759 0x22520e6c5b3039a) (w 0x34943be86a90eba 0x7341d6c11d1756 0x7fa0e6c081118e 0x35c4638d2701e6))) (q (q (w 0x2040e681ff99c2 0x34bc079870c839b 0xd9438149798c6e 0x35c46383ad12f2) (w 0x1c7a0e6c081039a 0x3cc69a812b1416 0x1bd2079c09901ae 0x228c40d83658256)) (q (w 0x1bfc66a87050952 0x73467b80d701e6 0x1b9a079c081118e 0x3cc38183ad04fa) (w 0x3ce04088c7039a 0x3ce079808103fd 0x304463841904fd 0xd9c20582b3110e))))) (q (q (q (q (w 0x342406b81ef1a1a 0x231c69a84a91a66 0x5cc53a8894839b 0x12a46998d09039a) (w 0xf9c39988c71a6a 0x736040802701e6 0x1c140f7c8950dad 0x1bfc37d869b10d2)) (q (w 0x20446380f3039a 0x35c19f41cd804e 0x7fe684811d07ce 0x7fa13ec0c10e31) (w 0x1b8c49641ff918e 0x12a469986530de2 0x7fc19fcd091a6a 0x22d437441ff918e))) (q (q (w 0x1bfc49643678f56 0xeb6386869b0df6 0x3cc0e681ff0e0a 0xc120e6c081118e) (w 0x282c38f82b31896 0x7fe38286e902e6 0x34cc06b827d0c4d 0xf9c68481c50952)) (q (w 0x2e404088c703fe 0x9f60e6809901e6 0x1bfc37d869b03dd 0x20446381ff04fa) (w 0x3cc0e680b90132 0xd9c19f83ac83df 0x2e404081ef118e 0x1c420e6c0f3039a)))) (q (q (q (w 0x3a407541ef8462 0x73407983e7004e 0x73407983e706c2 0x33b40e28d2681d7) (w 0x3ac04c80b9118e 0x3ae0e680f30102 0x3ce46388170e99 0x1d0c3a380d70cc9)) (q (w 0x3cc3a582950d42 0x204463874d0952 0x1d2c16c80eb0df2 0x231c3a684a901e6) (w 0x1be434080eb0102 0x20446340f381d6 0x3bc68986dc8103 0x1d2c05c844081df))) (q (q (w 0x1d0c3a380d701de 0x1d344c882950d42 0x1be407980990102 0x2e74681408181d6) (w 0x2043fc874e81d7 0x1e9c06880f48103 0x3ce46387a681df 0x1bb4040802701dd)) (q (w 0x9c10f40ef8102 0x1e7451c80c101e2 0x3d620080810e66 0x343428685050815) (w 0x16840d48be71622 0x34cc3c48b270f72 0x7162008d090952 0x7120e6c06b05bd)))))) (q (q (q (q (q (w 0x3bc04080d701ea 0x2dda077c0810dda 0x3d635787630f12 0x1df4354875d16ed) (w 0x20407a80ee838b 0x7fe5bd871c81df 0x1d8c3c48ad70e75 0x3bc040821f8d5e)) (q (w 0x331a13ec0ef19c2 0x1b6c36f86990dc6 0x9c426827c85b3 0x1d9c3598ad684fb) (w 0xcfe31b873f0f22 0x12843dc8ad90e75 0x9c13e80d1082a 0x33821b0c0ef0102))) (q (q (w 0x343c205421f843e 0x25c439b8d0d16f2 0x291c674869f0e5a 0xcfc2d0893308c2) (w 0xd8413e8ce71622 0x9f607780d705b2 0x1a7c39680eb0be9 0x2b8c167823b0e62)) (q (w 0x5cc543830b1622 0x20438480ef04fa 0xb244ef872281df 0x204103827d8512) (w 0x20468d80d10b66 0x20410f80810f3a 0x2e407a86ec86c3 0x3bc040836101eb)))) (q (q (q (w 0x4ac060827c86c3 0x1e7213ec79d1472 0xd84040827d1a36 0x9f6077808101ea) (w 0x1cb405c8b7719d9 0x1fa410f87310d3e 0xd8407780990102 0x2c9c3ce421f84fa)) (q (w 0x26431b832a84fb 0xe5c22881fe8657 0x24cc0958ae31622 0x1d743be87a10352) (w 0x1b9a0ffc32b0d52 0x3d432981ff19e2 0xb6405c8ce081eb 0x87c07a8653067e))) (q (q (w 0x20438480ef0102 0x3d60a1840a81df 0x1d420ffc47d17ed 0x2043d7808101de) (w 0x3be40a88ac8103 0x2ada10fc1ff0b91 0x331c39b42d998a6 0xcae3c086ab0ebe)) (q (w 0x2ff219fc0c11449 0x34e21b0c6e902e6 0xa0c1648be9150e 0xa3c2548c6f0182) (w 0x10660db84f6875b 0x1e6438f8441865e 0x12a459445058ee2 0x4ac14082c90a0a))))) (q (q (q (q (w 0xdc0c781010182 0x26b415a888f00d2 0xd0c16c4505851e 0x281467c872f0c4f) (w 0xa3c282832b0952 0x9c1a488e5109a 0xeb41b045058102 0x9c1a488e50a0a)) (q (w 0xcfc08043ad8102 0xad44478069031e 0x1e9c3cc832b135a 0x1c72195c28f007a) (w 0x141c551879f177e 0x4041ba812b0182 0xad44478069031e 0xcfe147803d135a))) (q (q (w 0x281419f88170e69 0xd2c147832b0952 0xeb40138ccf109a 0x333c040432b8102) (w 0x5cc40a8304867f 0x1bbc0678d2886eb 0xebc44a80ef050a 0xd8425482d91a66)) (q (w 0x3be01e828f1a12 0xa3c07783750dd9 0x2041d6832b067e 0x189c500874481df) (w 0x1d4a195c28f0952 0x34b42c68361945a 0x211406080cf0816 0xa3c25486270e8a)))) (q (q (q (w 0x2043a88ccf0e9a 0x33cc28740ef81de 0xeb6697879886eb 0x30ac20783af1259) (w 0x342469988450182 0x9f61d684a904fa 0x1a44d688771a29 0x2e41478103031e)) (q (w 0x351a1d6c845019e 0xdc01e8069135a 0x211406080cf075a 0x204147802704fa) (w 0x181213ec0ef067e 0x23c21d6c28f10c6 0x136c372806b0aca 0x40c0ae81a70616))) (q (q (w 0xebc13a8af30132 0x103c1a685910b1a 0x3040678c6f0816 0xb44169828f075a) (w 0xd9c2548d330c0a 0x17e40608bee875b 0xd9c25483ad007a 0x9f41ba8cf301ae)) (q (w 0x3bc0408027067e 0x1d14696836084fb 0x12a41958627019e 0x2041478ccf0e9a) (w 0x9f43aa87510b42 0x24ac39c40ef81de 0x9f607f80990fd2 0x228c3b980c1007a)))))))) (q (q (q (q (q (q (q (w 0x1ce2195c28f0c4e 0x1fa413f806905de 0x40404c818f0306 0x26aa19fc28f01fe) (w 0x1034060833f003e 0x1e6c1ed87730686 0xd86013808101de 0x34ec0ae8c5b0e71)) (q (w 0x1d3c01e828f0206 0x9ec43b8cc886cf 0x33c14783670132 0xd8419fc03d067e) (w 0x1d3c3cd832b0962 0x333c07787a50f5e 0x9c42680270102 0x18c42a783aa86c3))) (q (q (w 0x542fb80090cc2 0x163c2c88bd507e6 0x9d413d846908ae 0x265ce80b31236) (w 0xd9e43188b10201 0x173c13a8b050609 0x3042068c130b22 0xd9e313834306ce)) (q (w 0x5427f854f0fa9 0x7c1ab8359071a 0x189c65884af06ce 0x9f21bacb9d0686) (w 0x102a13ec03d051e 0x11f41c4438d98ee 0xacc29e83ad8b8a 0x1ce43908469995e)))) (q (q (q (w 0x34b43d88a37177e 0xdd43b9827d019e 0x243cd8ccf0f4a 0x20414781c3004e) (w 0x1d3c35687610f0a 0x3bc1b086eb0f5e 0xc1403d860e8013 0x33f41ac88630c3e)) (q (w 0xd9c49d801f0182 0xd8625880d70686 0x12c41b0833f0ee5 0x1bac66787a50656) (w 0x204147802708d6 0x2f5449986ad0f0a 0xcae2d087af0e9e 0xcfe1a18ca906cd))) (q (q (w 0xcfc3b98d2d194d 0x1e941fc80cf0652 0xa3c66780b9170e 0x24cc22685a10f5e) (w 0xdd42a287a4867f 0x1d843c287730692 0x1ec21b0c7af0d5a 0x9f40678d2d0a46)) (q (w 0x1e6c19f86eb06c2 0x70c01381a90656 0x1ecc3a78081051e 0x348a004c0ef0012) (w 0x1d02040c845019e 0x59c52e40ef8256 0x28c2f5860b04fb 0x1fa45bc8a5b035e))))) (q (q (q (q (w 0x1da409587410fba 0x33643948bab0de6 0x1ed435a87950f76 0xcae00487570e1e) (w 0xc2a19fca5b1611 0x1ca468081e1044a 0x1a41a1877b1086 0x3040ae818f081a)) (q (w 0xa3c31081031772 0xd860db827a83c3 0x1fa43a0887f0e52 0xf6c3dd81e10132) (w 0x2eac3798ccf0f5a 0x9c19587570f6a 0x82c30741e18012 0x2d4407e861f19fe))) (q (q (w 0x133c1e283f10132 0x24ec1ac84ab0182 0xf43bd83430812 0x1eb41ed81e1003e) (w 0x9c06b87bb199e 0xcac14787950d6a 0x243da8bab0de6 0x4ac505872883c3)) (q (w 0x1e8a195c7e90e82 0x1a20f0c00903c2 0x60c0c7860f0416 0x30467e80fb0c3e) (w 0x3434204840d0956 0x9c06b811d0172 0x1e540f083e70ed2 0x3ee00487b50d6a)))) (q (q (q (w 0x12ac1b3c143081d 0xc14075822b0bea 0x3ec37981730616 0x15143d68343121a) (w 0x1da435a877b0692 0x1ed43dd81e10f2a 0x3a207dc0090eae 0xaa43a040e98172)) (q (w 0x8ac16485f5059a 0xc2c18280eb0476 0x229407486f302e6 0x1e543b480d1082a) (w 0x3a638787b50d6a 0x9cc13d826d1681 0x6c4204c4f706eb 0xf9c3b480d7023a))) (q (q (w 0x141600486b503c2 0x17d423184ab1465 0x2de41158baf0cce 0xc2c1828a6101d6) (w 0x141628286f302e6 0x1da435a80fb069a 0x243ab87b50f2a 0x10340478b4081f7)) (q (w 0x1f042268d0d1262 0x47405c89b907f2 0xf9c3b4802701ae 0x1e5466c872903c2) (w 0x243da87570d6a 0x133c1b345f98652 0x3ac1158baf0bea 0x1bcc0b9830b060a)))))) (q (q (q (q (q (w 0x24341ab83590bf2 0x1e543b486b50686 0x141400487570f6a 0x3a43d680fb003e) (w 0x1da435a80270f76 0x1ed438781e10f2a 0x1852074c0090eae 0x9ec51a80fb84da)) (q (w 0x9cc008861486cf 0x10342c883e304ea 0x35c1a1842f0182 0xc2a282c7690d6a) (w 0x40c0ae85f9965e 0x1eb4282877b007a 0xa3c1f387bb199e 0x3a405c811d0f6a))) (q (q (w 0x243ab802703c2 0x2bc2f78bae8a0b 0x16441fd8275089a 0x1ad421780c1081a) (w 0x2e7447683e70ed2 0x10be0b983050686 0x9d42c8892304fd 0xb24217828f0132)) (q (w 0x15143d68343060a 0x1eec0b9877b0692 0x10bc01e85f8885f 0x1bcc3da8173051e) (w 0x9c0f080e90a0a 0x1c5a004c0090eae 0x1e44854027865e 0x78603d898281d3)))) (q (q (q (w 0x278a217c16718cd 0xfb427b450588fa 0x54e0a981188bf3 0x279a302c2bd13e1) (w 0x2ccc2e946218146 0x54c153465396b6 0x168452241538542 0x12a407646658ece)) (q (w 0x1a0605a8c4881db 0x2ccc2ea471991fe 0x182c38c845b09a2 0xc0c1828229046e) (w 0xec42eb47199622 0x28c1f447478766 0x1e0605a8b0a87d3 0x275a3fcc4ad19ad))) (q (q (w 0x30a240bc5270786 0x206e30585f5173e 0x206a422c0b31305 0x29244c1486382be) (w 0x21a618280790426 0x80618580eb0401 0x6435487490d2d 0x81e2d98206911f)) (q (w 0x22561c9839709e9 0xc8c3ae88d30d81 0x12942ea48a5864e 0x293c5c748b18b56) (w 0x17f430d803500b2 0xedc46983350bd6 0x1c621dbc59104da 0x81c35d47199396))))) (q (q (q (q (w 0x23c42f7871891e3 0x9cc13d826d016a 0x243628cc70d7a 0x1c640db88f08e33) (w 0x243628cc70d7a 0xc2c0e583b68e33 0x24244cd88c30e92 0x1c6435b43b782f2)) (q (w 0x1c660048bab076e 0x3a430d8a4f01c1 0x2ac50485eb00ea 0x9cc13d8b6f04da) (w 0x81c38e474982f2 0x345b54207836e 0x29c478c0e300ea 0x1cd43a482070dce))) (q (q (w 0x1fac663830b05a2 0x1c64364877d02f2 0x2444788a51622 0x28240e68720840f) (w 0x11c421a889d036e 0x1ab43c285b3023a 0x1d450441cd8ce6 0x280c182830b01c6)) (q (w 0x234c00a8691039a 0x9ec47f859114e2 0x2b44e1873904ea 0x1e143b086ad0f36) (w 0x73600482070d9a 0xeda103c6370da5 0x81c5fd87670d66 0x234c27781a8840f)))) (q (q (q (w 0x2b413a859104f6 0x2410386cd0f66 0x25ec38e4207839a 0x6a43a4851503ea) (w 0x89439a8b110fd6 0x5e4185850f198e 0x1aa43ae877d0f42 0x73410386c90f36)) (q (w 0x14f42e441cd8012 0xede5ca8388840f 0x1aea287ccad0b89 0xf0426e4637836e) (w 0xccc1fa471988b6 0x1f3e3e782448e93 0x230a24cc9750931 0x1262447c99b184a))) (q (q (w 0x1e7224cc5c5185e 0x193419b490b8a92 0x248e15a8c38921b 0x24c413a84551535) (w 0xb7c13087cc9257 0x25c60db88c2925b 0x24aa4bac98b0711 0x18342c949799712)) (q (w 0x2e2462b460d8d22 0x264619a869092f7 0x26ae24a8481142d 0xf2401a86030cd1) (w 0x38c03b8a7906a6 0x23fa03bc3f509ba 0x19a600486bf015a 0x1b72480c45f1201))))))) (q (q (q (q (q (q (w 0x14f450b49cb90ea 0x113422f89ca93c7 0x1caa334c74f0cd2 0x1afc33489cb9386) (w 0x19a60e680090e96 0x1d524f3c2190a01 0x243a786bf17f6 0x7360e6874b0cd2)) (q (w 0x20d4071800f00ed 0x1de1b286d6801f 0x342a1b2c12b0e49 0x29bc482415782ae) (w 0x27c609586b68cd3 0x732500c0191841 0x280e2e582ff07ce 0x1f3a502c1750c15))) (q (q (w 0x8a44bd4a258426 0x28ce22a85ba9457 0x2bb251cc25303b5 0xc9427f4a4f87b6) (w 0xf4283808094af 0x20be283882e8103 0xd622e6c5cd09fd 0x33d252cc07d00ea)) (q (w 0xb642c9893b0962 0x173416c4a5d87b6 0x187c31781be85b3 0xd0c52e850317aa) (w 0x18be11c8b248b9b 0x239252ec34b105d 0x3441a548e58846 0x10b401e882f01fe)))) (q (q (q (w 0x29be24485c081ff 0x9ea51cc5071471 0x2d744954a7987da 0xc1409e876a9503) (w 0x2a54461476b95c6 0x1a42549cad31336 0x271c4cd4a95802a 0x2a6e19184f0938f)) (q (w 0x1bba55bc5630605 0x58c5604ad78256 0x260e09e89829583 0x2b0256cc0f10dd9) (w 0x2c161828ae3138e 0x14ec1e780550679 0x2c262468874867b 0xe22592c48d18e1))) (q (q (w 0x12241034b2788f2 0x2cbe23c8a3c9653 0x2d062e18c2f0a7d 0x6fa555c48d1555) (w 0x8bc4314b498c5a 0x218e18183050482 0x1a445b58ac11585 0x28160b18a049697)) (q (w 0x16da5bdc539195d 0x1cf25c3c4670a5a 0x5c4a74b958256 0x1de03b86f6929f) (w 0x2e523b5c76b0ba9 0x1d8c3354b9f859e 0x15bc2a481c10c56 0x11540e9801b03c2))))) (q (q (q (q (w 0xc2c4058933129e 0x6a452385190a52 0xb442d08a03099a 0x2b220e0c23d05a6) (w 0x14a44cb8ad308aa 0x2b40d48a470a32 0xb4c16885a10382 0x7860f0856e8383)) (q (w 0x13342a4830b1016 0x1c24294c5a11406 0x1bfc34d82d305a2 0x1154499480b8382) (w 0x202c2d085b91392 0x1bfc37d869b05a6 0x2c34461480b8382 0x265c2c884671502))) (q (q (w 0x1bfc40580ad04ea 0x7060e0869b0df6 0xc0c1828a4916bd 0x16844998acf08aa) (w 0x2abc34d86fb0dfe 0x2c7c1b241c18382 0x1334377878d0d62 0x1c2c3588b771406)) (q (w 0x2a4c0e0878d0eca 0x1ac438582cf0e7a 0xd960e087650f1a 0x168450184cd0ed5) (w 0x1e3438586b116ee 0x2c141b281c10eca 0x1ac43c6876506ca 0x30220e0c1c10e16)))) (q (q (q (w 0x1e4435984cd163e 0x1d9c5bb8a930de2 0x19a21b2c6b30f22 0xd9455746698b1a) (w 0x1c34558873f1406 0x17542a68a6c9017 0x16ac3344ab18ba6 0x202c3de46698b52)) (q (w 0x204436741c18382 0x1a5c46a8cf69017 0x174c55b85b8960b 0x30449d4ab78b42) (w 0x5d41208308961b 0x6fc53583f29747 0x9d413d826d0a02 0x2d7c2944a6b87b6))) (q (q (w 0x19dc259840119ee 0x295c5238a2d0cd6 0x2b3c50184cd0a92 0x24cc22a8b5d0b42) (w 0xb2416882d31016 0x5449544b38382 0x284445283f316ba 0x16442338a471186)) (q (w 0x35c0568275132e 0x2adc2d083e70966 0x2e7c42587248967 0x14a6259884f0dde) (w 0x84c4bd80790f9d 0x174c18183050962 0x115423385a1124e 0x84c4df480b9266)))))) (q (q (q (q (q (w 0x280c266880b0606 0x14a4405c5a10ba6 0x1e3435881c10386 0x228a259c4b30eca) (w 0x14a62e7850d15e2 0xc2a451c28f03c5 0x90454641e183c2 0x2d405180b303c2)) (q (w 0xb4450184cd14d6 0x1ee40f0c54905a6 0x70c16488d50f56 0x1b4c3c887670d66) (w 0x8bc42282749257 0xc142c7813d0482 0x15242e985d70606 0x1ee409eca03099a))) (q (q (w 0x70449587910d66 0x2d2a0e0c4b30f7a 0x37c13a88c3001a 0x541f94845815a) (w 0x9d446185911696 0x286442243f3815a 0x1acc16482d105a6 0x2ac2422c7910ece)) (q (w 0x24ae33485d514a6 0x2b44228ba311ce 0x1d9c3c887bd0382 0x280c26684b30d66) (w 0x30a454a82748967 0x22fc2248658908b 0x1e2c5dd811900d2 0xf415988870546)))) (q (q (q (w 0x22fe0b7830a8cb3 0x34c034497b8482 0x26fe2448b26932f 0x18b40df89cd0d9d) (w 0x1b145bb82d11412 0x2a364bd86970d82 0xb440d886fb1035 0x2ac6059827b05a6)) (q (w 0x6c34d823d03a5 0x25ec5584acf802e 0x9d42c78a47159e 0x140c3b14af18166) (w 0x27343d34b4b864a 0x2cc5a58845106e 0xb44504862d037e 0x9d42c78a470386))) (q (q (w 0x2354582897b0166 0x273654682c915e2 0x28c546c26d04e9 0xc2c4a7891495e3) (w 0x1b5a53dc23d14f6 0xb442668a7b18da 0x12cc16489cd05a6 0x12243c14a7b9406)) (q (w 0x2a7437b4b05891a 0x2c7c38882bd059e 0x1a7c36d86f7091a 0x280c2668a7b0e62) (w 0x29ee4e682cf0966 0xb244088c6d0d6d 0x273653d89cd0966 0x236c39d81e10e6d))))) (q (q (q (q (w 0x1cb439881c30592 0xb3c35e828f0d3e 0x2a3a0f0ca7b139a 0x2a6c43149cd8166) (w 0x27dc2e985630d5e 0xc0c05982750b1e 0xcea53dc1e10e8e 0x14e460d43a38746)) (q (w 0x2d2e1468cb6963f 0x293a47ec59f11f9 0xaf44674a4f8b3e 0x2e7e1d28c36919f) (w 0x248a2c3c5871a39 0x70c0f449238e66 0x2116191884483d3 0x194a334c5a10cd1))) (q (q (w 0x169c0f846538e8e 0xc0c03c898283e3 0x2fbe2ea8983860a 0x1b6253dc55f14f5) (w 0x161a5fbc2b50566 0x27dc09e85d70036 0x157c0f087470a92 0x7843e18ad9027b)) (q (w 0x2fba56cc55f14f6 0x1d1c357873b0b5a 0x27064e0829a97df 0xc0c117813d17dd) (w 0x280c2668a7b15b2 0x13c209ec55f03c2 0x4f20f0c3330a4a 0x4a4259413d8b2a)))) (q (q (q (w 0x24aa53dc55f0967 0x280c2668a7b0b66 0x4f42ca8ba30e8e 0x24ae09e8a1114ca) (w 0x43253dc32309ed 0x11c091812708ae 0x5ac44786231412 0x11e1698af10152)) (q (w 0xfcc086c58f148d 0x35c1f388a51336 0x4f42ca80ad1422 0x24aa093c2d305a2) (w 0x4f409380ad11ce 0x4f629684f0824f 0x140a1f9c6330d1d 0x752311c01d0036))) (q (q (w 0x25742e4492b929e 0x25d6158897492bb 0x1d6a56cc2cf17e5 0x9e427b875b8132) (w 0x4a416c85cc84f3 0x14e459242d98686 0x2e8e29c8c6a8b9b 0x2fbe1a18b69149d)) (q (w 0x10b401e88d514b9 0x206147808097fb 0xb4c5bb892b0615 0xd242a2492b85a2) (w 0x94c3f080689803 0x1f8614782f105de 0x2ae2602c23b117d 0x2b0255cc3cf0a76))))))))) (q (q (q (q (q (q (q (q (w 0x14b45b14c13845e 0x30861d183f89837 0x1b5a612cad70e49 0x14ec2c24c2b8256) (w 0x30de07487ce985b 0x2dbc4e2809b16b1 0x30e61d183fe96b3 0x198261dcb3b07ed)) (q (w 0x1972290c5330a42 0x6a44998b89072e 0x314e22885209893 0x315e4fb8bd50f9d) (w 0x24cc1cb843515cd 0x49c3bb4ae78352 0xe842e44c678ede 0x31c62508cbe98df))) (q (q (w 0x174a63bc2390e15 0xce41c44c8d8a9e 0x1712656c3f71953 0x1b941e44cb18a0a) (w 0x212c3d043c989b6 0x212c2208778996f 0x25d265fccb7197b 0x1aec42786b7067a)) (q (w 0xb3c16486bd0da6 0xcf62ca81c1197e 0x192437d88d50ebd 0x25d64fa8a350362) (w 0x188c4ba899f0ee1 0x19ac52a8cd292eb 0x13344ba8763148e 0x25d62ca85a1148e)))) (q (q (q (w 0x17dc05a8adf14d5 0x2fbc3ac86610a52 0x100467b8af1148e 0x9c427b4a558b2a) (w 0xcbc46f859314d7 0x32c2064bef87b6 0x19ac328861b068e 0xf6c52a8bef0eb2)) (q (w 0x2e1c22a8af112ea 0x17b40d48933148e 0x49c16882d30b42 0x1ee24bac5950592) (w 0x23543d58a5585b2 0x1de41b2870d051e 0x1bda4bac2c912ea 0x2fbc58d873711aa))) (q (q (w 0x1cbc39f832f0b42 0xb242ca833d12ea 0xd9c139433d859e 0x189a1b3c1b116ee) (w 0x1e643ce834316d2 0xd9c381828f11aa 0x1df4354875d0ede 0xb242ca833d0d92)) (q (w 0x25d642786d2867b 0x212c35d884f13e1 0x1b2436982cf0d7a 0x214601e885093e3) (w 0x2ff438682311255 0x1e443b386b3036e 0x70426682c91096 0x8ec4954b698b2a))))) (q (q (q (q (w 0x2b1c34e86f5134a 0x8ee38a82d105a6 0x29e60d88a791635 0x24cc22a823b1856) (w 0x16e4296851d148e 0x2ff42d084cd0b2a 0x224211dc84f0592 0x14a437b8737051e)) (q (w 0x1744499845514f2 0x16842ca85b90a5a 0x13436d872d0e62 0x1b6c0c986290942) (w 0xb4c167823b009a 0x14a61b2870c8477 0x2da411d873f17fa 0x16540e082cf0592))) (q (q (w 0x7141ba8b1a8477 0x1e7c5fe87030362 0x1e842d085b90a46 0xb2411d86a90eba) (w 0x1b2211dc33d13e2 0x172c17f80091406 0x23543d5433d8b2a 0xd94197870d12ca)) (q (w 0x113416489330ef2 0xd964f8833d0476 0xd945fe89630a51 0x27c419e823b0592) (w 0x25aa1b2c5950382 0x8ec1678365009a 0x258c11d4365867a 0x8ee1b287a1067a)))) (q (q (q (w 0x31ac4c585370711 0x214c35d4365856a 0x9ec35c81b70a0e 0x1b14360869716ee) (w 0x1b445d386c307a6 0x1adc1bac957024e 0xcf435e86d106ca 0x49c11d82cf0592)) (q (w 0x6c440886fc86cb 0xb240598ba704f6 0x1ea416c87b68a53 0x2c6c385828f11aa) (w 0x18a60938c67065e 0xcbc28a8c6b0dc1 0x6c458d885389e6 0x195c4c586d89123))) (q (q (w 0x258e5fb85c70a72 0x258a429c85309ed 0x18a442981b7160a 0xb242948127067a) (w 0x6dc32c87248a53 0x1e345bb827b0e16 0x47421687650d62 0x2ca459785c68c53)) (q (w 0x6c44d282b30a72 0x18a45fe827b0cb3 0x18a609382c90166 0x49c1648c6d0ddd) (w 0x24ac3488d0690a7 0x145463586d70d32 0x163c19184f3148e 0x9ec13984f7016a)))))) (q (q (q (q (q (w 0x2ff432c8595099a 0xd94294862910a6 0x14a619e82c90476 0x219c38884410e5d) (w 0x13436d848d0c0a 0xcf41b285290e7a 0xd96093823b059e 0x2962294c97b1035)) (q (w 0x5bc3ce830b0686 0x1c0c46a881b0f32 0x1df4364876f06ce 0x1c0a1b3c75d0d52) (w 0x1e7c1b38bfd038a 0xb44169833d0a52 0x1b243ae86a90efa 0x1b9a1b3c3650592))) (q (q (w 0xd9439a836718da 0x8ee16482cf0476 0x1654093876b1015 0x8ec19e84cd0b42) (w 0x1b4c36286c10d2e 0x141c3f0436592ea 0x1acc5bb870d17fa 0x213c3bc87910ece)) (q (w 0x16540e080b3174e 0xd9c4be804c86cf 0x24ca1b3c365067a 0x3024378462994f2) (w 0x5fa32cc9df0c52 0x1e452482450936 0x174c18183050426 0x49c2d0884b0937)))) (q (q (q (w 0x29543bc47e18b2a 0x70446a8bfd0f56 0x202e386828f0b2a 0x1c9c0f185071979) (w 0xf6401b894b009e 0x202c17782f100d2 0xa3c0c985950382 0x1bc418182250e1a)) (q (w 0xcf426686590fc2 0x7061b383650476 0x78e3f786290e7d 0x1cfc2d688690ba5) (w 0xc0c0f187e10d66 0xcf426681c10e8e 0x7061b385950476 0x78e48181f513e9))) (q (q (w 0x29220fac3750679 0x34c418282730b1e 0x181435d82ef836e 0x1b440fa86b7091a) (w 0xcf426686970d8a 0x7042ca81270476 0x277c612873c83eb 0x1ac43b287ef16ee)) (q (w 0x163c62b87b686cb 0x9d40b7815f036e 0x2cc181830504f6 0xd9e09386b10e8e) (w 0xd2416c88e50f51 0x1c2c147833d18ce 0x323452842d9824e 0x1ea41ed8aa30cd2))))) (q (q (q (q (w 0x40c06080d10132 0xb64216803d10b2 0x1d943a384cd0b2a 0x1bbc0c9870b051e) (w 0x91216cc33d024e 0x189431c817f00ba 0x1e40dd81b70bce 0x5fe181830509ee)) (q (w 0xd941b382d90f6d 0x7040fa87470b66 0x160216cc23b024e 0x12842eb85430cae) (w 0x57443284eb08f2 0x10b41818305044a 0x2cc13d436587a6 0xd94448872e86cf))) (q (q (w 0x1c5a1bac9df024e 0xdd2312c6e10b9a 0x1fbc0d883671462 0x174c10987de86eb) (w 0x163c0b7815f06ca 0x2bc45d381bb036e 0xd9c13a8303060a 0x18a609385950166)) (q (w 0x6dc34e871502fd 0x31ac3c1463989ee 0x19665fb8b290b8e 0x173436f869902fd) (w 0xcbc1f484cd0c72 0xa3c07f417f824e 0x29244c189d10d4a 0x26405a858f113a)))) (q (q (q (w 0x6dc114827b04e6 0x1e45788747099a 0x3fe2ca8303060a 0x49c07f83650c49) (w 0xb641ba862902fe 0x7d40e0823b067a 0x5fe22a8ad481ff 0x706278839707dd)) (q (w 0x7d637a85cd0dad 0x3fc0e242d98e16 0xd962ca8ab6838b 0x34121bac50710a1) (w 0xc0c1828c290452 0x1d74354877d036e 0x175c2c3879c8c4b 0x1f3c10782130ba6))) (q (q (w 0xc0c182816f02be 0x1aa43ae88630b2a 0x8ec0e286250efa 0x16843b541c581fe) (w 0x1df411d84cd0f42 0x165419e81c50d52 0x2e8c38e458781fe 0x8f411887350f3e)) (q (w 0x13343b583030b5a 0x1aa43be823b067a 0x3fc2ca81c50dce 0x3fc65b45878b0e) (w 0xd942ca849a8c4b 0x8ec19e84cd0c4a 0x1e842d08587038a 0x1654177436581fe))))))) (q (q (q (q (q (q (w 0x1df411d833d099a 0xbbe07f81c50d52 0x8bc4c1890b0bad 0x1df411d84cd0606) (w 0x3fc0e2833d0d52 0x8ec302879e8477 0xd9424682ef0e3a 0x3fc0e286e7067a)) (q (w 0x2d40da827a838b 0x1762177c5ef0477 0x196219ec0b3108a 0x2c2436c43658a72) (w 0x7c649449b86ca 0x17545298a248b0f 0x2ac2312c5950ba6 0x1d41ce81270f1a))) (q (q (w 0xc141858a7d01c6 0x18a6159816b0152 0x7b43148a9105b1 0xb662ca8a03024e) (w 0x38c18581cb1185 0x2ac20e5c0a902d6 0x38c03a81cb0dfe 0x2a4182830b14fa)) (q (w 0x6ac46141cb82d6 0x18e6392870b0c53 0x1b8c36f86991525 0x165450181cb1612) (w 0x1c544e385f48cb3 0xc1411881630d3a 0x2b8c32c87470606 0x7d232cc2d915a6)))) (q (q (q (w 0x72c31c865912e2 0x1654501812705b2 0xc2c0f786f68397 0x1b6a0f7c16b1442) (w 0x1b620fac5b31556 0x16cc0fa8a851556 0x7d455586d683eb 0x7be2d980d703de)) (q (w 0x29943988a930ded 0x2a4510830514fa 0x173439e41f582d6 0x7bc0fa89c30db6) (w 0x280c09383e70396 0x29b42ea41cb8b2a 0x18ea0f7c5950cd2 0xb4403a8245067a))) (q (q (w 0xc141858a7d01c6 0x7d6093816b0152 0x7b40fa836515ad 0x70c2ca8a03024e) (w 0x43402342d98396 0x5ac53e83051336 0x7d42ca80a914ca 0xa540e581c3008f)) (q (w 0x28245608a06821b 0x1ac43c68725111e 0x7d616881270eca 0x280c0fa89710935) (w 0x7d608682d90b2a 0x1c9444782290be9 0xcf609387650d62 0x2b44528a1103dd))))) (q (q (q (q (w 0x58c19e849b0452 0x1d1c181830500f2 0x35c16c810d03ea 0x165450184cd07ce) (w 0x2884023410d8b66 0x1c42023c1cb0386 0x1b6c2e688c3036e 0x11c0e5c9c30e7a)) (q (w 0x16545018127021a 0x28cc2f68ac8808f 0xb4c50184cd0cd2 0x38c03a8a6505a2) (w 0x24cc23385950616 0x291c2d08790821b 0x7bc056810c83df 0x230a086c595008e))) (q (q (w 0x20dc2c981f5952a 0x19ec2e88a6707b6 0x2b24560860f0a1a 0x5d40568a651422) (w 0x7bc50184cd021a 0x168416882d3008e 0x6a4499846708aa 0x2b4564410d8b2a)) (q (w 0xcf603a890885b3 0x7d45b58ac10616 0x230c4cd85d9002a 0x7bc3598767015a) (w 0x4341b2c595008e 0xd9442782d305a2 0xb62086c2d305a2 0x115423382130a1a)))) (q (q (q (w 0x168449981a90ba6 0xc0c03c804703de 0x1654086830502c6 0x8a4334862485b3) (w 0x1d9c1b280ad0456 0x5ac0b182d90d66 0x434181830500f2 0x7bc50184cd024e)) (q (w 0x2f22023c595008e 0x4363e782450d46 0x29a2093c5a51465 0x49c3ea41ef88ce) (w 0xd9629685be85b3 0x17b4410849b88ce 0x14cc2df4625824e 0x1124411463988ce))) (q (q (w 0x166459c46598552 0x177c25f8c888cf7 0x286455146c58bc2 0x1bfe0ba8ac28dc7) (w 0x2a5a398c8870ab5 0x51c07a47478276 0x1df62008cf68ed7 0x230c2ec84ef0b71)) (q (w 0x1e0e05682750b1e 0x1f7e1e882611859 0x1f8615180d51949 0x2ae4158898b17fd) (w 0x2a044bc87bf0e52 0x230c2ec80150652 0x1134233846b0de6 0x1da43ca86b51262)))))) (q (q (q (q (q (w 0x11c5fd87b5015a 0x1bc424587b29017 0x20de0d681ce9047 0x1b8a422c53714dd) (w 0x1de2428c5e10942 0x30bc1c448538686 0x2a8a42cc5c51362 0x150c4a648678182)) (q (w 0x1782434c56f09b6 0x1372447c5c518e2 0x2e442e44891878e 0x2a422f88ea91cb) (w 0x1eac164887c9217 0x2ef4484492b8f06 0xc2c13582110e8e 0x1ecc0bc894b84ea))) (q (q (w 0x1acc05680471256 0x1ee23c8c7830f22 0xb6c10e82190a02 0x9ac2ec81f50c86) (w 0x1d9c359804704ea 0x1e0c09483db0ed6 0x252a321c791015a 0x3723c8c0ad008e)) (q (w 0x24ae16480ad1432 0x25b24a5c5af0b25 0x14043d7494d856a 0x9ac45d821d0432) (w 0x4a4356878504ea 0x5e40ba8163015a 0x1cda4b1c0471256 0x1ba413a826b18da)))) (q (q (q (w 0x24ac0b5896310fa 0x190e32180ad0592 0x1e441d783b10cf5 0xec632181290efa) (w 0x19cc23884350dc5 0x22942ec8a7103ea 0x5ac0bc827511fe 0x190c1ed877d0762)) (q (w 0x1e0c16483e701ae 0x20fa0fac0ad0252 0xe2c1c443b18a6e 0x2c243f4874088e3) (w 0x1e0c3e086438de6 0x11c0fa87b5015a 0x1b8c0b587908dc7 0x7d402387950d6a))) (q (q (w 0x1b8c0bc87908dc7 0x7d402387950d6a 0x1b8e24a876c83eb 0xc0c31c81271455) (w 0x7bc0938b5e8edb 0x7be182830302c6 0x2b4c0b1822b0c49 0x224a312c3050606)) (q (w 0xb7c391477d889a 0xf3c1c442df8e76 0x24ae0568ba68f23 0x7ba1b6c36d0b09) (w 0x21f43d541ef83ea 0x9ac39f82f310a2 0x21f601d837290a3 0x1eca428c8511335))))) (q (q (q (q (w 0x7d43c188510fd6 0x21460fa83048f07 0x72a3a4c45b0e91 0x1c420e5c7831612) (w 0x72c4e181f50f86 0x1e0c4388b09057a 0x1b6c0db8bf68397 0x113446189c30b8a)) (q (w 0x72c056878311fe 0x12ec5ee89bc8397 0x258e0bc885090e3 0x1e0c43a89c30e72) (w 0x1e0e3c180650396 0x1baa4b5c2f310b1 0x7d40e587830fd6 0x1e0e0b588508397))) (q (q (w 0x72a362c8030d89 0x11ac49841cb8f06 0x1a43f987c892eb 0x21440b1876c8fe7) (w 0x1da43ca86b503ea 0x1a23b6c0470396 0x82c17885150f9a 0x1d043e7880b0b72)) (q (w 0x7bc0b181750e52 0x1db42c7826b044a 0x70c4cd830310a2 0x1da43ca86b503ea) (w 0x72c02387830de6 0x1ad40fa862483df 0x11c0e587690f2a 0x11c0e581ef0e1e)))) (q (q (q (w 0x7d4473864283df 0x1ed405681ef0f82 0x11e02381cb12c6 0x17ba088c4c30221) (w 0x3bc39441cb8376 0x17ba0f7c6f301df 0x19720fac2750136 0x1a440fa42f1871e)) (q (w 0x196c2d28b7c83eb 0x304250840e871f 0x10d433c84b68c4b 0x33407484dd0c3a) (w 0x11f4553464380fa 0x19e61598caf0b8a 0x28f23b6c2b312d5 0x1e0e2e08c17091e))) (q (q (w 0x26c3cac4510fa9 0x1d1c37284d90156 0x1fa23e6c179028e 0x17d445d81f50156) (w 0x8a43f58b890f9a 0x1f360bc830b046e 0x2e0c3f389a90691 0xc94193840c9017)) (q (w 0x7d40da8b6e90a3 0x258e04a859283eb 0x1a361d9868d0aa9 0x30d24b5c39309e1) (w 0x68436249798276 0x26a613289431317 0x31da4e3c5a7162d 0x6b437c49d18462)))))))) (q (q (q (q (q (q (w 0x2dfc60d85b893e3 0xb6a503c5a1180a 0x183c32285bb0b4e 0x13640a38a7514fa) (w 0x11e43f2460f82f2 0x2e245be46458976 0x175c1088b329443 0x8d441b4a258ba2)) (q (w 0xe161c28540846b 0xb5414c82170ba5 0x1d2c24986dc842f 0x185216ac0ad014e) (w 0x24640dd854192c6 0x169c4d787dd0fd2 0x177241bc12904d6 0x57c5af49638976))) (q (q (w 0x26be5bf8303060a 0x28ce2df84610cb5 0x232435d4a479712 0x1752528c6b90572) (w 0x50616b829b0282 0x2b9a16bc4a9081d 0x174c18181a90ac6 0x103e2d08595124e)) (q (w 0x13e613d809909f1 0x294e2d1851d0b6d 0x1b7252ac1b103a1 0x132427b49ab9356) (w 0x299e3ee872a94b3 0x29a6015817701c1 0x1c4a1c6c59d0719 0x2d7c45f459d93c6)))) (q (q (q (w 0x2d745bf878f1042 0x144c04889e0917f 0x4444f829b0ba6 0x2fac09e4513842e) (w 0x4f61f183e115fa 0xc7a4f0c593146a 0xb9c4d949e39012 0x1e4c18f49b3819e)) (q (w 0x1044048101019e 0x41c08481e48083 0x41e2d6829b113e 0xc8418c819b0409) (w 0x79609489ba8213 0x196a14dc44911e5 0x18e65c48639024e 0x197444fc4370b25))) (q (q (w 0x211c2f685b9072e 0x23ce2d3826b0252 0x299a4ddc26b1336 0x6c43aa8bb31866) (w 0x29b62958ba894cf 0x2a3216ccaf105b1 0x6ac5364a6f8136 0xffc1b4836c94db)) (q (w 0x1f40ea436987f6 0xdb60bb802909ba 0x28241828c130605 0x2a060e58b6e94e3) (w 0x2a3637f8a6f14e2 0x2a4e07180750615 0x2a56053816b1036 0x16845f681cb16d9))))) (q (q (q (q (w 0xad408983b6952f 0x29bc54b87b91942 0x1edc167873b0592 0xb4454a86ed151a) (w 0x1abc3b1878905a6 0x154c5408688876f 0x14b432e84350ba2 0x16840d489330bda)) (q (w 0x1bb41db89230f72 0x1d8c3578a8d152a 0x29bc02381290f12 0xb3c39d82d105a6) (w 0xb44478827a876f 0x29c473830b05a6 0x4ac39d48f182d6 0x224c04c8b84951b))) (q (q (w 0x6c4139827b1636 0x2aae075865a954f 0x1abc23585bf0a5a 0x2dfc2f687890ec6) (w 0x2ac4553879c9563 0x4ec10c894e9563 0x253e18181cf03aa 0x2ade2dd8c530b71)) (q (w 0x15c42d284d505e1 0x14ac5ae85b90b7e 0x13561a6877e85e3 0x1bb439d8c4b150d) (w 0x135404c80b90fd2 0xf0c4eb87230a7a 0x21fc38444d58a2a 0x10ac28a8c3a8ae3)))) (q (q (q (w 0x1d442e484d50eea 0x4a44da44d58f6e 0x1dfe3f4826b0b76 0xe224dacb3d0f6d) (w 0x1f9c3ce4ab988ee 0x269c25c8ca88fcf 0xa3c3f18caa934f 0x2b264018280958f)) (q (w 0x2b561478ac704b2 0x1cea573c1b10e11 0x1bb457387dd129a 0x1edc3d7823d11da) (w 0x2ac43764ae78e12 0x3fe02380fe9563 0xc8418d82e71071 0x2c5e0a3840a960b))) (q (q (w 0x2cbe2d284510b6d 0x50c03a800d1805 0x37407183050616 0x267a5b4c27b02f2) (w 0x1b3c3f4873b05e6 0x1d8c3c4809916d2 0x6dc391499f8d5e 0x3d25b7c12b16db)) (q (w 0x1c245bc8201167e 0x2a1c1128211158e 0x2dbc37688ed02e6 0x2da4367899f0f4e) (w 0x1fa413d85910e76 0x1d8c357809904ea 0x223a4cfc1290f12 0x1c8c23287b90566)))))) (q (q (q (q (q (w 0x1c240758231175e 0x5cc3b186af176e 0x2cfe4768a870592 0xafc25081ed186d) (w 0x1ee4100888f0bc2 0x2cfc39d8919059a 0x5cc54382c90422 0x1d8c35786ed11da)) (q (w 0x223e17f855f0f12 0x2cfe249860516d9 0x8940d88ac70e11 0x17ba5c1c73b0fba) (w 0x443b186af15e2 0x164a5c2c7e90fba 0x2cfc04a87b90b4e 0x185c5c2879d016e))) (q (q (w 0x2e0c18581671816 0x9ac3f487dd0022 0x4a43c486af0e76 0x2e0e447811d01ae) (w 0x11344928bb30e45 0x2dbe5b782731126 0x2dbc5c2c94d0f71 0x223e4cf888f1706)) (q (w 0x1abc07887cd1709 0x1b3c3dd87890ec6 0x1f3c5ac85f4933f 0x190c201859296b3) (w 0x2d64074807501c2 0x2cfc3dc85a70f9a 0x1cec1358a5f0fba 0x29c10886ed133e)))) (q (q (q (w 0x2da43ce83050616 0x1b3c023817914de 0x1d8c35787bb111e 0x100e2af81290f12) (w 0x2436783b70fd5 0x133409484030b96 0x128449743b785fe 0xcfe5bc833e8807)) (q (w 0x1832321c1f51441 0x107c1fd460d8252 0xab416e8c7a8f9b 0x1ee44258722911f) (w 0x24be63d82bb056e 0xa2c164887b01e5 0x1cec3dd85ad125e 0x9940c8888f1286))) (q (q (w 0x3ce1db87510516 0x6dc28681e703f1 0x18fc39185530492 0x184c02f891f0d1e) (w 0x290c10b87b915e6 0x1abc13589190b5a 0x1d442af81290f12 0x229a0f3c1c3076e)) (q (w 0x1b9416b8cd3069e 0x5840a184db0f8a 0x21ec5798c231172 0x2f1a0a1c4a902e2) (w 0x16843dc81f9855e 0x5c40f3873b0286 0x1abc66787a70952 0x157c09487890ec6))))) (w 0xedc3a8828b04ca 0x3ce3ba80f30dda 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,1144037463540572278),(7,2271870063785038429046003443376148),(18,40134322102277),(19,900814489178906668),(24,9740061028098951421956),(25,9740205143287027277828),(26,9740205152083120300036),(32,4888595565030436109148655755403408),(34,8117414157133615890445),(35,5704785945),(37,1582216129874555527191914881269764),(38,12482723869),(47,14942214005766452543494),(50,16980353181),(52,11678236816),(55,14462814868921438257198),(59,756636626188566556),(64,132504641413273),(67,572010485097603104),(78,50583239335955),(82,184665178854596613),(94,6494033124650616791104),(95,35737148137480),(97,382823562593116179),(99,215425143324316050159313223684),(101,1252017190694215698),(102,1252047977422446610),(106,117658147291287),(109,990910679572709412),(116,53332622581777),(117,1787965338701504518),(118,4685981954812607651913),(119,1144000625471078444),(120,102814874124332),(121,596747552237057964427931598945),(122,4353854987594686259231),(125,207993875757661537067925028868),(127,116556756066369),(131,172876403707588198608537464229860567203844),(132,7121289991998519247001),(133,222849155454322850919979466756),(134,152464114477134587713085217838070407348240),(136,1148538865956675741),(138,986394433884217503),(141,56826376431345803499569292),(146,120960573808661),(147,8389353557),(148,119),(149,12550774941),(150,292758717542481928),(155,549474892626935839),(158,309517049565672166878296981508),(160,4686022498751911182367),(164,97318457319579),(166,12819243169),(169,119859385426076),(171,132503500562568),(180,184663529318678545),(184,436900845800628241),(190,50583239467028),(191,68725584339012),(192,1947304459941199242945950717706246),(210,1008911880453062808),(212,8523849836),(223,161631296618535),(224,46734747738180),(226,116556755902488),(229,1787965338432978950),(230,9371954912322101698678),(240,7583998029),(241,46734143529005),(242,8523497531),(244,8117522257818525302825),(245,90067113599800497725014028),(247,1143983578477330460),(248,68723436527642),(250,1787965338969907206),(252,1139516821147680944),(253,102816686661782),(254,12953551035),(255,1139532216055365696),(256,1582191376816757817121856574169094),(258,106115691405456),(259,1139531665762648237),(267,4686022498751911182383),(271,9335115467919967354944),(272,140200686092472),(281,202684525636100104),(282,62125427204134),(285,5704622085),(289,1582186420220897410657437207363590),(295,132503030833310),(297,132503030800542),(311,549504031429976083),(316,990910679571980324),(318,53330676506655),(323,104465953972377),(333,14966800539),(335,140200686092475),(362,9335047902372093435925),(364,309517049491862671485340532740),(367,707144313179947052),(375,14647097636780614238214),(376,2535581000295657500182211677397020),(382,531472589483319315),(394,1139540462862295213),(405,1144000625470939156),(411,11953868503918762827780),(414,382832908509061137),(415,16118471640268922196391131127700668422),(418,179226167279687),(419,179227241021511),(420,1638599),(421,1753287),(429,1139543211977121965),(431,1613865),(432,368660),(434,8389361741),(435,5704548381),(436,72846488485893228184600724),(438,3579082704007775592465),(442,8892235968219786322073),(448,14942340130748496445506),(449,139104060137629),(450,138554371694764),(451,139100973129901),(452,1786060),(454,4685981958111276752918),(455,119688268305301607734149186),(460,5435955659215982118030952747892740),(462,139104395690157),(463,1139531666501050568),(465,13423386765),(467,995408230208635053),(468,72846488485888830138253452),(469,10847217000577298186280),(470,139102516773052),(472,9335137999113988309020),(474,4169428084752130842692),(475,132497997045825),(476,139103053717532),(477,139102986395821),(484,101553901355202207348424720),(498,14942268070955837972498),(500,5704810515),(501,46734814511125),(505,3006759),(510,12483526714),(513,17114292319),(516,3099350261751699668998),(519,4686036000755170156606),(521,140202833797273),(524,557101),(535,123616244075262640916799494),(544,5704851501),(545,572010485097603098),(564,139102516633773),(568,1785933),(587,121504424173632),(588,76472823186837904404471964),(589,8389304397),(590,106114550341789),(591,1139532212229275676),(593,279807395243378250361010855942),(601,1135039056016220225),(602,14462814860124271362078),(603,12913288357382577635358),(611,1008928926708973726),(612,32946327961800135745257476),(613,1144036915530088606),(618,5132043907441508856365103849455713),(636,990910679572381732),(637,59379332751396),(642,16980353237),(647,139101912662173),(648,531485786106380338),(649,172883715516260219463066008886692905394182),(656,123315045777652445849600045),(660,279798025367241404392329682950),(672,20273120468047073679661132365432930308),(674,118211795796121),(677,508963388110798895),(681,13503521126143666995246),(682,13503584177088541573166),(683,14462814868371346866222),(685,16108085422),(686,17047609518),(694,1076422440596930608),(696,842268248342577192),(701,172883715414947219040473273012710898008070),(707,83022322073625),(708,31132976175407585912995844),(709,140202431144126),(718,9335119974268372779052),(734,68726725247027),(742,1139543211976794269),(747,69826371108926),(748,5704810516),(755,1751936540138848260),(756,14352044320389790793794),(757,1769950938648330244),(758,1024107),(759,1787965337157812228),(760,1805979735667294212),(761,14794766178158820032578),(762,14610172612439680614406),(763,1842008532686258180),(764,51132995239957),(767,3252489),(768,3318025),(769,3350793),(770,1139543211641249949),(772,508960090515644448),(773,14462598659850004201478),(774,8052418697223302950742622411472900),(775,2555893124389777437819011969785872),(776,3219805),(777,15089787958356128956422),(778,207993874909093293629307404292),(779,3252501),(780,3350805),(782,3252503),(784,6174711827),(785,7919689735),(786,1004385737951076422),(787,55615273706749051450089545),(788,46732264415257),(790,3252519),(791,62129789476909),(793,3350823),(794,3219755),(795,94568200839192),(796,14610384303065865404461),(798,1139540462392418461),(800,3350833),(801,309521885637862982272101326854),(802,77078356138425126873202833),(803,3350847),(804,2535571103424878000931331295461380),(805,25390246441303524050518020),(806,3252549),(809,172883050800909704340255580229150282219526),(811,1139541012483276844),(812,122608298713244),(813,14610298737421724516418),(814,2150173130585465956269840052797468),(815,3219821),(816,15053020595190753755202),(817,4686004472810408919062),(818,1134976933005123634),(820,314473947989597450677443067924),(821,14499618272979467206722),(822,92369446019100),(824,2751668243),(828,1139527816263868528),(829,51682885673030),(830,1080956277935153192),(832,1769965236795908102),(833,172883715516359265245638043606884773052420),(837,128105856704649),(838,311994743918519630106273644550),(840,1787965339372404740),(841,120409476784285),(842,72845197015620544632070284),(851,508960088569258009),(866,140203907621008),(867,121510330073116),(881,1144053408405364862),(895,62126769250321),(896,106115422945303),(908,508960089911697440),(909,15089733903615124357124),(920,131957435891899),(921,139102516633757),(931,34636696854548),(932,53332018831380),(941,990910679572062229),(949,531472590288969759),(950,140204712616109),(958,14832082995),(959,68727664713787),(960,5704663045),(961,1139540462392377384),(963,123708011561121),(965,123706736386201),(967,68727060668445),(968,132506252427473),(969,132504104607902),(970,20771337609745775615891122539720654852),(971,9408924951217490362525),(993,62126769553453),(994,436899197472735261),(995,119687235224565491083509766),(996,140203907334319),(997,140200686117008),(998,990910129816936596),(999,2271823009066154195719340926566406),(1000,8389492795),(1001,139104060448981),(1002,262470492037476332790507159556),(1003,2150158272886700103058918511525892),(1004,68725986533401),(1005,1139527816331083834),(1006,483364),(1007,1085495067303846033),(1008,9408803352378351247512),(1009,828759099802067089),(1010,8892344075504718184593),(1011,123709890019412),(1012,483348),(1013,53330676531225),(1014,409641),(1015,483369),(1016,108311895253074),(1017,1148550408681275536),(1018,53332488216599),(1019,409645),(1020,572010485164548127),(1021,3355811881),(1022,563003286043754525),(1023,19608344257925553685004196707114811398),(1024,8707709976289488380049),(1025,17114325136),(1026,193140408490553001469529890820),(1027,563009333223923732),(1028,12953575568),(1029,1148550411231879381),(1030,17114579137),(1031,72846599242925462586622112),(1032,12752068761),(1033,1139540462392541341),(1034,1507391),(1035,508960089106292781),(1036,436900846606229533),(1037,23576488659885076047331334),(1038,139102516641949),(1039,118761551200325),(1040,2150158270771006118235229424582662),(1041,9298154421375527026716),(1042,8892402627796627103913),(1043,8892235973168326844569),(1044,6198831172425498492968),(1045,8892344074404737130656),(1046,869297544030847129),(1047,72846082639502610793832584),(1048,1144053406190772350),(1049,797230050293841964),(1050,436895897662758932),(1051,4612122903879086178310),(1052,106114751733918),(1053,106114617516182),(1054,102816686530710),(1055,119860458913820),(1056,17114710209),(1057,828758550314819720),(1058,139104395993293),(1059,8389361723),(1060,8389607469),(1061,8523849773),(1062,1139529467276009625),(1063,69827377668125),(1064,64877025058838),(1065,9298059801251721961543),(1066,9371900862525074055197),(1067,139104395731117),(1068,140204712640700),(1069,140200283406486),(1070,106115422945430),(1071,869297544299389085),(1072,8892235968219987648648),(1073,34155032393462086570844166),(1074,8892344074403931488409),(1075,83019436843093),(1076,77076031272140709093048352),(1077,139102986444957),(1078,139102516682909),(1079,8302025737800751775897),(1080,140203840512219),(1081,140200350539951),(1082,139102986395805),(1083,828757450534666376),(1084,103366643687583),(1085,572024229395619902),(1086,70125372288515545213771921),(1087,102815948415129),(1088,120409141239965),(1089,64986884103286065670234272),(1090,16980344941),(1091,12617998511),(1092,69827377856604),(1093,58337681405925716353327257),(1094,572019282331623504),(1095,869297544232149145),(1096,508960090381090833),(1097,8389361715),(1098,6241755172),(1099,9335065917327674777753),(1100,106114751766686),(1101,9408924972659376513193),(1102,69825297104947),(1103,549504031967109170),(1104,40136872591377),(1105,1044931881915850888),(1106,14228324419),(1107,7449960516),(1108,508966138030858257),(1109,25692108772149784127643654),(1110,4685981958111478079550),(1111,1139516820946264224),(1112,572022030372397118),(1113,8302025743848535761049),(1114,69827377766429),(1115,8389607537),(1116,193137991266184144307630505990),(1117,311984466277949301900057903110),(1118,869299193029795985),(1119,2535580998481826044397798740434950),(1120,106115490078874),(1121,5704548377),(1122,1139531116543770772),(1123,14429913241),(1124,3959791657),(1125,328785314464317460),(1126,8892253984817319059613),(1127,139101979648157),(1128,6789194545579070529687),(1129,46734747664409),(1130,118210252054681),(1131,328785314934104084),(1132,436889298781052953),(1133,118210252177561),(1134,53332018798621),(1135,47834460659732),(1136,7583670308),(1137,631422266118201452809273442464),(1138,9335115454175669100602),(1139,35738288889881),(1140,508960090381426720),(1141,50583374045204),(1142,53330676416541),(1143,9334975842586549657757),(1144,38386272762113286467690502),(1145,37782474016164568025751580),(1146,35737148137504),(1147,531485236082171977),(1148,62126769414176),(1149,869295894763413661),(1150,56630687899686),(1151,6174711828),(1152,436895895515275284),(1153,7248453705),(1154,67626139820052),(1155,563003285439807508),(1156,46731391868936),(1157,436896998315237401),(1158,14647093138680357363716),(1159,1139532766214004890),(1160,7121289985950198505625),(1161,139102986403949),(1162,3221561352),(1163,68727664812061),(1164,68725986779165),(1165,6174711837),(1166,1144030862040604693),(1168,139104395952333),(1169,139100771557460),(1170,8117409660680814141588),(1171,572025880072405054),(1172,531478088451285062),(1173,5704851481),(1174,1085497265119142045),(1176,8389361684),(1177,8523849820),(1178,17114341545),(1179,68725986590749),(1180,508966138030923824),(1181,531472590490353686),(1182,68725651447876),(1183,106115489931421),(1184,884781),(1185,1148524020201029792),(1186,8389361709),(1187,121509256011858),(1188,8892375600152220139696),(1189,531483585405214770),(1190,140204712616093),(1191,1947304460243504520857998739079192),(1192,7121298999747529744541),(1193,50583374045213),(1194,1220649),(1195,116558433329173),(1196,534850550051423522048869318800),(1197,869299742717722664),(1198,1139531666635063469),(1199,7969961822620572319776),(1200,12550865040),(1201,140203706294491),(1202,50583374045252),(1203,2576128491667288936085706539925510),(1204,62129654865929),(1205,7248519245),(1206,17114300603),(1207,1085498365838729361),(1208,5704622105),(1209,65289410679062857581273236),(1210,68725181227028),(1211,4353895524389714444311),(1212,34636696854536),(1213,62126769283089),(1214,5704736797),(1215,2535563667321644988449677518094340),(1216,869297544769118365),(1217,1947346554134476421414485649195014),(1218,1582186419313723367543556622385158),(1219,139104060145757),(1220,131399223705680),(1221,1148550411231699105),(1222,15053110669932885622814),(1223,50583239426073),(1224,14647097638431291236358),(1225,869298094726316192),(1226,92369177583640),(1227,118209178165392),(1228,8389304349),(1229,5704663065),(1230,106115624067225),(1232,999917878962077849),(1233,869299194304921753),(1234,11544100901),(1235,72846082657524706891604165),(1236,9408924968810079256745),(1237,1139532214645030940),(1238,12550865071),(1239,2535580998482194983793320066785286),(1240,140202565394622),(1241,12953313433),(1242,131949919182950),(1243,549504031967060027),(1244,139102516519069),(1245,37782473989136372721745945),(1246,140202833830078),(1247,16980386013),(1248,4462595626620964407949312500580373),(1249,5704736793),(1250,14647012054643261980678),(1251,20771479539566141307234877989118689286),(1252,20771479616322655426023469252228661254),(1253,864793388741296153),(1254,5704589341),(1255,67703387880463462759006212),(1256,1080956273908129837),(1257,26391299301384),(1258,1941540),(1259,508966136890007597),(1260,7583670313),(1261,7248125993),(1262,17114316895),(1263,35738289020969),(1264,2535603293493267216011722309910534),(1265,869295894964732048),(1266,2271904729128194741340886767108102),(1267,531485236081975343),(1268,184668477859241989),(1269,328789163828871193),(1270,16980476117),(1271,2576128492272046993798200480104454),(1272,864783491727204389),(1273,1139543211641413805),(1274,5704851492),(1275,572024230469492798),(1276,172882219932017626141809767078320173989894),(1277,123314344747336099095494722),(1278,572010485097562141),(1279,572019281995743291),(1280,25994783020972103023345680),(1281,1008876143438897217),(1282,118477608307068424572575750),(1283,21104029996752860758397020378690199558),(1284,119688341966159519812812806),(1285,3020234772),(1286,139102986281117),(1287,884777),(1288,1677885447),(1289,1941545),(1290,16980344873),(1291,119860459208768),(1292,1556503),(1293,11544100972),(1294,3959660569),(1295,1148480034634719280),(1297,4686004451915929427988),(1298,172883050740072379654446714704344276664326),(1299,53332421550100),(1300,7584178212),(1301,20771013044145257318815120054573842438),(1302,572024230469492830),(1303,463897153052680200),(1304,5704851497),(1305,980486294030858289695934758978),(1306,598021),(1307,572019281995767867),(1308,1085478023464296606),(1309,14610330273065281896514),(1310,119860459012136),(1311,118781131146668675716104228),(1312,572022031445876783),(1313,572022030372134943),(1314,67078128689202),(1315,980486294030817753450192322605),(1316,572024230804463647),(1317,25994340227052891329839108),(1318,382851600072499204),(1319,463922444504834121),(1320,76471679385110445937877016),(1321,8389484636),(1322,2751774728),(1323,64878568857667),(1324,32946327961781993803399172),(1325,35738087710761),(1326,72846082639509757820739720),(1327,35738087579673),(1328,62126769381408),(1329,46733203939353),(1330,5704802324),(1331,1135012669750247465),(1332,436889297707253777),(1333,4563820565),(1334,68727060406313),(1335,204819),(1336,980486898678109419361502625798),(1337,508960090515742797),(1338,6510207008),(1339,508942496181854240),(1340,6241820713),(1341,548900),(1342,2147688455),(1343,84023517447329088113098760),(1344,1787965337627672582),(1345,328785315336847385),(1346,571992890763747369),(1347,53330676531229),(1348,67074370527258),(1349,508960090381066257),(1350,95118292729914),(1351,335892),(1352,5704589337),(1353,292751569643012113),(1354,193138595802826875925367562246),(1355,314474552489369214342236618758),(1356,436883800551792660),(1357,884803),(1358,139102986403881),(1359,17114710079),(1360,53330676416537),(1361,51682885672982),(1362,131956026736752),(1363,14295212073),(1364,9335119974268373172288),(1365,262470492037476332792050851846),(1366,119860996178004),(1367,62126769553449),(1368,85770296410153),(1369,3355680793),(1370,138553096503420),(1371,123315045836203089296113709),(1372,123709890928844),(1373,26391030734853),(1374,663550369827195340507324743684),(1375,104455752327176),(1376,119686534126683053747281926),(1377,62126769307665),(1378,531486885618180166),(1379,140199545086105),(1380,17114267792),(1381,8389533755),(1382,6174711875),(1383,92366560567303),(1384,4686022498755535527998),(1385,35736879570961),(1386,140199343759513),(1387,1080966726516867100),(1388,52291834660588823316520984),(1389,193138595101778540781050658822),(1390,38387564232380474206789669),(1391,5704589317),(1392,1144000625470963753),(1393,69823350825001),(1394,72844901854204564517593152),(1395,77078356133920974066991169),(1396,1013430876934242385),(1397,8265010643660253265948),(1398,4353895523839958990921),(1399,8388976681),(1400,696339),(1401,572024230268117079),(1402,8892199942721302167709),(1403,1148482783078506566),(1404,8389533788),(1405,8389492787),(1406,32039744327098153717252100),(1407,7181017129),(1408,8892344072205713907872),(1409,990910679573168328),(1410,869298094524932256),(1411,2292182183344911946520479297224708),(1412,139103321940125),(1413,3355607045),(1414,680108420758151238),(1415,215510050996295),(1416,69825498456095),(1417,139103322153148),(1418,436865108451442708),(1419,4353823459647240265750),(1420,16108085439),(1421,557097),(1422,1139531116745236680),(1423,1085497816955330684),(1424,572010485164728400),(1425,139102919499964),(1426,1139540463197724829),(1427,139103322218700),(1428,1139534414541717677),(1429,572022031244836955),(1430,1139531116745236628),(1431,68726725288027),(1432,14647012051893341962244),(1433,2576170576490284032236265043787782),(1434,172882219830605574496700169146098136514566),(1435,14647043595235762790406),(1436,531476438915391558),(1437,1613932),(1438,8523849841),(1440,139104328581292),(1441,120960776314901),(1442,508960088569225241),(1443,572019281995948105),(1444,218256145448999),(1445,118210453528729),(1446,69826572509254),(1447,463918595744276488),(1448,1252017190694215701),(1449,8389533737),(1450,1135017065582338089),(1451,4685981960860659884105),(1453,2576145827663652890332513010057222),(1454,8389533803),(1455,20771479569277307081933198623699615750),(1456,58337054131051667529572416),(1457,21103644591356310488466182758950109190),(1458,1769950940862922756),(1459,3221561382),(1460,29319329115003567388917766),(1461,193138595101778540780715032580),(1462,11543560229),(1464,972894625889992754),(1465,2150175607069896720337866078683142),(1466,6789090952341407989793),(1467,38386272762113287273029638),(1468,53330676359185),(1469,139104395681965),(1470,119688268377364150849486914),(1471,8389353501),(1472,8389402715),(1476,8389484589),(1477,215507366379559),(1478,19948973304261589440970756),(1479,53332622319625),(1480,1139532214243139642),(1481,69826572509222),(1482,1080959028861730874),(1483,7248314409),(1484,47834460659741),(1485,11216124826914795069456),(1486,237587),(1487,9335119975916029411356),(1488,64878098653231),(1490,8389533732),(1492,8389492772),(1493,6510256157),(1494,1220644),(1495,119687235224564391571881990),(1496,120960776314916),(1497,1024045),(1498,11953981098307493601284),(1500,7969822189595405746312),(1501,7969754636151153696904),(1503,925741),(1504,4612037335484622675974),(1505,4686022498754461417503),(1506,140203907358895),(1509,7822284272946888998961),(1510,15906537669),(1511,17114292408),(1512,572025879736934462),(1513,8892375593004522053808),(1514,572024229798092847),(1515,12953542840),(1516,963874786211225752),(1517,17114267823),(1519,3355811860),(1520,9335038906727107461268),(1521,17114710203),(1522,9372031484511957418158),(1523,572025880072536158),(1524,572010484829044798),(1525,32039854985041848588976134),(1526,14610384323408105685058),(1528,436899746289295377),(1529,779209057398898712),(1530,1139540461855711389),(1531,1139514622123278364),(1532,1941701),(1535,139652608131198),(1536,118211795812505),(1538,35736879603729),(1539,1144036915731415198),(1540,1135009920971669548),(1541,980477830443131674390876635142),(1542,1842008533156143110),(1543,119860459044908),(1544,12953542825),(1546,262470492037476334439774601220),(1547,139104060399829),(1548,999920078253678749),(1550,855786745148711066),(1551,8389402701),(1552,8117540287063126081677),(1553,572024230804963375),(1555,68726725288021),(1556,1787965338365960198),(1559,16980222140),(1560,2416156697),(1562,283744370790965256),(1564,990909029432852621),(1566,8855446054062535483441),(1567,1139532766213791901),(1568,1139527265568399444),(1569,131952670539813),(1570,12953567401),(1571,995412078767349824),(1572,2576175533691123951939647688777756),(1573,12617998399),(1574,486424496904159273),(1575,1941549),(1576,483373),(1578,35737349365785),(1580,1139527264494059564),(1581,69823350923296),(1582,869298094726381728),(1583,1941572),(1584,68725651447881),(1585,220702223016165384),(1586,139104060186811),(1588,12818325552),(1591,1139531665762721980),(1593,2147688453),(1594,1139527259594784796),(1596,9372085521654668328988),(1598,139101174481083),(1599,16980123835),(1600,571991241496346650),(1601,62128917061649),(1602,9335047913369357680668),(1603,684579032150540312),(1605,140203907539088),(1607,1787965338365771780),(1608,17114292335),(1610,139101174309021),(1611,905319193217540233),(1612,72844901930765760330514476),(1613,9372085521660507684990),(1614,1144053408405823614),(1615,139102919295133),(1617,1139531116543377477),(1618,17114292374),(1619,1080987064260837472),(1620,119861063262405),(1621,140199075192976),(1622,990911779286196425),(1624,16980287676),(1625,95668317429913),(1626,783719254499467401),(1628,106114550341785),(1629,1148536115231572112),(1633,140200686092441),(1634,9298028311789867204636),(1635,38386973792431835131109382),(1636,123156845821989),(1637,79791797634489647120973828),(1638,11275124786),(1639,14429790361),(1641,21103969179244888091607775611196112962),(1650,83418980732527781374738439),(1659,117655663714311),(1666,119686534126683053747314694),(1668,963840147165290563),(1673,53332153114653),(1689,64877494984711),(1691,7379400247656378327068),(1701,105015911235728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2292840 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21820a1c8bd1955 0xa2c41341e7807a 0x1eec07983b70ea2 0x3ce1db87510286) (w 0x85c0a089e50ba5 0x4a43c486af0532 0x202403582c90abe 0xb7439d85ad04d6)) (q (w 0x1d4407982e90f76 0x141c5f240f3876e 0x1c8a0a1c3d700c6 0x23ec124c73b18a2) (w 0x1cea16bc28b1302 0x1f643dc8a1d03f2 0xedc3a8828b04ca 0x1bb4079c0f30d9e))) (q (q (w 0xb5e1db875105ae 0x1bb40db82b70e45 0x1cec13580f304e6 0xb5c18f832105ba) (w 0xedc3a8828b04ca 0xb5e15d891081e7 0x195a31fc7cb1975 0xa44084468f88fa)) (q (w 0xb8c26684988dcb 0x1ee224cc3b70ea2 0x1e740598499120e 0x1bb407987090362) (w 0x1f6414686ce8933 0x1ee23e5c3b70ea2 0x1bb424c87cb1962 0x1f2e0d88c308933)))) (q (q (q (w 0xc62413c0f30e12 0xedc3a882e30932 0xedc14687508933 0x218441386ce90c3) (w 0xe2422388c0904f 0x22d43dc85c5185e 0x12643dd83b70ea2 0x52415244998dda)) (q (w 0x1e4c17082550636 0x126441383b70ea2 0x16f43fd42558dda 0x14bc23280f30e12) (w 0xabc15587b90e46 0xedc3a886ed04aa 0xb86134820484ab 0xab413481951325))) (q (q (w 0x1ee45d982de8933 0xb7c29b8bf485bf 0xedc3a886930712 0x95424c8255052a) (w 0xc8212ac3b70ea2 0x1cea16fc31b05c2 0x1c240d882550fba 0x2a6445d40f381e6)) (q (w 0x239c47886ff045e 0x1e243b186af0616 0x9560b680f30f6e 0x11940798af90f6d) (w 0x1bb41dd87b905c3 0x20e418f43b78256 0xb7413f80cf01ca 0xa3c0948bcf0012))))) (q (q (q (q (w 0x2642668a0b0e12 0x1d42072c3b70e46 0x39436786a718fe 0x3cc3db83b70e46) (w 0x14ac57d827481cb 0xedc39180e50f72 0x39604c80f30f6e 0x9ac1dbc09904e9)) (q (w 0x812072c0e50e76 0x1266190831b04ba 0x196a2dec26b17bd 0x72c51446938396) (w 0x196c19a8b30904f 0x1d8c3578a2909ee 0x17bc31c48618f12 0x176400a827a917b))) (q (q (w 0xdc56445d9816a 0x51c4104907851e 0xc04474860908a2 0x19ac2ab48e9845e) (w 0x2d740d485bf08c2 0x11942df4557965e 0x172415c87229223 0x257248fc5150a4e)) (q (w 0x13d40db87230572 0x28ec27844f5923e 0x2e7427b87c50396 0xca427a875102e6) (w 0x1d8c35783f9165a 0x39417087b90f12 0x206a27ac0f30f6e 0x320c304822f0956)))) (q (q (q (w 0x15ba3e2c17311da 0x5c40b08b5b144a 0x3b4254846309b6 0x2102076c3c313fa) (w 0x3b43dd891f1312 0x1dd41e187c50ea2 0x1d8c35784f50856 0x1ee43e687a70f12)) (q (w 0x3cc3db80e505c2 0x2cec46240ed8252 0x14f40b8c38902c3 0x17240db872309eb) (w 0x1d4448f82af09e6 0x29c50e873b04aa 0x1ee43db80ed0d9e 0x3b607280f305c2))) (q (q (w 0x9562fa88271041 0x3b60768bab0f39 0xb8622e8523100d 0x1d44170886b0f71) (w 0x3b43768047015a 0x330a170c0f30f6e 0x3c439d47cd8576 0x209e56a8722900f)) (q (w 0x2b9a435c9131281 0x247e3dd80f3099a 0x1b3c3dd886b104d 0x209e1708751123e) (w 0x922435cc510e75 0x1bb441382bd056a 0x3b437687cd01da 0x92617086cf0f76)))))) (q (q (q (q (q (w 0x1cea170c45d15f1 0x222c07882c91902 0x6c413887230e12 0xfba3e6c105036e) (w 0x28a41f585f90fae 0x4bc08284430f9a 0x28c05a86cf0322 0x1e243b186af015a)) (q (w 0x172c0e682bb01ca 0xf9c1248129099a 0xb843dc80ed0dda 0x2182082c0f30f6e) (w 0x1edc51384f70666 0x109408147cd81e6 0x1f5e0c88291007a 0x9544fc81770679))) (q (q (w 0x16b45208a4304de 0x1f5c3d3433d8252 0x79419e83db0d9e 0x1dd41c488810e76) (w 0x1d8c357832f09de 0x3cc07287b70f12 0x6c4384825711de 0x73415d81b70e46)) (q (w 0xf9c09484cd0b96 0x73607686ed0f72 0x73427883e9160d 0x289c3c487630d5e) (w 0x92408287cd0376 0x3cc3db82e10f72 0x41607987b703c2 0x1454293863d0e45)))) (q (q (q (w 0x3b437680f30f6e 0x22dc2d38a8c839b 0x3b43768bb30e46 0x13520f0c0f30f6e) (w 0x1e740f087b901e6 0x182401a4249820a 0x2dac2fe8979028e 0x2a8453782110bd6)) (q (w 0x92436781790fd6 0x1d8c35787511152 0x6c407987b70f12 0x6dc39182bd0376) (w 0x7843dc80ed0dda 0x95c47781708493 0x1c8c38482bd0492 0x1bb407281b70362))) (q (q (w 0x1ee4082879d01da 0x1e72072c4f303c2 0x7843dc8105039a 0x202414040e581ca) (w 0x41610282a081db 0x2be20b8c0650dd9 0x3cc3db80e5089a 0x1ee428280e481e7)) (q (w 0x16b428941cd81e6 0x1e7448d817083c3 0x113407987b9039a 0x221c65c40e581ca) (w 0x5c615c882d01e7 0xa3418b82871131 0x92659385c4839b 0xb744d68787063d))))) (q (q (q (q (w 0x3943d789c30e76 0xcf636780470ea2 0xcf45df82570e45 0x1b3c02387510f6e) (w 0x26a40a180ec867b 0xcf413280e50f5e 0x11c3a8892b0eea 0x26d43dd40ed8d9e)) (q (w 0xae459482488287 0x1e72124c0e50f5e 0x26e437640ed81da 0xcf639186cf143a) (w 0x1c8c19e83bb0e75 0x3943d78485177e 0x17345b6433d8f6e 0x1ebc50e87dd0dda))) (q (q (w 0x1c8a26ac6cf01ca 0x1bb415980a706c2 0x135439d8b090b8a 0x1ebc24286cf067a) (w 0xb4c29444d581ca 0x1f3626a80ec8a53 0x1d8c13a80a711e5 0x9ac1f386cf0f12)) (q (w 0x1f343dc80ed01ca 0x1f342dc87b881db 0x1f5422c89308faf 0x14b4537827b0376) (w 0x1bb4413c0a70a3a 0x1f5c29787230256 0x1b3c3c487630d5e 0x3b439d87cd0f72)))) (q (q (q (w 0x1bb43fb80f08f9b 0x1f342c78275014e 0x3b6076873b0d9e 0x1bb45bf878f1555) (w 0x1c8c565873b0256 0x1d8c3578a6d16ba 0x2efc39147cd8f12 0x1f3419e87b88faf)) (q (w 0x2c24376433d8abe 0x9ec39d80a70f9b 0x3943d781ab1192 0xd6c39148618d9e) (w 0x1ebc19e87b710c2 0x1c221adc70901ca 0xd6c3dc8861954e 0x2a44384488b81da))) (q (q (w 0x1b3c445879d01da 0x222e145870881db 0x22a607289bf0f5d 0x222a3ebc2b90fad) (w 0x171c28a84f30362 0x1d4407687b70fae 0x1c8a3ebc6cf008e 0x1f5c4f9891b92e2)) (q (w 0x22a436780470ea2 0x1bb43f48a8c8faf 0x2b43eb87b912ea 0x1f5e367891b0d9e) (w 0x1eba454c1ab1115 0x13a248dc0e5137a 0x1e4607287af0f22 0x10e04681d70085))))))) (q (q (q (q (q (q (w 0x1c8c05388a904f5 0x10c02880530dda 0x16142c0855900d2 0x20ac07686cf079e) (w 0x3943d787d70f3a 0x246c3c884bf0712 0x3943d788e30622 0x203c2f1404381da)) (q (w 0x14ec4a0872283af 0x75c25d83890a2a 0x10e07287af0086 0x3943d787d70fcd) (w 0x75c4c5804283af 0x10e17480e50f5e 0x142a188c2230ab9 0x1a41ec85830516))) (q (q (w 0x3943d7815b0622 0xb94076830f0086 0x56c3f2880882b7 0x1ebc3eb879d1056) (w 0x12e41c4415b81ca 0x1e7420d8b0109ce 0xc3e07287af0fae 0x1a2437681f51931)) (q (w 0x1434669855308b2 0x1d8c3578c230ba2 0x16842af86cf0252 0x7d61cb80430f76) (w 0x29c3768c491931 0xef41ac84071196 0x7d425084af09d2 0x1ee42d089330b72)))) (q (q (q (w 0x1d8c384835b005e 0x1dd402187bb0f12 0x1ebc3eb879d1056 0x1e9c0ad86cf01ca) (w 0x10e076828b061e 0x1b3c50e88870e75 0x1bb407687870626 0x1ebc0eb80430332)) (q (w 0xcf4445404381ca 0x1e7407680430f6e 0x163c45b40438fae 0x23cc40340ed84ea) (w 0x3b405386ed1766 0x1b3c07287890ec6 0x1d8c47940ed8fae 0x4743eb80e50f12))) (q (q (w 0x56e5d98723151a 0x8442c8876b1529 0x4a462a827511ce 0x23c43dd41d7814e) (w 0x1ebc07687b71016 0x1bb40eb87a701ca 0x1b3c021875102b6 0x1e7435787630f12)) (q (w 0x13543ce40438fae 0x10e02187b90fae 0x1abc3f485130fb9 0x16b413581290ec6) (w 0x25f43ce40ed859e 0x173429c86ed0fa6 0x56e07287af0e46 0x1fa40598b250dd9))))) (q (q (q (q (w 0x1ebc39187d30f3a 0x21c41c441d781ca 0x56c0eb853d03eb 0x1eec07287af0e46) (w 0x1e2c27440ed81da 0x12ec4b185590aea 0x3144076415b88f2 0x11043ba40ed8e76)) (q (w 0x19141c4848910de 0x1ebc02186c5033a 0x35c0e287bb01ca 0x1f320ebc79d0086) (w 0x3943d782750166 0x12840658aa2861f 0x17c43d385e10c3e 0x176420982f30276))) (q (q (w 0x23e4187826d0f86 0x1d8c35781d70f6e 0x35c0e287bb01da 0x3943d7879d0086) (w 0x21140ad838883af 0x56e02180e50f5e 0x23e40ae8ae913ad 0x1eda187c0e50f5e)) (q (w 0x10c214830f02b6 0x1ebc3e98515090a 0x29720adc1d701ca 0xfdc1cf803d134e) (w 0x1d8c3578b770e12 0x121402184290f12 0x1ccc37680e50f5e 0xb44294430f81da)))) (q (q (q (w 0x1eec18787b70f86 0x1abc39986ed02b6 0x75c07687890ec6 0x39458987ae82b7) (w 0x3b40ad87230566 0x30bc1ce81f483af 0xacc0eb81c50f76 0x1ebc076815b0e46)) (q (w 0x3b602180d701ca 0x3b43dc8763081d 0xa8416482f30f76 0x3b455887b882b7) (w 0x56c16380430ae2 0x16ea0adc2ff01da 0x75e139858f14f2 0x3b43dc8aa70f3a))) (q (q (w 0x3c20fac7090362 0x3b43dc815b1766 0x56e2d3877e81e3 0x1ee4078873b0f3a) (w 0x22dc3db42c781da 0xf4667834b105e 0x3c439d85a703ea 0xb1c21480ed0f72)) (q (w 0x7d602180e50f5e 0x333c28e89e10f4d 0x4a43c486af0b72 0x1cec2d3826b0086) (w 0x1dd407687b901e2 0x1ee4163886103ea 0x2bc445e40ed81da 0x4ac0ad873a81e3)))))) (q (q (q (q (q (w 0x266437680f10e46 0x17643c487630d5e 0x1ebc214879d01e3 0x1d420fac04301ca) (w 0x7d43dc80ed0492 0xb1e1468c5c8493 0x67c464873b055e 0x1ebc07687510086)) (q (w 0x98c102430f81ca 0xa4415781090636 0xc3c384886b04c7 0x7d43dc82490e46) (w 0x1ebc0768751033e 0x1c8a0fac04301ca 0x20e444c870914da 0x1ee2124c0ed0ea2))) (q (q (w 0x20244ce40f181e2 0x18402180ed0ea2 0xa344a18142861f 0x10c0768751033e) (w 0x9242af80e50f5e 0x2ae20a1c7b9061e 0x3c43ce81f51602 0x1d440cf81430f6e)) (q (w 0x3943d7804301da 0xa4413289e281e3 0x3c40fa88b307b2 0x1ebc0768751033e) (w 0x50c3db804301ca 0x92414680408493 0x3c4459886507b2 0x1d440cf81430f6e)))) (q (q (q (w 0x3943d7804301da 0x225c666404183ea 0x10c1358c510e46 0x1ebc07687510082) (w 0x284c38440f181ca 0x1cec15782630b8e 0x104021819f01e2 0x3943d780ed0ea2)) (q (w 0x10407287af137e 0x20e418682868083 0x3960558b0a8087 0x3b6279801509e1) (w 0x3c628383d710f9 0x16fc07285a50c91 0x17b453788930b76 0x7d60538b148287))) (q (q (w 0x9262568a4909b1 0x1482131c0191495 0x16e442381f10876 0x120455241f18b4e) (w 0x7f43a9430d874a 0xe941fb430f8e7a 0x4ac0a943118742 0x4240c4889882a7)) (q (w 0x304439e41098932 0xae466482768627 0xd6e0678068867b 0x22ba1d0cc7f0e71) (w 0x2cc14686eb11f6 0x9ac46482770e42 0x1ecc1d0879b0f66 0x20221ebc1b10d9a))))) (q (q (q (q (w 0x101e18d832104d2 0xa344a14413851a 0x110615786e48877 0x104c18c82e51971) (w 0x1bac059833c88b3 0x110439c826b05ae 0x1e6c148826508b2 0x32e4468883a85af)) (q (w 0x27fc020433d8522 0xc7c16482e90f6a 0xa4416b87b1067a 0xa1a16bc4410e72) (w 0xb5c41c828785ce 0x1b341eb87070522 0x9ac1d042d78f66 0x1e6c05687b304ea))) (q (q (w 0x27541c142d785ae 0x1bac3f787390362 0x1ecc3cd8a8f0166 0xaf429e850e8707) (w 0x1ce21d0cc510e42 0x1ed43d983a1129a 0x4a416b874f1406 0xe863cd80b30dd6)) (q (w 0x2cc37580650b81 0xe863d983a10f36 0x9ac1478bcf0e71 0xe0c38383a104ea) (w 0x11c50186cd0f6a 0x4a43cd82d70e9e 0x150c11c856a85af 0xe0e3b68be30e42)))) (q (q (q (w 0x6fc120862d14e1 0x2f5436685010ad6 0xe0c3da80090a92 0x1fa439c82750b1e) (w 0x1ec417f86ad0f0a 0x1ccc37543838252 0x28dc3668739014e 0xbfc09487b50012)) (q (w 0x8e450f87c28743 0xf5c27a872087af 0x1ec41c180990742 0x8540fb43838a2a) (w 0xf5e5df87b08743 0x1722220c2cb139d 0x57c18244d58a0a 0x273a287c2cd09eb))) (q (q (w 0x444bd8303045e 0x27c28784410a1e 0x1ce43f487dd0022 0x1bac4bd84d50566) (w 0x1ec41eb87210c7a 0x1ecc02081c30706 0x2e84181438385ae 0x4a4287881b0596)) (q (w 0x110629c89ec87af 0x1414289c9d50b81 0x11043908521836e 0xe0e16b87b30706) (w 0x286a294c2b51025 0x15c64f685150a72 0x9b4039800b139d 0x9ec0ea82190276)))))))) (q (q (q (q (q (q (q (w 0x1f0c47a87fb046a 0xe1c39c400b8356 0x2abc16487ed04d6 0x1ec461e800b0e42) (w 0x1ecc1c187070ae2 0xae426a400b85ae 0xdbc28442359426 0xfdc14581d903b6)) (q (w 0x95c42b84f10652 0x1c1c15c85c90a2a 0xb5c3a78505046a 0x32c211ac00b0f66) (w 0x1d3c4648739055e 0x304462887388707 0xc6c128814889ab 0xabc0fc82dd1182))) (q (q (w 0x135438345058516 0x1ecc390874f0706 0x2e11a800b05ae 0x1e4a11ac33309e1) (w 0x15aa0c4c4590312 0x33c4ac42d78a86 0x135623585be8707 0x2a2b8c21d0aa9)) (q (w 0x16e22e6c7211766 0x29c13a858f104e 0x1d8435686eb0c8b 0x192a357c00b0f0a) (w 0x13c453781430726 0x148c0238ba50376 0x1b3e09585cc8d8b 0x1d8436789bb0e71)))) (q (q (q (w 0x1abc08e800b0f0a 0x1b96653800a8d5f 0x16cc17f82c30405 0x14542e6825b0016) (w 0x1ce400585a70b72 0x1bb60ad88f28587 0x1e143b082c3023a 0x169c372800b0e72)) (q (w 0x245e7800b0e72 0x4a417f86af0d9a 0xb0e35786cd051e 0xc5a372c04f1011) (w 0xadc49f47098516 0x1c862e682c30e9e 0x1c8e5ed887900d1 0x1ed400585150351))) (q (q (w 0x95c155829f0406 0xa7e2e682c30e9e 0x14b428e80af12fd 0x9ac2d385b904ea) (w 0x2c3c287610d5a 0xa7c39c87210dd6 0xb0e5e2863e853f 0x1c86283803b03b9)) (q (w 0x13fc32d821b1691 0x2a39dcac50a06 0x1d3e3cd80b312ea 0x9bc2f68adf0fa9) (w 0x169c2dd812708ce 0x1d8435686cf0e72 0x1c1c2cb800b0f0a 0x1d3c375879b053e))))) (q (q (q (q (w 0x8645b3426f8082 0x1c1c5a9800a8d9f 0x6c45e046eb853e 0xa3422c8aeb0e9f) (w 0x1d84356800904be 0x17340f6800b0f0a 0x1bac3d8829f0e0e 0xfe43be82728013)) (q (w 0x10ac0d884f70652 0xa7c383826f0016 0x116435786cc88b3 0x173608e80ba88b3) (w 0xa7c383895508b1 0x13fc648800888b3 0x165c01783510d9a 0x6c427b87dd0e72))) (q (q (w 0xa7c38384590ee6 0x322c1e883888013 0x50a357c6eb0f62 0x1abc3da85d1086a) (w 0x19c43ea84330b4a 0xd0c3d285450d9a 0x15f42c2854309fe 0x147400481d5044a)) (q (w 0x283c51a85150a5a 0x1ab42cb850b0362 0x1ec413787850ec2 0xa7c383800b0dd6) (w 0x2622c83490ee6 0x1644bc8305048d 0x2e070826300ba 0x1e431d8ac1048d)))) (q (q (q (w 0x260048040848f 0x28aa084c2ab0211 0x24cc22884611622 0x29f456d8b6884df) (w 0x5e4185823714ea 0x11662e784d8853f 0xa7a2becc090e7d 0xc2c3f582111622)) (q (w 0x1d1c5e1429f82f2 0x2e3c61188b88d5b 0x1ab413184a910f6 0x38c13d858f001a) (w 0x2874053816d04ea 0x36537812903ea 0x1712356cb530f81 0xacc357cc2f1936))) (q (q (w 0x233c5ff46cd8e52 0x1c1e0898c1c8dd7 0x190a39cc5ed1465 0x190e3b286b10f1a) (w 0x1c323a8cbcb0f3d 0x25e23b0c73f0fde 0x2d7c05585ff006a 0x1fac5b4838f11d2)) (q (w 0x5e453a8a7d0616 0x1d8e641845108c2 0x2ac53784610f29 0x5e453e8a7516d2) (w 0x5e453a8a7d0286 0xebc1d984fe8287 0x1dae28a8c648767 0xece02081290765)))))) (q (q (q (q (q (w 0x1db63cb8bc50939 0x22213c4270011 0x121400441998332 0x10a62148008890b) (w 0x22246c48d0011 0x64c0044197832e 0x121e24380088327 0x221e5c3cb0011)) (q (w 0x122c00444898912 0x120e24180088917 0x221e7c3cf0011 0x12ec00444bd897a) (w 0x12fe25f80088977 0x2226fc4df0011 0xf5400443d387a6 0x1386270800887ab))) (q (q (w 0x221ecc3d90011 0x1084004442d885a 0x108e21180088843 0x2220dc41b0011) (w 0x11dc004419f833e 0x11e623c800888ef 0x2223dc47b0011 0x63400444b98972)) (q (w 0x62e0c58008831b 0x220c3c1870011 0x67400441a18342 0x13b62768008833b) (w 0x22271c4e30011 0x13a400444e789ce 0x1396272800889d3 0x131a004c4eb0011)))) (q (q (q (w 0x13340d244c7899a 0x10c62668430834b 0x32120d3c4cd034d 0x11fc60c44cd890a) (w 0x1dce1458b0489d7 0x6223bac59f15d9 0x6c5c64189851a 0x1dfe17f8b608efb)) (q (w 0x85a0a0c5ad0281 0xebc50042178b5a 0x1e1617f8ae4875f 0xe22313c59b0c4d) (w 0x1e26244878788f2 0x1e2e216819f09d9 0x1e1a3c6c4850b89 0xfea3c3c5c5185e))) (q (q (w 0xf9c07f4791890a 0x1e5e40483188f2b 0x16123c8c4290f21 0x224271479b87a6) (w 0x11dc1c4479d89ce 0x120c27147a58906 0x108c4d047a7879e 0x11c38947af897a)) (q (w 0xb9c44c47b18d76 0x23ec3d9c31b0642 0x1ede1ea83708f6b 0x13b20c4c1890825) (w 0x2b413b4413879e 0x1eee1d988048f73 0x27223e6c3b31175 0xecc32447d38766))))) (q (q (q (q (w 0x17d61d985f48c93 0x17a32dc3b30cb5 0xecc305405f8766 0x184e1d986128c17) (w 0x19aa330c3b30cc1 0xecc2f9466b8766 0x17a61d985e88be7 0x28fa1c0c3b30701)) (q (w 0xecc32e47d78766 0x1f961d98c148cbb 0x28223f3c3b31041 0xecc0c048058766) (w 0x201e1d989f88303 0x31a3ffc3b30ffd 0xecc57e40c78766 0x12e1d9804a9017))) (q (q (w 0x2df2407c3b316d5 0xecc59a48218766 0x20ae1d989fa904f 0x2faa417c3b31781) (w 0xecc5f6483b8766 0x21861d98c0a908b 0x128a121c3b30485 0xecc68244a38766)) (q (w 0x21ae1d98cc690cb 0x22e2437c3b31309 0xecc21748718766 0x21e61d98b76885f) (w 0x80243dc3b31665 0xecc3e742018766 0x206e1d9881a8f9f 0x19a243ec3b31305)))) (q (q (q (w 0xecc56046698766 0x225e1d98a049117 0x218a454c3b316c5 0xecc08648638766) (w 0x1f561d987d4821b 0x281a459c3b3138d 0xecc4d748b98766 0x22f61d988be9177)) (q (w 0x278245fc3b31375 0xecc51d48cf8766 0x18e61d9863891a3 0xb62471c3b3148d) (w 0xecc09e42d98766 0x23a61d98b68827b 0x1f1219fc3b3067d 0xecc17847c58766))) (q (q (w 0x9561d9825485e3 0x7c2479c3b3152d 0xecc2ab41f18766 0x246e1d9894e8aaf) (w 0x23c248fc3b314e1 0xecc55b48f18766 0xf5e1d983d6925f 0x1912083c3b3020d)) (q (w 0xecc36246458766 0x1bb61d986ec8d8b 0x91a39dc3b30e75 0xecc3a742478766) (w 0x1a4e1d986928e9f 0x32137c3b304dd 0xecc1c7400d8766 0xece1d98738871f))))))) (q (q (q (q (q (q (w 0x17d2039c0730301 0x87445e41818bde 0x4ec295856b05e2 0x193432d413b8616) (w 0x215c39442f1866e 0x1efc02387570c52 0x120c23b8bfe8c53 0xe440488da8e73)) (q (w 0x344146819f0202 0xe0e030838291b7 0x1712498c4791559 0x25413a4943899a) (w 0x4a40e5826d0b26 0xc640d08204929b 0x1b9a24cc2ab0932 0x12f42f0494f9882))) (q (q (w 0x1e6e283879a92ab 0x24c24acc53b1559 0x26743c949318912 0xdde1e9837692c7) (w 0x17a623985e90cdd 0x19be354875d11e1 0x1b9c30288bf0f41 0x1b9a4bec75d143a)) (q (w 0x11e423d87a10c8a 0x1916354875d12fa 0x1df407089770015 0x1f3c31d807501d2) (w 0x6c45d081cb14be 0x9cc185809b0156 0x1d74322817904ea 0x9ac094879f0d52)))) (q (q (q (w 0x1a2322c0410e3a 0x16024bbc18d0342 0x1654493497d849e 0x260e25e841092ff) (w 0x143c45e82cb1175 0xbec25f85e09177 0x26162f68660917b 0x262640481a10ee5)) (q (w 0x262e0dc833109ed 0x226a4cfc4a90c4d 0x65c03449a18a0e 0x12841de84e2934f) (w 0x4ee09d83029353 0x4a4354875d0a81 0x1506008873504d6 0xc2c2a08175101d))) (q (q (w 0x4dc13a87dd0022 0x22cc16588bb0b4e 0x1d743e88847072e 0x1cd4354879f04d6) (w 0xe5c44f87d2872f 0x169c42387d1026e 0x1e7c09486a90eba 0x252a09bc73504d6)) (q (w 0x19d40e585f3012a 0xe4c21984730ce6 0x145429e84f1155a 0x1d7437382bd0b8e) (w 0x1e8413581290d52 0xe5e0db871d089a 0x1aa43ae83d7129d 0x6dc38e81370f42))))) (q (q (q (q (w 0x253a2a0c7350fba 0x6dc38e854112f6 0x1cd409b87a10fba 0xb2c0c041378f3e) (w 0x206a2a0c6a90eba 0x1c0a3e9c6a90eba 0x1f4c0358c051956 0x143c16782cb0f46)) (q (w 0xf5a3e9c7e912ae 0x2192459c75d0d52 0x22ca45dcbd50bde 0x1f4c181830500f2) (w 0xf3455647d38e6a 0x157c32289590b0a 0x1cd4628871d04b6 0x2b1c3d146458a0e))) (q (q (w 0x96c32286c9038a 0x191639a8c510e3a 0x164c2d38c410f41 0x1aa43ae8615012a) (w 0x1b9c39a826b0252 0x5e42a083049167 0xe5c30284cd17e2 0x26c00886e70f42)) (q (w 0x17b40a1439794be 0x1d741cb86ed0287 0x1c743ee826b04ea 0x19143b788b318a2) (w 0x1f7462880110e3a 0x1cd4135870304ea 0x1cd43f787d3026e 0x222c00885ee826f)))) (q (q (q (w 0x1f743f48a6f041a 0x9ac14c8303060a 0x222c56185f48533 0x4dc02043978396) (w 0x8fc01081d4826f 0x27bc29288068043 0x17020eac4ad094a 0x333c3d644cd890a)) (q (w 0x12141cf45418daa 0xe543498272873f 0x24f42df88930b46 0x191657881270b76) (w 0x9ea177caf105dd 0x1ba00ac0150026 0x2c43ea406f8cd6 0xfbc1fa83dd07be))) (q (q (w 0x141c1e983788163 0x229c2b0868c87eb 0x22841aa81450436 0x24ec47e84ff1206) (w 0xd561a1832f149e 0x228a2b0c4870de5 0x1a4a3b7c507007a 0x14743e9cb7f173a)) (q (w 0x1ad441748078a5a 0x147429687d30ed2 0x192a3e9c7690d6a 0x135404f83931076) (w 0x169413a84f10b7e 0x13562dc858f0b46 0x1f4c27988a38376 0x10b427647d38d6a)))))) (q (q (q (q (q (w 0x1d02453c3d30326 0x1ca42e282b518a2 0x1702459c5390dc6 0x27a2371c8b30dc6) (w 0xccc3ea41b38366 0x152e117854a9167 0xe3a39dc32d0e75 0x147413984f7166e)) (q (w 0x1cc06f438f9752 0x262418c407381ba 0xc624a7c28b04ca 0x1dcc4c4818d1072) (w 0xcb44f748398516 0x15442a786e109e2 0x209402085150a0e 0x1b7c3b980890b02))) (q (q (w 0x2262a1806b0d32 0x16062268bf10909 0x135a4c4c19f063d 0x1c426d49af80f6) (w 0x10ac081406d80da 0x14342a94071807a 0x26be4d784d8936b 0x1b72128c2511971)) (q (w 0x217c39e49bb94ce 0x25ca42fc6ef0e4a 0xf4c2764973885a 0x201c26a49bd884e) (w 0x8dc11485f4937f 0x6741ea8008938f 0x272440189549393 0x11e455249cf897a)))) (q (q (q (w 0x200c2f049d78912 0x1cf4159872493c3 0x17124f2c7e906c2 0x7b415f49d793ae) (w 0x1c94628873c93d3 0x2cc37782bd056a 0x327a4ebc9d713ca 0x170a4f6c725057a)) (q (w 0x1c9415e89ed0cae 0x170c18685c493db 0xc364eb8bab0dde 0x9f42f789c710c1) (w 0xc3415a873d13f3 0x1bbc4f6823b15e2 0x1d9435889d71756 0x275e2268bae861b))) (q (q (w 0x27b6186815b0f79 0xc343de899915ad 0x27b64f6873d0e4a 0x18e24fdc45d0c89) (w 0x1ef44f682ef85de 0xc363b286b1061a 0x3ac09083a110c9 0x277c47a81ab1416)) (q (w 0x1d94358870b13a2 0x20bc0dd89be8243 0x1bbc3768b948743 0x1ac45d987250742) (w 0x62c03446398eca 0x106c4c149bf833a 0xe3c4a688209307 0x16ec23085b90a3a))))) (q (q (q (q (w 0x274600a8336871f 0x11844e8894d09ed 0xc3442285bb0c9a 0x1ac43b28639071e) (w 0x119440385be93a3 0x9cc39e812b0dde 0x2ecc2c785a70e4a 0x1d94358863913a2)) (q (w 0x124c50687248c73 0x1e7c31c87bd0dde 0x2b1c38549d1861a 0x21ac3f786d10f7e) (w 0x8943b286b1143a 0x1cf24f6c9d111da 0x2a1c16489ed070e 0x18e43de872513a2))) (q (q (w 0x1ea447e8bb493a3 0x2354020841909e6 0x17dc368877d0c9e 0x29c47a82110592) (w 0x23b45438121015e 0xc343b286b102e6 0x1fdc1368361036e 0x2754294412193a2)) (q (w 0x314439e81210dde 0xc343cf89d1036e 0x1332090c6390f7a 0x1fa404c8b2d0cae) (w 0x1e7c31c87bd0242 0x21fc621464f861a 0x1cf418a851509e6 0x18e43de84850c9e)))) (q (q (q (w 0xc343cf84290e4a 0x19e43de464f8242 0x1c94186879f0c72 0x275624285c893a3) (w 0x27b62d682cf0531 0x287437782bd0f19 0x1e7c31c87bd0242 0x193c3688725061a)) (q (w 0x193c4e8873c8c9f 0x204c28a89410c9f 0x1e7c31c87bd056a 0x6dc27c4813861a) (w 0xc343cf8121090a 0x145431c87bd0c9e 0x8dc3a387cc89f3 0x23c462a88e70452))) (q (q (w 0x1ac421486d1014e 0x484186879f0eca 0x1cf440986ef0c9e 0x13e44f285c89027) (w 0x1ef409084851026 0x2d0c186879f0c72 0xc343cf8813090a 0xc3631c87bd0242)) (q (w 0xc361868c510c9d 0x76419e803713c5 0x94419e44f9851e 0xa3c02184f884a3) (w 0x402021c2510ee6 0x13b2128c03d085a 0x7843f4433d87b2 0x9ac16784f98fba))))))))) (q (q (q (q (q (q (q (q (w 0x1c5c5bd872f0c73 0x13223b9c7590d4a 0x1fdc20c84f30126 0x1dea409c1b706c2) (w 0x21fc563872f0c72 0x165c5d9871704b6 0x10c3a287590d4a 0xf9c00988128c73)) (q (w 0x6dc0e2836109ee 0x2b1c1338caa9027 0x204c3b9877884cf 0x35c133877b0c72) (w 0x1a9402187450b2e 0x146c43d857a8c73 0xc2c2b5839100f6 0x8e416882d30ade))) (q (q (w 0x1cbc43f87170f86 0x15243ac86a5146e 0x10c3a28ccf0ee2 0x77a1c8c6390eee) (w 0x18e4147851b8a12 0xe461c8877b120e 0x15ee2d682cf1511 0x1df20fdc1fb1a95)) (q (w 0x3fc3cc46398436 0x1fa40fd87368ee3 0x40407e80370132 0x9fc164830502ba) (w 0xa3c4d641fb851e 0x15ec08f87e88ee7 0x1dcc65a411f98b6 0x22ea2bdc28f0206)))) (q (q (q (w 0x9ec2c7826d036a 0x5742bd809904ea 0x8a4169881a8af7 0x15ec1858305046e) (w 0x1d7c355887f0e3e 0x7ec067811f0e6e 0x10c3a680410f5a 0x8dc33c871e83f7)) (q (w 0x2c44168881b1906 0x1eac1858737150e 0x10a445a8173023e 0x1dc43af86ab03f6) (w 0x7ee021874d0f5a 0x21ac2ea821710f9 0x9ac16785ad0b2a 0x1eac28a85288af7))) (q (q (w 0x1c7c0db8bb309e6 0x1aac2bd87370256 0x1eb406b81c50ebe 0x7ec37480430e9a) (w 0x1c7a294cad503f7 0x7ea294c529177e 0x7ee29487a904ce 0x2dd426c4267999e)) (q (w 0x7ee46a81fa8a53 0x83414b858f0539 0xf42168376841b 0xa7633584b4852f) (w 0x32625580c91545 0x1edc08083411619 0x4060348c97033a 0x67625d847909d1))))) (q (q (q (q (w 0xe1214bc507052d 0x5442254377918a 0x12d605d83fa82a3 0x1dc628e852d0d25) (w 0x1c9a3b9c47d07ed 0x11f4607481396a6 0x23562a480409177 0x308c4d7824910dd)) (q (w 0x21e25285ab010e 0x138a483c48f181d 0x1a3c2e149d187a6 0x30bc45d468f8b8a) (w 0x11444c248bb8b8a 0x9d42dd8c0d08c2 0x1c5450e88be930b 0x1c9c2d389850e22))) (q (q (w 0x1c4413587150d3a 0x1f3c4ee80e8930b 0xb2416583970d3a 0x26c52f83050fba) (w 0x21ac13a830b0e52 0x1c4c38a869d02f2 0x8324f1c71104d6 0xc0c0ba880f0216)) (q (w 0x239c14c85b1060a 0x9ac13a809b0156 0x12ec32b410b94be 0x1ca41cb84cd0bc2) (w 0x42c16482cf0596 0x9d404d8a5f0fba 0x1c4c38a869d13c6 0x8364c2871104d6)))) (q (q (q (w 0x10a43c6884d057d 0xb2c40d484d8d76 0x32cc18286d9130b 0x1ac01b810302ba) (w 0x1c5434e8cab17b6 0x278e14787130e22 0x1b6415f87c50d1d 0xafe38987150d3a)) (q (w 0xbf4347c3430081 0xf9c15f811d0c2a 0x1a7413582750022 0x21343ee81290e2a) (w 0xafe38886bb04ce 0xafc38b842b13c5 0x1ca413582750132 0x9f438a869d10d6))) (q (q (w 0x1c4c35d884d0e22 0x1c9215fc6f5041a 0x2642918bb91472 0xf421582750b72) (w 0x1c442d3828f04d6 0x201e403882e8f8b 0x1a741c786ed0b72 0x213638885a70e2a)) (q (w 0x1c9c42687c50e2d 0x1bd410686bb057e 0x198419981c0841b 0x17dc2c985b10b5e) (w 0x4a438a869d15e2 0x99c13583db0f02 0x1c44106871d0f62 0xbf431c41c18dea)))))) (q (q (q (q (q (w 0x10447e834311ee 0x1c5413a82730022 0x83609486f504ce 0xafe47e863911ed) (w 0x8341368a350082 0x4a437a82670e2a 0xa3c5e781c0841b 0x5426445af8dea)) (q (w 0x9cc27b84f304da 0xb445a488048993 0xc2c181856f00f6 0x2e4c2a481d9044a) (w 0x1ca40ef85070e4a 0xa3c389869d0b5e 0x1bd41068717007a 0x29bc3be420d8082))) (q (q (w 0x140c10d81be8b5f 0x83c18147c589fe 0xc0a426c1bf0432 0x15fa435c21d0426) (w 0x23cc112851507a6 0x222c2aa830b0352 0x2134280854310d6 0x13240dd85eb0c56)) (q (w 0x1a242f6834d0d8a 0x21360948a6f1502 0x9141648075157d 0x1a74445830b060a) (w 0x18ec10686bb0e26 0x141c426804093c7 0x1c5434e86c50e4a 0x1ec435d86f50e26)))) (q (q (q (w 0x250a362c34d041a 0xc2c0b5817917ee 0x239c49186d8909b 0x31a426c84d0422) (w 0xc2c0dd826300ea 0x9ec06e80e30e8e 0x29c0b58b9d11ce 0x213439987150db2)) (q (w 0x1c740e087130d76 0x1c9c0e0c20d0f62 0x106c1fb46c58d8a 0x9403a800a909b) (w 0x222c40287750616 0x174461189270aa6 0x14b42378435086e 0x2cf40d4893311e6))) (q (q (w 0x18ec2f683a10b42 0x29bc54086890ce6 0x2e38a869d0252 0xc0a012c86b0aa9) (w 0x154e2808ba10432 0x17b401289e30082 0x4a45378a810d12 0x1c9c00587150d3a)) (q (w 0x1ec436287170382 0x2e389820d0d76 0x148c2d2883b09e1 0x17b4537800b116e) (w 0x1b1438b81c10e4e 0x2e34e820d0d76 0x204c6188bf71175 0x2c3f787110362))))) (q (q (q (q (w 0x70638980470e3a 0x91c4078c350609 0xbc4f586910456 0x2b4c2648273002a) (w 0x1a7402381c11636 0x2c38981b10e2a 0x170446289068383 0x26430a874f0e4e)) (q (w 0xca400a851504da 0x2c6c279827304f6 0x6c438a869d0e3a 0x83401384f6841b) (w 0x70400581b1069a 0x1c9c5fb896c804f 0x2c6c13d83ed0c8a 0xf9c1b381c50e52))) (q (q (w 0x1c440d887150d3a 0x70400587130fde 0x6c434e80270992 0x2b4c407400b8016) (w 0x70624785c0804f 0x28e2106c657181e 0x23dc37a87170516 0x130c28a871f141e)) (q (w 0x150c1068c170982 0x4a440680411082 0xe14106c00b0abe 0x17843b68658870b) (w 0x10ec21843ed85d2 0x2dc404c849d06d2 0x24642d387e90db2 0x26c41f6871104d6)))) (q (q (q (w 0x1c9c2618793178a 0x178425d84c1041a 0x1c741c2800b05d2 0x211c21b869286d3) (w 0x14742c980950fba 0x1c5434e82750b72 0xe162d3826b0252 0x26f438f88f70e2d)) (q (w 0x1db41c2871087db 0xfb21c2c38b0e4e 0x1044aa89770906 0x1d3c02186f487db) (w 0xfb436c87d90d76 0x2f144208543070a 0x1c9c17487150d3a 0x303c0058129041a))) (q (q (w 0xffa106c71d06d2 0x2d7432d4369876e 0x25b21c2cb7f01d6 0x24d400543ed855a) (w 0x10ee4d287dc8863 0xabc61744c38862 0xe141f686d88cb3 0xe2c38a869d0dea)) (q (w 0x1964393820d0e4a 0x304400584c30e22 0xe2e00584c30e22 0x303c409853f182d) (w 0x21621f6c6f50e4a 0x1e3c1c244c3855e 0x8341f6871c870b 0x3114005420d8716))))))) (q (q (q (q (q (q (w 0x836218820c8717 0x2c3ee8c7d0e21 0x90a1f6c38b134a 0x304450d443180fa) (w 0x1c9c29187d10e22 0x1ca21f6c00b07da 0x91a29fc20d0352 0x384055809b0bde)) (q (w 0x6f414480c11196 0x1aec01789eb03a2 0x2c38a869d1696 0x66424389bc8d8b) (w 0x1a741a684c88e27 0x2bb4257883a8edb 0x1c7c467813d04da 0x1db438b86c5146a))) (q (q (w 0x1bd428e85a109ee 0x26943ee87110d3a 0x8341f687290a7e 0x4f61c580410252) (w 0x1aec3888a1d0db1 0x2c0218505192a 0x7e421d87108717 0xa1c00541f98016)) (q (w 0x1aec4d289ea850f 0x7e41128793050e 0xe2c37a87250016 0x284c26641f98e2e) (w 0x21b436c88d9050f 0x1bd40fc828d0d76 0x7e600587170716 0xd3434e89a50991)))) (q (q (q (w 0xfb409e872703f2 0x109c25a438b8e3a 0x1aec36c800d090a 0x7e41c58043192a) (w 0x1a741f6813d0e4e 0x2c38e82ff0e2a 0x13e209ec20d0e52 0x9ac09487150d3a)) (q (w 0x7e616482dd0e22 0x83409e87290016 0x6360c68792827b 0xa0417481f90e51) (w 0x301c27641f98016 0xb9c404808b1392 0x236c18d832105d2 0x40a106c19f085a))) (q (q (w 0x18c01c81010fe2 0xc6201cc3db085a 0x1bd2031c31b031a 0x1aec056828b151e) (w 0x4f40fc800b051a 0xf4c21680088017 0x15ac21885688203 0x168c2d2865a827b)) (q (w 0x66c134808c831b 0x16dc29686608337 0x169c1c741f994a6 0xda659d83688717) (w 0x13c21f6c17b1121 0x227c32d44318a46 0x14b41398933129a 0x10ee2d081a90a3a))))) (q (q (q (q (w 0x5562248155098d 0x1caa224c4a31205 0xaec15a84b598a2 0x1d2a263c00b103a) (w 0x232439a44f9992a 0x2c27c87031246 0x16b457944c7898e 0x2efc3a944f98a92)) (q (w 0x14fe0c389a68a0b 0x17bc2c781b504e5 0x2c234ec8e30b72 0x14c428f832f159a) (w 0x1a1c253866a8163 0x86c4f785550d1a 0x129e311850309fe 0x1f1466586010c61))) (q (q (w 0x1aee10c81be8c03 0xc0c362c21d13cd 0x1bd622783ee8db3 0x11cc1838bf11151) (w 0x1a1c33a842f0aaa 0xc1e33585f30cc2 0x17c206814515d9 0x1f143be863107c6)) (q (w 0xd0c27f821b0c46 0x11645f443e38b2e 0x19d4217855508e6 0x19ac2f986610d0e) (w 0x1c4610d8b8a88b3 0x18442398bf107c5 0x24a447e83310e22 0xcbc196834309fe)))) (q (q (q (w 0x2bfc2cb84190646 0xc8c311881708b2 0x24a420c832d065e 0x23f41a184ff0436) (w 0x18b43e244598b2e 0x2bbc29783b30e23 0x165c1a1892908b2 0x1ba1d9c4190646)) (q (w 0x14bc4258b2f0bda 0x11cc3fc87e680df 0x1a1c33a82370aaa 0xc1e33585f3060e) (w 0x136c22cc1470609 0x165c0b387c5069e 0xf145c7807e8be7 0x182c036823702f6))) (q (q (w 0x18ac33b85f3096e 0x1f12036c5970c46 0x12dc26b807f869e 0x184c2fa867f0c5a) (w 0x17ce5f886230a9e 0x17cc0b3845909b1 0xecc036861108e6 0xcb403783070a9e)) (q (w 0x188c20c8323065e 0x182a036c8170b2e 0x136a037c16702f6 0xc1e0a3807f80fe) (w 0xf142f9c43509b5 0x20142aa43c597e2 0x165c18345558d12 0x1a342e7807e860f)))))) (q (q (q (q (q (w 0x188c2aa862d060e 0x1fe2cb83c506fe 0xc1e20c8817060a 0xc0416781b703d5) (w 0x18d425285ab0baa 0x5ec037868d0096 0x1b41bf830702ce 0x106419683310c46)) (q (w 0x7aa036c8170b2e 0x1a340258635150a 0x129c26d816700de 0x274c27e802d06a6) (w 0x6b457f8231039e 0x165c311881700da 0x1064198832d0646 0x12e2528b2a805b))) (q (q (w 0x1b621f843909ad 0x7ae21e843709ad 0x135c0b3842f1319 0x168c2d4847309ba) (w 0x1b6308806d0cd6 0x13fc1a880bf0755 0xeae2cb8419005a 0x7ac1f2809506c1)) (q (w 0xf162f984dc83d7 0x18c40f58b650b25 0xc8c311806d0756 0xecc198832d065e) (w 0x106401684ff069e 0xd4405f8b8b0b2e 0x165c01684ff0a02 0x8a436c402d8832)))) (q (q (q (w 0x13fa016c597005a 0x23b4016406d869e 0x136c2e784b6817f 0x23f4280834f060e) (w 0x5cc47a84190a06 0x8a4309867f005a 0x165c31180bf046e 0xb40b988f5037e)) (q (w 0x8a411b85f50c5a 0x7ae2cb8623017e 0x165c1e2807f00d9 0x254288866a80db) (w 0x1df4091862b0126 0x15c203fc1f3037e 0x13cc28f866b0d0e 0xd3c28184ff00fe))) (q (q (w 0x2c440a3813f09b6 0xc8c40b806d03d6 0x23d420c8331065a 0x8a401681730b2e) (w 0xb60168a87017e 0x1b637d82670d81 0x1fe364841b0d95 0x1c1435c85450e05)) (q (w 0x2fe0db8c8e812b 0x104425e86d5100a 0x25413386cb00fe 0x2ad2036c34900da) (w 0x37404c83fb0906 0x104420b84b90182 0x2561a4841b073e 0x212c04a875d017d))))) (q (q (q (q (w 0x262c016834d100a 0x1e8c5d98094817f 0x8dc016834d017e 0x256164802d12aa) (w 0x133205fcbb30f55 0x12ec1c480bf0a6e 0x2fe164802d0bc2 0x1cdc39988f10dd1)) (q (w 0x1eb442582cf0f56 0x1ea43cc875f017e 0x8e411b806d012a 0x23d44c5830b060a) (w 0xb42cb834d0c46 0x1b40f1830a80db 0xf9c07f835480db 0x5143ba40958c46))) (q (q (w 0x18c4193885100be 0x86c31187c507c6 0x6b41a1859709fe 0x13dc1a188a111fa) (w 0x10fc3ba405f9316 0x38205fc3e10b26 0x1ee015835900f6 0x48e15582b90e7d)) (q (w 0x1d0209fc0a706c1 0x7ae60881e3943a 0x10c14582210daa 0x1bac28a816083e7) (w 0x2643d184c70c7a 0x9ac17f82751336 0x10c36a8c110e82 0xa2c11081f30de6)))) (q (q (q (w 0x7ce50e86f282c3 0x174a183ca1d0099 0x1b6c2d685d50112 0xc641648809060e) (w 0x20e41458265127e 0x2260b0859b1822 0xb9c404803b10ed 0x3144005828b188a)) (q (w 0x1040ed80890a12 0x314400582570572 0x22602186b70516 0x1bc21acc3b90b89) (w 0x2a044c0891596 0x1fdc005439f8572 0x127c2e243ab8572 0xfe1b7803e8767))) (q (q (w 0x15a42e8844d1351 0x2a1b7c5a10b6e 0x97c00543e18556 0xd0c57b8a4e87cb) (w 0x22bc00544178b3e 0x308c4d7860a887b 0x127e157878c887f 0x129e18e888712ed)) (q (w 0x12f4208835d09c5 0x221aec48507ee 0x12ac07a4411937e 0x2ad4246883e81eb) (w 0x12342448822891b 0x12de1e9878a891b 0xc7227ec47b0919 0x1ffa155c25f0556)))))))) (q (q (q (q (q (q (w 0xf0c1e384a9095a 0x3d458745098a92 0x16a443d84ff0cd6 0x175c2e881bd0b1a) (w 0xf0402585091726 0x14262a483c3078e 0x26fc1828559153d 0xf4c208455582ba)) (q (w 0x166e2cb84fe8823 0x1d5c3df86a70da9 0x2c11b881a8baf 0xb4416786bd0566) (w 0x1b041858b11060a 0x17ce36a81730d2e 0x184627883290ee5 0x275410385150712))) (q (q (w 0x2efc0054631890a 0x2a33ac2b30c6b 0x2504005415382a6 0x133433bc5150a72) (w 0x2d1c361467f838a 0x19d4318842700fe 0x28dc31786bd0016 0xf9c33f86d10a92)) (q (w 0x15ea03fc041038a 0x212c369457b823e 0x201c0d4462f80fe 0x1b0434b807f0da6) (w 0x2f54168840e8c63 0x21f42ea42d18b42 0x18c435b8ad90b2a 0x168434b86c105a2)))) (q (q (q (w 0x1fc369862f0016 0x24bc217830a80ff 0x9be16885a104de 0x1344454850d17cd) (w 0x1654181830b02f6 0x13442ea440f88c2 0xc12180c5950602 0x2c207830115b2)) (q (w 0x16ec0d486b704de 0x1a5c36089171702 0x32c2137c5a100fe 0x172c39986b70be6) (w 0x9bc369807f038a 0x9bc2bd86bc84df 0x1ba137c6970d82 0x4ac00543018bd6))) (q (q (w 0x103e4b7800a8257 0xba42ef854311ed 0xe242448920885f 0x1af42de800a8be7) (w 0x14dc6178c650572 0x7045fa86b712ae 0xd0c2cd45bd8a6e 0xe2426086cb0c5f)) (q (w 0x203442085430b7a 0x1e242e045bd8082 0x574317806c8c63 0x17742a1857509d2) (w 0x2c1c484bb08f2 0x1afc02085390a6e 0x2fca036c6310b7a 0x2c1d086b70dda))))) (q (q (q (q (w 0x1b4c34b86c11766 0x321a036c06d0ceb 0xd3c26b84651766 0x17842a184a10b36) (w 0x13c43e886bd17c6 0x23449681a4869f 0x14c285828b0d16 0x93c1c483d10fbe)) (q (w 0x1b2c06989970982 0x166c1a182810512 0x2f8c2f085430ab2 0x2360368041069a) (w 0x234069c38b0d79 0xd3c28a852f0016 0x1b402086970d82 0x23417980d2811b))) (q (q (w 0x23603686970d82 0x1ada069c2bd1001 0x200c13080d3150e 0xb400585390592) (w 0x1b402085bd0d7e 0x1b220d2c08d0da6 0x34c0e086b71032 0x322c26082610712)) (q (w 0x150c2cd83430d96 0x14e42f085df0942 0x16f435f802d0016 0x234369806d0082) (w 0x10841a5406d834a 0x6dc264408d86f2 0x17720d2c02d01a7 0x14dc2b983890976)))) (q (q (q (w 0x1772127c7890b82 0x14dc1c484bb0aea 0xd2c5e6837284c3 0x200c2138421010a) (w 0x93c03685e10d86 0x12ec13084e3033a 0x1e242e085370712 0x93e3ee86bc833b)) (q (w 0x2c0db8787055e 0x1fc35f878913e6 0x1e1a03fc19d0daa 0x18d20cec00b0566) (w 0x98603f86d10a7a 0x13a42f183bd0ad9 0x23e43e1815d0592 0x143c4c2434f8472))) (q (q (w 0x1af44bd886309af 0x2c15e82b30d6e 0x9841c484bb069e 0x1e242e085c50a2a) (w 0x1fc36886970d82 0x1fe35f826f0daa 0x1af4130c26b0755 0x1fe03f8787055e)) (q (w 0x1a5c36082411035 0xd3c22086d0869f 0x2bc04f89f90016 0xc1413a8211059a) (w 0x1a5c36081730616 0x18da1a7c26b00fe 0x14541b443ab8c0a 0x1b445df800b0c7a)))))) (q (q (q (q (q (w 0x1adc24987dd0756 0x17d21a7c26b069e 0x9f41b4c861045e 0x1b440e583ab9906) (w 0x1f7400582bd073a 0x1adc05180b513f2 0xd3c3648bab04ea 0x9ac03f86970d82)) (q (w 0x94c39087f2869f 0x32945e781590526 0x178417f806d0d86 0x1af413786d505e6) (w 0xe1c005406d869e 0xbcc03686d1177e 0x9bc36a834f0d7a 0x151c12181d480db))) (q (q (w 0x20242ea85d300d6 0x29046288c450592 0x4a434b86c11486 0x1b542d6807f0386) (w 0x304435e828b0442 0x9ca0eac06d0d7e 0x9d4057810703c2 0x1adc164880900d6)) (q (w 0x1b44132893f0632 0x1a5c360826b03aa 0x1b5460886bd0252 0x1b435f828b0442) (w 0x41e60886bd04c2 0x1af20eac8770015 0x2452110c2af14a2 0x17f4019860b18c6)))) (q (q (q (w 0x1afc11081fc8487 0x41c4ca824f00da 0x1afa036c06d0d7e 0xe9c4f9410784de) (w 0x13c2110c2b904be 0x285a058c32f0162 0x1c6212fc7a708ee 0xabc151426190de)) (q (w 0x1b7445387448573 0xc94281434f892e 0xe9e2d48ad0870f 0x17d400980910bdd) (w 0x92451386f5135e 0x16542e8854d0886 0x2461ee84a50b56 0x1bda1eec2670df1))) (q (q (w 0x110613387051696 0x2da221c06d0da5 0x10c3a945038c32 0x15363bf800a8a8f) (w 0x1d4a2a3c30d0a8d 0x6d438d456d861a 0x6d613987e903e2 0x25420f8c28b0ad9)) (q (w 0x1d4c24e82bb05d6 0x1a4a2bac30d03e2 0x2e0453784610bda 0x4ac39e87dd108e) (w 0x151c36887650d62 0x169c391873c8b7b 0x1ef40ca81f10c86 0xc343a981990aea))))) (q (q (q (q (w 0xab409585470da2 0x16f22eac30d0ea6 0x175439e85a70c86 0x1ef418687530332) (w 0x15d62a386d10aea 0x20cc15b82e9062d 0xbfc2ba81f10016 0x6d613581b48aeb)) (q (w 0x151c36887650d62 0x15d643687bd0aea 0x15d439e82ad03f9 0x1fa439e45758ada) (w 0x11c3a980ad1302 0x151c36885750f3e 0x1b9409a457583e2 0x2c41982b7062e))) (q (q (w 0x2c47d85bd85fe 0x24cc04c844d036a 0x260439e826b04ea 0x1efc0f887650d62) (w 0x6d62a386d10aea 0xfec421803f03b5 0x17d42de806b093a 0x2643cf81cb0926)) (q (w 0x29bc4e1821704e6 0x7c43b286b104ea 0x2c2ca8a4304d6 0x6d43de8c511066) (w 0x151c36885750f7e 0x20ca01fc31305fe 0x2604190873d18a2 0x1ef415d803f0332)))) (q (w 0x15b417f81f1036a 0xfc50e86ee807f 0x1cf42b680430da2 0xc346088752807f) (w 0x3f807e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,999917878492004448),(5,1409068),(6,38386973738387537674838022),(7,2271870063785038429046003443376148),(10,565253),(16,508929300297293829),(18,13503584177088541573185),(19,163427731927524052871126499332),(22,463924092832587821),(24,9740061028098951421956),(25,9740205143287027277828),(26,9740205152083120300036),(28,33400585753651654000619397882621648981),(31,16107511920),(32,102),(33,12953395353),(34,8117414157133615890445),(35,5704785945),(37,572022031244861531),(38,12482723869),(47,463918595274473517),(49,8892199942722308997216),(50,16980353181),(52,11678236816),(54,16979787800),(55,14462684238689358585862),(56,64382716314351885700243604),(57,1947269792179342745701316231856134),(59,756636626188566556),(61,328801257382920209),(63,139098422247448),(64,132504641413273),(67,21103887997606946652363135228766781446),(68,7121204406558403289116),(70,70125372288516094969315424),(72,314470925711973434597417959430),(74,4353895519991534002241),(78,50583239335955),(82,184665178854596613),(88,3394583755666078539782),(94,6494033124650616791104),(95,4353895522190691475506),(97,382823562593116179),(99,26296571754015242508697604),(100,436896998315253779),(101,1252017190694215698),(102,1252047977422446610),(105,46184320573446),(106,117658147291287),(109,990910679572709412),(114,3355648005),(116,53332622581777),(117,1787965338701504518),(118,884741),(119,1144000625471078444),(120,8892235975917911220369),(121,869298094726193305),(122,4353868498393568370719),(125,207993875757661537067925028868),(127,116556756066369),(128,8892330553156937392224),(130,106115490078864),(131,105563317854232),(132,869297544769151129),(133,2435262985794259984390),(134,18611342099258987767647473687058432016),(136,1148538865956675741),(138,986394433884217503),(141,56826376431345803499569292),(143,69823350923293),(144,131948912320577),(145,869298643542179898),(146,120960573808661),(147,8389353557),(148,119),(149,12550643756),(150,292758717542481928),(155,116560715481153),(157,309519165075099459694927126534),(158,2292184664664640061592714541776902),(159,3020136473),(160,572022027821924383),(161,563003284164976665),(164,97318457319579),(166,12819243169),(168,999920078253449367),(169,119859385425964),(170,122609909063777),(171,132503500562568),(173,8389304379),(176,1139516821214666878),(180,184663529318678545),(184,1139516821147590809),(190,50583239467028),(191,68725584339012),(192,19948973259214048160956420),(195,88521357631584),(196,132504104698009),(197,88521357598816),(198,1783494180170465346),(201,88521223381088),(203,88521223315552),(204,106113677893728),(205,72845455346594921403482248),(206,139100771057708),(207,106113677860960),(208,106113677795424),(210,3800466174531873382406),(211,7084274890716363227233),(212,8523849836),(217,22542538711045),(223,161631296618535),(224,139104060350669),(226,116556755902488),(229,1787965338432978950),(230,7121298999746791473305),(234,828755250773033004),(235,68725181325348),(240,21103887920845596092273190767329189894),(241,1144016568389443609),(242,8523497531),(243,8892235968219987648665),(244,8117522257818525302825),(245,9371815277089723228185),(247,1143983578477330460),(249,1144000075715272729),(250,53328260309014),(252,15053106181176799477826),(253,104464947290198),(254,12953551035),(255,1139532216055365696),(256,163427731927524053970973859846),(258,106115691405456),(259,1139531665762648237),(262,7416460415725764550752),(267,572022027821924399),(271,9335115467919967354944),(272,1139543210634780845),(281,202684525636100104),(282,7248453709),(285,5704622085),(289,7950882840389929852691348140900356),(291,980482362844958496334863867910),(292,4686022498754461663263),(295,102264782225432),(296,60755311598650549368701024),(297,132503030800542),(298,2292135137391735876433281959460870),(303,596754202472975679630581956672),(304,153823748461908556011356565229847623892998),(305,3173137234747667398660),(307,11342651478),(311,83571407069208),(316,990910679571980324),(318,53330676506655),(323,139102515888169),(331,8892235975916099149920),(332,36874672761231984088522758),(333,14966800539),(334,311992929976338370547667189790),(335,4685909880174327210009),(341,8892199942722241798304),(348,1139516821349032090),(351,292184982321267089462270246916),(353,1148550410560610448),(355,869298094726185113),(360,572025876582506543),(362,9335047902372093435925),(363,131399223705648),(364,37782842955548542332092420),(367,8892199941622730260640),(368,68727060832341),(375,562996687095046150),(376,262470492258837264976979705860),(382,531472589483319315),(384,240180317295671328020063371268),(387,12482486297),(390,16107044929),(391,1080967272178647098),(392,130306625151181),(394,1139540462862295213),(405,1144000625470939156),(411,11953868503918762827780),(414,8892321554204019794016),(415,1967557159286619170525519575924742),(418,179226167279687),(419,179227241021511),(420,1638599),(421,1753287),(423,4888536129701162876867140448157724),(426,38085517213380810537246726),(428,139102516641820),(429,95667780509840),(430,77078356025829638228484192),(431,1613865),(432,368660),(434,8389361741),(435,5704548381),(436,980482666847386407707330347014),(438,3579082704007775592465),(439,534828484978274548545926037600),(442,8892235968219786322073),(443,8744743096367864709268),(448,1824016129241743426),(449,65289373785574160406405273),(450,4612194961471916187654),(451,64878098800678),(452,1786060),(453,4612122907727846924294),(454,4685981958111276752918),(455,4612235510913140539398),(456,900812844475146312),(459,2292075712944566263944512012435462),(460,5435955659215982118030952747892740),(462,139104395690157),(463,139101174472748),(464,68723906158598),(465,13423386765),(467,572022031446270014),(468,72846488485888830138253452),(469,14610330266466534252550),(470,139102516773052),(471,25994524766555071089623056),(472,9335137999113988309020),(473,1139514070287417372),(474,4169428084752130842692),(475,1220658),(476,139103053717532),(477,139102986395821),(482,53332421509152),(484,101553901355202207348424720),(485,114912724066400),(487,132505178579040),(489,132505178546272),(490,114912455172192),(491,31132275118060844227887110),(492,132505178087520),(494,864775246866546728),(496,106115557187628),(497,255041944922886849143620370436),(498,132504104607788),(500,5704810515),(501,46734814511125),(502,508960090381361169),(505,3006759),(506,72845750530552538885849184),(510,12483526714),(513,17114292319),(515,1085473625686343840),(516,3099350261751699668998),(519,1085498365838499884),(520,72845971959038166925779040),(521,8892321554207039815776),(523,1148474535667474505),(524,557101),(525,119311441764448),(528,119311441666144),(529,119311441272928),(531,119311307448416),(532,119311307055200),(534,119310501748832),(535,9408708737198052794441),(536,8389533764),(541,4686036009551263055878),(542,1139516820946157612),(543,7951019038278024659525579240095750),(544,869278846493868072),(545,10201563160),(548,34155290679404864846635014),(556,52231164657695),(564,139102516633773),(568,1785933),(571,121510733455456),(572,139103053766752),(573,121510732996704),(577,121510330736736),(578,139103053717600),(579,121510330343520),(580,139103053652064),(581,121509793472608),(582,995415372738592796),(587,121504424173632),(588,7121285486749087539296),(589,8389304397),(591,1139527816666636384),(593,34156176177163598433558534),(595,7121298999747731128416),(601,1135039056016220225),(602,105565599039533),(603,8892321545959897243744),(604,122610245099616),(605,140202699612256),(606,140202699579488),(607,140202699120736),(609,1148557006153957563),(611,1139505274261504064),(612,46184320499718),(613,1144036915530088606),(614,139104060350560),(618,563009328995418116),(619,19949674384130177688010758),(623,122610378874976),(624,122609573568608),(625,999920078052524128),(626,8191345279406278180960),(627,999920078052130912),(628,999920077515260000),(629,999919528095211677),(630,990910679237263456),(634,35738288906269),(636,4685981958111478079547),(637,59379332751396),(638,995381837633945628),(641,123615764234714201433718788),(642,131954280759341),(644,2576158207668988363872333965107206),(647,35738087579677),(648,531485786106380338),(649,16980344868),(653,1080973874081112200),(656,16980287533),(660,455608181404310030359827562588),(671,95668317429856),(672,1144007222541074456),(674,118211795796121),(677,508963388110938159),(678,7121204408758232064044),(681,531485236081991727),(682,9408924933623022092353),(683,309519166071412811203846094894),(685,16108085422),(686,17047609518),(688,9371941402068545962012),(694,16107700336),(696,13503584177088541573183),(701,4685770268035720085510),(702,1134993426082119724),(704,9335047913917569835025),(707,83022322073625),(708,31132976175407585912995844),(709,140202431144126),(717,7382818886),(718,9335119974268372779052),(727,2435177405305369862148),(742,10201767965),(747,76775644847459032973975597),(748,696325),(755,1751936540138848260),(756,307041169708493863709141647388),(757,1769950938648330244),(758,1024107),(759,1787965337157812228),(760,1805979735667294212),(761,139104395935840),(762,1783450743219552262),(763,1842008532686258180),(764,51132995239957),(767,3252489),(768,292184981804744745699032367108),(769,3350793),(770,1139543211641249949),(772,508960090515644448),(773,1765436344710070278),(774,8052418697223302950742622411472900),(775,2555893124389777437819011969785872),(776,1139531116745236588),(777,1841997538375368710),(778,207993874909093293629307404292),(779,3252501),(782,3252503),(784,6174711827),(785,7919689735),(786,1004385737951076422),(787,6788973832908948824137),(788,76776124165545381031387161),(790,3252519),(791,60480052453449),(792,16980476000),(793,3350823),(796,4095474443931776860164),(798,1139540462392418461),(799,1148536115432898704),(800,3350833),(802,563000536660983814),(803,3350847),(804,309517956961044671247771811844),(805,25390246441303524050518020),(806,3252549),(807,131948912058412),(809,172883050800909704340255580229150282219526),(811,1139541012483276844),(812,139101979812027),(813,1783483732595408962),(814,262472305979671137239836409884),(815,3219821),(816,1837526928123854914),(817,4686004472810408919062),(818,1134976933005123634),(820,38387933104198906747781140),(821,1769972933713297474),(822,92369446019100),(823,7821991490589376618521),(824,2751668243),(826,138548666433560),(827,16980517101),(828,1139527816263868528),(829,51682885673030),(830,1080956277935153192),(832,1769965236795908102),(833,172883715516359265245638043606884773052420),(839,5839069255),(840,1787965339372404740),(841,32039854976030798896054278),(842,72845197015620544632070284),(846,309517654397548374265518243846),(854,1144052852273848361),(855,1144053407868747902),(861,161632437469223),(866,64878098767919),(867,121510330073116),(870,9372085517260715704364),(871,34637837885481),(881,1144053409747542142),(885,9372085520008555503742),(886,563002734409113628),(895,62126769250321),(896,106115422945303),(899,986392784549552285),(900,7121298999746992873632),(904,1787993930164912168),(905,8892290020762505683040),(920,131957435891899),(924,1144035815682195552),(925,2393604138812936203779132157870120),(931,34636696854548),(932,53332018831380),(935,562986240056729606),(936,8855392024066247000113),(941,990910679572062229),(944,138550948724860),(945,2535581006945450605944559987130393),(949,139101174456429),(951,1085478022927425689),(952,37782953658525483222056966),(954,463922444504809545),(958,2435177405305369804804),(960,5704663045),(961,1139540462392377384),(962,8892199933374580629589),(964,16980353120),(966,139102516641888),(968,1139527813981962336),(969,132504104607902),(970,8523522113),(971,869298094524989584),(973,8892393603552794452064),(974,999920078052008032),(978,14832803936),(979,8892330561406831796320),(983,1148536115768270944),(985,869298094524965024),(986,869298094524965021),(987,65289410742128094764662880),(988,46732599918617),(989,21762362033678585266511876),(994,1324123168545751080),(995,119687235224565491083509766),(996,140203907334319),(997,2751701017),(998,38083487868848175575072774),(999,277313379838514095941922979846),(1000,8389492795),(1001,139646433468445),(1002,32039854976030797620887556),(1003,14499649798177328480292),(1004,68725986533401),(1005,1139527816331083834),(1006,483364),(1008,9408803352378351247512),(1009,828759099802067089),(1010,32039854976032446888329220),(1011,262470491963644309505084358662),(1012,483348),(1013,53330676531225),(1014,409641),(1015,483369),(1018,53332488216599),(1019,409645),(1021,3355811881),(1022,563003286043754525),(1023,2393596711172552913025347923083270),(1025,17114325136),(1026,14610393299268996825094),(1028,12953575568),(1029,3911101602428839051268),(1030,17114579137),(1031,19948973259217896451653636),(1032,12752068761),(1034,1507391),(1037,2435177399807140560902),(1039,118761551200325),(1040,14610384323408709820482),(1042,8892402627796627103913),(1043,21103786600415719469222205375257903110),(1044,6198831172425498492968),(1045,15053020599040051159106),(1046,869297544030847129),(1047,562986239721185286),(1048,1144053406190772350),(1049,797230050293841964),(1050,436895897662758932),(1051,4612122903879086178310),(1052,106115489931360),(1053,3911115107729693360134),(1054,102816686530710),(1055,119860458913820),(1057,828758550314819720),(1058,1783494180103528514),(1059,8389361723),(1060,8389607469),(1061,8523849773),(1062,990910129817288800),(1063,69827377668125),(1064,64877025058838),(1065,9298059801251721961543),(1066,9371900862525074055197),(1067,139104395731117),(1069,140200283406486),(1070,106115422945430),(1071,72542670417288912957702172),(1073,4169261433972054007814),(1074,14610114065644726231046),(1075,83019436843093),(1076,77076031272140709093048352),(1080,19345137664821423367127046),(1081,140200350539951),(1082,139102986395805),(1084,4685770268034512166918),(1086,237713201929364838273316487174),(1087,102815948415129),(1088,120409141239965),(1089,64986884103286065670234272),(1090,16980344941),(1091,12617998511),(1092,69827377856604),(1093,14610114065644726198278),(1094,572019282331623504),(1095,869297544232149145),(1097,8389361715),(1098,6241755172),(1099,14462540113055049785350),(1100,106114751766686),(1101,9408924972659376513193),(1102,69825297104947),(1103,549504031967109170),(1104,40136872591377),(1105,563009329532477446),(1106,14228324419),(1107,8892321545957481324640),(1109,25692108772149784127643654),(1110,4685981958111478079550),(1112,572022030372397118),(1113,262470492295699224625049288708),(1114,69827377766429),(1115,8389607537),(1116,2576175536712552971684041631965190),(1118,17114062944),(1119,4612118400279458840601),(1120,106115490078874),(1121,5704548377),(1122,1139531116543770772),(1123,14429913241),(1124,3959791657),(1125,328785314464317460),(1126,8892253984817319059613),(1128,1783487582161289282),(1129,46734747664409),(1130,8523751535),(1131,328785314934104084),(1132,436889298781052953),(1134,53332018798621),(1135,47834460659732),(1136,7583670308),(1138,9335115454175669100602),(1139,35738288889881),(1140,3578965623610865254406),(1141,50583374045204),(1142,53330676416541),(1143,9334975842586549657757),(1144,4685770268033706827782),(1146,35737148137504),(1147,531485236082171977),(1150,56630687899686),(1151,6174711828),(1152,436895895515275284),(1153,7248453705),(1154,67626139820052),(1156,46731391868936),(1157,436896998315237401),(1158,14647093138680357363716),(1159,1139532766214004890),(1160,68726725287965),(1161,139102986403949),(1162,3221561352),(1164,68725986779165),(1165,237704134358433848958984093720),(1166,1144030862040604693),(1167,119688342123785504220643334),(1169,139100771557460),(1170,8117409660680814141588),(1171,572025880072405054),(1173,5704851481),(1174,1085497265119142045),(1176,1139532215987470420),(1177,8523849820),(1179,68725986590749),(1180,508966138030923824),(1181,531472590490353686),(1182,68725651447876),(1183,106115489931421),(1184,884781),(1186,8389361709),(1187,121509256011858),(1188,8892375600152220139696),(1189,531483585405214770),(1190,1787996126704869382),(1191,1085473625686220896),(1193,50583374045213),(1196,8892398116500686610516),(1197,869299742717722664),(1198,1139531666635063469),(1199,7969961822620572319776),(1200,12550865040),(1201,1085473625820504217),(1202,50583374045252),(1203,2576128491667288936085706539925510),(1204,62129654865929),(1205,7248519245),(1206,17114300603),(1208,5704622105),(1209,60755311598650549368684640),(1210,68725181227028),(1211,106114550341728),(1212,34636696854536),(1213,62126769283089),(1214,8892402629995650195614),(1215,69827377741886),(1217,1148536116775272544),(1219,139104060145757),(1220,7121298997547969486944),(1221,4899315717),(1223,50583239426073),(1224,14647097638431291236358),(1225,869298094726316192),(1226,92369177583640),(1228,8389304349),(1229,5704663065),(1230,106115624067225),(1231,6788973832909150150729),(1232,9408924959464767217833),(1233,869299194304921753),(1237,1139532214645030940),(1238,12550865071),(1241,12953313433),(1242,13503521126143868321838),(1243,549504031967060027),(1244,139102516519069),(1245,1135012663508934684),(1246,8892321552557503938656),(1247,95668317397088),(1248,4462595626620964407949312500580373),(1249,5704736793),(1250,14647012054643261980678),(1251,14610114067294798987270),(1253,864793388741296153),(1254,5704589341),(1255,9408812373322373472352),(1256,8892330563606056345696),(1257,26391299301384),(1258,1139540462392541280),(1259,119691810039612669677535238),(1260,7583670313),(1261,7248125993),(1262,17114316895),(1263,35738289020969),(1264,17114579088),(1268,864795044787486765),(1269,328789163828871193),(1270,4685770268035720093702),(1271,2576128492272046993798200480104454),(1272,864783491727204389),(1273,1139543211641413805),(1274,5704851492),(1275,572024230469492798),(1276,240180317295729881412288954372),(1277,563003285440053254),(1285,3020234772),(1287,884777),(1288,1677885447),(1289,1941545),(1290,16980344873),(1291,119860459208768),(1292,1556503),(1294,3959660569),(1297,4686004451915929427988),(1299,53332421550100),(1300,7584178212),(1302,572024230469492830),(1303,463897153052680200),(1304,5704851497),(1306,598021),(1310,119860459012136),(1312,572022031445876783),(1313,572022030372134943),(1314,67078128689202),(1316,572024230804463647),(1318,382851600072499204),(1319,463922444504834121),(1321,8389484636),(1322,2751774728),(1323,64878568857667),(1324,32946327961781993803399172),(1325,35738087710761),(1327,35738087579673),(1328,62126769381408),(1329,46733203939353),(1330,5704802324),(1332,436889297707253777),(1333,4563820565),(1334,68727060406313),(1335,204819),(1337,508960090515742797),(1339,508942496181854240),(1341,548900),(1342,2147688455),(1343,84023517447329088113098760),(1344,1787965337627672582),(1345,328785315336847385),(1347,53330676531229),(1349,508960090381066257),(1352,5704589337),(1353,292751569643012113),(1357,884803),(1358,139102986403881),(1360,53330676416537),(1361,51682885672982),(1364,9335119974268373172288),(1366,119860996178004),(1367,62126769553449),(1369,3355680793),(1370,138553096503420),(1373,26391030734853),(1374,663550369827195340507324743684),(1375,104455752327176),(1379,140199545086105),(1381,8389533755),(1382,6174711875),(1383,92366560567303),(1385,35736879570961),(1390,38387564232380474206789669),(1391,5704589317),(1392,1144000625470963753),(1393,69823350825001),(1398,4353895523839958990921),(1399,8388976681),(1400,696339),(1401,572024230268117079),(1402,8892199942721302167709),(1404,8389533788),(1407,7181017129),(1409,990910679573168328),(1419,4353823459647240265750),(1420,16108085439),(1421,557097),(1422,1139531116745236680),(1423,1085497816955330684),(1424,572010485164728400),(1425,139102919499964),(1430,1139531116745236628),(1431,68726725288027),(1436,531476438915391558),(1438,8523849841),(1440,139104328581292),(1442,508960088569225241),(1443,572019281995948105),(1444,218256145448999),(1445,118210453528729),(1446,69826572509254),(1447,463918595744276488),(1448,1252017190694215701),(1449,8389533737),(1450,1135017065582338089),(1451,4685981960860659884105),(1453,2576145827663652890332513010057222),(1454,8389533803),(1459,3221561382),(1465,2150175607069896720337866078683142),(1468,53330676359185),(1469,139104395681965),(1471,8389353501),(1472,8389402715),(1476,8389484589),(1479,53332622319625),(1480,1139532214243139642),(1481,69826572509222),(1483,7248314409),(1484,47834460659741),(1485,11216124826914795069456),(1486,237587),(1487,9335119975916029411356),(1488,64878098653231),(1490,8389533732),(1492,8389492772),(1493,6510256157),(1494,1220644),(1495,119687235224564391571881990),(1496,120960776314916),(1497,1024045),(1500,7969822189595405746312),(1501,7969754636151153696904),(1503,925741),(1506,140203907358895),(1512,572025879736934462),(1513,8892375593004522053808),(1515,12953542840),(1516,963874786211225752),(1520,9335038906727107461268),(1528,436899746289295377),(1532,1941701),(1536,118211795812505),(1538,35736879603729),(1544,12953542825),(1547,139104060399829),(1551,8389402701),(1552,8117540287063126081677),(1553,572024230804963375),(1555,68726725288021),(1556,1787965338365960198),(1559,16980222140),(1560,2416156697),(1564,990909029432852621),(1567,1139532766213791901),(1569,131952670539813),(1570,12953567401),(1571,995412078767349824),(1573,12617998399),(1574,486424496904159273),(1575,1941549),(1576,483373),(1580,1139527264494059564),(1581,69823350923296),(1583,1941572),(1584,68725651447881),(1586,139104060186811),(1588,12818325552),(1591,1139531665762721980),(1593,2147688453),(1594,1139527259594784796),(1596,9372085521654668328988),(1601,62128917061649),(1603,684579032150540312),(1611,905319193217540233),(1614,1144053408405823614),(1617,1139531116543377477),(1620,119861063262405),(1621,140199075192976),(1622,990911779286196425),(1628,106114550341785),(1634,9298028311789867204636),(1637,79791797634489647120973828),(1639,14429790361),(1650,83418980732527781374738439),(1659,117655663714311),(1668,963840147165290563),(1673,53332153114653),(1689,64877494984711),(1691,7379400247656378327068),(1701,105015911235728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2292840 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6d629985ef0319 0x8ca0edc64909a9 0x7b416040298052 0x8ce158800a83e3) (w 0x2a158c2b70015 0x96c005425d84ba 0x96612c800a84b7 0x2a159c2b30015)) (q (w 0x14ec00542b78a72 0xb160f682c48583 0x2a104c2090015 0x14f400542038406) (w 0x14e029800a8627 0x2a02ac0550015 0xaf4005425784ae 0x92e125800a857b))) (q (q (w 0x2a126c24d0015 0x2f4005404f809e 0x1276416800a817b 0x2a26ac87f0015) (w 0x2264005453393e6 0x14ee441800a8a73 0x2a29ecaf50015 0x2c7c0054547919a)) (q (w 0x16f6492800a8aeb 0x2a2eac63d0015 0x24b400546199372 0xc5618a800a8c6b) (w 0x2a302c6050015 0xe7400546378cf2 0x18f642b800a873b 0x2a321c95d0015)))) (q (q (q (w 0x734005467991de 0x19fe3c2800a839b 0x2a0b8c1710015 0x1ed400543bb8776) (w 0x1a363d9800a8d17 0x2a353c1ed0ea1 0x1c1c00546c38dd6 0x426084800a8d97)) (q (w 0x2a234c4690015 0x126400546d996f6 0x81e103800a8933 0x2a372c9590015) (w 0xdd400546eb92fa 0x1bd6421800a86eb 0x131a091c1230015 0x7b45a044c783da))) (q (q (w 0x7b60f683768e0f 0x2a155c2ab0015 0x964563400b8442 0x2841f842219956) (w 0x2b4c1d740a187be 0x16bc18280e112f2 0x166c280889706a2 0x132401288f70aa6)) (q (w 0xe842f586890c2a 0x54049869105b2 0x9ec139852d0646 0x17b431184f309ee) (w 0x1aec28040258252 0x1e45cd40938ae2 0x1e618183051742 0x1a2431580938126))))) (q (q (q (q (w 0x9b434885eb0c76 0x6c40dd81290c46 0x1e6094807884b3 0x1d5c36a80430e1d) (w 0xdde01f870a86a3 0x1a5c35080430d35 0x1a425f89e0875f 0x1b4c02387a087bf)) (q (w 0x1aee1608a3c8aa7 0x632365c2c90d95 0xb7a385c845183e 0x1c2a0d0c2050342) (w 0x3ba16fca6f1502 0xa2c3874715917e 0xc1c1b081b10932 0x1ce41fb471784f6))) (q (q (w 0x15841fc43f7884e 0xfda2b0c099014e 0x7c07143f79952 0x158621383790ac2) (w 0x7c387825b03b9 0x9ec07181b1036e 0x2ecc3658740803f 0x1c4c3ab88bf060a)) (q (w 0x1da400f80a70de6 0x106415b401f87ee 0xca400f87c1182e 0x7e1e983f70ac2) (w 0x141c38781b10991 0xf9c00f834d0d6a 0x1bcc156894e803f 0xfde3f487170e82)))) (q (q (q (w 0x38c3a3802b0f9d 0x1f02015c21111ae 0x29c37986e30e2a 0x1da435a855f0056) (w 0x1b2e28a84cc8ac3 0x6dc5d984f30f82 0x1dec18583050ac2 0x14544ea401f803e)) (q (w 0x1d0427987c1055e 0x158662881b71766 0x1fa2389c0a70e2d 0xb2413585a71382) (w 0xac4095853d0e82 0x1c4c37984870332 0x158431e83e50f82 0xfda00fc01f0eae))) (q (q (w 0x11c3ab8265015a 0x3ba1fbc01f0f46 0x230c4e186f30356 0x1c3c31487c112ea) (w 0x7c3d180ad07ee 0x6d4410401f8abe 0x6d634e8b890bde 0x2ac3f787410256)) (q (w 0x1bcc3b486b50656 0xcae5c08a6f0fb2 0x1f0437187cb0de5 0x1c3a195c01f0656) (w 0x1b8c379832b03d6 0xcac47487568657 0x1ad437186f3014e 0x1a4a195c01f0ed2)))))) (q (q (q (q (q (w 0x211c3ee84610a3a 0x6d409587410fa2 0x31cc5c087690d6a 0x1f043ec86f314de) (w 0x18f200fc01f0656 0x5b40b587570ac2 0x6d600f86e30de6 0x5ac3ab82af03c5)) (q (w 0x253c00f86e30de6 0x1bcc0b5875702da 0x18a4387801f0dc6 0x6d62af81b50f46) (w 0x7ca0f1c2dd0555 0xb743a08bb30562 0x5744a7828b063e 0x9940da87c1003e))) (q (q (w 0x1d045d9812a83e7 0x5ac3798769117e 0x1f0400f81f30eae 0x29c0f741f3836a) (w 0x13cc13d87dd0a5e 0x7cc38781ef8362 0x1d020f9c1b50f82 0x1c2c09581cb0fba)) (q (w 0x1da435a8a6f1766 0x5b437981b50f82 0x10200fc01f03e6 0x1b8437486e7149e) (w 0x10b421184290942 0x6d61e7841309d2 0x1b1a0f9c8930fd9 0x21c2195c44d0b76)))) (q (q (q (w 0xfde45884a51846 0x9243358683087d 0x14f632d86910252 0x14f425285eb087d) (w 0x1b6a29ec1290492 0x1262044c0891822 0x25e43f3449984ae 0x72428b8525104e)) (q (w 0x6f42b7888d047e 0x15245c985090096 0x19b446141c98b2e 0x93418c423f8386) (w 0xe7c21e8cb905ca 0x1adc4ec824d851a 0x22436b423f847e 0x304436b423f847e))) (q (q (w 0x14d41c0868485cb 0x14263f786da8703 0x18f22b0c0430dad 0x1adc13587b9036e) (w 0x1bbc36d85090ac2 0x1dac279423f847e 0x8fc608823f0cda 0x8fc0ad86f0847f)) (q (w 0x56c0fe86da82b7 0xbbc0ad86db07c2 0x8fc37886df0d32 0x8fe25d883e82b7) (w 0x119c2ec851905b1 0x17840da823e8a13 0x1a6428486ef0aaa 0x113402386b70dbe))))) (q (q (q (q (w 0x3fc37982f308ba 0x6d60ad86dd07ce 0x6d436d8597136d 0x1b7c34c86450b6a) (w 0x119c2d1829c836b 0x16fc2dc8127028a 0x1b8469b8a4f1276 0x3fc0da85970dbe)) (q (w 0x49e0ad86dd07ce 0x26fc09380610071 0xa3c4d682671956 0x63413989c50dae) (w 0x16e436d84670b1e 0x1bcc57887d10b7e 0x1a640da80ff184e 0x1adc2cb83e70dbe))) (q (q (w 0x49e0ad86dd008e 0x99c37984170dc1 0x56c36e80470d6e 0x2eec01c8068828b) (w 0x2efc37a89bf0073 0x10b401e82970dde 0x99c200834b028a 0x11c35b8597051e)) (q (w 0x56c36e83e701fe 0xbe43e486ee828b 0x6d60ae89bf14c2 0x123441f83cb09d9) (w 0x8fe17c85e10976 0xf543db894709d9 0x6d411f8069192e 0x273c374834b07b6)))) (q (q (q (w 0x22f402386b7085a 0x49c1f380ff0de6 0x1ba2093c15b0dba 0x1b841a487af082e) (w 0x1adc0a286d7024e 0xf9c07f86f3008e 0x1bca093c15b0dba 0x1b741f380ff082e)) (q (w 0x1b5a0a2c6e102b6 0x1adc0a28a3104ce 0x1b840ad86dd008e 0x74c0de806e828b) (w 0x28ba0dac23d14c2 0x51c1e441d38456 0x74c037860b060a 0x199c2fd8033036a))) (q (q (w 0x2de42f785e70bd6 0x3d430541b5808e 0x1a6418583050422 0x3c42a586ee83a7) (w 0xca407c80cf00d2 0x134c47f89650132 0x32c1058aa309a2 0x74c0ae816700de)) (q (w 0xf414785970c36 0x99c200834b07b6 0x5141a681b50dae 0x1b7c57881270bb2) (w 0x1b7402386b70d32 0x277455140f982b6 0x16403580cb1006 0x17c42f5861f01f2))))))) (q (q (q (q (q (q (w 0xd340da86d704ce 0x2bc409385d9028a 0x11c35b86df0d32 0x1b741f380ff0de6) (w 0x96c3cd40f982b6 0x3e607c8040824f 0x5162d984790919 0x56e2d888b309ed)) (q (w 0x8220dac19f0939 0x1654520405380a6 0x8fe4f6857a83a7 0xa7615980f90765) (w 0x9a09dc2390275 0x1f740d78a5b14be 0x165c69b840c804f 0x8e64458a92835f))) (q (q (w 0x18ec03c880505a2 0x96434c826d0396 0x9d42f6858f116e 0x10436e86df04f6) (w 0x7ec14b81ae8767 0xd041d986b70196 0x1e43e282c905a6 0x18ec410861b0c56)) (q (w 0x72c2f586ef04b2 0x19b40d881bb116e 0x17b42c7859104da 0x1b7c34c827504f6) (w 0x1e636e80410b2e 0x1b6c03c829d0de1 0x1702065c0990fd2 0x1b9c37882b70d8e)))) (q (q (q (w 0x2ee40ea41fb81f2 0x34dc14bc42b007a 0x29bc35b828f04ce 0x4431685ef0f8a) (w 0x1fa43ee83ab0dae 0x1b7c34c86db0fde 0x1b9c06580410b2e 0x1b740fd86ef01f2)) (q (w 0x20fa008c6f1053a 0x145418984f11946 0x1b9c3788011099a 0x1ba2008c0cb01f2) (w 0xca43ba83f90836 0x164c13884f70992 0x16ec2268435086e 0x3e437386990b4a))) (q (q (w 0x7ee03c80410b2e 0x190434380930049 0x19ac49981f30c66 0x148c296865d0cc2) (w 0x1042cb80f90dbe 0x440fd86dd0bda 0xe4c32e41f38196 0x7cc14ec4f10b7e)) (q (w 0x32c07c86df03f6 0x1ba20f9c0110bda 0xfe41a6841f035e 0xca4178858d011e) (w 0x3b427885b90396 0x1b9c36f869909e6 0x17b403c804101f2 0x6be4a684c880f3))))) (q (q (q (q (w 0x113403c85b5071e 0x307c5c0870b01f2 0x1a6436f82df0d6e 0x148c0d8809280f3) (w 0x24cc44985bf04e6 0x19ac320868700f2 0x2e0460f862d0cc2 0x442f681f30e16)) (q (w 0x165c36e86df0196 0x145410140118082 0x24e1d885c080f3 0x4404988490de1) (w 0x19cc48684f08127 0x13cc09d81b908ea 0x1a6404986ef0a4e 0x4436e80f90dbe))) (q (q (w 0x10e41bd8433089a 0x13c40dc864a8197 0x102c04b888509e6 0x2bb406584510de2) (w 0x4407c86990dd2 0x164c21a837b089a 0x10dc21c80410b2e 0x14bc2e086f0812f)) (q (w 0x24a065c0110a2a 0x24e21c8433089a 0x3e436f86990275 0xd2209dc6dd0022) (w 0x7ce4c1841b06ba 0xb4370841d1959 0x10cc226809703e6 0x1b9c36e80410022)))) (q (q (q (w 0x1bbc09d86f101f2 0x2e2423940938126 0xcdc178864d0ce6 0x13c40dc80978726) (w 0x3e436f802d09e6 0x4ee00880410dba 0x1ba43398d370e21 0x25c426846f069a)) (q (w 0x13c407683290726 0x3e437386df13b6 0x113400880410b2e 0x113404980cb0276) (w 0x25e4a080108127 0x251404b86c70195 0x4407c86e70126 0x1a6407c81a48127))) (q (q (w 0x25e02086dd0022 0x2502065c1a50081 0x1bc407c86e70d96 0x24c37980111096) (w 0x6840314011812e 0x24e406801080c7 0x26f4370842f0081 0x12ec41f848312ee)) (q (w 0x166407c86e70022 0x2f1404984bd0dd2 0xba400840938022 0x2c1c586f0812f) (w 0x24c00886df0d32 0xde401d80688017 0x107465483cd1136 0x314400540ed8a0e)))))) (q (q (q (q (q (w 0xf8416080528017 0x1b6c32c86f11766 0x1304161883f0016 0x4413280970bc2) (w 0x19c030863e8017 0x1b842c5883f01da 0x3e4373800b012e 0x214155400b8022)) (q (w 0x1f7420e83710db6 0x1614378850b15de 0x13dc28a83290382 0x3e4373866d141e) (w 0xf44134800b0dae 0xd042c5883f0586 0x1042ef85430b36 0x2e00882e90022))) (q (q (w 0x1bc43638c510a65 0x44029c0f90dce 0x169c4a6870a80c3 0x1b6c03080678fba) (w 0x1f845d983e080c3 0x2f5c261828d0de2 0x184005801105c6 0x2e36f86990126)) (q (w 0x1862ca826b0875 0x1a6436f800b0de6 0x1b9c36385c4810b 0x14a049c6f101f2) (w 0x1bc2029c011010a 0x4415783e11096 0x14c36d800b0de6 0x3e419586e6810b)))) (q (q (q (w 0x2c37980930b42 0x2ec1ff400b810a 0x1b9c146800b06be 0x1b6c5eb801101f2) (w 0x1b6c172801100a6 0xaaa005c01100a6 0x224008405392ee 0x1bba042c00b0dde)) (q (w 0x214336800b174a 0x1bc41cf8358810b 0x4407c86e7010a 0x2e00586ef177e) (w 0x132008c5390639 0x327450a40858fde 0x22457787c08113 0x24e0cc800a8113))) (q (q (w 0x247204bc0b3144d 0x6c4159827b0112 0x2263e987c1010a 0x2241b386af0f45) (w 0x2263e987c10362 0x223c3c980cf1079 0x2c3df87ef0e82 0xac434540bb851a)) (q (w 0x1b5414680bb14da 0x2f6205dc00b03de 0x131c57040ed8a76 0x298c3a040f987ce) (w 0x3e43d189d90256 0x1f0400586e30f7e 0x1b5404487570176 0xb9c027811a81f3))))) (q (q (q (q (w 0x9dc04c81cd1012 0x4ac3a0826b0362 0x27643ab81910576 0x1f0437187bf01f2) (w 0x22400587570176 0x73c10c83008177 0x2abc1858af10476 0x1efa07cc2310356)) (q (w 0x22400586e313b2 0x46c5d987c08237 0x14b416c86148237 0x9cc279801504da) (w 0x6c427b85ed04f6 0x1ad43df86e30f82 0x5606b800b0ed2 0x1ab209dc91b0615))) (q (q (w 0x90a0ccc00b0c32 0x2de40b38adf0bd6 0xc2c48d8af11462 0x6643d181b1047a) (w 0x5406b87690d6a 0x5608d80890176 0x124c3f788750e81 0x11c3d1800b0d5a)) (q (w 0x5436a801f0f7e 0x2a00ac0bb0112 0xa6c2744089814e 0x46e26a87408177) (w 0x66600a84d50e1d 0x40c07e803706b5 0x1f4c3764037937e 0xda07ec7c10ed2)))) (q (q (q (w 0x121c00541a1935a 0x73e095800a8373 0x3f43a087d31766 0x2f8436140fd8f82) (w 0x4cc125814883df 0x7bc02a8679026a 0x4ce0db82bd090a 0x4cc04c87e901dd)) (q (w 0x31c06640ef836e 0xc2c06e87470422 0x1d5c0b586ff11ce 0xddc38780a703d6) (w 0x17ac30d8015003e 0x4ce3b486b514de 0x175436185150c21 0x11c3d180ef084e))) (q (q (w 0x2c15e88390eae 0x5407e870f0266 0x1d02077c1bb036e 0x9ac28a8485062a) (w 0x9cc2798bbf0f46 0x7c1bb80fd1186 0x31e443a4133802a 0x10a40d041498016)) (q (w 0x68600a870f051e 0x6843d180b30291 0x1b541b0809901fa 0x6dc62881330e82) (w 0x10b401e80388293 0x3be07781328073 0x102099c1490331 0x64c4b9877b012a)))))))) (q (q (q (q (q (q (q (w 0x1e443d180b30016 0x4cc3a087e90132 0x10c14782670eae 0x1c3c09480ef0daa) (w 0x2a077c0fd002a 0x1d0415d826b1566 0xbfc608816106a2 0xf5a07ec0150e1e)) (q (w 0x17043a088550b02 0x1b8c15b86d90016 0x1dec01687690d6a 0x320c1eb87408267) (w 0x1abc30c82b30016 0x15020a4c7690d6a 0x4a435a804706aa 0xdda0ccc0150e1e))) (q (q (w 0x6643d181490266 0x5407e8757005a 0xb6020877b01de 0xddc5df82bd1061) (w 0x1ac0d341338dc6 0x26440d80711772 0x84401e87e90a1e 0x10ac0058a8711da)) (q (w 0x1040d286cc8293 0x2eac3d181490e82 0x1da435a81330016 0x10c3ab80ef051e) (w 0xb600a870f005a 0x1abc00582b3060d 0x1e8c00f85d70c32 0x3bc36a8757008e)))) (q (q (q (w 0x1a72016c0fd005a 0x24fc53782b10a56 0x1ad43ec8b810016 0x1b5400f83770ed2) (w 0x3bc00a870f0086 0x1d8a07ec02d0f82 0xc2c108860f16ba 0x5e43f583770dfe)) (q (w 0x3bc00a8769003e 0x3f43ab802d0f82 0x20dc5d9811a803f 0x1f0407787690d6a) (w 0x1c3c00f86d5005a 0x25a44844015802a 0x25a43dd401f82ee 0x3be158800a805b))) (q (q (w 0x4f205cc0b90015 0x1c0a07ec6c5028e 0x27c3ea411b8086 0x64c0054133815e) (w 0x5de02187548293 0x171423c859d0b85 0x6661898a3c8327 0x1020d0c0b306c1)) (q (w 0x262202fc32f00be 0x22dc1bb41a78f26 0x7be4dd86f883d7 0x1d520f9c11d09f9) (w 0x1b0417741fb988e 0x229a125c6d30d2e 0x9961b3800b03e6 0x285a158c1370e95))))) (q (q (q (q (w 0x1bda161c4790912 0x121449842df943a 0xbbe28f84f285cb 0xc0619983350fc9) (w 0x1702195c1ad13e9 0xcde2f984790cee 0xafc1f180c500f5 0x13203dc34311fa)) (q (w 0x154c3aa40c58fba 0xd0623f800a857f 0x2a1a8c3370ef1 0x120400541f383e6) (w 0x26643f7885e86b3 0x108425c800886b7 0x4d609a800a86bb 0x282a048c44f0121))) (q (q (w 0x131c0054367814e 0x521b8c0a7015a 0x4ac39a437b897a 0x14b444f865c8727) (w 0xec62f685bb0b72 0x19241d9c6230081 0xec42d2829d0252 0x29bc08e804701ca)) (q (w 0x10214ec1290bda 0x22dc2f685cb04b2 0x8e440242598b1e 0x96400a82d112fe) (w 0x28445408649086a 0x17b453781bb04e2 0x8e62c785b91126 0x1324070807b04c5)))) (q (q (q (w 0x222c4da830b00ea 0x11c540880f0d12 0xb4413d80ab14de 0x4ac34f407b8252) (w 0x29c0058bb300f6 0x6c0e8407b84f6 0x2b4c40781d1802e 0x25fc2e882d300f6)) (q (w 0x2ac2dc88b705a2 0x10203dc12904f6 0x197421a807b004a 0x14b411c827b014e) (w 0x9ac44988b70b72 0x962f680470b1e 0x9413a829d0111 0xe2425d84ea804b))) (q (q (w 0x1bec39682330a8e 0x6c400a85a70016 0x9cc3328a45014e 0x22945d985b304ea) (w 0xc8c218876501ae 0x29aa03dc0250252 0x18d400540898646 0x84403a87ce8473)) (q (w 0x239c18580e30e8e 0x9ec0d8823902d6 0x16e439685150112 0x1d9403d858f04d6) (w 0x9435183230862 0x1ee0a180259766 0x7741de836312bd 0x145437d85070afe)))))) (q (q (q (q (q (w 0x295c2788b1b0a86 0xc8c094841d0082 0x15c41f981be8113 0x4a452b83871636) (w 0x3424020837d0646 0x16d430741438252 0x13c41388665148a 0x1d6401588a109ee)) (q (w 0x8445d981430112 0x1fac0bc830b044a 0x1d742188765004a 0x1ec19286a30646) (w 0x9609485b3008e 0x4a42d3826b1489 0x1d7435482988057 0x1ee0e282cf0b5a))) (q (q (w 0xcdc2b688d50add 0x712044c7a105fe 0xcda044c0891542 0x1d7417f86a7053e) (w 0x2ab20a1c1c50f42 0x12842e38313187e 0x137426d800b089a 0x1d74354817911e2)) (q (w 0x50c03d87350566 0x77604481c50f42 0x50c03d83bb0e69 0x7743c480890f42) (w 0x72c13d40898f42 0x2a0a1c91f14de 0x31620eec1c50cde 0x1d740ee81c5053e)))) (q (q (q (w 0x1ec1c941dd8f42 0xc2c03e814280f7 0x1aa40e2816b014e 0xcdc2b680890eba) (w 0x2c17f87a103ba 0x2efc2b6407b80f6 0x1e840ee83370113 0x71203dc07b05fe)) (q (w 0x5203dc07b004a 0xacc625414385e6 0x71443181ce838b 0x15b409b875d0d52) (w 0x4da0e2c7a105fe 0x943d081c50db2 0x1ec1108014826f 0xe4a09bc1370d92))) (q (q (w 0x4dc0e2c7030fde 0x9ec07d827283bb 0x2a1c4eb85c681f7 0xadc15988ed02e6) (w 0x1e8404280eb066e 0x1d7435481b1105e 0x4dc38181dd0016 0x218c36787cc83bb)) (q (w 0xa54185816f02be 0x8f403d875d0d52 0xbfc0ee856d0562 0x2a03dc1370e06) (w 0x1ee09b807b038a 0x16641334137977e 0xcdc5d987a082bf 0xbfc09b856d00f6))))) (q (q (q (q (w 0x10403d86a9034a 0x4de119800a80f7 0x24f444984ef04e5 0x1ec0b7c45d184e) (w 0x7764398014838b 0x99a11cc2bd0739 0x1fdc11c42599276 0x8e61358bab0016)) (q (w 0xdd41ed88530819 0xa3c13388ab0082 0x1d9c35986d30252 0x27e4138c70d008e) (w 0x8e43598767067e 0x9f43ee82ff0ada 0x1ec3f485d915e2 0x1d9c2f783aa8473))) (q (q (w 0x1ec2ec8af10d66 0x134453042998472 0xeac2f78acd0df6 0x2d44428429d959e) (w 0x33dc1d5861d0bde 0x1b414e82670802 0x2bc413e87e9008e 0x8e414c81290bb2)) (q (w 0x1e5400a423980f6 0x26422685bc8533 0xa765328acd0e5a 0x29dc14fc2c910d1) (w 0xa7c18442b1847a 0x9b42888568853f 0x9045b982550a2e 0xf6c255829f045e)))) (q (q (q (w 0x25b415886f704ce 0x113c22d84d1099e 0x11c036829d057a 0x2eac00581290532) (w 0x17642f7429f80f6 0xb3e11785f50563 0x15bc2a18c690bc9 0x128426e8167059e)) (q (w 0xfb45d5800b053a 0x4ac47242cf8c42 0xc2410e856b0a2a 0x1e0422c8181045e) (w 0x134c31083ed053a 0x2c15e829f059e 0xa64023806d1756 0x60603d81c50472))) (q (q (w 0xcd434887c70615 0x134c0c0859107de 0x11c036829d059e 0x1ec5d5800b0532) (w 0x6060e28239053e 0x6400e8259159d 0x8745df8180843b 0x1ec023806d0252)) (q (w 0x1a440b389c68303 0x8ec3fb83050606 0x1a7c3968b910c0a 0x15b42f082c905e6) (w 0x2c17f82990302 0x8e4250807b1756 0x100c00a4181838a 0x8e403d80ff0e7e))))))) (q (q (q (q (q (q (w 0x216a0c0c1c50302 0x8e6147826710ce 0x27e439f80f90e1a 0x11c369823b15e2) (w 0xac207cc7670d66 0x4ac39f83ab15e2 0x1d9c3598bab0016 0x15b4259801501f2)) (q (w 0x1ec0e2818105fe 0x9f4578833e81f3 0x1d9c359873f0fba 0x1ec5d581ce84b3) (w 0x1fa413e8270853f 0x1ec14f873f04b2 0x313207cc0f9038a 0x181c2fa82150732))) (q (q (w 0x6ac5bc869102ce 0x1fec4ef88f50462 0x27e439f82390e1a 0x8ec07f8af1002a) (w 0x1b4c359876701f2 0x1ec5d581c5008e 0x85455e40f98302 0xc2c181817b00de)) (q (w 0x1a442f58607138e 0x2eac0db806f84e6 0x7da0e2caf10476 0x1cb410a82b5008a) (w 0x6ac5bc87cd02ba 0x277c47a82311192 0x26422682670df6 0xc945328acd0cf6)))) (q (q (q (w 0x172c5d5800b038a 0x116023829900da 0x34cc133812d0d35 0x4b609480170036) (w 0x13640db85f906c1 0x1b4096804502ce 0x1bda022c07b008e 0x159c279412b8256)) (q (w 0x136c1ed80f50612 0x2b7c019412d82ce 0x99c095823d122a 0x29ec3eb85fd025a) (w 0x164023806d0fba 0x18142b68609089e 0x2eac00584d9089a 0x1ec09482ff008a))) (q (q (w 0x6c4095405982ce 0x15942808346825b 0x17ac3be83090ca2 0xf6c59c80c901ea) (w 0x4b40d881bb04ce 0x182402c827d053a 0x136c22686050ada 0x16c02e816709b2)) (q (w 0x4a45d5800b05fe 0x11403d804700da 0xa64110806c80b3 0x16e022807b008e) (w 0x1ec5d580650015 0x6c437d405d81f2 0x2bc42ec83ab0bde 0x1814096856d043a))))) (q (q (q (q (w 0x4a417f805b00ba 0x604022804700da 0x3e403d8bab0016 0x20ac3408a2680b7) (w 0xcc12186030fae 0x8f448a8b8f15be 0x196a019ca29008e 0x289c13b84f71322)) (q (w 0x2642fc852880bb 0x216c397803d00ba 0xa3c1338aa30182 0x28a44fa80330256) (w 0x18142b68a73043a 0x1f7414e805905fe 0x11414c804700da 0x1ec5d5800b0252))) (q (q (w 0x2eac005805b00ca 0xce03d80f90302 0x81a022c3cf17a5 0x1a7c4744059891e) (w 0x29c13a826b0e5a 0xe2418981c080b7 0x2c02d84cc80cb 0x10202dc5d5062a)) (q (w 0x4ae00e80c9969a 0x5ac096c6190015 0x186423483fc8303 0x29f4117839714be) (w 0x29bc2798a9b0616 0x16c15b864f0a2a 0x16e032818108fa 0x11dc55a406580da)))) (q (q (q (w 0x1f3c19280c88303 0x6c403a881b0f9a 0xd8407187471422 0x9d4108826b04f6) (w 0x6ae0b580a711ce 0x16e023805b00f5 0x5ae0b581ab0615 0x2c012805b0af9)) (q (w 0x27b20e0c16b0357 0x19401286b30ece 0x1ec06b80150382 0x23f402041c1808e) (w 0x26841ef41c58ef2 0x38406681c507a6 0xc2c0358075061a 0x6fc44b880f072e))) (q (q (w 0x42c30d862b0596 0x9c3ee87610bd6 0x9d4055809b14be 0x16c01287670d66) (w 0x15f413582950382 0x9402d816b0016 0xf142388472804f 0x203c3398baf00fa)) (q (w 0x6ac13e87dd0396 0xc141088a6f008e 0x23a405581790616 0x16c01286b30ece) (w 0x12842ac85e480eb 0x48403580e900d2 0x9f43ee8397101e 0xc1410882c914de)))))) (q (q (q (q (q (w 0x23a405581790616 0x26e01286b30ece 0x26c39f82331101 0x9c03a847f0222) (w 0x2c023807b004a 0x9e0e0805b02d6 0xd426d83530831 0x179c4bc81470bf6)) (q (w 0x8dc0db816b00de 0x29bc182830b0462 0xd84055817914fa 0x248c3964035804e) (w 0x11c62880350ece 0x9c012816b0016 0x271c0638b16806b 0x5202dc2370452))) (q (q (w 0x364402840b13ba 0xb2402d830b02ea 0x1fdc34885910252 0xd419b86b30ece) (w 0x2ac0128bbf061a 0x271a02dc02706c2 0x16c181830502c6 0x1acc3b387f70d22)) (q (w 0x2efc1868035066e 0x9c1b080ab004a 0x1eac20d80da80b7 0x121c0db802500b6) (w 0x5ac005804700f6 0x2efc1868035066e 0x9601383610132 0x2a013c4bb0029)))) (q (q (q (w 0x25ec1eb40358a7e 0xaf4159800b07fa 0x1be03d874a80b7 0x310a03ac0ff00f5) (w 0xe7c662409b807e 0x36601282d4819b 0x198a070c3e510bd 0xa3410640e98b32)) (q (w 0x42e216841081ff 0xda088c32305e1 0x165c2804037851e 0x36012800c8243) (w 0x174205fc59f017d 0x167c1aa41638b2a 0x2562cf809482d7 0x1ca0bac6230ffd))) (q (q (w 0x165421d40739422 0x6fe124843e8357 0x520e0c5db0029 0xba400a41c58ab2) (w 0x81e171801483ef 0x52106c4c50029 0xbec00a42158982 0x88617c8014843b)) (q (w 0x52114c2eb0029 0xbdc00a423385da 0x8e617a8014846f 0x5211dc4bf0029) (w 0x177c00a42438bc6 0x9c62f0801484b3 0x132a00ac5dd0029 0x172c2ae42958b96))))) (q (q (q (q (w 0x43e087800a8533 0x2a089c1130015 0x1244005429d892a 0x15602a800a853f) (w 0x2a028c0510015 0xab400542b18576 0xad615a800a855b 0x2a0c8c1910015)) (q (w 0x654005418f831e 0x13e027800a832b 0x2a0c2c1850015 0x11ec00541838306) (w 0xb2e245800a8577 0x2a0cbc1970015 0xaf40054187830e 0x4be097800a857b))) (q (q (w 0x45a005c1310015 0x47408c4117823a 0x4c608e82c48233 0x27a20d1c11d0345) (w 0x9c654411d823a 0x102162c3d309c6 0x962167c5430c5e 0x11407842d1838a)) (q (w 0x232078c2530a0e 0x94c078803b008a 0xee28383d300d2 0x1160cb82bb09d1) (w 0x76a046c18700d1 0x9c2078c5ed173a 0x54a0edc0151632 0x1a20a9c1370226)))) (q (q (q (w 0x50c1504253831e 0xb56110828085a7 0x2d613d80b50fa9 0x1712171c13705a5) (w 0xad425a42e983fe 0x7fc2e042eb857a 0x2c0a176c06f03ff 0x55413842f18622)) (q (w 0xa7c1a08a1682ab 0xa060a1828085e7 0xfe2152c10f0549 0x96217ac0b90372) (w 0xd041fd42f78286 0x76e01381da85f3 0x254a17dc34306ad 0xdc418a430988d6))) (q (q (w 0x9ec05389bb01b2 0x6c4139826b0e56 0xc36637833a81b3 0xd2a188c04f0015) (w 0xdec20a433f884a 0x53413f43418836 0x7540ec80cf1776 0x7520a6c42b007a)) (q (w 0x146a0ecc0cf01ce 0xa3c14280e702ae 0x141c28240e7869a 0x39c3a2803d03be) (w 0xcdc3aa40e7851e 0x76414241578ea6 0x1caa073c28f01ce 0x117c05841d9839e))))))))) (q (q (q (q (q (q (q (q (w 0x77e15885c68163 0x319402682b10fb5 0xe6a142c4f30a2a 0x14c42318049065a) (w 0x5460ac81508093 0x1eaa0acc1f704b1 0xe221a3c88911d6 0x7dc138434b874a)) (q (w 0x1114463829486a7 0x202417383d90012 0x2092173c19f03ee 0x1a21aac50707a6) (w 0x1d52114c2330452 0x11342df43579112 0x41c023835686c3 0xd8628a836086af))) (q (q (w 0x1e821b1c4770695 0xd4a1bec7791206 0x13cc0db86e5088a 0x145462f832f00de) (w 0x6ec078438786c6 0xe2427984330576 0xcdc28a837d074a 0xd8c1c386a50eb2)) (q (w 0xe1e222801486c7 0xd2a1c9c22104b1 0xf4c4a4434b870e 0xd2c2bb857306c6) (w 0xcdc1a981fa870f 0xe5e1c3844508ee 0x42c1cb83610aa5 0x7141c3844508ee)))) (q (q (q (w 0x42e19b83630696 0x1ee137804700f5 0x1cfa14cc2990215 0xa641118a1d0552) (w 0x222415d8447066e 0x88e0858515089a 0x38c1f881c70b11 0x13cc1ae8adf02ba)) (q (w 0xf4c1a68041068e 0x222419b870d0d66 0x1134054822306aa 0x38e15d810b0a2a) (w 0xd5c07184970da5 0x1ec28a844d066e 0x1e8203dc10b08ee 0x113419b807b1112))) (q (q (w 0x1ee23b810b0a2a 0xcdc03d888906f9 0x11dc0858515089a 0x145419b837c80f7) (w 0x1454226888908ee 0x67c08040e38216 0x111419b875501c6 0x1ec085847700ea)) (q (w 0x42c28a844d1112 0x60203dc3a50712 0x6840f940e38906 0x40407187a08203) (w 0xe8c09a4181866e 0x71e02c83ac8343 0x190a0f9c02504dd 0x88e05c82bd165a))))) (q (q (q (q (w 0x10208fc11f0099 0x26413a858f13ee 0x190c1508b2d0592 0x1214111426f8566) (w 0x9bc08f42998852 0x10a42b68bbf0532 0x41c03a8337090a 0x1712137c2ff004a)) (q (w 0x47c0964299857a 0xaf215dcbbf08d2 0x47e15b85c3023e 0xd1e1dc8c4f0b81) (w 0xbfc15d856d023e 0x316c026411f80ea 0x47e137811f02e6 0x1d4137c52108d1))) (q (q (w 0x106c178411f823e 0x6860d082f48577 0x943b386b30af5 0xa3c3f1896085e3) (w 0x10221a5c303044a 0xd5601281b110f2 0x1c34178834b0e7d 0x1acc3b383e706aa)) (q (w 0x13521a5c0250da6 0x1acc1f384c9036e 0x189c2e7862e86af 0xa3c1a5804106ae) (w 0x1cfc1aa870d04ce 0x1d9c01286d305e2 0x1d41f3811f0d66 0x18bc2a885ae823f)))) (q (q (q (w 0x29a44a742f191fa 0x2e4c131880f0f7a 0x85c0a080cd0b5e 0x1cfc1838c5104d6) (w 0x1b4c53782f11822 0x1d543b386b30086 0x4a451a81c3023e 0x24c61081348283)) (q (w 0x10210bc1b90836 0x304439f41418282 0x10c36942f184d6 0x8140f0873e8697) (w 0xc8418c81950592 0x95c06687670d66 0x7860db812904ea 0x336066804f0209))) (q (q (w 0x1b4c053828b03c1 0xbc43aa827502ee 0x230c1a541058eaa 0x1acc0a081050992) (w 0x1eaa082c11f0eaa 0x1c0439f4141883e 0xa2c3698a1d03ea 0x7dc18f41778086)) (q (w 0x9a6134831e83c3 0x122178c02f13a5 0x99c3864049877e 0x9fc31282428697) (w 0xd0c2cd8543051e 0x47c38682c90696 0x94369434b8b2e 0x5b426c434b8696)))))) (q (q (q (q (q (w 0xd760cf800886ab 0x184c296896b03f1 0x7e625884af12ce 0x1a21b0c02706a5) (w 0x4dc1524363809e 0x30bc1ac8388854b 0x8dc152437d8b8a 0xa0e0a18282846f)) (q (w 0x1e5a1c3c19500d1 0x1a340c281950a72 0xdec3d38b02872f 0x292406e43998836) (w 0x15409a407380e6 0x8ec0d340dd853e 0x5140ef429f8486 0x1ac130865283bf))) (q (q (w 0x1ae17f82c91012 0xc32130c2b103f9 0xc3617c88c50856 0xe6e159873105ed) (w 0x45e273818b022d 0xc4c1c480270896 0x10a43c684cd0566 0xacc169418b890a)) (q (w 0xa96152853885a7 0x6e421480b90341 0xdac14d84e48343 0xbd40d08103025e) (w 0x40e0dc84290172 0x40a14dc0ef0541 0x95c3844103851a 0xc6c119853886d7)))) (q (q (q (w 0xa6e103829a8467 0x60c034813703b9 0x8844084183831e 0x63e05c8429006e) (w 0x6441468963063d 0x3441a0439d83ee 0x4c4067885c8747 0x33e1468189034e)) (q (w 0xf403d82c507e9 0x7dc622407b824e 0xe9611d8352858b 0xb421d5c28b0931) (w 0xb4603482398472 0xfe41d6c4130675 0x4d21d8c0b90852 0xd8e11b81dd06c6))) (q (q (w 0x7760ee823700d1 0x72a0ebc1b103ad 0x1a6c37d84f707d2 0x5fc481851d0cb6) (w 0x1bec37e832f0936 0x168c16c423783ae 0x6ec2df85b908ce 0xb6634d86fb174a)) (q (w 0x13b401382cb0711 0xb62004c3d30012 0x10b4004856d0cfa 0x8de0a481d7046e) (w 0x524165c9bd0759 0xb6621482f50372 0xca416c84310ad9 0x8dc037842905ea))))) (q (q (q (q (w 0xa660a28298846f 0xaf40c943ad8e1a 0x4ea1ddc7550327 0x9943bc413b847a) (w 0xcdc16c87a11462 0x35c0d8813b0ada 0x1e3209dc2370776 0x4ec1d64265857a)) (q (w 0x226044813b846e 0xcae19b832b0ef1 0x10b41e9810109d9 0xb2c17a41018656) (w 0x40403781b90852 0x4ec11b81490112 0x4065df83768113 0x224165c70d066e))) (q (q (w 0x285a044c2370276 0x9c0e286eb0582 0x61c0cb84e300d2 0x6e44de83d3084e) (w 0xf6411d82d08277 0x1caa0c3c4ed09ce 0x65e0d887dd05c6 0xafa11bc7d1190d)) (q (w 0xf9c023807f03ae 0xafe03f86d283af 0x9436086970811 0x75e0eb82d18362) (w 0x65a171c025057d 0x2bbc0cbc08903ae 0x1d5419b850483af 0xb8a0ebc19703ae)))) (q (q (q (w 0x2240cb81d715de 0x1be401286b8832f 0x285a044c089032e 0x16cc0fd84770906) (w 0xdec21189d0832f 0xc24518874d0e8a 0x1a841c28753032e 0x6c406d41d78e86)) (q (w 0x75c0378429032e 0x1afa06dc1b1175a 0x36e0d880db1862 0x273403784291761) (w 0x36c3aa81b10586 0x65c3e5807e832f 0xe2206dc0db0eaa 0x1e740d14197881e))) (q (q (w 0xe2423b815109ce 0xdec1a0841b0f4e 0x36e06d808882a3 0x1ba0d1c1430551) (w 0x138a0ebc089139a 0x42e0858575004e 0x8e44df87a5030d 0x2d4c2b680850852)) (q (w 0xd92154c1d70112 0xacc3c642c388da 0xc2c10c886485c7 0x1d9c43180eb16ce) (w 0x3ae5678287047a 0x26f2143c2f70189 0xb3c4df877901c6 0xa1c071c337038a))))))) (q (q (q (q (q (q (w 0xcdc0d883a30f56 0x75c04480eb0ada 0x21206dc0db0552 0xbda075c2930502) (w 0xbc55f41d78a86 0x65c01380148553 0x964110821d00d2 0x36c0758088802b)) (q (w 0x1a6c37d83a081b7 0x65e06d808901d7 0x2cc3f4819d0ded 0x9c40138a3c833b) (w 0xb2403784cd0626 0xcdc1bb8863033a 0x1bec04481970e1a 0x22606d86f90d36))) (q (q (w 0x36c04481970595 0x148c3e881d88113 0x13dc3b8890281b7 0xd3c19783e902fe) (w 0x5fe3a987430d42 0x9c022808d09d1 0x160c16081c5142e 0x1d1428383d3024e)) (q (w 0x7ec0bf86bf1256 0x20cc3a9806f0b66 0x1bc4cc808901b6 0x2362cc83dc808b) (w 0x520bfc1c307b9 0x1d141cc874d059e 0x6e406d87530276 0x228c5d24015808a)))) (q (q (q (w 0x97c1cc40db8a46 0xe4c01b413b86f6 0x4ec3a682cf01ce 0x2240228429069a) (w 0x1a8400a80db0ea6 0x4ec03d87448277 0x1a8404480db0ea6 0x4ee0228429002a)) (q (w 0x9c50b803b0e89 0x8e413882cf0476 0x1d3418382f70286 0x1afc06d875302a2) (w 0x1a8404480150276 0x76c2ce4015808a 0x254c22683370b82 0x2240e1819307ba))) (q (q (w 0xc1a01dc0150eaa 0xec35f81930736 0x543aa833700de 0x121421481168077) (w 0x11418386be808b 0xb8c2ce8027121e 0x1d5401d8265099a 0x8844df4015802a)) (q (w 0x102c060825104fe 0x240a01dc2670942 0x2ecc00a40458a5e 0x2efc01f41178eaa) (w 0x22408b813b866e 0x119c0c64015802a 0x13cc2df85b90396 0x77208bcaf11536))))) (q (q (q (q (w 0x2540204151826e 0x5242168008812b 0xf4c085879a8013 0x45a085c25b085a) (w 0x5ac1c841178a46 0xfc00482670082 0x99c2cc8cf7022e 0x45e1c880408013)) (q (w 0x14542df4127824e 0x318457c803f024e 0x752004c00908d6 0xa3c216803d1776) (w 0x2543bc41278292 0x49e1338127012b 0x1de4164803b04e1 0xf6c1478b9910c6))) (q (q (w 0x99c3b386b30b32 0x99c14780388077 0x42c04a4039937e 0x24093803b007e) (w 0x1f52004c06f04ce 0x119c57885d90bda 0x1a5c360864508aa 0x2401dc2bf008e)) (q (w 0xe2004c06f008e 0x2204ac03d0dea 0xec0448015199e 0x2600a806f008e) (w 0x99c2cc8039022d 0x224022828f05aa 0x17c01c87788077 0x57c3d5828f05aa)))) (q (q (q (w 0x22466780890076 0x24125800900de 0x2600a806f008e 0x1344d6855b05ed) (w 0xa3c14c80b30fd2 0x54037804700fe 0x2efc0448009066e 0x2240048337007e)) (q (w 0xe6214807a8013 0x68201dc1370341 0x6e44de818703e2 0x11600484290292) (w 0x163c22683b707f1 0x10c445b8af90652 0xc8c3008758808f 0x188c1d08325000a))) (q (q (w 0xe40e1804100bf 0x224023803f05b2 0x218a01cc0090852 0xa3c3b386b3102a) (w 0x18bc04f8638808f 0x6ec02087e911fa 0x1de417b804d050e 0x11c01f810b01c6)) (q (w 0xe43b38267031e 0x22400481290386 0x31440264039802a 0x99c07182f7008f) (w 0x2efc01f80451766 0x19d400480890072 0xaf201cc015004a 0xcdc01f878d177e)))))) (q (q (q (q (q (w 0x4ec0c58064808b 0x540048039008a 0xa341cb40098112 0xe9429c401581de) (w 0xe60cf828d03c2 0x148c16b40458012 0xf9411d86d10486 0xc72032c2250a72)) (q (w 0x93a03dc09301de 0x1ec06d86d10556 0x1a5c0fb81b100ca 0x7140ac407f8012) (w 0x1b4403f89770113 0x7dc032807b01b6 0x11600480450d2e 0xafa032c0390d71))) (q (q (w 0x2403280450072 0x13a2022cbb30073 0x69c14f823b0af2 0xc7c5df87bd0302) (w 0xafc0cf81f7051a 0xe60048039008a 0x8ec29c87cb00f5 0xd4c004803903ee)) (q (w 0x39407840458012 0x1ec0f5858f0b4a 0x1bec11d853903ee 0x241a9855f0d36) (w 0x7042078a3c80cb 0x1baa03fc0270452 0x25dc27081c50d76 0xc1a04fc0270476)))) (q (q (q (w 0x1fc03d809f0556 0x24032837707ca 0xe4004804506a6 0x48c25340459766) (w 0x14e403d8a1d060e 0x240fb80390476 0x1960048353008a 0x14428a83290751)) (q (w 0x13dc55a877906ce 0x8e4167806913b6 0x9c11d81ad05ee 0x1eac4ec87bd0302) (w 0x19401c870d06f6 0x232439f4027808a 0x194022870d004e 0x24162800906a6))) (q (q (w 0x8ec26f8010804f 0xd841a9839f0c86 0x46004802703ee 0x9c00883370e0d) (w 0xac415780468073 0x9c00480110072 0x51405d800a8013 0x1bc5d581ee8023)) (q (w 0xcc00440278012 0xe82013c0270073 0x1d54022c7430d42 0x1194281404783de) (w 0x224c00983230cc2 0x9ec27b8b8104da 0x2ea428e852d0fda 0x241f380138362))))) (q (q (q (q (w 0x5041fc4051804e 0x2ebc100844d01ea 0x5cc4768a870456 0x164434880990652) (w 0x1fb413d84f701f6 0x4a40d884c9146a 0x1d9c35983e70012 0x14401380470da6)) (q (w 0x60c06e8a3c808f 0xa8a028c1370172 0x50c09b80510226 0x1a6c37d806680a3) (w 0x1bdc5d9805080cb 0x1bec01383a100ca 0x11c38686b90d36 0x1f640f740278012))) (q (q (w 0x9c01280270012 0x9c0128754808f 0x9437c4027808e 0x1460c18362808f) (w 0x28c3a1815b0b25 0x9ac13b83eb1296 0x1a840d88adf0252 0xca45cb406583b2)) (q (w 0x172428a859d118a 0x19403783b90172 0x19601382bd0d7e 0xa8c14480d102a9) (w 0xbac464872b0286 0x9c00480650d7e 0x1fe059890080cb 0x145410f82b30109)))) (q (q (q (w 0x6c403f806f141e 0x27e03280270012 0x1bc4ed851503fd 0x27c4f8807f0177) (w 0x196013800900ca 0x170c2e283590cad 0xe4032409f857a 0x8f447640d187ce)) (q (w 0x18dc04240dd8012 0x1bc032812d01ba 0x2852068c02701a2 0x9c00480330772) (w 0x8c400488ed00ca 0x172032c06501a2 0x263c0568a2908b6 0x1a843a1806f0362))) (q (q (w 0x2a72068c00900ca 0xa0a06ec2bd0772 0xa4c04281f50182 0x9c06880dd01ae) (w 0x245a280650012 0xadc06c40c180ca 0x9c06080250ea6 0x2c8c55440c180ca)) (q (w 0x2a4405d40d18b86 0x2ec0bc88f48177 0x9c00480650182 0x170c5cf85c480cb) (w 0xe437c40bb857a 0xc340cc403980ca 0xaf41dc80b90b92 0xb4c37b40c18d72)))))))) (q (q (q (q (q (q (w 0xc14185824109ae 0x240b9869b0df6 0x1be401380390182 0x1e0c019403980ca) (w 0x9c01c8377056e 0x9e03286f90012 0x32a01cc0330df1 0x9c01c83e70d36)) (q (w 0x9403286f90012 0x27ea013c0650df2 0xe63aa87430d42 0x1961e181d70ad1) (w 0x14609b80b900a1 0x1d0c35080670e55 0xbcc02840c18eaa 0x1afc01c806f0182))) (q (q (w 0x73a01cc755008a 0x16d41c740518fb2 0x1d5402880c081b3 0xda201cc0090072) (w 0x99a028c27d0396 0x15a40188557169e 0x24e41e18c83045e 0x168c0c681110bfe)) (q (w 0x118422883230376 0x2be42188ba50b72 0xc629181c305c2 0x38e2918c2700dd) (w 0x118435e80650221 0x1f440dd85a50b46 0x2ea421885b915f2 0xc407183e70a46)))) (q (q (q (w 0xc601c8009004e 0xc2c182821105b5 0x99c20584d10956 0x185c32380b7011e) (w 0x1f4454d865b0cc2 0x2ea40dd8461165e 0x16e42c782750b1a 0xf9c2df85ed0252)) (q (w 0x244411b40659222 0x1a3c133406580ca 0x23e0e185ff1996 0xc94071c6010081) (w 0x28d4277808f0e16 0x70c094889304e6 0x2dc277827a811f 0x7400080071996))) (q (q (w 0x1c2c06c85ff0c2e 0x1419180e28003 0x4a40478001064a 0x1603283e70386) (w 0x2e0410881470219 0x23b454387fd17e2 0x14003c46502e6 0x70c032851d0a5a)) (q (w 0x1c1c58c86800b 0x1a5c360851d0a5a 0x160e18065000a 0x11442d1811109e1) (w 0x16fc2dc81bb08c2 0xdd2003c3e71752 0x73c397801d851e 0x9b46724065908e))))) (q (q (q (q (w 0x23e13984c904f6 0x185c04783b31299 0x1d62047c1290e16 0x1942da808f0ede) (w 0x19600383e704b6 0xe8432080570489 0x743ac40578cc2 0xfc0e18b8100ae)) (q (w 0x5cc1858a870422 0x1c296851d00ca 0x321a003c03f000a 0x1324385894d0b4e) (w 0xe841f386970d82 0x1400386c10d2e 0x9c004803101f2 0xbf402840058072))) (q (q (w 0x4a4641827504e6 0xa0439f400784d6 0xd0c3b386b3000e 0x2407c8038800f) (w 0x2ee437a8252803b 0x1de4215803d00e2 0xa3c05c8041000e 0xd5c39f403184ce)) (q (w 0x10464183d7000e 0x1acc14782670062 0x1f3a003c6d30ece 0xc0c109817b02ce) (w 0x1acc1a5862f060a 0xc41ba87788063 0xfc14782670082 0x14369801d000e)))) (q (q (q (w 0xe401381c30012 0x8d2002c039004a 0x9cc0e587d511a2 0x1d0c350878115e2) (w 0x9ac2c985b11296 0x73c39581c3011a 0x1afc1ee83db1a26 0x1e00480270386)) (q (w 0x98a00ec1cf1395 0x20d404e87f5066a 0x7422f8d1303ea 0x240038743015a) (w 0x1afc0bf8026800f 0xed41a1873a803b 0x70c0468743017e 0xc414b87448063))) (q (q (w 0xa3c169872b04d6 0x1afc00e804101ce 0x1bc00280270012 0xaf4174401d800e) (w 0x1e002800700de 0x7400382d3060d 0x26ac2e34007800a 0xadc018c2bd003b)) (q (w 0x237c0f387448073 0xe4176828f0166 0xadc41981c307ba 0x50c50c4039807e) (w 0x1afc018830703ea 0x1c01f82b70072 0x1e00280270012 0xe600282bd06f9)))))) (q (q (q (q (q (w 0x14616482a10099 0x11f44628bf90b91 0x1443f480990712 0x5cc182803300b2) (w 0x17d4192871080a3 0x104094862300b6 0x144159804d059a 0xc2c182822f0482)) (q (w 0x2401c81730386 0xe60038005004e 0x8443e7807d09b9 0xc1418586230a1e) (w 0x18dc2e0804d089a 0x27c0b980330b2e 0xe401f82b70082 0x70c0048005000e))) (q (q (w 0x2ecc3aa4005804e 0x1acc0654007800a 0x1c07c83e71766 0x32a2003c009000a) (w 0xcec05c842b05f2 0x170429b83ff0073 0x2401983b90172 0x9c0e18101000e)) (q (w 0x204013403f800a 0x1444fa874480a3 0x1bc002803f036e 0x15e470875280a3) (w 0x1401f81b700a2 0x14dc01c81ec80a3 0x2e42af85c11552 0x1c02883b9000a)))) (q (q (q (w 0x140db8057007e 0xd1c0194039807e 0xfe0048007000a 0x144a028c9710d7d) (w 0x14402bc06f0772 0xfc0038005036e 0x188c0d240078072 0xf9c00281290082)) (q (w 0xdca019c0090066 0x132201cc379067e 0x344c264403f9756 0xd34350800907ba) (w 0x140db80270386 0x1322028c033000e 0x14435f81b71186 0xcc00286a1069a))) (q (q (w 0x166297891080a3 0x1c00280b10011 0xcc02887450d42 0x50c0aa81a280a3) (w 0x1bc068811d199e 0xcc003800500a2 0x1643aa80270012 0x240198007000a)) (q (w 0x9c09f86be804f 0x2efc0198005000e 0x26cc3c94005800a 0x9e1ce8004800f) (w 0x1ef2019c2b10635 0x7dc14680331766 0x2efc0028191004e 0x9a44d98068804f))))) (q (q (q (w 0xce14681f71972 0x141bb80518112 0x16e0e2803280b3 0x16c032c6b10991) (w 0x4c202dc34d02b2 0xce01981890472 0x1640d6807f00b5 0x2efc0048005004e)) (q (w 0xac40fb89a2804f 0x1ea202dc0050322 0x1ddc3cf862f0a8a 0x1fc0ac80510a86) (w 0x9c1a4800900b6 0x2efc02c81ad000a 0x10c5d9870c804f 0xcc156818880a3))) (q (w 0x2bbc464873f0f7a 0x140138bbf00a2 0x9c40a78386804f 0x81c1568239063a) (w 0x67 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,20771398456974586792249812468583596056),(2,1572990),(3,132504104607897),(4,1032288),(5,8117414157133414498332),(6,4685909880171911127046),(7,2271870063785038429046003443376148),(8,626460530957835909031850147868),(9,563003285372739608),(10,106113140097052),(14,9335115456374825811996),(15,4169450602750133084177),(16,508929300297293829),(18,532505),(19,84121096085549),(20,202684525636165649),(21,8389156923),(22,279807092532163871304199512068),(24,9335115456366504149020),(25,8892199941072235773980),(26,95668316930076),(27,7969777159096690180192),(28,8560226109437798195336),(29,527422909926355672192596148252),(31,436888748689694726),(32,102),(33,12953395353),(34,105561505398813),(35,105564390883353),(36,436891499951923229),(37,572022031244861531),(38,12482723869),(39,79724055724060),(41,72844901930780604878290988),(42,112709404557340),(43,1139516264478441500),(46,262472607915915075424704692230),(47,60450903198231269686353944),(48,572025876582457350),(49,8892199941622730260576),(50,1080925488857808932),(51,563003284164927494),(52,11678236816),(53,144437193886544092579995686408045693636804291800006662),(54,16979787800),(55,14228652116),(57,21103969179240050838550577035515969556),(58,14228119617),(59,756636626188566556),(60,103365905063980),(61,7121298993144553373724),(63,53332018495517),(66,12482584605),(67,21103887997606946652363135228766781446),(68,132504104591486),(71,309521885637890007169809743896),(72,38387564173824331994382342),(73,106113677393948),(74,497707512616113755985929740332),(75,53332421550109),(77,16107044901),(80,50583239368723),(82,184665178854596613),(90,262470492295730749823648940038),(92,117108257234972),(93,1139503067654586396),(94,6493974558611322961964),(96,1135012671696674880),(97,382823562593116179),(98,12482543645),(99,26296571754015242508697604),(100,8523751494),(102,7121285463106096824348),(103,623994624701762420457104318493),(105,46184320573446),(106,117658147291287),(108,37782953690065526436937734),(109,68727060275206),(110,1139527806666219548),(112,7121240411162475331612),(115,864784047456559168),(116,572010484829143062),(117,92367365668893),(118,477902286077393003014421413932),(119,106115556016156),(121,869298094726193305),(122,4353868498393568370719),(126,160632054763455899274931994471816692563974),(127,905329640591269984),(129,527420794343181932181387477020),(130,138549807538300),(131,105563317854232),(132,869297544768987180),(135,102815008776220),(138,986394433884217503),(140,119857371897885),(141,954869234142969896),(143,8523841601),(144,7382818854),(145,869298640253304876),(146,120960573808661),(149,8523751431),(150,139102515462172),(151,8117414157133414563868),(153,32039854976030798359207942),(154,8117414157133011845148),(155,103916398542876),(158,2292184664664640061592714541776902),(159,3020136473),(162,139103052759068),(164,88520954478620),(166,7859218300091782864940),(168,842252303611559964),(169,102814739431452),(171,864759305693036608),(176,1139516821214666878),(177,69827176546398),(180,184663529318678545),(183,8389402709),(184,1139516821147426860),(186,292187098531805775515789541392),(187,9298028300794751361053),(190,50583239467028),(192,1085489014553444397),(194,106113677910044),(196,132504104698009),(200,106113677860892),(201,9334917245206341713948),(202,106113677795356),(204,9335119974266762002472),(205,72845455346594921403482248),(207,106113677860960),(208,64382679438873188518068252),(212,8523849836),(213,572025876582383622),(215,14647264279864243929094),(217,22542538711045),(218,869297542688145452),(220,121510329843740),(223,970583378696047932070993559558),(226,132507191599230),(227,139102516641836),(228,314470925933356867733220958214),(230,7121298999745919000620),(231,12549718044),(232,2751758343),(233,69826572148783),(236,864726316719898652),(239,1139540461049610268),(241,1085473625619038252),(242,8523497531),(244,8117522257818525302825),(247,1135012670488444956),(249,10201587777),(251,12953575550),(252,21104030036375405566276728696244142086),(254,12953551035),(257,129754989985836),(258,106115691405456),(259,106115691405438),(260,1062952877964754988),(262,122609976205438),(266,122610245099646),(267,532378599572174924786105581596),(273,76472675630912355271278620),(276,106115691053182),(281,58337607600937221424660524),(287,571993440922329094),(291,980482362844958496334863867910),(292,4686022498754461663263),(294,139101174177836),(298,2292135137391735876433281959460870),(299,106114751733804),(301,132503030800428),(302,106114751537196),(304,139101174456348),(305,3173137234747667398660),(307,11342651478),(311,16980287675),(316,990910679571980324),(322,1139527816665579556),(330,1004422578033639551),(333,869297540875780124),(334,139103053651996),(338,7121298999197303144476),(340,855724064126533657),(341,8892199942722241691692),(342,106115557187612),(344,139101174472732),(345,139100906020908),(346,139100906020892),(347,139104396091436),(348,1139516821349032090),(349,8744747601068144787552),(350,139100904849436),(351,83571205996568),(353,8389238813),(354,12953395326),(355,869298094726185113),(360,684593327211094044),(367,837761892352237593),(370,139103052759124),(371,596753900056949740349598933088),(373,1139516271525101596),(375,7181017124),(376,328789164097347609),(378,7969952814325564178460),(379,15973441662),(381,463918595274473480),(384,3911115114326763126790),(387,12482486297),(391,1080967272178647098),(392,66497856775236931906011164),(394,1139540462862295084),(411,16980516960),(414,8892321554204019794016),(418,179226167279687),(424,1085477469681352776),(425,14899748990),(426,436900847075696665),(428,139103053766684),(429,594269556058489351434217553961),(430,8191327260608715497568),(431,1613865),(437,7121298999746523037740),(438,3579082704007775592465),(439,534828484978274548545926037600),(440,1139445893116928021),(442,8892235968219517755436),(443,16107044904),(448,307042983687591156904182169644),(449,65289373785574160406405273),(451,869290396399943708),(454,4685981958111276752918),(456,900812844475146312),(459,869298094523908124),(463,139101174472748),(464,68723906158598),(467,572022031446270014),(469,869297543761887276),(471,35187056640007),(472,596753597714845880402928467996),(473,966663),(476,139103053717532),(492,132505178087520),(494,864775246866546728),(496,106115557187628),(498,132504104607788),(501,46734814511125),(507,21103969179240354066210741959428014086),(515,1085473625686343840),(525,119311441764448),(531,119311307448416),(532,119311307055200),(542,1139516820946157612),(544,869278846493868072),(545,10201563160),(548,34155290679404864846635014),(578,139103053717600),(590,869297543158374444),(591,1139527816666636384),(593,34156176177163598433558534),(603,8892321545959897243744),(612,46184320499718),(618,102815679848492),(627,999920078052130912),(630,990910679237263456),(634,35738288906269),(636,4685981958111478079547),(637,59379332751396),(665,1139543211641413676),(668,106114751643692),(670,21103969149529793160309151102037704708),(678,7121204408758232064044),(694,16107700336),(707,83022322073625),(717,7382818886),(718,9335119974268372779052),(742,10201767965),(748,696325),(756,307041169708493863709141647388),(757,1769950938648330244),(758,1024107),(759,1787965337157812228),(762,1783450743219552262),(763,1842008532686258180),(764,51132995239957),(774,8052418697223302950742622411472900),(776,1139531116745236588),(777,1841997538375368710),(782,3252503),(785,7919689735),(787,6788973832908948824137),(791,60480052453449),(792,16980476000),(798,139104395730988),(805,25390246441303524050518020),(813,1783483732595408962),(815,3219821),(820,38387933104198906747781140),(821,1769972933713297474),(824,2751668243),(831,8892199926225405911084),(840,1787965339372404740),(841,32039854976030798896054278),(842,72845197015620544632070284),(866,64878098767919),(890,828758550046113836),(931,34636696854548),(932,53332018831380),(935,562986240056729606),(941,990910679572062229),(951,1085478022927425689),(954,463922444504809545),(958,2435177405305369804804),(960,5704663045),(966,139102516641888),(968,1139527813981962336),(969,132504104607902),(1002,32039854976030797620887556),(1004,68725986533401),(1006,483364),(1011,262470491963644309505084358662),(1014,409641),(1019,409645),(1021,3355811881),(1028,12953575568),(1029,3911101602428839051268),(1031,19948973259217896451653636),(1039,118761551200325),(1044,6198831172425498492968),(1049,797230050293841964),(1052,106115489931360),(1053,3911115107729693360134),(1063,69827377668125),(1070,106115422945430),(1080,19345137664821423367127046),(1086,237713201929364838273316487174),(1091,12617998511),(1092,69827377856604),(1094,572019282331623504),(1098,6241755172),(1102,69825297104947),(1104,40136872591377),(1106,14228324419),(1110,4685981958111478079550),(1112,572022030372397118),(1114,69827377766429),(1116,2576175536712552971684041631965190),(1120,106115490078874),(1121,5704548377),(1123,14429913241),(1124,3959791657),(1125,328785314464317460),(1128,1783487582161289282),(1129,46734747664409),(1130,8523751535),(1131,328785314934104084),(1132,436889298781052953),(1134,53332018798621),(1135,47834460659732),(1150,56630687899686),(1153,7248453705),(1154,67626139820052),(1156,46731391868936),(1157,436896998315237401),(1161,139102986403949),(1164,68725986779165),(1171,572025880072405054),(1173,5704851481),(1177,8523849820),(1179,68725986590749),(1189,531483585405214770),(1191,1085473625686220896),(1193,50583374045213),(1197,869299742717722664),(1202,50583374045252),(1212,34636696854536),(1219,139104060145757),(1220,7121298997547969486944),(1221,4899315717),(1223,50583239426073),(1225,869298094726316192),(1226,92369177583640),(1228,8389304349),(1229,5704663065),(1230,106115624067225),(1231,6788973832909150150729),(1238,12550865071),(1246,8892321552557503938656),(1254,5704589341),(1269,328789163828871193),(1271,2576128492272046993798200480104454),(1274,5704851492),(1275,572024230469492798),(1287,884777),(1288,1677885447),(1289,1941545),(1292,1556503),(1294,3959660569),(1297,4686004451915929427988),(1300,7584178212),(1302,572024230469492830),(1304,5704851497),(1306,598021),(1310,119860459012136),(1312,572022031445876783),(1313,572022030372134943),(1318,382851600072499204),(1321,8389484636),(1322,2751774728),(1324,32946327961781993803399172),(1330,5704802324),(1341,548900),(1343,84023517447329088113098760),(1345,328785315336847385),(1349,508960090381066257),(1352,5704589337),(1366,119860996178004),(1373,26391030734853),(1381,8389533755),(1382,6174711875),(1390,38387564232380474206789669),(1391,5704589317),(1393,69823350825001),(1401,572024230268117079),(1404,8389533788),(1407,7181017129),(1421,557097),(1422,1139531116745236680),(1424,572010485164728400),(1425,139102919499964),(1430,1139531116745236628),(1438,8523849841),(1443,572019281995948105),(1444,218256145448999),(1445,118210453528729),(1449,8389533737),(1450,1135017065582338089),(1451,4685981960860659884105),(1453,2576145827663652890332513010057222),(1471,8389353501),(1481,69826572509222),(1486,237587),(1488,64878098653231),(1490,8389533732),(1493,6510256157),(1497,1024045),(1503,925741),(1512,572025879736934462),(1536,118211795812505),(1538,35736879603729),(1544,12953542825),(1556,1787965338365960198),(1559,16980222140),(1564,990909029432852621),(1576,483373),(1594,1139527259594784796),(1603,684579032150540312),(1668,963840147165290563),(1673,53332153114653),(1701,105015911235728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2292840 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1b4028c37104f5 0x1401382ff036e 0x1460d6805080b3 0xcc3c9810f1181) (w 0x1cfc09f87bd055a 0x2efc5d986d318a2 0x9e013800500b2 0xc6419081950451)) (q (w 0x9e01380408067 0x1e7a02cc28d0009 0x93202dc6d11522 0x2ab2038c005004e) (w 0x30bc2e2807d86b2 0x3bc0b0408181de 0x23600280270176 0x9c0408a9100d9))) (q (q (w 0x206038808d000a 0x1c3412b828b0065 0x543698a9101de 0x7dc0e6408d8f42) (w 0x1401380ef0322 0x14040808c813b 0x83408c4081804e 0xb7c38282b9042a)) (q (w 0xe7c0b081f71216 0x9c002806d06a6 0x584381408d8012 0x9c002839f011a) (w 0xd4c2508354811b 0x24002845f00da 0x296204fc08100e2 0x19c450780a511b2)))) (q (q (q (w 0x1b2435481b102da 0x24038808d013e 0x6c403f40718102 0x140bb870c80ff) (w 0x1c43d0807f0012 0x71a038c0090102 0x1fe0138005073e 0x1fc00282c50e19)) (q (w 0x8c325408180e2 0x2ac325408d81be 0x19c43598a19011a 0x1b4c27984f7072a) (w 0x574154408d8362 0x2344f58225063a 0x6c40fb80ef07ce 0x1404e80810da6))) (q (q (w 0x1c6038807f004e 0x21410383e10541 0x9c00280710102 0xcc0c8823280e3) (w 0xcc12b86b880ff 0x1ae2040c0ef00fe 0x23600280590516 0x20601380050102)) (q (w 0xe8204ec29101d5 0x13204fc6c10d2e 0x1401381091232 0x23404f80710012) (w 0x1fa040c0710102 0x1f74643407f81de 0x1b0434b89950742 0x1c40e1802700b2))))) (q (q (q (q (w 0xf9401940598102 0xa6c35e403381de 0x24dc0d887dd00fe 0x267429c407f8362) (w 0x16403f408d862e 0x9c00280090102 0xa2c34d405980e2 0x19e015806680ff)) (q (w 0x20607781f70639 0xbdc37b409f87ca 0x65403481c50516 0x1fc033809f030a) (w 0x54439e406786ee 0x1fe040825d07ca 0x224040c29b0e79 0x1fc0c2819500d2))) (q (q (w 0x19e03381b10fba 0x19c565828b00ed 0x240388005004e 0x9c002806716a6) (w 0x1bd2033c00900e2 0x654034827f0b0e 0x1bdc1b5815d030a 0x3b2034cacb01de)) (q (w 0x1a44608151032a 0x3bc06b837703ee 0xcc04040698066 0x1a40d887dd174a) (w 0x1c4013800500ce 0x1f64004400580b2 0x1602c800500e2 0x113439582b50b8d)))) (q (q (q (w 0xf741ed8b2103ca 0x141c01e8039077a 0x13dc4fa83290e8a 0x1be40db84f30a2a) (w 0x1d5402b8005066e 0x26002811f036e 0xa3438682b1080d 0xddc00481910086)) (q (w 0x9e17585c28013 0x47c3aa84f30a2a 0x230c0364033800a 0x1b4c056805c8073) (w 0x147c31188a50072 0x6dc1f384f30a62 0x30441358734807b 0x171c1dc870304e6))) (q (q (w 0x41438640578562 0xf4279851500ae 0x140db85950066 0x314439f40098012) (w 0x1d54386894f055a 0x1408f8009066e 0x1d52004c04106ee 0x283c28a811f004e)) (q (w 0xac40c44027800a 0xb74003831680af 0x64402b873f055a 0x98439e4007851a) (w 0x232401380070f7a 0x9e14286c8800f 0x14646481b700a2 0x227202cc62301a5)))))) (q (q (q (q (q (w 0x1fec4f7880f12f2 0x27ac017898b044e 0x144369802900b2 0x188c57f811f007a) (w 0xc8c2ca8a0f0a62 0xcc0db800509ee 0x1e02081b7000e 0x1de451883b10f41)) (q (w 0x52419b8181096e 0x13ec07f87768053 0x1e7a019c515036e 0xac40ef80330f1a) (w 0x1c0ab80290f7a 0xa6002811f0012 0x264a019c8c3057d 0xbc439f8225055a))) (q (q (w 0x1e844de87791192 0x6dc19b81810066 0x16a019c2bf0126 0xcc3de82b10f1a) (w 0x2400381570052 0x1e5d98005023e 0x17ac2528453037d 0x163c057865b0013)) (q (w 0x9cc13d8c2905de 0x1a8401f8049173a 0x1c0db85950e86 0x4ca014c005023e) (w 0x1aaa004c0af0012 0x2d2c004801901d2 0x9b402683230a62 0xbbc279858f0b22)))) (q (q (q (w 0x1fdc13d87dd09ee 0xa400281b70b2a 0x340834009800e 0x1b4a00cc7430d42) (w 0x363598767001a 0x3409f87dd004d 0x6dc5d580090032 0x2ecc002811f000e)) (q (w 0xf6440480ce8013 0x28c43d0842909da 0x60438684b70ef2 0x312013c19f066e) (w 0xa52014c0ff055e 0x2c741c184e71802 0x28c43cf8429090a 0xddc14680290eee))) (q (q (w 0x6dc02180270f7a 0x47c0ab819f000e 0x9e5d98009000a 0x1c004813f057d) (w 0x304435c4007804e 0x1e5d980068013 0x2a40b6845f001d 0x24c0dc89bc801f)) (q (w 0x16a42568a2c804f 0x194432a866b0c26 0xce158878c8053 0x202404580830021) (w 0xa34163831b0642 0x1a008c19f0562 0x39c3c84007977e 0xfe1a280c8807b))))) (q (q (q (q (w 0xe1a024c29d00f9 0x26b442e836b0296 0x10c3b7874480a3 0xadc007803080b3) (w 0xddc0028755020e 0xa2c1cb4031800e 0x110c007805b81de 0x20cc1bb80590062)) (q (w 0xc6003800500ea 0xf7415e898712c9 0x240c28a80430eaa 0x17646e832f000e) (w 0x16c002892b020d 0x1c01888dd00ba 0x2ea018c00500ea 0x93400386b9001e))) (q (q (w 0x1c018870d0df2 0x1ba007c00500ea 0x1c00787a10c7a 0xc60b7800f86ee) (w 0xc6018811b00dd 0x253c1d5830701dd 0xcdc369805d800e 0x47c0ab870d0086)) (q (w 0x19e1bb8337000a 0xe84034c061190d 0x1a5c3608005000e 0x10c033837700ba) (w 0xe8403081d880bb 0x1400387430d42 0x1740028107004a 0x207c450407180ce)))) (q (q (q (w 0x189c27f854f03f2 0x10a42ca85a10686 0x10400286a10e86 0x1d1407380370416) (w 0xde133828f0852 0x6c10d85cf10f9 0x189c02f88fd0c5e 0x35c00285950722)) (q (w 0xdc020828f04ce 0xdd4038805d00ce 0x1c40038377051e 0x1760a481a0806f) (w 0x1ea01dc1490075 0x1bec1d0806112b6 0x19c00280370d36 0x11c1bb800707ca))) (q (q (w 0x172023c0370d72 0xcf202ec00701de 0x2744c4880905ce 0x1be441483e500ba) (w 0xdc0338377000e 0x1bda02ec0470852 0x1c11f83a10076 0x174023869b0df6)) (q (w 0xee01b800500ce 0x1a4c19c84331479 0xbd428e852d04da 0xe840d481ab0992) (w 0x1434d86fb07ce 0xec213834d00ce 0x1201bc037008e 0x11e01b803b967a))))))) (q (q (q (q (q (q (w 0x15245e880fd1459 0x165429185a1000e 0x1a84020805d800a 0x19e1cf883880bf) (w 0x1c60028007020a 0xaec3a68b470081 0x1401b8007062a 0x64a03ec4850e8a)) (q (w 0xafc003807d060e 0x1f602380710eaa 0x47a03fc39f0f19 0x1403e8081967a) (w 0x20e021807d806e 0x1408f803d0ea9 0xdc03e80830076 0xf602380708077))) (q (q (w 0x2cb415385cd02a5 0x109c18a82b30b3a 0x18442ce4047890a 0xc1c15e85c90a2a) (w 0x41c2138007008e 0x1408f8755090a 0xdba01ec03b007a 0x148c2ca842711aa)) (q (w 0xec01b803d000a 0x1c147814c807b 0x171a01dc03b007a 0xe7c2428b230332) (w 0x2b2c06d8076807b 0xf4386869b006e 0x1be201ec03b000e 0xdc01d803d0102)))) (q (q (q (w 0x4e41314037800a 0x235c51a822d018e 0xee0d889eb1196 0x5a401d878d0ef1) (w 0x1c04280a707c2 0xdc0d88a7b0ce2 0x35440482888077 0x4d40978217009e)) (q (w 0x3bc049827b0132 0xafc003803b0372 0x21c201dc0370362 0x158c2e985d1028e) (w 0x192c0108abb045a 0x163c27984f70a4a 0x1f7424f82770d66 0xbfc1f38085014e))) (q (q (w 0x1433881b10b2a 0x1cfa010c34d006e 0xcc0dc81cf04f2 0x1c01d84270042) (w 0x8615f80370362 0x28d41078691048d 0x1c4f58a8311ae 0xce0d884f70646)) (q (w 0x9da01dc3510eed 0x6c4541801b0066 0x13c404807a8067 0x3bc049803d826a) (w 0xcc04c80a70372 0x1c01d89eb044a 0x8415f80370362 0xb7444380528077))))) (q (q (q (q (w 0x6c406283e1008f 0x1c03f87bd006e 0x1fc3de80270042 0x8600380210076) (w 0x4ca01dcb53006d 0x17b419180a70d2e 0x2c6c161827b16fe 0xb7403d40538362)) (q (w 0xf203bc00700e3 0x1dc39780330132 0x38404980ef006e 0x1af2019c1b9000e) (w 0xec070803300e2 0x14c0d887dd000e 0x192019c0370042 0x14c0198027069a))) (q (q (w 0xf9c0d880210076 0x2b742794021806e 0x212013c0050a92 0xee0038033836a) (w 0x1c01b80330041 0xf610282aa8067 0x3bc0cf81cf0205 0x8600380210066)) (q (w 0x1c0428a130629 0x10428a80268067 0x121401980dc804f 0x1c002811f0eaa) (w 0x13d2019c0370042 0x14e00287e71172 0x2952032c3231635 0x14c00bc0170036)))) (q (q (q (w 0x2b8c6028b7f00ca 0x1140d482c30a3a 0xcc01b8021000a 0x202c25787748037) (w 0x153c198883b065a 0xbc002862f05f6 0x1d6c13d402f8082 0xdc0dc81b11636)) (q (w 0x19c401740338036 0x1d14350841b0e9a 0x140838033084e 0xbd2010c0370042) (w 0x84017c42906be 0xb42010c01b006e 0xdc010801b07ce 0x6e01b801b005e))) (q (q (w 0x1d1c06183a70fa9 0x263c22b87d48043 0x6c433885250a2e 0x1df2017cadf141e) (w 0x163c13689f70432 0xbc5c985d91336 0x41c4278157000a 0x1403a87430d42)) (q (w 0xce020801b00de 0x195422b8953007d 0x13cc2f785f711a2 0x55c13b826d15be) (w 0x2cc3a781b113ea 0x1d4350874300de 0x1d1201bc0050036 0xf7414788df012a)))))) (q (q (q (q (q (w 0x1be40378595000e 0x2cc002801b00ea 0xcc00d806f006e 0xa3421e870c8067) (w 0x1c019819f0086 0x19fc59e8376806f 0x67c01b8007000a 0xec01940378066)) (q (w 0xeac1834037806e 0xafc01980070e1a 0x7f416f403b806e 0xafc01d839f1072) (w 0xee0038033006e 0xec5328a11005d 0xbe01b82bf0152 0x48c2e380470f79))) (q (q (w 0x283c50e83070a2a 0xcc003844d005e 0x5f401b82bf0076 0xdc15f80a90076) (w 0x19c381402f9332 0xcc003801b005e 0x1d7435483a0806f 0xbc00d80370f42)) (q (w 0x145417285c6806f 0xcc1cf81b109e6 0x1d743a787a1000e 0xdc017801b0d52) (w 0x1c0778838805f 0x1c3201bc02f0067 0xbc00380370176 0x24c003854c806f)))) (q (q (q (w 0x28f201dc037005e 0x43c08a800b00aa 0x2f456585390dee 0x148c444844d0076) (w 0x1c077801b00ea 0x1401b802f0126 0x2c33f83768017 0xdc0178093000e)) (q (w 0x128c224802c8017 0x1cac1358a230f02 0xd4484820b110e 0x1a843a1859502ba) (w 0x1c0178755057a 0x1d400580ad02ae 0x164a016c0050036 0x288c3c08073149a))) (q (q (w 0x19a42ca826b1482 0x2c056802f0e86 0xde002801b00ea 0x164446984ef1185) (w 0x352c151403b8946 0x1cac44381530622 0x5140ab802d006e 0x1c0178755057a)) (q (w 0x2c002801b00ea 0xf6c0f2872a805b 0xb415f8267039e 0x1400d80750df2) (w 0xb6003802f0016 0x6c03a800b00bd 0x221a01bc005005a 0xd4030872b026e))))) (q (q (q (q (w 0x1c01b8833017a 0x1be43508743005e 0xb400d80750016 0x1c00a400b800a) (w 0x2c54882bf002b 0x2c5a9802d805e 0x19fc3ee873c806b 0xbc04980070362)) (q (w 0xde01a800b005a 0xbc049800703c5 0x26c46186d0807f 0xfe01b8035007e) (w 0x249c07b84a106b9 0xb241ec804f0336 0x165403182ab007a 0xbc049800701de))) (q (q (w 0xd6c05e403d800a 0xd401b803f007a 0x6c03a8007005a 0xbc049800b000a) (w 0x1d540138630805b 0x6c03a800b02ae 0x182005c02d000a 0x2c39587430d42)) (q (w 0xb4002801b00ea 0x2e0178007039e 0x6c005803300dd 0x6c0058703005e) (w 0x24c0a281e8804f 0x1843d0402d80de 0x1439a802d0067 0x6c005875d0d52)))) (q (q (q (w 0x1c0e78027005e 0x440374027805e 0x9c017801b0016 0x1d7435480050066) (w 0x1cd2008c01b0016 0x1c0138011036a 0x2e00d800b00de 0x1ac046401182de)) (q (w 0x13dc19980b48037 0x1453d80911452 0x28c13b40278016 0x744013402d84da) (w 0x6a013c1b1005a 0x1bdc0488a411486 0x644021849d0df6 0xebc2ca800b051a))) (q (q (w 0x141f38075004e 0x44221800701de 0x1cac27c80408037 0x1be408383dd09aa) (w 0x1d400380270036 0x6e002800b07ce 0x41a004c4410011 0x2904026800907ba)) (q (w 0x9244e683af04aa 0x2cc6898749120a 0x2841f38075012e 0x6c22f8a8b159a) (w 0x2600285950016 0x4f42b58ba10081 0x2441f3807516b6 0x1c0028595004e)))))))) (q (q (q (q (q (q (w 0x594010401b8016 0x2c3a480910012 0x6ec00d80050b2a 0xec3a4801f09e6) (w 0x4ac0058009015a 0xf9c06b88a5000a 0x1a545aa40098012 0xa3418b8809009e)) (q (w 0x2c1f3800f0322 0x443de83e501de 0x1b4a00dc0070012 0x24007801b1522) (w 0x6e00583e70022 0x7e36881710e79 0x6c400f80570071 0xf9c0088009001e))) (q (q (w 0xc0200fc0070016 0xfac04383ef1296 0x9ac01682770bf2 0xf9c00480750136) (w 0x8600285950016 0x7c010805700d9 0x24007801b1522 0xecc00583e70022)) (q (w 0x3c4e680050b2a 0x2c1f380110012 0x15b415b801c8037 0x6c3aa82bd0012) (w 0x4400283e700ea 0x2400789cd000e 0x2600583e70022 0x46004800718e9)))) (q (q (q (w 0x30e41dc842b0445 0x3bc0c880b9026a 0x1b4a00dc3b9000e 0x1c00a869700d2) (w 0x6c0084015800a 0x14f2008c01500da 0x16844448a530a5a 0x14200ac0050016)) (q (w 0x6e14580ef05ba 0x147406c81af0cb5 0x114400285a10012 0x16e400ec00b08c2) (w 0x142ca86230b42 0xf940778202803f 0x1454003805d06ee 0x168417f801f0b6e))) (q (q (w 0x10400285950c46 0xc0118a7e803f 0x74400e84f28007 0x83c0d9401d8362) (w 0x14b41fb87e71576 0x294c124836d002a 0x1f740e8801d0b6e 0xbfc00f81b10ce2)) (q (w 0x1684008800b0b2a 0x1c02d4015800a 0x82200ec0150e1a 0x7e07780cd054a) (w 0x7a010c1e50009 0xb24010873f1426 0x742ca88b1086e 0x140058015000e))))) (q (q (q (q (w 0x1344001860c803f 0x14340b18af3095a 0x19cc2d4861d09e6 0x19c400484730bd2) (w 0x1400581b1112a 0x7400886b3003e 0x163c3f64003802a 0x17d451a85ee803f)) (q (w 0x140457981bd02ea 0x7c12483810a9e 0x19c40058007000a 0x197c0df401f941e) (w 0xdfc2d584a50a6a 0x283c27b8395003e 0xc1b680410392 0x54359801d0362))) (q (q (w 0x2c00380050b2a 0xee429940038022 0x2c003800f06ee 0x83c014400f8b66) (w 0x15ac1a283c1078e 0x172428a8b57111a 0x12c31181210b36 0x142ca800b0a92)) (q (w 0x1b14489813c802b 0x22b41c6840501ea 0x166c31180150952 0x3bc17f80410a92) (w 0xc00785950772 0x5600280070016 0x9ac27b812504ed 0x1040e4830f0136)))) (q (q (q (w 0xee42998015002e 0xc00380ef05fe 0x56008800b000a 0x12c09e8b4911a1) (w 0x74c0208b930a92 0x1c0c60887351486 0xc17f8007001e 0x1aa400580050b2a)) (q (w 0x14ca007c009002a 0x1040e4879f0092 0x1400a86a9001e 0x44004800b000e) (w 0xac39640038006 0x3e00180070036 0x1d9c0078b1b0df5 0x1cb2007c0030646))) (q (q (w 0x13c428a831503ca 0x1c002800f0772 0xc3ae8323064e 0x47c3aa40038012) (w 0x4dc03c400f800a 0x7bc12d80c1000e 0x148c2b680070016 0x23a008c003001e)) (q (w 0x142d089330002 0x2c00480250026 0x6a4001800f0022 0x4b4001800f000a) (w 0x24001806f000e 0x40f987428003 0x3422008c0050006 0x4c37d828f118e)))))) (q (q (q (w 0x1d0c08f801101ae 0x1400185950002 0x32000c0090016 0x4002800b116a) (w 0x40fe83068007 0xc0368007073e 0x400580050032 0xf84079849c8007)) (q (w 0x1c45a870d010a 0x10c00580050002 0x360018007049a 0x3e00083a1001d) (w 0x13e43a9883300b1 0x1be41ee828f133e 0x3c13780850e56 0x1c00686a10082))) (q (q (w 0xc00580050002 0x1d3c57c8030801b 0xc000800b08ca 0x3e004800d0d52) (w 0x3c04281710f41 0xc006806f0236 0xe0008009000e 0x1400088b5023d)) (w 0x19437d40018016 0x140f2872d1822 0x40018743064e 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h50 h52 h58 h60 h64 h81 h91 h105 h122 h123 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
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
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2292840 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1123 u82 82) u85 85),Z2170,Z3357⟩,⟨(R u71 Z362 71),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2365,Z3810⟩,⟨Z597,Z1614,(R (R (R Z2616 u49 49) u52 52) u179 179),Z3989⟩,⟨Z782,(R u37 (R Z1888 u5 5) 37),(R Z2909 u128 128),Z4116⟩⟩,⟨⟨Z153,(R u71 Z1165 71),Z2254,Z3430⟩,⟨Z447,(R (R (R Z1495 u85 85) u89 89) u125 125),Z2382,Z3909⟩,⟨Z663,(R Z1658 u128 128),Z2762,Z4010⟩,⟨Z804,(R u101 Z1937 101),(R u57 Z3106 57),Z4138⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1202,(R u37 Z2291 37),Z3551⟩,⟨Z493,(R Z1548 u90 90),Z2420,Z3946⟩,⟨(R u7 Z720 7),Z1765,(R (R Z2804 u114 114) u117 117),Z4064⟩,⟨(R (R Z943 u17 17) u27 27),Z2025,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4167⟩⟩,⟨⟨(R u71 Z320 71),Z1224,Z2343,Z3670⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1582,Z2470,Z3968⟩,⟨Z762,Z1848,Z2862,Z4089⟩,⟨(R Z1021 u83 83),(R u57 Z2076 57),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z1021 u83 83)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R Z1128 u82 82),(R (R Z2191 u44 44) u171 171),Z3382⟩,⟨(R u71 Z369 71),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2369,Z3821⟩,⟨Z605,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2694 u114 114) u115 115) u124 124),(R Z3994 u115 115)⟩,⟨Z790,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2921 57),(R Z4122 u115 115)⟩⟩,⟨⟨Z158,Z1184,Z2262,Z3472⟩,⟨Z453,(R (R (R Z1499 u85 85) u89 89) u125 125),Z2388,Z3921⟩,⟨Z690,Z1712,Z2767,Z4016⟩,⟨Z810,Z1957,(R u57 Z3116 57),Z4143⟩⟩,⟨⟨Z267,Z1207,(R u101 Z2317 101),Z3613⟩,⟨Z506,Z1553,Z2432,Z3951⟩,⟨(R u71 Z733 71),(R (R (R Z1814 u67 67) u97 97) u115 115),Z2811,Z4069⟩,⟨Z976,Z2034,(R (R Z3209 u122 122) u125 125),Z976⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1228,Z2347,Z3696⟩,⟨Z575,(R u91 Z1586 91),(R Z2485 u128 128),Z3972⟩,⟨Z769,Z1855,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4101⟩,⟨(R (R Z1046 u5 5) u17 17),Z2124,Z3318,(R (R Z1046 u5 5) u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1137 7),(R (R Z2217 u105 105) u123 123),Z3388⟩,⟨(R u1 Z392 1),Z1437,Z2373,Z3854⟩,⟨Z629,Z1643,(R u37 Z2714 37),Z4001⟩,⟨Z796,(R u37 Z1908 37),(R u57 Z2928 57),Z4128⟩⟩,⟨⟨Z162,Z1193,(R Z2274 u124 124),Z3505⟩,⟨Z458,Z1534,Z2401,Z3931⟩,⟨Z702,(R u50 Z1728 50),(R u50 Z2772 50),Z4054⟩,⟨(R u50 (R u26 Z879 26) 50),(R u37 (R u7 Z1973 7) 37),(R u57 Z3124 57),Z4149⟩⟩,⟨⟨Z288,Z1213,Z2332,Z3644⟩,⟨(R u91 Z529 91),Z1562,Z2439,Z3956⟩,⟨(R u71 Z742 71),Z1822,Z2824,(R Z4074 u115 115)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2053,(R (R Z3232 u64 64) u191 191),(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z338 7),(R u26 Z1296 26),Z2353,Z3743⟩,⟨Z588,(R u91 Z1591 91),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3978⟩,⟨Z773,Z1866,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4106⟩,⟨Z1083,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3323,Z1083⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1146 7),(R (R Z2222 u105 105) u123 123),Z3420⟩,⟨Z440,(R (R Z1469 u30 30) u157 157),Z2377,Z3897⟩,⟨(R (R Z647 u69 69) u73 73),(R Z1654 u128 128),Z2755,Z4006⟩,⟨Z800,(R u37 Z1915 37),(R u60 (R u57 Z3002 57) 60),Z4132⟩⟩,⟨⟨Z185,Z1197,(R u37 Z2284 37),Z3545⟩,⟨Z479,Z1541,Z2409,Z3940⟩,⟨(R u7 Z710 7),Z1749,Z2794,Z4058⟩,⟨(R u50 Z883 50),(R u101 (R u71 Z1999 71) 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z4160 u115 115)⟩⟩,⟨⟨(R u7 Z304 7),Z1220,Z2339,Z3663⟩,⟨Z547,(R Z1574 u27 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3961⟩,⟨(R u71 Z749 71),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2841,Z4079⟩,⟨(R (R Z1017 u82 82) u83 83),Z2057,(R (R Z3236 u64 64) u191 191),(R (R Z1017 u82 82) u83 83)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2358,Z3753⟩,⟨Z593,(R u91 Z1597 91),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3984⟩,⟨Z777,Z1870,Z2895,Z4112⟩,⟨(R (R Z1098 u30 30) u150 150),(R Z2165 u105 105),Z3328,(R (R Z1098 u30 30) u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1124 u82 82) u85 85),Z2183,Z3359⟩,⟨(R u71 Z363 71),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2366,Z3811⟩,⟨Z598,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2618 u49 49) u52 52) u179 179),Z3990⟩,⟨Z785,(R u101 Z1889 101),(R Z2910 u128 128),Z4117⟩⟩,⟨⟨Z155,(R u71 Z1175 71),Z2256,Z3445⟩,⟨(R u26 Z450 26),(R (R Z1496 u89 89) u125 125),Z2383,Z3911⟩,⟨(R (R Z673 u30 30) u142 142),(R u37 (R u1 Z1666 1) 37),(R u50 Z2764 50),(R Z4012 u115 115)⟩,⟨Z805,(R u101 Z1938 101),(R u57 Z3110 57),Z4139⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1203,(R Z2299 u173 173),Z3609⟩,⟨Z494,(R Z1549 u90 90),Z2424,Z3948⟩,⟨(R u7 Z722 7),Z1773,Z2806,Z4065⟩,⟨Z970,Z2028,(R (R (R Z3206 u122 122) u125 125) u128 128),Z970⟩⟩,⟨⟨(R u71 Z321 71),Z1225,Z2344,Z3689⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1583,(R Z2482 u128 128),Z3969⟩,⟨Z764,Z1851,Z2863,(R Z4093 u115 115)⟩,⟨(R Z1022 u82 82),(R u57 Z2080 57),(R (R Z3262 u123 123) u128 128),(R Z1022 u82 82)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1129,(R (R Z2193 u44 44) u171 171),Z3384⟩,⟨(R u71 Z370 71),(R u91 Z1425 91),Z2370,Z3823⟩,⟨(R Z621 u5 5),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2697 u114 114) u115 115) u124 124),Z3995⟩,⟨Z791,Z1905,(R u57 Z2922 57),(R Z4123 u115 115)⟩⟩,⟨⟨Z159,Z1187,Z2264,Z3500⟩,⟨(R u26 Z454 26),Z1528,Z2389,Z3923⟩,⟨Z699,Z1723,Z2768,Z4050⟩,⟨(R u26 Z875 26),Z1958,(R u57 Z3117 57),Z4145⟩⟩,⟨⟨(R Z269 u5 5),Z1209,(R (R Z2325 u105 105) u125 125),Z3632⟩,⟨(R Z514 u27 27),Z1555,Z2434,Z3952⟩,⟨(R u71 Z736 71),(R (R (R Z1817 u67 67) u97 97) u115 115),Z2813,Z4070⟩,⟨Z982,Z2048,Z3211,Z982⟩⟩,⟨⟨Z334,(R u57 (R u26 Z1242 26) 57),Z2348,Z3701⟩,⟨Z576,Z1588,(R Z2486 u128 128),Z3973⟩,⟨Z770,Z1857,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4103⟩,⟨(R (R Z1049 u5 5) u17 17),Z2126,Z3319,(R (R Z1049 u5 5) u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1139 7),(R Z2218 u105 105),Z3390⟩,⟨(R u1 Z395 1),(R (R Z1446 u90 90) u124 124),Z2374,Z3866⟩,⟨Z635,Z1644,(R u37 Z2716 37),Z4002⟩,⟨Z797,(R u37 Z1910 37),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),Z4129⟩⟩,⟨⟨Z163,Z1194,Z2276,Z3506⟩,⟨(R u26 Z459 26),Z1535,Z2404,Z3935⟩,⟨Z703,(R u50 Z1729 50),Z2773,Z4055⟩,⟨(R u50 Z880 50),(R u37 (R u7 Z1974 7) 37),Z3158,Z4151⟩⟩,⟨⟨Z289,Z1215,Z2333,Z3647⟩,⟨(R u91 Z538 91),Z1563,Z2444,Z3958⟩,⟨(R u71 Z745 71),Z1831,Z2829,Z4075⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2054,(R (R Z3233 u64 64) u191 191),(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2354,Z3745⟩,⟨Z589,(R u91 Z1592 91),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3979⟩,⟨Z774,Z1867,Z2886,Z4107⟩,⟨Z1088,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3324,Z1088⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1148 7),Z2250,Z3424⟩,⟨(R u26 Z443 26),(R (R Z1470 u30 30) u157 157),Z2378,Z3899⟩,⟨(R (R Z651 u69 69) u73 73),(R Z1655 u128 128),Z2757,Z4007⟩,⟨Z801,(R Z1931 u166 166),(R u57 Z3010 57),Z4133⟩⟩,⟨⟨Z186,Z1199,(R u37 Z2285 37),Z3547⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),Z1542,Z2411,Z3941⟩,⟨(R u7 Z713 7),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2795,(R Z4060 u115 115)⟩,⟨(R u50 (R u26 Z884 26) 50),(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z4161 u115 115)⟩⟩,⟨⟨(R u7 Z311 7),Z1221,Z2340,Z3665⟩,⟨(R (R Z567 u28 28) u140 140),(R Z1579 u27 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3964⟩,⟨(R u71 Z751 71),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z2855 u115 115) u117 117),Z4082⟩,⟨(R (R Z1018 u82 82) u83 83),(R u57 Z2067 57),Z3257,(R (R Z1018 u82 82) u83 83)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2359,Z3754⟩,⟨Z594,(R u91 Z1598 91),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3985⟩,⟨Z778,(R u37 Z1875 37),(R Z2906 u128 128),Z4113⟩,⟨(R (R Z1102 u30 30) u150 150),(R (R Z2166 u105 105) u122 122),Z3351,(R (R Z1102 u30 30) u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1126 u85 85),Z2185,Z3372⟩,⟨(R u71 Z365 71),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2367,Z3816⟩,⟨Z599,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2619 u52 52) u179 179),Z3991⟩,⟨Z787,(R u101 Z1891 101),(R Z2911 u128 128),Z4118⟩⟩,⟨⟨Z156,Z1182,Z2258,Z3469⟩,⟨Z451,(R (R Z1497 u85 85) u125 125),Z2385,Z3915⟩,⟨(R (R Z675 u30 30) u142 142),(R u37 (R u1 Z1672 1) 37),(R u50 Z2765 50),Z4013⟩,⟨Z807,(R u101 Z1939 101),(R u57 Z3111 57),Z4140⟩⟩,⟨⟨Z247,Z1205,(R u101 Z2304 101),Z3610⟩,⟨Z497,(R Z1551 u90 90),Z2427,Z3949⟩,⟨(R u7 Z723 7),Z1787,Z2807,Z4067⟩,⟨Z971,Z2029,(R (R (R Z3207 u122 122) u125 125) u128 128),Z971⟩⟩,⟨⟨(R u71 Z322 71),Z1226,Z2345,Z3690⟩,⟨Z573,(R u91 Z1584 91),Z2483,Z3970⟩,⟨Z765,Z1853,Z2869,Z4095⟩,⟨Z1025,Z2086,(R (R Z3263 u123 123) u125 125),Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1132 7),(R (R Z2194 u44 44) u171 171),Z3385⟩,⟨Z386,(R u91 Z1426 91),Z2371,Z3824⟩,⟨(R Z625 u5 5),Z1634,(R u37 Z2703 37),Z3997⟩,⟨Z794,(R u37 Z1906 37),(R u57 Z2924 57),Z4124⟩⟩,⟨⟨Z160,Z1189,Z2267,Z3501⟩,⟨(R u26 Z456 26),Z1529,Z2392,Z3925⟩,⟨Z700,(R u50 Z1724 50),(R u50 Z2770 50),Z4051⟩,⟨(R u50 Z877 50),(R u37 (R u7 Z1962 7) 37),(R u57 Z3118 57),Z4146⟩⟩,⟨⟨(R Z270 u5 5),Z1210,Z2329,Z3635⟩,⟨(R Z519 u27 27),Z1556,Z2435,Z3953⟩,⟨(R u71 Z739 71),Z1818,Z2815,Z4071⟩,⟨(R (R Z991 u28 28) u148 148),Z2049,Z3225,(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z336 7),(R u57 (R u26 Z1245 26) 57),Z2349,Z3704⟩,⟨Z577,Z1589,(R Z2487 u128 128),(R Z3975 u115 115)⟩,⟨Z771,Z1858,(R (R Z2883 u64 64) u184 184),Z4104⟩,⟨Z1076,Z2135,Z3321,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1143 7),(R (R Z2219 u105 105) u123 123),Z3412⟩,⟨(R u1 Z396 1),Z1447,Z2375,Z3868⟩,⟨Z641,Z1646,Z2753,Z4003⟩,⟨Z798,(R u37 Z1911 37),(R u60 (R u57 Z3000 57) 60),Z4130⟩⟩,⟨⟨Z164,Z1195,(R u37 Z2278 37),Z3519⟩,⟨(R u26 Z460 26),Z1536,Z2406,Z3937⟩,⟨Z704,(R u50 Z1732 50),Z2777,Z4056⟩,⟨(R u26 Z881 26),(R u101 (R u71 Z1988 71) 101),Z3166,Z4152⟩⟩,⟨⟨Z293,Z1217,Z2335,Z3651⟩,⟨(R (R Z541 u67 67) u73 73),Z1568,Z2450,Z3959⟩,⟨(R u71 Z746 71),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2830,Z4077⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2055,(R (R Z3234 u64 64) u191 191),(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2355,Z3746⟩,⟨Z591,Z1594,(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3980⟩,⟨Z775,Z1868,Z2888,(R Z4109 u115 115)⟩,⟨Z1089,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3325,Z1089⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1149 7),Z2251,Z3425⟩,⟨Z444,(R (R Z1471 u30 30) u157 157),Z2380,Z3901⟩,⟨Z652,(R Z1656 u128 128),(R u50 Z2758 50),Z4008⟩,⟨Z802,(R u101 Z1932 101),(R u57 Z3011 57),(R Z4135 u115 115)⟩⟩,⟨⟨Z187,Z1200,(R u37 Z2287 37),Z3548⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),Z1546,Z2414,Z3944⟩,⟨(R u7 Z714 7),(R (R (R Z1762 u66 66) u97 97) u114 114),Z2799,Z4061⟩,⟨Z924,Z2011,(R (R (R Z3183 u30 30) u58 58) u190 190),Z4163⟩⟩,⟨⟨(R u7 Z314 7),Z1222,Z2341,Z3666⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u91 Z1580 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3965⟩,⟨Z758,Z1845,(R (R Z2858 u115 115) u117 117),Z4085⟩,⟨(R (R Z1019 u82 82) u83 83),(R u57 Z2070 57),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z1019 u82 82) u83 83)⟩⟩,⟨⟨(R u7 Z344 7),(R u91 Z1373 91),Z2361,Z3756⟩,⟨Z595,Z1603,Z2613,Z3987⟩,⟨Z779,(R u37 Z1883 37),(R Z2907 u128 128),Z4114⟩,⟨Z1118,(R (R Z2167 u105 105) u122 122),Z3352,Z1118⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1127 u82 82) u85 85),Z2188,Z3375⟩,⟨(R u71 Z368 71),(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2368,Z3820⟩,⟨Z602,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2692,Z3992⟩,⟨Z788,(R u101 Z1895 101),(R u57 Z2919 57),Z4119⟩⟩,⟨⟨Z157,Z1183,Z2260,Z3471⟩,⟨(R u26 Z452 26),(R (R (R Z1498 u85 85) u89 89) u125 125),Z2386,Z3918⟩,⟨(R (R Z678 u30 30) u142 142),(R u37 (R u1 Z1677 1) 37),(R u50 Z2766 50),Z4015⟩,⟨Z808,(R u101 Z1940 101),(R u57 Z3112 57),(R Z4142 u115 115)⟩⟩,⟨⟨Z261,Z1206,(R u101 Z2311 101),Z3612⟩,⟨Z500,(R Z1552 u90 90),Z2430,Z3950⟩,⟨(R u7 Z725 7),Z1788,Z2808,Z4068⟩,⟨Z973,Z2031,(R (R Z3208 u125 125) u128 128),Z973⟩⟩,⟨⟨(R u71 Z330 71),Z1227,Z2346,Z3691⟩,⟨Z574,(R u91 Z1585 91),(R Z2484 u128 128),Z3971⟩,⟨Z768,Z1854,Z2875,Z4099⟩,⟨Z1032,Z2117,Z3317,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1135 7),(R (R Z2195 u44 44) u171 171),Z3386⟩,⟨(R u1 Z389 1),(R u91 Z1428 91),Z2372,Z3825⟩,⟨Z628,Z1637,(R u37 Z2710 37),Z3998⟩,⟨Z795,(R u37 Z1907 37),(R u57 Z2925 57),Z4125⟩⟩,⟨⟨Z161,Z1191,(R Z2270 u124 124),Z3503⟩,⟨(R u26 Z457 26),Z1530,Z2394,(R Z3929 u115 115)⟩,⟨Z701,(R u50 Z1726 50),(R u50 Z2771 50),Z4053⟩,⟨(R u26 Z878 26),(R u37 (R u7 Z1971 7) 37),(R u57 Z3123 57),(R Z4148 u115 115)⟩⟩,⟨⟨Z287,Z1212,Z2330,Z3641⟩,⟨(R u91 Z525 91),Z1557,Z2437,(R Z3955 u115 115)⟩,⟨(R u71 Z740 71),Z1819,Z2817,Z4072⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2051,Z3231,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z337 7),(R u57 Z1254 57),Z2351,Z3742⟩,⟨Z581,(R u91 Z1590 91),(R u50 Z2560 50),Z3976⟩,⟨Z772,Z1864,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4105⟩,⟨Z1077,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3322,Z1077⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1145 7),(R (R Z2220 u105 105) u123 123),Z3415⟩,⟨(R u1 Z401 1),(R (R Z1468 u30 30) u157 157),Z2376,Z3895⟩,⟨(R (R Z646 u69 69) u73 73),Z1653,(R u50 Z2754 50),Z4005⟩,⟨Z799,(R u37 Z1913 37),(R u60 (R u57 Z3001 57) 60),Z4131⟩⟩,⟨⟨Z184,Z1196,(R u37 Z2281 37),Z3524⟩,⟨Z462,Z1540,Z2408,Z3939⟩,⟨(R u7 Z707 7),Z1734,Z2793,Z4057⟩,⟨(R u50 (R u26 Z882 26) 50),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4158 u115 115)⟩⟩,⟨⟨(R u7 Z303 7),Z1219,Z2336,Z3661⟩,⟨Z546,Z1569,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3960⟩,⟨(R u71 Z748 71),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2832,Z4078⟩,⟨Z1016,Z2056,(R (R Z3235 u64 64) u191 191),Z1016⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2356,Z3752⟩,⟨Z592,Z1595,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3983⟩,⟨Z776,Z1869,Z2889,Z4110⟩,⟨(R (R Z1097 u30 30) u150 150),(R (R Z2164 u105 105) u122 122),Z3327,(R (R Z1097 u30 30) u150 150)⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1163 71),Z2253,Z3427⟩,⟨(R u26 Z446 26),(R (R Z1472 u30 30) u157 157),Z2381,Z3907⟩,⟨Z653,(R Z1657 u128 128),(R u50 Z2760 50),Z4009⟩,⟨Z803,(R u101 Z1936 101),(R u57 Z3013 57),Z4136⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1201,(R u37 Z2290 37),Z3550⟩,⟨(R (R (R Z491 u66 66) u73 73) u90 90),(R Z1547 u90 90),Z2418,Z3945⟩,⟨(R u7 Z719 7),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z2802 u114 114) u117 117),Z4063⟩,⟨(R (R Z938 u17 17) u27 27),Z2022,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4164⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1223,Z2342,Z3668⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1581,Z2465,Z3966⟩,⟨Z761,Z1846,Z2859,Z4087⟩,⟨(R (R Z1020 u82 82) u83 83),(R u57 Z2074 57),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z1020 u82 82) u83 83)⟩⟩,⟨⟨(R Z360 u136 136),(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2362,Z3757⟩,⟨Z596,Z1606,(R (R (R Z2615 u49 49) u52 52) u179 179),Z3988⟩,⟨Z780,(R u37 Z1885 37),Z2908,Z4115⟩,⟨Z1122,(R (R Z2168 u105 105) u122 122),Z3353,Z1122⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
