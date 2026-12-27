import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2471332 : Store4 := (node (node (node (node (node (lf 286725) (lf 128104447385737) (lf 794713) (lf 9445881521099734106334)) (node (lf 5570224147) (lf 3557187619) (lf 436900846807679008) (lf 3277139)) (node (lf 2214846487) (lf 35738356211743) (lf 860261) (lf 123157516910646)) (node (lf 55528357404707) (lf 1794253) (lf 974899) (lf 55528357404707))) (node (node (lf 13221798021) (lf 6936768500368374268044) (lf 16846135515) (lf 3285391)) (node (lf 30238650343447) (lf 103916265447603) (lf 9445746396616225063072) (lf 3252619)) (node (lf 8191210140627843104918) (lf 1144019320927797406) (lf 16040943787) (lf 126458199326806)) (node (lf 99517413499043) (lf 14832738445) (lf 1859763) (lf 99517413499043))) (node (node (lf 95118293049477) (lf 16040452267) (lf 123709890977949) (lf 3227927)) (node (lf 963870386419851410) (lf 531454995955236886) (lf 486445941139456068) (lf 1277980)) (node (lf 106113677910173) (lf 141300197695649) (lf 130307497500845) (lf 106113677910173)) (node (lf 1368103) (lf 1794259) (lf 17114783927) (lf 1368103))) (node (node (lf 5436219409) (lf 11879702701) (lf 12913288357932669026334) (lf 3326271)) (node (lf 972878684850667656) (lf 106115288703145) (lf 4353927054535982366758) (lf 105564659515436)) (node (lf 1335331) (lf 6912925767) (lf 17248936169) (lf 1335331)) (node (lf 127005875298467) (lf 4353854988144777674774) (lf 999516) (lf 127005875298467)))) (node (node (node (lf 1335429) (lf 8560118005452542083208) (lf 15101272279) (lf 9445881518900173848766)) (node (lf 945853788618670227) (lf 12282405043) (lf 123710025212065) (lf 3211615)) (node (lf 6375596059) (lf 69823216672815) (lf 15638257893) (lf 1572928)) (node (lf 55528357437477) (lf 6241787981) (lf 811091) (lf 55528357437477))) (node (node (lf 2751537157) (lf 1433647) (lf 14967070875) (lf 3211529)) (node (lf 47832447049751) (lf 846777897163571364) (lf 6778806307) (lf 94568200896536)) (node (lf 53328528793625) (lf 4362584096) (lf 7315742821) (lf 139653010145376)) (node (lf 95119098552453) (lf 53331750395921) (lf 1040503) (lf 95119098552453))) (node (node (lf 253969) (lf 1450033) (lf 123709890863261) (lf 3211559)) (node (lf 18143619768329) (lf 7010591510958326464662) (lf 128108474179749) (lf 139648446742556)) (node (lf 123708011454623) (lf 9445602264933595480224) (lf 1648378493627318318) (lf 123708011454623)) (node (lf 56628003282983) (lf 14832787653) (lf 2056315) (lf 56628003282983))) (node (node (lf 10805715081) (lf 106114751766697) (lf 123710025195679) (lf 3211591)) (node (lf 120407194820755) (lf 864792845495992488) (lf 9076870068535266394278) (lf 126455380754476)) (node (lf 3615787041520735256611) (lf 15436792007) (lf 17248919785) (lf 3615787041520735256611)) (node (lf 1035927981531652258) (lf 9076798002144061571270) (lf 69827243663455) (lf 1035927981531652258)))) (node (node (node (lf 2483101701) (lf 96218878664867) (lf 123159866687640) (lf 141304358772929)) (node (lf 15944596496389) (lf 12282388627) (lf 141302345474257) (lf 3178861)) (node (lf 3468267126628559306774) (lf 11732696719070564040734) (lf 128108541542568) (lf 1884262)) (node (lf 29140078338053) (lf 7315628109) (lf 2056439) (lf 29140078338053))) (node (node (lf 2751668233) (lf 7449468971) (lf 1810525) (lf 3244303)) (node (lf 100615985504407) (lf 103366442524836) (lf 15772459235) (lf 105563317338136)) (node (lf 35736342732817) (lf 106115691421873) (lf 7315497005) (lf 35736342732817)) (node (lf 125905424130181) (lf 14027432081) (lf 8523800679) (lf 125905424130181))) (node (node (lf 1433759) (lf 35737416605737) (lf 53332690034775) (lf 3195179)) (node (lf 396334361072549896) (lf 9076653869361651826838) (lf 1044961022799544484) (lf 1376296)) (node (lf 106113677893777) (lf 6778626117) (lf 17114718439) (lf 106113677893777)) (node (lf 10846928735012546469922) (lf 14497235140) (lf 8523833451) (lf 10846928735012546469922))) (node (node (lf 14027071633) (lf 12953460909) (lf 140202699612375) (lf 3195211)) (node (lf 51129505521685) (lf 106115557138605) (lf 9076870067985174806694) (lf 105565196386356)) (node (lf 12013854883) (lf 396360752371892232) (lf 1153052362330144976) (lf 12013854883)) (node (lf 26940786663433) (lf 9076798002144061472918) (lf 572024230805094462) (lf 26940786663433)))) (node (node (node (lf 9463472261) (lf 128654538801323) (lf 8255152219) (lf 3187075)) (node (lf 10182728842672787832836) (lf 3557179428) (lf 8302034753247350751392) (lf 3244399)) (node (lf 12819095707) (lf 140200686117039) (lf 7449960547) (lf 125357211287616)) (node (lf 88255274378863047984037892) (lf 14832738501) (lf 2056419) (lf 88255274378863047984037892))) (node (node (lf 83572548509828) (lf 11879702695) (lf 6510321693) (lf 3178773)) (node (lf 118209782145171) (lf 34638307581975) (lf 15772442787) (lf 126454038577176)) (node (lf 53330676293657) (lf 141300197744825) (lf 130307900350637) (lf 53330676293657)) (node (lf 125906229436549) (lf 6107619411) (lf 7986798647) (lf 125906229436549))) (node (node (lf 3288473609) (lf 11215841098488869093392) (lf 69825498701855) (lf 3326257)) (node (lf 119307280507017) (lf 101717107974297) (lf 61029808136231) (lf 125355600674856)) (node (lf 123705863905425) (lf 13758931077) (lf 140203773485231) (lf 123705863905425)) (node (lf 100617059377319) (lf 52232641372183) (lf 139654822969562) (lf 100617059377319))) (node (node (lf 1543675923) (lf 11879653521) (lf 1843297) (lf 3342667)) (node (lf 990879889489084556) (lf 105565801250972) (lf 57731273498665) (lf 139650057355316)) (node (lf 24741763391523) (lf 468422745127419912) (lf 1153052362061512880) (lf 24741763391523)) (node (lf 468400752277372936) (lf 6510288983) (lf 141304358985951) (lf 468400752277372936))))) (node (node (node (node (lf 286739) (lf 6789194545579406164104) (lf 6510288921) (lf 9445881521099734106302)) (node (lf 10403111059) (lf 3557187603) (lf 436899747296051232) (lf 3178845)) (node (lf 4228128799) (lf 69823350956087) (lf 7047258153) (lf 125356540198966)) (node (lf 55528894275619) (lf 1925325) (lf 1007715) (lf 55528894275619))) (node (node (lf 1122313) (lf 8707709976289488486564) (lf 14832853147) (lf 3326211)) (node (lf 47830836387863) (lf 101716973740197) (lf 1859683) (lf 3187075)) (node (lf 1318945) (lf 1581121) (lf 16846250155) (lf 139652339056726)) (node (lf 125905692565667) (lf 15906480269) (lf 1728691) (lf 125905692565667))) (node (node (lf 112711552966797) (lf 12819226791) (lf 14832853149) (lf 3277079)) (node (lf 1253401) (lf 531458844581478422) (lf 486445941139456036) (lf 117658213859356)) (node (lf 123705863954589) (lf 7121298999747529801888) (lf 1957999) (lf 123705863954589)) (node (lf 30239321546787) (lf 1728659) (lf 16577781975) (lf 30239321546787))) (node (node (lf 9731940489) (lf 106114751783081) (lf 12913288357382577635358) (lf 3350935)) (node (lf 972878685320454280) (lf 106115288703129) (lf 4353927053985891008550) (lf 117659287601196)) (node (lf 2617548835) (lf 179227241136199) (lf 16040927441) (lf 2617548835)) (node (lf 127005875364007) (lf 122610110881991) (lf 8188166236) (lf 127005875364007)))) (node (node (node (lf 1335443) (lf 8560118009301034123400) (lf 14564384921) (lf 9408965512754617893054)) (node (lf 15944596496403) (lf 12148170915) (lf 123710025179345) (lf 3244383)) (node (lf 4228112407) (lf 69823216672799) (lf 128108608659625) (lf 1753174)) (node (lf 29139809902597) (lf 7315529805) (lf 811059) (lf 29139809902597))) (node (node (lf 22541666230281) (lf 3288719399) (lf 14698569883) (lf 3227913)) (node (lf 10256777044239291965458) (lf 103366442524850) (lf 7181492323) (lf 98966247473176)) (node (lf 53330676293663) (lf 35738289045536) (lf 7315742765) (lf 126459138850916)) (node (lf 125905692598437) (lf 6510223377) (lf 974951) (lf 125905692598437))) (node (node (lf 148437157003280) (lf 26941189365801) (lf 14832738461) (lf 3227943)) (node (lf 18143619751945) (lf 9076653869361651925158) (lf 130307497435301) (lf 94569274638376)) (node (lf 88521223381137) (lf 9445602264933327044768) (lf 1648386740300103726) (lf 88521223381137)) (node (lf 56628540153895) (lf 14832836805) (lf 1040507) (lf 56628540153895))) (node (node (lf 11879456905) (lf 97318390276241) (lf 140202833862871) (lf 3227975)) (node (lf 119857371906203) (lf 864792845495992472) (lf 8781695141208057757862) (lf 139649520484396)) (node (lf 11208532131) (lf 5436399685) (lf 17248886993) (lf 11208532131)) (node (lf 1384489) (lf 8191327264458147414166) (lf 69827243663423) (lf 1384489)))) (node (node (node (lf 2483200005) (lf 129204227498147) (lf 1794139) (lf 17248821441)) (node (lf 29139004497941) (lf 819754100241744018) (lf 141302345474209) (lf 3195245)) (node (lf 10805829783) (lf 106115691372719) (lf 1925227) (lf 2080894)) (node (lf 55528894341157) (lf 14832771277) (lf 2023651) (lf 55528894341157))) (node (node (lf 9740061028098951421956) (lf 4228243495) (lf 6510321755) (lf 3260687)) (node (lf 118208171548823) (lf 1499191) (lf 15369789603) (lf 117657945423896)) (node (lf 53330676293661) (lf 106115691421857) (lf 13429720636300764741676) (lf 53330676293661)) (node (lf 99517413499013) (lf 15101206673) (lf 8523800663) (lf 99517413499013))) (node (node (lf 11678236816) (lf 26941055115281) (lf 69825498701915) (lf 3178801)) (node (lf 396334361072533512) (lf 9076653868811560468630) (lf 1062975421309026468) (lf 105564391079976)) (node (lf 123705863938193) (lf 6778560517) (lf 16040911023) (lf 123705863938193)) (node (lf 10847144907794660253730) (lf 14765670596) (lf 8523833435) (lf 10847144907794660253730))) (node (node (lf 14027202705) (lf 11879686289) (lf 1008928926708973726) (lf 3244363)) (node (lf 103914654638235) (lf 106115557138589) (lf 1908841) (lf 117659824472116)) (node (lf 15235080355) (lf 468418346409820168) (lf 1153052362330144944) (lf 15235080355)) (node (lf 26940786647049) (lf 9076798001593970114710) (lf 572024230804963390) (lf 26940786647049)))) (node (node (node (lf 11074084997) (lf 128654538793122) (lf 6376087635) (lf 3195139)) (node (lf 1237015) (lf 3557179412) (lf 9445746397716005191840) (lf 3285391)) (node (lf 14966579355) (lf 140200686117023) (lf 8255299691) (lf 126456722931776)) (node (lf 95119098552483) (lf 15906480325) (lf 2056403) (lf 95119098552483))) (node (node (lf 92368641532036) (lf 12819243183) (lf 6241755165) (lf 3227925)) (node (lf 118209782210711) (lf 279253416822489110) (lf 1876069) (lf 139648178307096)) (node (lf 53330676293649) (lf 141300197744817) (lf 15906676941) (lf 53330676293649)) (node (lf 6641602578041397330052) (lf 5839151123) (lf 7986667575) (lf 6641602578041397330052))) (node (node (lf 5435957257) (lf 11215908654132681342992) (lf 69825364451415) (lf 3211583)) (node (lf 119309428072601) (lf 106115288719529) (lf 4353927054535982596166) (lf 126455112319016)) (node (lf 123708011454617) (lf 15369543813) (lf 140203773452463) (lf 123708011454617)) (node (lf 127005338443943) (lf 4353854988144777773126) (lf 8255283293) (lf 127005338443943))) (node (node (lf 3422724115) (lf 12953460881) (lf 53332690051105) (lf 3178833)) (node (lf 990895282853224602) (lf 103915929829532) (lf 860263) (lf 1490998)) (node (lf 29139809902627) (lf 745549) (lf 1153051262549885104) (lf 29139809902627)) (node (lf 468400752277356552) (lf 53332287348761) (lf 140204578693311) (lf 468400752277356552))))) (node (node (node (node (lf 141839281831940) (lf 8560118009301034123428) (lf 6510288921) (lf 9445881521099733975230)) (node (lf 12013723795) (lf 3691405347) (lf 123710025212113) (lf 3244381)) (node (lf 6375612447) (lf 69823350956079) (lf 7047258153) (lf 126456051843126)) (node (lf 29140078370853) (lf 15705260236) (lf 1007699) (lf 29140078370853))) (node (node (lf 22541666164741) (lf 8707655931444491223180) (lf 14967070931) (lf 3350935)) (node (lf 47832447000599) (lf 103915996995749) (lf 6913040483) (lf 3219847)) (node (lf 35736342749213) (lf 35738356162593) (lf 9224444023324234498218) (lf 125359358771296)) (node (lf 125906229436579) (lf 1712209) (lf 1126035161941164210) (lf 125906229436579))) (node (node (lf 918820095555379332) (lf 16040452263) (lf 15101305037) (lf 3178785)) (node (lf 18143619768341) (lf 100617327796375) (lf 468429893160960036) (lf 125354795368476)) (node (lf 106113677910169) (lf 9445602264933595545776) (lf 69826438324327) (lf 106113677910169)) (node (lf 56627600613411) (lf 14698602707) (lf 16577781943) (lf 56627600613411))) (node (node (lf 10805715085) (lf 11879702697) (lf 123710025195735) (lf 3227973)) (node (lf 87421711769747) (lf 101716973658265) (lf 131407277777063) (lf 123156845821996)) (node (lf 6644080675) (lf 1753287) (lf 16040927409) (lf 6644080675)) (node (lf 819750800968704162) (lf 119311441649815) (lf 884828) (lf 819750800968704162)))) (node (node (node (lf 10872832132) (lf 8560118009301034107016) (lf 123709622509721) (lf 17249067233)) (node (lf 29138736029715) (lf 12148170899) (lf 123710025179297) (lf 3277151)) (node (lf 6375596055) (lf 11732417495893667069982) (lf 15638257833) (lf 1835104)) (node (lf 55528894308389) (lf 6241755205) (lf 679987) (lf 55528894308389))) (node (node (lf 1677860873) (lf 4228259887) (lf 16846119067) (lf 3162383)) (node (lf 100615582834835) (lf 101167217918116) (lf 6913024035) (lf 100065759117336)) (node (lf 35736342732825) (lf 4362469408) (lf 7315693645) (lf 139653278580836)) (node (lf 99517145063557) (lf 1513262256791060496) (lf 974935) (lf 99517145063557))) (node (node (lf 1302673) (lf 35737416622125) (lf 1008927827197264028) (lf 3309863)) (node (lf 396334361072549908) (lf 9076653869361651925142) (lf 1062977070778040516) (lf 98967321215016)) (node (lf 106113677893785) (lf 9445602263833815416992) (lf 16040943847) (lf 106113677893785)) (node (lf 56628540137507) (lf 120960776290500) (lf 1007723) (lf 56628540137507))) (node (node (lf 14026940553) (lf 11879686313) (lf 123710025162911) (lf 3342663)) (node (lf 119857371898002) (lf 833265998702641304) (lf 9076843046387410583718) (lf 100067638165556)) (node (lf 11476967587) (lf 4765294601) (lf 17248886961) (lf 11476967587)) (node (lf 26940786663461) (lf 9076798002144061571222) (lf 69826438225983) (lf 26940786663461)))) (node (node (node (lf 4630683653) (lf 95669055742114) (lf 6376104027) (lf 141304291655872)) (node (lf 29138736029701) (lf 1482805) (lf 123709622460577) (lf 3244397)) (node (lf 12819112095) (lf 106115691372703) (lf 7449976939) (lf 117660629778496)) (node (lf 55528357404677) (lf 15906513101) (lf 2023635) (lf 55528357404677))) (node (node (lf 92919001325701) (lf 7449468967) (lf 6241869853) (lf 3293455)) (node (lf 118209782161559) (lf 34638307680279) (lf 15772475619) (lf 123155503644696)) (node (lf 35736342700049) (lf 141300197744829) (lf 15906726117) (lf 35736342700049)) (node (lf 125906229502117) (lf 123159329734800) (lf 8523800631) (lf 125906229502117))) (node (node (lf 1187857) (lf 35737416605713) (lf 69825498701911) (lf 3244337)) (node (lf 88520954929289) (lf 106115288719541) (lf 1062977070777794724) (lf 117659019165736)) (node (lf 123708011454621) (lf 1459221259950268420) (lf 17114718383) (lf 123708011454621)) (node (lf 100616656707747) (lf 14765719748) (lf 17114816747) (lf 100616656707747))) (node (node (lf 7674638256168252833928) (lf 106114751733905) (lf 1144037465621479582) (lf 3260747)) (node (lf 121508719763613) (lf 106115557073053) (lf 7047274597) (lf 125356405981236)) (node (lf 8338730055520019054755) (lf 468422744456331272) (lf 1071986469257216176) (lf 8338730055520019054755)) (node (lf 468400752277372964) (lf 1777753) (lf 572024230268092478) (lf 468400752277372964)))) (node (node (node (lf 13221568645) (lf 1417261) (lf 8255168603) (lf 3227907)) (node (lf 30238247673875) (lf 29140413874196) (lf 9445746397716005126304) (lf 3309935)) (node (lf 12819095703) (lf 140200551833775) (lf 15906726059) (lf 139650862661696)) (node (lf 99517145063587) (lf 13758931085) (lf 2056371) (lf 99517145063587))) (node (node (lf 86321394720901) (lf 11745452199) (lf 12839366271999406604316) (lf 3326229)) (node (lf 819742003801809042) (lf 531458844581576742) (lf 59930162520101) (lf 98966515908636)) (node (lf 87045020344130017658339344) (lf 141300197744801) (lf 15906676909) (lf 87045020344130017658339344)) (node (lf 8412490009117514285188) (lf 1522266157846519826) (lf 17114783975) (lf 8412490009117514285188))) (node (node (lf 3288604689) (lf 97318524526761) (lf 69825364418591) (lf 3244351)) (node (lf 828750302635278472) (lf 106115288719513) (lf 4353927054535982596134) (lf 139649252048936)) (node (lf 123708011454609) (lf 125358017388676) (lf 1144045712696983726) (lf 123708011454609)) (node (lf 127005875314855) (lf 4353854988144777773078) (lf 8188166236) (lf 127005875314855))) (node (node (lf 5570207763) (lf 1466419) (lf 436900847076180048) (lf 3211601)) (node (lf 990895282853224588) (lf 1564735) (lf 7047274537) (lf 105565330604086)) (node (lf 55528088969251) (lf 876635) (lf 1007735) (lf 55528088969251)) (node (lf 92919941079177) (lf 729175) (lf 140204310257855) (lf 92919941079177))))) (node (node (node (node (lf 1204357) (lf 8560081976655523119240) (lf 729113) (lf 9445881521099197104318)) (node (lf 14161240211) (lf 3691405331) (lf 141302345490653) (lf 3277149)) (node (lf 2080595991) (lf 69823350956063) (lf 860201) (lf 139650191573046)) (node (lf 24741763391493) (lf 5436448837) (lf 1007667) (lf 24741763391493))) (node (node (lf 1677795333) (lf 8707709976289488437388) (lf 16846151899) (lf 3178761)) (node (lf 47832446984211) (lf 103916265447589) (lf 7181475939) (lf 92369177608216)) (node (lf 35736342749209) (lf 4362584112) (lf 1941613) (lf 126458870415456)) (node (lf 99517413531813) (lf 6510223437) (lf 2023543) (lf 99517413531813))) (node (node (lf 918828892453707908) (lf 16040583343) (lf 15101304989) (lf 3178789)) (node (lf 13745439023113) (lf 105015642742935) (lf 130307497681093) (lf 126454307012636)) (node (lf 123705863954585) (lf 9445602264933595545760) (lf 69826438291503) (lf 123705863954585)) (node (lf 30239724216359) (lf 14430134419) (lf 16577650871) (lf 30239724216359))) (node (node (lf 14026940557) (lf 12953460911) (lf 140202833862875) (lf 3342661)) (node (lf 120407060603027) (lf 106115288604825) (lf 9076870068535266394310) (lf 125355869110316)) (node (lf 3422871587) (lf 1884359) (lf 16040730801) (lf 3422871587)) (node (lf 1035923583082487970) (lf 122609976533143) (lf 2089087) (lf 1035923583082487970)))) (node (node (node (lf 1409359877) (lf 1342130966160048171) (lf 15101272217) (lf 17249067201)) (node (lf 29139004465171) (lf 12282388643) (lf 123710025113761) (lf 3318163)) (node (lf 6375858207) (lf 11732696719620923834398) (lf 15638241449) (lf 1867876)) (node (lf 55528088969221) (lf 7315497029) (lf 549504032302579762) (lf 55528088969221))) (node (node (lf 2751602697) (lf 7449485359) (lf 9224371956933029675162) (lf 3211535)) (node (lf 118207768879251) (lf 103366241173668) (lf 15504023779) (lf 1245208)) (node (lf 53328528777241) (lf 106115691421881) (lf 7315693613) (lf 139653412798566)) (node (lf 125906229469349) (lf 15101206733) (lf 974903) (lf 125906229469349))) (node (node (lf 1433745) (lf 35737416622121) (lf 1826911) (lf 3326247)) (node (lf 396330512580509704) (lf 9076626847213796245654) (lf 1062977070778040484) (lf 100066832859176)) (node (lf 123705863938201) (lf 1613893) (lf 17114718443) (lf 123705863938201)) (node (lf 56628540203047) (lf 14765719762) (lf 1007707) (lf 56628540203047))) (node (node (lf 11879587985) (lf 106114751766673) (lf 140202833862815) (lf 3162443)) (node (lf 1286173) (lf 864792845495894168) (lf 9076870068535266164902) (lf 1474612)) (node (lf 11476983971) (lf 468422745127436356) (lf 15638077617) (lf 11476983971)) (node (lf 22542605918217) (lf 9076770979996205891734) (lf 572024230805094494) (lf 22542605918217)))) (node (node (node (lf 4630814725) (lf 1053937981860438178) (lf 6241869907) (lf 3162371)) (node (lf 29139004465157) (lf 29140480991253) (lf 9445746397716005191888) (lf 3211631)) (node (lf 10671579287) (lf 140200686117047) (lf 7315742819) (lf 123158187999296)) (node (lf 55528894275589) (lf 14027432077) (lf 2023603) (lf 55528894275589))) (node (node (lf 92919001391241) (lf 7449600047) (lf 6510321741) (lf 3326223)) (node (lf 100615985488019) (lf 30239992635415) (lf 15504007331) (lf 125354526933016)) (node (lf 53328528744465) (lf 106115691389089) (lf 15906726061) (lf 53328528744465)) (node (lf 125905692565637) (lf 1728595) (lf 7986798679) (lf 125905692565637))) (node (node (lf 2214731785) (lf 35737416572945) (lf 53332690001951) (lf 3309873)) (node (lf 119307817394327) (lf 101717107974313) (lf 1892455) (lf 123156577386536)) (node (lf 106113677861009) (lf 15369609413) (lf 140203773485287) (lf 106113677861009)) (node (lf 127004935774371) (lf 1761367) (lf 17114816731) (lf 127004935774371))) (node (node (lf 1204243) (lf 12953460905) (lf 1144036915530088606) (lf 3293515)) (node (lf 846764701413228684) (lf 103915996946589) (lf 7047274597) (lf 126455917625396)) (node (lf 1351717) (lf 468422745127436296) (lf 1153052362329948336) (lf 1351717)) (node (lf 468396903785332744) (lf 6510288983) (lf 572022031244836926) (lf 468396903785332744)))) (node (node (node (lf 13221601413) (lf 59926672416805) (lf 14967087323) (lf 3252619)) (node (lf 47830433718291) (lf 3557064724) (lf 9445746397715736690848) (lf 3342703)) (node (lf 14966579351) (lf 140200551833759) (lf 16846282987) (lf 125358687682646)) (node (lf 125905424130211) (lf 15906611405) (lf 1859795) (lf 125905424130211))) (node (node (lf 95118293082253) (lf 12819226795) (lf 15101305051) (lf 3211543)) (node (lf 963857191877664914) (lf 531458844581576726) (lf 59930162274341) (lf 100066027552796)) (node (lf 87046200935750735069642768) (lf 141300197728433) (lf 15906480301) (lf 87046200935750735069642768)) (node (lf 8412526037914533249156) (lf 1761491) (lf 17114783959) (lf 8412526037914533249156))) (node (node (lf 5436088337) (lf 106114751783085) (lf 12913153249393756520478) (lf 3277119)) (node (lf 972878685320454294) (lf 101717107875993) (lf 4353900032388126785574) (lf 1409068)) (node (lf 7084274890716363292816) (lf 1630279) (lf 16040960209) (lf 7084274890716363292816)) (node (lf 100617059360931) (lf 4353827965996922093590) (lf 999532) (lf 100617059360931))) (node (node (lf 3422740499) (lf 3691421747) (lf 436900847076180000) (lf 3227987)) (node (lf 1302559) (lf 35738356211759) (lf 7047274537) (lf 117659958689846)) (node (lf 29140078338083) (lf 181426532859980) (lf 974947) (lf 29140078338083)) (node (lf 97318121824393) (lf 5973401625) (lf 140203773386943) (lf 97318121824393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cc61fc84050d65 0x1cce1ee858d057d 0x72c26e858b0579 0x14340ee820a8e6b) (w 0x18b435186528e6f 0x188a39cc04b04b2 0x15e2311c0050c4a 0x177a39dc3b304f2)) (q (w 0x1a84339473d8a4e 0x1cfe002837f0c3a 0x18723a0c27f0535 0x18ba30ec0050c3e) (w 0x14025861b0d4a 0x1c00581bc8c3f 0x834036857a837b 0x130a3a1c50f04f2))) (q (q (w 0x1d1e25287458312 0xca23a4c2e10689 0xecc24e474b8266 0x1d3e0d787428e9b) (w 0xa623a8c1390651 0x14f42674753831a 0x1cd62dc87348eab 0x1d5e29e81b5099d)) (q (w 0x178a3acc1cb0579 0x14a2f1c4310a4e 0xf3a3adc14902ba 0x544029475d8862) (w 0x1d860b781e88ebf 0xa623b1c1930531 0x10e423f4765830a 0x12c31286368ecf)))) (q (q (q (w 0x89a31bc66d0c4b 0x1b4103466d807e 0x1dae21885e48ed3 0x162c160476d8a4e) (w 0xf3a3b7c5b909ba 0xefc1f447718786 0x1dd60e584dc8ee7 0x17ba3bbc119085d)) (q (w 0xa341554779889e 0x1df61df83ee8ef7 0xf423bfc447079d 0x1a943384781869e) (w 0x1e0e025837f0c5e 0x1e1617182e50da5 0x2223c3c2770ae5 0x13d426247898786))) (q (q (w 0xb9c378478b894a 0x1a94328478d85ca 0x9b413b86e08ca3 0x69c17082028dc3) (w 0x16fc1f6478f84d2 0x1e4e2cf83d08f23 0xaa23cac3c1079d 0x98c02947978516)) (q (w 0x98c0ec820a8f33 0x1e7618982c88f37 0x8ec3cfc11500a5 0x75414782c88477) (w 0x1e8e2cb82d08f43 0x1e760ec879d0626 0x16bc3d2c27f0579 0xc5c2e086028f4f))))) (q (q (q (q (w 0x1eae13f829c8f53 0x1eb60ea828f059d 0x1ebe2e5852f0bbd 0x1ec60d3826d0419) (w 0xaba3d9c3030be1 0x12bc26647b58342 0x9b40d5820c8f6f 0x1eee0ec80528f73)) (q (w 0x1ef6105816b0419 0x1efe18c831b00a5 0x17923e0c59f079d 0x11542f947c38a5e) (w 0x1f1e1df83ce8f8b 0x1f2623585bf0c09 0xdfa3e5c1af0559 0x12cc26747cd8ce2))) (q (q (w 0x1f462c385e08f9f 0x1f4e2c085870be5 0x17d62fb857d0be9 0xb7c00c80630071) (w 0xdba00cc205040e 0x177a2fbc37500b6 0x1a9430d47d58b96 0x1f6625284c28faf)) (q (w 0x186630c866f06fd 0x1f6e13d826700a5 0xc9a3eec5990c05 0x2c402947df8606) (w 0x153425a84e68fc3 0x1f9605983ec8fc7 0x1f9e0d8835b09a1 0x18e23f4c3c107a5)))) (q (q (q (w 0x1404c86170d46 0x18cc34d865e8c73 0x1fae02583110cbf 0x55c13a82e70695) (w 0x72c27f81f68fdb 0x1fc62c185de8fdf 0xc6c3af47f38986 0x1d7e17a8345069a)) (q (w 0x3b23acc5b90eb1 0x5bc10d47f5822e 0x188433a416f847a 0x19d6343862186fe) (w 0x134a343c18703f5 0x75416547f786ae 0x35606a82028ff3 0x1cba3fdc50b099d))) (q (q (w 0xc4069472f8b56 0xb2a3ffc12f0ffb 0x2d4166480185fa 0x20e04187f49007) (w 0xca23fac4a50981 0x19cc1bf4805825a 0x1c1e2d787068ce7 0x133a403c0b9059d)) (q (w 0x6d415748098a12 0x6bc17082a89017 0x203e099832c901b 0xcb2408c1dd0595) (w 0x129426d481384a2 0x18be317804a902b 0xaa23ffc4030ffd 0x97c029481785e2)))))) (q (q (q (q (q (w 0xd8426f425f84de 0x2942dd82be9033 0x28404e861e9037 0x207e13f8298903b) (w 0x208625584ad0e7d 0xac2411c5910595 0x168c1e8482585e6 0x7f41564827855a)) (q (w 0x90c3cf48298592 0xdda3cfc2cf059a 0x16541e6482b8756 0x20be13f82c0905b) (w 0xa6a418c5270bc9 0x19e41bf48338126 0x20d617082b08cf3 0x104241bc4390bc1))) (q (q (w 0x20e61e983d5077e 0x1e721d0c3a10089 0x1544273479d85b6 0x1a84315483b8b7a) (w 0x20f604d83de8c57 0x199241fc0a5019d 0x185c00246658d42 0x172c2f948418d46)) (q (w 0xee422883da9087 0x85e290821688a3 0xd2a290c7d10535 0x12bc41d484584ee) (w 0x21262e585e0908f 0xa62425c5810535 0x156c274484d8fa2 0x10c4426455b83b6)))) (q (q (q (w 0x18242c88606909f 0x1d601b80748c0f 0x182618e831f00a5 0x207a3ccc2750f31) (w 0x11bc3034851830a 0x13ec36d48538f7e 0xbf43ac48558a0e 0xc54189805290af)) (q (w 0x1cbe2d4872e90b3 0x216e17e85430be1 0xb3416580b10f75 0x217621888488f77) (w 0xfb242fc01d09a1 0x5dc40f4861815e 0x219613f875290c7 0x15da433c1230691))) (q (q (w 0x16bc37f48698a7e 0x9fc3ac486b8b5a 0x1c1e2d4870690db 0x20ee2a887dd1075) (w 0xf7a437c3d909bd 0x1a6c31948718572 0x197e32f804a8c67 0xfae1f5859507e1)) (q (w 0xfc629e81ab09a9 0x191631686a30c89 0x5a209ec04b027a 0x1914025469b8386) (w 0x183c2a885728c8b 0x117422d878290e7 0x21de176834c90eb 0x5cc43cc1710b49))))) (q (q (q (q (w 0xe4c1cf857682e7 0x1a9c0c686b68727 0x21f621885e090f7 0x1086210841f0c09) (w 0x21fe2e380bb0599 0x1a5a440c03701c5 0xdfc2a486710d4a 0x220e22785f28ce3)) (q (w 0x14a442c21302e9 0x14ca130c27304c2 0xdfc33786a30d22 0x185c35186468cdf) (w 0xb3230bc0050332 0x172c2ee48878172 0x130e2c584c29113 0x5d2445c59909d1))) (q (q (w 0x1bc11d488d8966 0x223e10982228477 0x12448c1cb03ed 0x294385461b8c36) (w 0x22562c984d29127 0xc3244bc0a50581 0x62c30e430d8cbe 0x18fa32fc2830502)) (q (w 0x12a002c0050fae 0x11ac24d46338c66 0x129426e47d78c22 0xc5c307834a9133) (w 0x85e12082169137 0x1e6a3b0c23d0ec1 0x143c3dc479b85b6 0x1f6627a87d88f73)))) (q (q (q (w 0x1d1a2adc5bd0ab5 0xb7c3dd474789f2 0x18c6318804a8f77 0x12a316c62d0095) (w 0x19dc1bf404b8c6a 0x18d634083bc86ff 0x18b21dec67f0779 0x1a94349462d8d46)) (q (w 0x186e352861a8cef 0x19aa33fc6a50f99 0x1a8431d466b8d42 0x190635086408c77) (w 0xef2325c6a10c95 0x1a3c02543bd8d42 0xdfe347837e8097 0x193a31ec6630c79))) (q (q (w 0x198c32c464f8cc6 0x198633186608cb3 0x191c339852d0331 0x13ba0ccc8410c3a) (w 0xafa275c4eb0b26 0x168c1e944ef84fe 0x198e2cd83d08c8f 0x10d421d85cd0ce5)) (q (w 0x163a340c5e50bbe 0x188431a86230952 0x1a3e22984550cf2 0xe7e1cf839b07a5) (w 0x1a4e14082830c39 0xd9a350c4b10b49 0x1a8e1f583ed0b86 0x1a9620084070d69))))))) (q (q (q (q (q (q (w 0x1ad61fe84070d65 0x1ca23e6c4070d75 0x1492420c6bb080a 0xf3a44ec557096a) (w 0x6240fd489f8b36 0x18de31b83629143 0x5e60e1817903ed 0xc9a451c68d08bd)) (q (w 0x940fb48a584a2 0x114c22c8782914f 0x13e425284de9153 0x1f12455c5b90396) (w 0xd3c26247c58b66 0xc141838630915b 0x22c60c2829e915f 0x22ce0e0809b05a5))) (q (q (w 0xce6167833905a5 0xac245ac3150fb5 0x4142f948b78366 0x1405541058206) (w 0x117e344845e800b 0x7ea45cc24903e9 0xbba45dc025002e 0x22f615782b10512)) (q (w 0x22fe14482d50555 0x7e2460c03103ed 0x332461c1f50022 0xb5415448c58216) (w 0xc2431748c78512 0x4e419648c98616 0x23360e084dc9197 0x233e0fd816303f1)))) (q (q (q (w 0x7ea468c1270651 0x18c2469c025031e 0x9434348d5826a 0xd3445a83468d0f) (w 0xf142d248b585aa 0x235e146800c878b 0xdda46cc0c703ed 0x19d421e48db8062)) (q (w 0x237601883748ceb 0x237e09480a101a1 0x238612b81350659 0x205a12dc65704b5) (w 0x7842744817836a 0xc9a471c5c5096e 0x232a472c24f060a 0xae40fc48e784a2))) (q (q (w 0x19cc254861c8573 0x153c2ea860091d3 0x23b62c484de91d7 0x11fa477c22f0ce1) (w 0x19b2478c101021a 0x12bc3ab426f84de 0x1d5e17e86068cdb 0x23ce29d85350709)) (q (w 0xaba47ac5190b1d 0x9140f248f785ee 0x1d16297874491f3 0x23ee13882f10699) (w 0x61c47ec2531039 0x1fbc0bc82c103f2 0xc427f85b90396 0x16cc22a85ee91ff))))) (q (q (q (q (w 0x9c417a83489203 0x24160e581f89207 0x21a2483c2f30d81 0x186a139c2730762) (w 0x321d8c285050e 0x1cfa434c28f0522 0x17c2484c3b90776 0x244069490b8b0e)) (q (w 0xe6444f4025804a 0x119c24d40918cc6 0x5c40f24663887e 0x20060e0880082e3) (w 0xca2486c1970539 0x2446180890f8256 0x20d2489c35b0019 0x168c1e74915835e))) (q (q (w 0x246625784ec922f 0x209c146828b1225 0x6dc006491b855a 0xe2c3c1491d8346) (w 0x248613a834c923f 0x1ffa491c36109b5 0x16341ee47ff8126 0xfee05283fb1036)) (q (w 0x382492c5d30bdd 0x1692493c3d1003a 0x162426d4929896a 0xfae04d83ea9257) (w 0xf32496c5d30f05 0xd4c349492f877e 0x24b62e8892c9263 0x13c2499c44f0901)))) (q (q (q (w 0x16f42a8860d0fba 0x24d62c185dc8fbb 0x1d9a48ec91d0dbd 0x147410d4937825e) (w 0x24ee11389398442 0x197e14f865f0535 0x1e0a49ec34f07a5 0x2506182893f860e)) (q (w 0x19ca466c5431199 0x24d426049438a52 0x130e2618298926b 0x186c349808d0535) (w 0xb4a4a2c62f0c62 0x2543494947817e 0x252e14f82991293 0x13024a6c093053d))) (q (q (w 0x4ec196494f8b06 0x4ec3c1495184ae 0xc9c196891105fe 0xbf4091834292a7) (w 0xaf40f6829892ab 0x255e219867283db 0x25662f085df0722 0x10cc4adc5cf0bc1)) (q (w 0x12bc25981e892bb 0x25860bb820492bf 0xc9a4b1c2f70561 0xb020f6c27f03da) (w 0x95c40e862f0762 0x7dc0fc818f02fa 0x3424b2c30105fe 0x29406842b98572)))))) (q (q (q (q (q (w 0x25a62c683de92cf 0xb024b5c28b11ad 0xffc1b083df0b1a 0x17824b6c5b9014a) (w 0x47c05e496f8eba 0x71c0e1861e92e3 0x1186344846092e7 0x3424bac36107c1)) (q (w 0x14c412c48939126 0x17942e685cf0f06 0x25de31686530bc2 0x25e62e6852b0bbd) (w 0x10cc21b867904b2 0x1894316865312ee 0xa62329c2ff0602 0x9b42b9497782c6))) (q (q (w 0x1f6c2b2885292f7 0x11bc029456584f6 0x214e2bb86070766 0x12024bec8ed07b5) (w 0x180202dc05b00ae 0x177a4bfc46b0c1a 0x1424423494f929e 0x1ece2e587b2908f)) (q (w 0x13a24c0c14100a5 0x8124c1c54d096a 0x26024c2c27705c2 0x1424336498182a2) (w 0x261e0c982588cdb 0x261a4c4c1830c39 0x162c2624987831a 0x23c14d498b8532)))) (q (q (q (w 0x263e2c58752931b 0xde41b983fd06c5 0x8bc11584dc86e7 0x264e32586309323) (w 0x11fc030810f0c61 0x3824cac22d0906 0x177a4cbc0e30226 0x14bc4ccc2990b0e)) (q (w 0x250a4cec1931337 0x250e2ef84350876 0x161c14087d10c3a 0xa7c14c808f012e) (w 0x1f443498942933f 0x10d44ad49438b0e 0x14b4294867312b7 0xa6c047861d0d02))) (q (q (w 0x267c0c181971286 0x268604985209287 0x102c3be49a38872 0xb424d2c0b50b8e) (w 0x98c42c80530162 0x23a2168c2e704ea 0x9fc3b144a7894e 0x14bc0c984c291d3)) (q (w 0x173429485de934f 0xa0c046829c9353 0xbc417749ab831a 0x1b3a4d6c2af055a) (w 0xb8c15549af830a 0x6943cb49b1851a 0x175c2df83c48f2f 0xb263d182c8878b))))) (q (q (q (q (w 0x1e8e0d8819f0019 0x20da403c291100d 0x1ac10449b38b96 0x2c0df49b5840a) (w 0xa3c00649b7800e 0xa3c0f082ce9373 0x119c2eb86049377 0x25401380d2937b)) (q (w 0xc642aa8602937f 0x196632c86789383 0x3245fc2f3117d 0x8324e1c19d035a) (w 0x151c2f849c58362 0xf7a4e3c5b1060a 0x167c1e948ed91da 0x1fe24e5c7e71393))) (q (q (w 0x6a410647f9851e 0x81400d820a939b 0x4bc21c8482939f 0x274614682ac825f) (w 0xf441e7839906b9 0x112c22183848733 0xd6c4e584b113a7 0x168c15649cb8fce)) (q (w 0x26024eac3c31386 0x275e1a683450632 0x1cfa4ecc5cb0bdd 0xde24edc35106a6) (w 0x26a44ac49dd8756 0x13dc252881893bf 0xeac09d848289ef 0xf1c05c83f28757)))) (q (q (q (w 0x12dc0eb84e89033 0x278e2d183e893c3 0x26d64da80390411 0x21fe42c887f00a5) (w 0x279602780390f35 0x98c4f2801b0409 0x24623cdc79b03b2 0x24660ee85c50a16)) (q (w 0xf7a4f2c593099d 0x65c262492b9256 0x11141c249e786a6 0x25b60e5896c93d3) (w 0x3024f5c0690075 0x91c2924997932e 0x164e2c88593047e 0x2272447c1a3111d))) (q (q (w 0x171c40c489d8baa 0x201e2e388069033 0x2022137c2f504dd 0x16fc4bf4809895e) (w 0x270630789c092ff 0x20ea447c539111d 0xb6c3cd483b8b7a 0x15962b685648f37)) (q (w 0xfea2b6c5b71255 0x16ec39943fb8b76 0x24ae201882a8e67 0xe12429c60d10a5) (w 0x24aa4f6c5d50bae 0xdc06e492b805a 0x93c40e49ef85ce 0x7e4142818f04ae)))))))) (q (q (q (q (q (q (q (w 0xc43ac82c30fde 0xb024f8c1cb0b72 0x27ce13f85b90396 0x16e4018896513e1) (w 0x141445049658396 0x27c63e987589143 0xb3209fc645027d 0x5ec30e464585ba)) (q (w 0x25244ef49f58316 0x1e0a4a4c29f0532 0x1f542f0852d0866 0x17924fbc5cb1352) (w 0x27ee29689f9886e 0x2aa4fec4f90e89 0x662319c6330c86 0xf1c4304643831a))) (q (q (w 0x27fe29a84ce90c3 0x1a72500c52f1111 0xac0684a038096 0x8dc2f74a05826e) (w 0x6941574a078be6 0x282e29387d49413 0xe562bc83950ae5 0x2702506c35b0c8d)) (q (w 0x1640694a0f8b3a 0x284e04b86929423 0x28561e189d307a5 0x177a415c02f1055) (w 0x15041c24a178afa 0x23de0d088f69433 0x286250dc27f1035 0x172c3e24a198a72)))) (q (q (q (w 0x68c2a087f6943b 0x7b62d781ec8fef 0xaf250fc38d0ce1 0xaea510c58b0afe) (w 0x1bda15dc2c30b02 0xb02161c72b031a 0xaa237bc287013a 0x9543c142a985ae)) (q (w 0x289603c82c09447 0x1f7a513c5c70ee5 0x255423f47df84a2 0x1f624aac4550f8a) (w 0x69c41a4a298a5e 0x28ae0e582ba906b 0x1892516c02106b9 0x15f42f04a2f8276))) (q (q (w 0x28ce34982989463 0x200a51ac0610f05 0x7240fc48038b8e 0xa2416c82aa946f) (w 0x28ee3ae88489473 0x28f614482d90559 0x5a251fc09b07c1 0xf0c00641698952)) (q (w 0x284e509829e8953 0x1792520c14d0685 0x58c30f4a438876 0x29161b083da8c3f) (w 0x291e04680950c45 0x1692524c0a50ad9 0x1cc1054427884e 0x1f9c4da4a4b80da))))) (q (q (q (q (w 0x293628584af0f46 0x3dc07e842301d9 0x6ac2578754949f 0x133c2938a168eab) (w 0x118a528c5990356 0xfa2529c483082a 0xf24269497192e2 0x15f44b74a558b3e)) (q (w 0x296621883d494af 0x79252dc55109d1 0x39c2174a5d82d6 0x70417e82c894bf) (w 0x298e116894494c3 0x342532c2fd0651 0x42c4a24a678216 0xca41278a6982f6))) (q (q (w 0x26fc196829911c2 0x210409c803101a2 0x1c7406185810e52 0x102452b48418b52) (w 0x16b439189bf877e 0x16a436e85a91082 0x29ae1b288469083 0xd3c085863706e9)) (q (w 0x93c1e9832901a2 0x141c018832d04ae 0x1014536c5ad0b56 0x28c2537c3bf0272) (w 0x29ae5358a6f0862 0x28c41df843114d9 0x16ac09c8a6b0e42 0x2022518c4050b5a)))) (q (q (q (w 0xa6450b81770a4e 0x1604518871b14d7 0x28c638685ab1082 0xca414c8a6901a1) (w 0xc41968257049e 0x101409c884b012a 0x1d4c3924a698b02 0x29a6518858114d2)) (q (w 0x28c453487530e31 0x16045354a318b02 0x29ae2d586db14d3 0x25264a4898913bd) (w 0x29b614d8095011a 0x28c436b8a6b0db2 0xdda518c57d0b02 0x211c2b8835f074a))) (q (q (w 0x1c82535c5510a12 0x1c7a537c365108e 0x16045378a718ea6 0x21044df85ad0b56) (w 0x111424b4a739462 0x175c30483850766 0x15444bf86070baa 0x16ac36d84090c1a)) (q (w 0x1b5423585af0d9e 0x28c442085ad14e6 0x21062a8897e8db7 0x15061ab854109a9) (w 0x169427487a902e1 0x183c25785510a12 0x12cc2d241719382 0x28c63a9872c9383)))))) (q (q (q (q (q (w 0x16045188a690e5d 0x155c3d44a318b52 0x183c2a887a894e7 0x29bc1df817094eb) (w 0x16b42d586db0b4e 0x29de1ab838482e3 0x29dc41c844b0709 0x1ea4302854f08e2)) (q (w 0x1c1439083170c1e 0x1b6c06185a702e2 0x28c42d785ad0b56 0x1c9c53a870082e3) (w 0x1b1c53a86be9073 0x20e42d785ab1346 0x16bc2d586db02e2 0x29d443541719462))) (q (q (w 0x1bec53a86da9073 0xa6253aca310b5e 0xa542c08a750586 0x1b1a0b8c1710b56) (w 0xe12161c7271346 0x1b1e27984cd0a76 0x183c479803114d5 0x29dc2cc86db0d8e)) (q (w 0x1c3420285d50bae 0x16ac3888a3102e2 0x1b1e2c0875282e3 0x5c60b88a318e1e) (w 0x1ea44de85570709 0x169c4358721062e 0x1ea630885ad0b56 0x34535c35b07a1)))) (q (q (q (w 0x10242d28291051e 0x12bc38385a7077e 0x16a42d687230e5e 0x166c3bf4a7582e2) (w 0x16a42d687230812 0x29e62c088328eff 0x16a453c877f0d91 0x27a23bfc17114ea)) (q (w 0x2143eb86630d42 0xc6c18c80bd0eb6 0x1e4430887c9062e 0x1c8205ec40908d6) (w 0x16ac30887c91072 0xefc05e46638b5a 0x5c4331877e817b 0x1d3402946638db6))) (q (q (w 0xc64435846b0eb6 0x198c3a6c3170636 0x1b6c0b8877f0c22 0x2f422287a88cc7) (w 0x1dfc06185a70cc6 0x29ba05ec6db02e2 0x16b43bf86638b56 0x102453b83d08eb7)) (q (w 0x17542cd81710eb6 0x2f63bf80bd0bae 0x6342bf88ad07a9 0x16b439184090a06) (w 0x24c14e475b8b52 0x6343ad84470d92 0x5c42d485810e5a 0x175453940bd817a))))) (q (q (q (q (w 0x15940f188528d93 0x154441d87dd073e 0xe141b288390b36 0x26f443587210d92) (w 0x16b42d586110b4e 0x1f24204889e8acb 0x5c405e86110aca 0x2f4308874d0db6)) (q (w 0x27a2364c6db02e2 0x26f42b287c90baa 0x18022b2c6110b4e 0x10fc4f485d50aae) (w 0xc5c435870508d6 0x1b242d585af0aca 0x169c0b880bd0c22 0x86205ec6d10db6))) (q (q (w 0x343d181750482 0x13a428f80b914a2 0x142c3f388690b4a 0x12bc38380bd03ba) (w 0x1c8c1df85a70e5e 0xb4a0b8c5a90b5a 0x21a40b8824194ca 0x142c38e81390fce)) (q (w 0x169c05e870703ba 0x5c62d4872f095e 0x1cb42be858114d9 0x16a439485a902e2) (w 0x14344b0829882e3 0x1cb428089a70dc2 0xc8c0618581149a 0xb6c2d68723100e)))) (q (q (q (w 0x5c405e872f03ba 0x13420b8c5a90e0e 0xe341b7456594ee 0x15441b284ea8d93) (w 0x21ac0ee86db8a1a 0x902370c171017a 0x169c09c8a5707ca 0x8c1ba471d877e)) (q (w 0x177c0bb84bf040e 0x269c372826d0532 0xd7c38e87250a02 0x13ac35285a1095e) (w 0x16042d381dd09d2 0x143437080c30afa 0x1a960b88551017a 0x1b9629a82151139))) (q (q (w 0x29dc1f185d714bd 0x1b944e98a15079e 0x156c27481d7001a 0x12bc42387551396) (w 0x1c0c2a8850d077e 0x212c04a808d1292 0x1a9438089a30d7e 0x2f42be85a70dc2)) (q (w 0x1a821f1c5af02e2 0x10c41e98a770baa 0xa4440c84710bc2 0x156e1df857d0b4e) (w 0x16941e2852314ed 0x12cc0cf817509a2 0x156c00681d5051e 0x2524395850f1396))))))) (q (q (q (q (q (q (w 0xd9c4258095011a 0x1c9c1618721077e 0x15f42d383e30e0a 0x16b42d58171017a) (w 0x12bc52d43c58b5e 0x148e0ee83e38a16 0x2340c184330331 0xa642ef85e11352)) (q (w 0x14044d389e70536 0x1c6c37e85230e32 0x16ac2d783c50e2e 0x15fc2be85810b4e) (w 0xf160b880bd03d6 0x148e0ee89cf10d1 0x80c323801d10d1 0xa642f081770862))) (q (q (w 0xb2416580bb0f32 0x169c0ee831705b6 0x1bec05e857d0b02 0x16bc37083c502e2) (w 0x16ac2d687208ab7 0x143c3cd89808d4b 0x30c16182771136 0x16bc38282db02e2)) (q (w 0x156c2d580bd078a 0xbd43b186e88d7f 0xb0c3078277068a 0xc5c16d86bf0e56) (w 0x156c2d585af0e0a 0x5c405e8581078a 0xb0e1df8a5682e3 0x5c420485ad0e46)))) (q (q (q (w 0xf162d485ad0e46 0x1b6a2adc88b12fd 0x2f40ee8171137e 0x14342ad40bd878a) (w 0x156e4df886a878b 0x5c21e2c5510789 0x1dca05ec0bd0ab6 0x11ac2d3840906ce)) (q (w 0x2f40b8872f0d4a 0x5c628a88ee817b 0xb3c291823b01b9 0xd416f81dd0592) (w 0x1afe3508a768ab7 0x13b2370c6090f75 0x1cc2b946e583c2 0x2cc01b805280e7))) (q (q (w 0x25ea374c0df01c6 0xe941bc47018a1a 0x55c0a280528e07 0xd6c0db84d28e2f) (w 0xf3c2108a768e37 0x774168442187a2 0x201c4dc82ce8e3b 0x29a4363872c8e43)) (q (w 0x156c39046c78b52 0x2d416f81dd0a1a 0x156c36386dc8ab7 0x2f435d87070b4e) (w 0x156e2d485ad0e46 0xa6235dc02f06ed 0x198a363c87b0b02 0x1082331c55b0b5a))))) (q (q (q (q (w 0x16942ea85f90bf6 0x12bc05a83ed10d2 0xdba210c3bf14d6 0xd3c2ba85f9874a) (w 0x28c416186628bf7 0x16043318a708dbb 0x166c42046638b5a 0xd3c2fb47078f22)) (q (w 0x7ac05e86c68e43 0x198c36e8a690816 0x108620584208cc7 0x32161c40b0585) (w 0x1b1e05a840b124e 0x1b540ee86db0ab5 0x108236dc5ad0cc6 0x156c05e86a70b4e))) (q (q (w 0x17dc01944218cc6 0x12fc31586dd86ea 0xa644f385df13be 0x1b6428089a506be) (w 0x15f42c084010842 0x198c05e86a70afe 0x108636d86630dae 0xf8e2ad85a707c5)) (q (w 0xb4e30583e705a5 0x5dc29380190449 0x9e414c85df0436 0xb4c30486a9063a) (w 0x16642d08501134e 0x260c27588e309d2 0xf8c35b85510a1a 0x2f42be85810b4e)))) (q (q (q (w 0x10840ee86db0ab6 0x168c14786c68033 0x2d416f8807059e 0x77436d85a70032) (w 0xb0c35640198842 0x16bc00c886b017a 0x11ac20687068033 0x2f435386d5016a)) (q (w 0x64331855b0b5a 0x1b6c0ee83c484f3 0x169c2ad801904f2 0x90c3f2805284f3) (w 0xf1439d86070b36 0x1544286860d1082 0x1ab4367840d08d6 0x198c00c827910d6))) (q (q (w 0x16bc05e85a70ab6 0x1a941b389a48033 0x6438280bd0d72 0x1b9200cc5ab0b5e) (w 0x6b41cc40bd896e 0x19c42f74243855a 0x6c01d4279940e 0x13408a80dd0587)) (q (w 0xf162e289ba85a7 0x243a1f1ca130531 0xa0c4c643e7860e 0xf8e4fa83e28843) (w 0x156e09281310c61 0xcb41948257115d 0x250c387455b8ab6 0x169e2e585f08aff)))))) (q (q (q (q (q (w 0x32305c5cd123d 0x32331c1a10366 0x3da352c1a50372 0x4fa354ca4f0232) (w 0x17a426e46b780ae 0x52c06e45e98b06 0x25d4385414b806e 0x17cc53084de8d73)) (q (w 0x1b5e1ed85850b12 0x74236cc9c30559 0x4fa36dc61b0c92 0xca4193805d049a) (w 0x97413580528dcb 0x137a12ec19b0406 0x1e41ef426b82c6 0x1a5c2a547058776))) (q (q (w 0x165451d46978cfe 0x1c9603084808e0f 0x38406f80690f3d 0x1ca62e380b50e4f) (w 0x27f2361c9b30d85 0x23942ad472b894a 0x156c21083e28ab7 0x156e4c784c487c7)) (q (w 0x1b5a397c10b07b9 0x1b5e27d8361147e 0x18e239dc0ad0019 0xa7c4f382810506) (w 0x1d6e4c7874d8532 0x1d8e1cc802107a1 0x13aa3bfc3030df5 0x1c923c8c5430382)))) (q (q (q (w 0x2884437472580ba 0x72c27e89f11456 0x139c0b588f88f3f 0x7c1ae47a389da) (w 0x1f260958a2e8f53 0xaf23ebc59713c5 0x6cc15747dd846a 0x20e60e588988fcb)) (q (w 0x13843b7835f07d5 0x18921f5c1cb09fa 0x1524338869f0752 0x1a7e145800c8753) (w 0x25f241dc6a50559 0xfde1fb84ff06c2 0x2106349817f0531 0x120a425c1ab13c9))) (q (q (w 0xcae09d832b00c2 0x2052429c16303a5 0x6bc121481589ea 0x90e36c83c3055a) (w 0x187e115805d0c3d 0x25ba36cc5a10559 0x187c3d2486b8b2a 0x25ca30fc3270652)) (q (w 0x6e415847a5805e 0x1e0a437c797001a 0x1e430f487b849e 0x254a30fc01309de) (w 0x222e48889791446 0x17ca44cc953049a 0x163a44ec5d308a6 0x288a456c693077a))))) (q (q (q (q (w 0x150c2ba48f992f2 0x247e11984dc921f 0xd8a450c2511141 0x249e1b8837909f6) (w 0x7ea4a4c5290bb9 0x15ea4b0c0310a0e 0x146433849738a7a 0x1f3e0d287ce8a33)) (q (w 0x23e24bdc1350c5d 0x198c36548f9849a 0x171440846639386 0x2dc07280888d97) (w 0x204601881f881cb 0x25ea46ac12711a9 0x22cc068497b824e 0x4c6098832c9167))) (q (q (w 0xa6a4bec0bb00a5 0xe743d4497f8506 0x1ea614588f6873b 0x20d2412c2e31049) (w 0x171405e483585e2 0x13be00c84ee817b 0x27ba3fbc4b30fed 0x14243aa48f782ae)) (q (w 0x13de2db84f68eab 0x20ba072c29101c9 0x171438e482f8032 0x13e627c88388e3b) (w 0x1b1a2bec57d0bd1 0x47416945e9877e 0x90e1728242823b 0x1e7a169c5b707ed)))) (q (q (q (w 0x14144b243f78b66 0x16ce2e086e08a0b 0xfaa27cc5b909f1 0x1f4c15f43eb8b72) (w 0xafa083c109020e 0x42608081050b0e 0x1b1e2da890b1035 0x1302370c2d70d95)) (q (w 0x6e4156479f8a5a 0x242e01a83989073 0x25961ea83c114ed 0x323d2c0290f49) (w 0x133405e80218042 0x2f625785091012 0xf52098c2570261 0xe6c112498d86b6))) (q (q (w 0x27fa1cdc39d06ba 0x1e4415d49a78962 0xf6a363c0a50d8e 0x25023c8c4150772) (w 0xee41ee49b98a5a 0x26f62ca83ce9377 0x197a4b4c9691035 0x197e4a589f5011a)) (q (w 0x136a4b4c0a512d1 0x13324dfc5150956 0x14ac33c49c38a76 0xe4433a49cb8a62) (w 0x273e3ea884912f2 0x5c24e9c4331395 0x1f544248391082a 0xfee22a83fa82e3))))))))) (q (q (q (q (q (q (q (q (w 0x20724f1c1a705dd 0xaf415f81cf039a 0x156e0c6855a93d3 0x117e33f845f04f1) (w 0xa7a420c8410c39 0x129c26249ef8322 0x196632c825893fb 0x5a24ffca110659)) (q (w 0x14b42f24169841e 0x284629885e4841f 0xaaa462c1031189 0xaa24f1c2af13c6) (w 0x1ce2154c289034e 0x25a2509c6310cbe 0x9fc37d45bb8b76 0x26260cb898892d3))) (q (q (w 0x14bc0c9c1930fb1 0x28560bf881e8fb3 0x1a4c14d808d1081 0x19cc2e789589447) (w 0x28c60cf8204945f 0x1d024e1ca771385 0xa444434a3b8126 0x28fe1e08384910f)) (q (w 0x1d42331c77b0cc5 0x4e419682550ca6 0x293e29d857a8ca7 0x294617f824d064d) (w 0x288e51181911295 0x152a468c30111a1 0xe342604a039406 0x297e0818a6694af)))) (q (q (q (w 0x298614482d50595 0x16b41b084fb09bd 0x6bc287820c94cb 0x24a62ea892894cf) (w 0x1c3a534c0e50019 0x25e43734a6d8f86 0x14bc3f946e79352 0x29c62818a6f8312)) (q (w 0x177a4cbc99701c1 0x172c098895b1372 0x231e33188c69373 0xe2c2e6810f1469) (w 0x17942f089370906 0x10e4465822d12b6 0x178251ac139080a 0x43c24185e50c16))) (q (q (w 0x182e09c840508fe 0x29ce00380c111ed 0x9724b9c50f12e5 0x25e44ac425d83aa) (w 0x296e2de8a5a94eb 0x1f2e14482d70f95 0x19ca4e4c9c909a5 0x29e64bc85e5086e)) (q (w 0x17841c889bf0cdd 0x5c419349bf8bbe 0x172c2d488430be2 0x25262e6894882e3) (w 0x1ed253dc01d132d 0xd3c3f447b58516 0x204627f88108fd3 0x29f6016813701a1))))) (q (q (q (q (w 0xb3a4bac44f12e9 0xb3e2d183b7107a 0x1bca0f7c1ef10a5 0xa6241ec0190b5a) (w 0x276c3cf485392d2 0x1e7e1dd83b91212 0xe641e8800714f5 0x163c4f3879e94f7)) (q (w 0x2a060ab834c94ff 0xd6c0dc86d909a5 0x186c01483769507 0x20ac3c1862f074e) (w 0xf1c05783ee8053 0x143429186ca815f 0x1b2e25787fa8a47 0x25fa3fdc4170b1d))) (q (q (w 0xa0414c497f811a 0x16f44944a8582f6 0x8dc05380289253 0x12b42558a210582) (w 0x114427084570b16 0x72c1b082d314ca 0x18ca014c5070b5a 0x7ea169c6370396)) (q (w 0x4dc015848300c2 0xa2c0ce82ae8c67 0x2a1e29e82fa9443 0x1ada544c9891295) (w 0x7d40fd81030466 0x274c2ef46b7864e 0x24e413749d38bc2 0x9be12f8053007e)))) (q (q (q (w 0xab249cca350e95 0x14bc4a74a358512 0x28d616a8a349517 0xd341a383150f31) (w 0x18de1158636951b 0xe942b788670901 0x15cc2bb8607089e 0x219e1a489810aaa)) (q (w 0x26062e784330bb9 0x298a547c28d0f11 0xcb408580590022 0x4e406680d30652) (w 0x4614d8281053e 0x183c13882f510cd 0x27be04a89ee90cf 0x22b2531ca2314e9))) (q (q (w 0x102c1e748ad8032 0x7545184a75877e 0x271601a89c49463 0x1fb438b8a0f0b65) (w 0x9dc307889b0b82 0x6344cd4a0f85b6 0x2a464c486729337 0x35e38b80d70f39)) (q (w 0x38a549c05706ed 0x1e41ee43cb8796 0x28409480cc952b 0x243604a890c952f) (w 0x25843f7863703ed 0xc444846378062 0x258607880d09123 0x15ea080c1010651)))))) (q (q (q (q (q (w 0x1c4254cc2770a1e 0x1cdc38845098a12 0xd9e26b83668e6f 0xda22aec4d70ab9) (w 0x12bc388436989ae 0x12d625a8710895f 0x1c422a8c5510e21 0x13b438844e789ce)) (q (w 0x13a6274871089db 0x1c42275c4eb0e21 0x135c0f444f189e2 0x79e26b81e683d3) (w 0x1c423b0c4d70ec1 0x135c28845c58b8a 0x142e28587108a23 0x1c42286c50d0e21))) (q (q (w 0x16f438845c38b86 0x7760ee87108b7b 0x1c4225bc4b70e21 0x155c388454d8a9a) (w 0x139627287108aaf 0x1c422a9c5530e21 0x75c38841e183c2 0x76e0ed871083af)) (q (w 0x21520f1c1e30e21 0x238c38844d789ae 0x21ce439871090ab 0x1c42423c8470e21) (w 0x260c38848099012 0x19b6336871091c7 0x1c424c1ca4d0e21 0x1d5438847b78f6e)))) (q (q (q (w 0x1c0638087108eab 0x1c4238ec71d0e21 0x1e8c38843c5878a 0x246648c87108f47) (w 0x1c42370c6e10e21 0x2f438849e193c2 0x1b1e3638710817b 0x1c423f1c7e30e21)) (q (w 0x148c3884a4d94b6 0x24a649487108a47 0x298a365c6cb0e21 0x25c41f747118b96) (w 0x17140ee84ec87df 0x60c32149718a1a 0xa6448685cf0c87 0x26743e885e10bca))) (q (q (w 0x11fa52dc9a912fe 0x13aa082c459020a 0xb7406f4a6383ae 0x6144cc4a9b816a) (w 0x2a7e21c85e4953b 0x1a040c8808f1081 0x792340c81f0e82 0x170c2d241e58472)) (q (w 0x1bc0294aa1877e 0x1be1a382390226 0xb2a089c09f019d 0x216e0f0885510b6) (w 0x1ada080c1010c3d 0xb2230fc32d030a 0xcec3cc86b78162 0xb7444d433b85ce))))) (q (q (q (q (w 0x283e18b8a0e9137 0x2162551c8590695 0xca2552c523006e 0x24c3fe4aa7824a) (w 0x171414785a49553 0x1b403a4aab896e 0x21643de871700c6 0x7543fc82d10626)) (q (w 0x21643dd406385ce 0x1fe628684ea85a3 0x1ca2556c5510c01 0xa2441c47298816) (w 0x5143ed483985b2 0x16f42a88602955f 0x14242578a4c9563 0x2ace259800c949b))) (q (q (w 0x191255ac2370a95 0x20a406e4ab78b3a 0x1e7447b871710b2 0x29d2414c28905b2) (w 0x102c1214ab98862 0x2af621d8a109577 0x220255fc23914b9 0xb84156415782ae)) (q (w 0x5c2440c28b033a 0xb5c1564ac18606 0x5bc1124ac38512 0xa6c08082be958b) (w 0x40613f8019103e 0xafe10e82f1118d 0x1b4112816f040d 0xbc43a448c780ce)))) (q (q (q (w 0x2a9439b474984d2 0x76406a879c8e6f 0xbc415540d58e2e 0xb8c45b4aa58512) (w 0x191c2f184d2916f 0x267a2f1c5a106b6 0xb545524ac7831a 0x1fbc1b688aa954b)) (q (w 0xc2443a47ef8f16 0x19ba455c5f10bde 0xf9c47c4a919522 0x2b264248433086e) (w 0x2b2e1d384370905 0x178411685cf0c15 0x4e43a88951065a 0x3441ec8462959b))) (q (q (w 0x12402c872509c6 0x1a740b182590a96 0x288c4a5868d0cae 0x18841bf873f1042) (w 0x8b421b8433145e 0x2544bf832d0ea2 0x4e420280190022 0xe2c511866e87b3)) (q (w 0x120c4ca8a5b0b9e 0x1d441ec85e50bc2 0xf662028139065a 0x138e4ca843712ad) (w 0x236a32bc3fd1489 0x1b2a410c507080e 0x55438648db8356 0x1846308870c82ab))))))) (q (q (q (q (q (q (w 0x1c32207c40f0e19 0x54c38646138c26 0x53e0a7870c82a7 0x1c32223c4470e19) (w 0x1124386460d8c1a 0x1116222870c8893 0x1c321d7c3af0e19 0x11ac3864487890e)) (q (w 0x119e233870c88d7 0x1c32234c4690e19 0x11b4386446f88de 0x1216242870c88db) (w 0x1c32244c4890e19 0xecc386448f891e 0x125624a870c8767 0x1c32245c48b0e19))) (q (q (w 0x103438644918922 0x1026204870c881b 0x1c32246c48d0e19 0x10fc386415b82b6) (w 0x124e249870c887f 0x1c32220c4410e19 0x524386446588ca 0x51e0a3870c8293)) (q (w 0x1c320a1c1430e19 0x564386415d82ba 0x1286250870c82b3 0x1c3224bc4970e19) (w 0x1274386449b8936 0x126624c870c893b 0x11ca24fc49f0e19 0x11e423a447388f2)))) (q (q (q (w 0xed623c83b488eb 0x1132208c4790821 0x11e430a444d88f2 0xfc628783f088f3) (w 0x55a30ac2db1519 0xb5415f415785ce 0x100e2018a7c857f 0x1cda386c5b71489)) (q (w 0xb9c06a473785ce 0x41e2da810681ab 0x22424abc3811385 0x16dc32b489189fe) (w 0x42608181089387 0x27a236bc5b10dad 0x16d445545b98b72 0x1f6c2a985789157))) (q (q (w 0x1c424b49e980a6 0x111424b40718936 0x10fc1e74497875e 0x296e0ad80de948b) (w 0x27422adc5030ab5 0xcc41024a7d835e 0x6bc40686e103ba 0x1692406c2890a16)) (q (w 0x109a215c42b085a 0xc5412f4425884a 0x137a213c347069a 0x216215bc58b056e) (w 0x201c1b24a8d82ba 0x6ea567c91903ba 0x1282568c0070016 0x5ac0f34ad3875e))))) (q (q (q (q (w 0x2b5621f838482d7 0x11bc3ab4ad7888a 0x18341248261064e 0x2b6633286728eaf) (w 0xd22556c5bd1559 0x169256dc15d04f6 0x159256ec2890b8a 0x5244f44565934e)) (q (w 0x26e24f4c61302ba 0x14543374adf9352 0x1f414d4ae18722 0x262425e82830b1e) (w 0x8fc0294ae38032 0x1aee1b086ba847f 0x2b961d984951545 0x23f2573c04f0769))) (q (q (w 0x20440bc81870496 0x5e60e580311122 0x14a0c3c3b3093d 0x15da125c14902ba) (w 0x16a442148fd84c2 0x2b7e56f880495d3 0x88c0328115047d 0x11ac1f44115844e)) (q (w 0xfa61d28932847f 0x24ce42c815d0c29 0x6560ca83530989 0x2bae1fe84550dad) (w 0x27e2576c4671559 0x11bc47e49f99396 0x248a475c54f11d6 0xecc3044aef89f6)))) (q (q (q (w 0xb9453e46098c06 0x5c00a829e94fb 0xb4643482d0802f 0x2b40a580e500a5) (w 0x82413281e881cb 0x2401a89c51072 0x13020a5c1af05ca 0x77447142098a5e)) (q (w 0x184c47d42658a1a 0x2bc60d789a691f7 0x2bba572c61315c9 0x276a28bc5170a2a) (w 0x173c14d84c1011e 0x177c2c385830b9a 0x256c2108a9095e7 0x229a57ac52d0a52))) (q (q (w 0x102c535418f831e 0x5f4142869a914f 0x1eaa0bec61d094e 0x1e1a0c5c18b012a) (w 0x24c451744a78c26 0x266429482991316 0x1e1e31088a28d37 0x184c49948a3821a)) (q (w 0x24c430983449263 0x2412498c2db04ee 0xc0c080490584ae 0x184c0ad834a9267) (w 0x2be628a85de95ef 0x11f250fca1f06f1 0x16c50f4afb80be 0x150c1af84eb09e6)))))) (q (q (q (q (q (w 0x13641d4847d0382 0xaf411a858507b6 0x174439980a90fa6 0xfe43e285d30bea) (w 0x74a02dc4550b5e 0xde43d280330002 0x24b4313864d071a 0x11f402d862d0096)) (q (w 0x136427583a909e6 0xf6c0e0823506be 0x174c2e88543057a 0x1f4c05480a70b0a) (w 0x16bc39987c50bea 0x61fd845507f2 0xce2c682b507b9 0x133a02dc5150a91))) (q (q (w 0x2bec23f42b5895e 0x1ac417086a68753 0x98c38b43db8f0a 0x2944dd878284c7) (w 0x11f428a813d074e 0x16bc444847f0752 0xc2c181845507f2 0x1c221d3c0010612)) (q (w 0x16bc4ec43fb920e 0x17461718a4089b3 0xd0a26cc45509b1 0xc0c38445d384ee) (w 0x14642c746278002 0x10dc1e783b71386 0xc241d384310866 0x115400080330bd6)))) (q (q (q (w 0x104426c85af07f2 0xce1eb862705c6 0x1c3c36f84311401 0x840dc81b307a6) (w 0xac42d1828b12d6 0xc0c1fd82ab0ef6 0x1bbc4d980330002 0xedc208875c8067)) (q (w 0xf5c05283dd074e 0xfe422a89d91366 0x174a1d3c6af0b5e 0x4f423f44d985ce) (w 0x1f454a413d8752 0x145433c863d0132 0xa6414d87d50026 0x26cc09e84370866))) (q (q (w 0x9fc1d380c313b2 0xc0c18583090066 0x16bc1fc84550002 0x139c52e89e48003) (w 0x1272019c4af09d6 0xe3c1aa43a793d2 0xebc24e43f98bbe 0x146611587388a2b)) (q (w 0x18c22e9caf515e5 0x174a2f5c255049a 0x14a2e9c99f0306 0x1cfa0a3c159028e) (w 0x189e14f89790322 0x1ac61c7838b06dd 0x10241df85bf047d 0x1a6c5718958847f))))) (q (q (q (q (w 0x140421b85df0a52 0xdc551469b8bc2 0x1cce16f820301aa 0xb4238ec71d0e6d) (w 0xb4601a80370b2e 0x1e640a280b101b9 0x37239bc2d105be 0x1cdc10180d5058a)) (q (w 0x2a1a162c2df05a2 0x20a42ca89e514d2 0xdc06c80530f76 0x28c410689c503b2) (w 0xb1416f850f040a 0x1132168c335067e 0xb7c072808901d2 0xd741e9800d01d3))) (q (q (w 0xd401b8053073e 0xcfc57b8569041a 0x16543d0879d05a2 0xcd416282df059a) (w 0xe841c18ac4889b 0xb7c072805301d2 0xe6c1c1821a81d3 0xbec07483d306ba)) (q (w 0xd400682df01ca 0x35c41480dd11ee 0x16543d0879d067e 0xb7c16482c5059a) (w 0xb44226840f066a 0x86e361872281d3 0x86c27b8aeb0e59 0x15ac03a800d007a)))) (q (q (q (w 0x75457b80531136 0x80c10681c103b2 0x3a405680b101b2 0xcfc38e80d705a2) (w 0xb1416f83351006 0x80c16380dc807b 0x9dc26c8859006e 0xf601e80d705be)) (q (w 0x1eec01e87070e25 0x80c01b85b310b2 0x35e16282df0676 0xb7c0ab87e101bd) (w 0xf406b81d90e2e 0x35e2d588ec807b 0x3a61fe836109f6 0x14a06ac26301a9))) (q (q (w 0x55e05882c70fda 0x1ccc3cc83310d6d 0xf406a861505be 0x76401e81568437) (w 0x7fc55141578436 0x35401e82df006e 0x160c26e403d8436 0x55c01e80dc83ff)) (q (w 0xb2201ec2df01aa 0xb7c0fe803710b2 0x1c5c06e40d5807a 0x55e05682df0f3a) (w 0x7f60ad840f01c5 0x86e38f87af0dc5 0xd9c4d282df15d6 0x1c7401e81b10352)))))))) (q (q (q (q (q (q (q (w 0x1cb43ec86ea84c7 0x6c450781a904c6 0x1be20d4c71d007a 0x7f40d486f315d6) (w 0xf416f81ad141e 0x6a638e8367134a 0x7f438e82df15d5 0x67c10d426385be)) (q (w 0xf4131800d0336 0x55c38e8367134a 0x1f6437c421b8352 0x67450786eb0e5a) (w 0x1c7401e819b033e 0x55c0d4821b001a 0x66e18a86b682af 0x320cec3b30941))) (q (q (w 0x55c06a80ad0036 0x3643b141a9807a 0x67c10080630b2a 0x55c06a803d0352) (w 0x18e01a89cc807b 0x299427b84ad0c2d 0x36611a86da81ab 0x206408c842901d5)) (q (w 0x2d41e380e50112 0x102c07040e585be 0x3ae05a82df006a 0x7640ee836701c9) (w 0x341488807110e 0x171c05a87ad01d6 0x17e2072c70b05be 0x5ac2e240eb869e)))) (q (q (q (w 0x1c9a08cc2c9059a 0xc9a0abc2d90512 0x10243e341a98466 0x45e08b842e8403) (w 0xd2a10dc4090ef9 0xef2131c6130496 0x296a162c081014a 0x28c23042c7881e)) (q (w 0x1e441ef870d0cfe 0x17d2164c3ff06c2 0x72418289c70afa 0x297c3f542d18a8e) (w 0xcee116803104ae 0x36627b80d915dd 0x25fc36d828112ed 0xe6e11a81d0867f))) (q (q (w 0x186c26d84df0c92 0x136c1cd84de8743 0x8dc11783268737 0xf1e204892e877b) (w 0x6a2226c3bd0a95 0x6a625284dd1322 0xde2230c28f1381 0x2aa21c7c38f0716)) (q (w 0x5243ed44d9880e 0x1be037834489bf 0x184c1a384df0689 0x15a628388c089bf) (w 0x1dd22b5c6770c5d 0x28922bec5af09fa 0x4c0fb45b3850e 0x173c33945f9801e))))) (q (q (q (q (w 0x16fc10d46158b9a 0x1ade22789c28cef 0xf4c1cf8a2d055d 0x163c20b85e08d87) (w 0x7be4c981ee8dc7 0x25242ee852d0cf1 0x276c01383748dd7 0xaf41b182850c3a)) (q (w 0x8d42a3866b0dee 0xc2422985f10ce6 0x14042d780011152 0x1c07643098802) (w 0x41c22c81108df3 0x26240b447078142 0x18bc31886510c36 0x9fc41787a70216))) (q (q (w 0x194617f87dc82d3 0x19ca28dc51b11e9 0x212457184bd0ff6 0x1f54294852d0532) (w 0x16243cf471d8b96 0xf0c1df80c08e47 0x4a418587068e4f 0x1c1e1df84108253)) (q (w 0x1182399c02d1191 0x76c10144618b8e 0xf4c38383d48e6f 0x37c4f580e08e0f) (w 0x1ce03983b481c3 0x21042c381910531 0x7423aeca790bbe 0x8dc48f47758466)))) (q (q (q (w 0x129428082088efb 0x1fe03f83de8413 0x12c1ef810d0cad 0xe6c36d864d0776) (w 0x16ac1b084db046a 0x26043738696821b 0x87425d852f0f5e 0x4ac09d862e8777)) (q (w 0x195e20a84808c9b 0xeee10483510775 0x11f234bc4531249 0x74220cc41d0832) (w 0x11f20b3c1670762 0x19fa1d8c41b082e 0x19fa20bc4190b9a 0x59c2c783b112f2))) (q (q (w 0xdb445084dd06a6 0xeec26d836b082e 0x1404252820906a2 0x120a0b3c4010b56) (w 0x4ec31843b18cae 0x25e433c83b10256 0xd440b3864b0c9e 0x12941dd84db06d6)) (q (w 0x16ac28084010412 0x222c0c081d08277 0x19341d8852f0fe6 0xdb4450813b0c92) (w 0xeec26d84dd06d6 0x129428085ab0802 0xc9a09dc20906a2 0x4ec12684a50efa)))))) (q (q (q (q (q (w 0x19fa09dc5ab0a02 0x269436a41678a36 0x14040ca420981ca 0xdae20486b2832b) (w 0xeee36a89a50d4d 0x1dca20bc7af0e25 0x8fc20b44198812 0x105e385813b06ce)) (q (w 0x95451481810219 0x13dc1fe8501065a 0x129420b81951026 0xee405187828303) (w 0x28e1b0870d07c2 0x2a630e80a90c61 0xb41bb805f01a1 0xee656c8354832b))) (q (q (w 0x85c10a823d09d1 0x182429b88ea842f 0x9c436f423d8a9e 0x105e04d80e084e3) (w 0x106e56781dd1305 0x107650383a90c5d 0x11f62d4845d0be5 0xf3c1a784311269)) (q (w 0x10dc508451b87a2 0x16144388a648c13 0xd841fe85af0b06 0x195e02f8a928c5f) (w 0x256c4e58a430cf1 0x9544bc86e50c4a 0x115c39746db864e 0x7fe2d581fe8dcb)))) (q (q (q (w 0x1b4373c7bd03d1 0xe541da8a4b009e 0x6ac36f472f8af2 0x3e007829e8357) (w 0x274c2e789f912a5 0x18c40078a328ee7 0xcb40958951030a 0x141c0fa479f84a2)) (q (w 0x9441938233030a 0x25e43b9479f8f3e 0x68e0d186de8ee7 0x15342e1836509d5) (w 0x11a43ed47a191c6 0x184c4f4857b093a 0x41c08481108f4b 0x41e22c830b11e2))) (q (q (w 0x2052084c50f1095 0x14f436f41118b56 0x116620a86748617 0x172c4e3830502e1) (w 0x274c3e4832c860b 0x14f618285cb1592 0x1b7a0dac1b50dbd 0x21641a2427384e6)) (q (w 0x12a414885a48f5b 0x172c3bc83ea8f5f 0x1eee1458a088ef3 0x15f42fc84ad0c71) (w 0x13f44f9829b00f2 0x20723dec27f0396 0x3142fc82b9045a 0x17bc39642b9818e))))) (q (q (q (q (w 0x19bc2198415047e 0x5e41c884ab0b06 0xd7c2f085df0e3e 0x1dbc2708583014a) (w 0x13f42d7857d09f2 0x96a11fc6af0396 0x199c1fc425b8096 0x1ff41bc85f90c46)) (q (w 0xfe6018805d00c2 0xae412d83250ff9 0x72c27e817907f2 0x72c408822d0142) (w 0x113c2f787cc8143 0x1ad41df86a30cee 0x12b41af80a107ea 0x138439a809b0b06))) (q (q (w 0x16bc37b876f0afa 0x8fc25d81cb09fa 0x12ec05041798d5e 0x12b439a8583047e) (w 0x5e420286f70afa 0x13f43b786af0b5e 0xe443c140a18396 0x177c4ae85e112a2)) (q (w 0x72c3b7810b05fe 0x5e62be84ab0b06 0x22e211fc4fd0e6a 0xbcc41285d102ee) (w 0x20dc3de86c50dea 0x284061823f0e32 0x15f42c181cb09f2 0x8fe27e873505fa)))) (q (q (q (w 0x26c43cb8a830019 0xa437942b985c6 0x10c429382b914ea 0x2842f085df0e12) (w 0xa611f857d0b06 0x1af211fc2f30ddd 0x20dc384823f07f6 0xa62be85830052)) (q (w 0xa642d989f512b1 0x72c2d780290e82 0x15f425585830b16 0x8fe52984808053) (w 0x13f439a81790051 0xb8c35288268053 0xa6200802882f3 0x13f40e5836109c1))) (q (q (w 0x23ec36f42b98b5e 0x1c2a179c15b05c6 0x1de438942b98572 0xa415c840d0b5e) (w 0x10341f543f98142 0xae41fc846b0142 0xb140b340a18052 0xec43458689086e)) (q (w 0x59e052823f0906 0x26c43cb891302f1 0x101c355417985c6 0x88611086de8573) (w 0x1e9a1d8c63d0131 0x1ba21f5c235046e 0x5161738051028a 0x23452389cb0eb9))))))) (q (q (q (q (q (q (w 0xa644ae829b02fe 0x12e444243f984fe 0x15f6140862689f3 0x174629888410c29) (w 0x15a40fc821f0bbd 0xc0450145f98062 0x189e05087590ca2 0x1b7a178c2f10dbd)) (q (w 0xbd436f42f785ee 0x69e0d386de85eb 0x1b7a136c26d0dbd 0x6cc36f41b7836e) (w 0x6860d086de8367 0x1b7a29fc53f0dbd 0x87417d45378a6e 0xbe610e82f885f7))) (q (q (w 0x1b7a113c2270dbd 0x10c36f42238446 0x89611286de8087 0x85210cc21d0431) (w 0x8740dd4215843a 0x9a613486de8377 0x1b7a020c0410dbd 0x84c36f45398a72)) (q (w 0x11e10e80468427 0x1b7a108c2110dbd 0x1e3c36f403f807e 0x19de3d886de8c7b) (w 0x1b7a35ec7b90dbd 0x98436f46c58ebe 0x97e12f86de84c3 0x1b7a374c8170dbd)))) (q (q (q (w 0x258c36f47199206 0x1cb649d86de8e3f 0x1b7a39ac7f70dbd 0x1ea436f475f911e) (w 0x1de650c86de8edf 0x1b7a3c7c80b0dbd 0x1d5436f4797906a 0x15062a086de8eab)) (q (w 0x1b7a3d4c7e50dbd 0xaa436f43f187e2 0x1ec64f186de8553 0x1b7a3dac7b50dbd) (w 0x13e436f47b992e6 0x97612e86de89f3 0x1b7a0dec21d0379 0x9bc36f47bd90ce))) (q (q (w 0x1c0638086de84df 0x1b7a336c66d0dbd 0x87456847c591b6 0x1d263a486de8f8f) (w 0x1b7a15fc2bf0dbd 0x231c36f4427884e 0x1f4e45b86de8f9b 0x1b7a3eccaa50dbd)) (q (w 0x45436f47dd935a 0x1d5e3ab86de822b 0x1b7a38dc71b0dbd 0x87410b47e591fa) (w 0x18e03186de842f 0x1b7a10ec23d0dbd 0x68401041098212 0x1b7e3bc84ce847b))))) (q (q (q (q (w 0x323f6c1b30951 0xaba3fbc28d0366 0x12a23f6c7b50fda 0xf4a403c1b30342) (w 0x1c22405c6470fda 0x25ac155481585e2 0x205e38482e30fa6 0x1492412c50f134d)) (q (w 0x1bea109c4b90426 0x180c10e82fd0202 0xb4a25cc54f0baa 0xca40688a5f11c2) (w 0x13744bd836d067e 0x101c57781a90222 0x186c34c8639089a 0xa0403d86930ba6))) (q (q (w 0x1e2c14f8299002e 0x26a4252899d103e 0x137203dc01909ea 0x261a0d4cab50eea) (w 0xc9c194899100ba 0x195434c86490352 0x6414186930c36 0x60c0cb84a509ea)) (q (w 0x1f431a405d831a 0x6a6373820a80fb 0x7ea105c4ff1245 0x1f341da41fb8f3e) (w 0x6ac2a0830b0f72 0x39437f42d384da 0x113629f838486db 0x18522e9c7c90ee5)))) (q (q (q (w 0x253231ac9df13f6 0x2a2431a46e7830a 0xb439c477392fe 0x8b43fe80d3118a) (w 0xb6c3cd82628eeb 0x293a3cdc2770a1e 0x17444ac479f875e 0x1d763ae89791082)) (q (w 0xeb23e4c28d0f1d 0xd3c381405f80be 0xeb620483c70942 0xed2089c08b0225) (w 0x15dc113839700ce 0xc2c307827105e2 0x24e43604067836a 0x19c17787090e3e))) (q (q (w 0x19b40da80290a86 0x19e15981eb0186 0x2b8450185cd0bbd 0x2b344688951077a) (w 0x202401484bb12ba 0x15d2177c7090616 0x29741ab839795ce 0x293428487b7157e)) (q (w 0xbbc0bb88910aa2 0x1c4c18582b303d6 0xef6284887285df 0x28140b389690ddd) (w 0x237c117825b026e 0x15dc1d280311022 0xef401481cb0a86 0xbbc191860f04e2)))))) (q (q (q (q (q (w 0xacc389830b00ce 0xed2033c4050b5e 0x96c2bc839500aa 0x204428888df045e) (w 0x150c0e581eb0062 0x183c19184050052 0xbb20b3c2710e26 0xbd4362826f0ede)) (q (w 0x96e307827103d6 0x24dc22789ed1559 0x154413986c1080a 0x113c49b86c084df) (w 0x101413787bf0c0e 0x202a137c5510c1e 0x1ea423f835d0862 0x167422781230a7e))) (q (q (w 0x2ac430387190f7a 0xbbe17a85510c1e 0x108c04389290709 0xa8c07e80f70d52) (w 0xcdc139803f04b6 0xbbc18d87bf0632 0x9bc17a89d705da 0x183c13881670aa2)) (q (w 0xacc0f587130186 0xf42033c067080a 0x281c1864087900e 0x10720b3c89d08a6) (w 0x1014082867f0d1e 0x96e33986930032 0x1a740b481cd0a91 0xea4025861b061a)))) (q (q (q (w 0x114c34b8237083a 0x1014082825b113a 0x93c51b41698032 0x17c417e826284b7) (w 0x16a42e585430aa6 0xd601a80e284df 0x105434e85490bdd 0x212418389410096)) (q (w 0x12e2e585a9060a 0x2022151c3d706c9 0x288c36d42ef8616 0x18c2186c24d0bd6) (w 0x4fe09f83a99446 0x1e4433a83890d91 0x108e0938a12877b 0x17c4574841515c1))) (q (q (w 0x27fa2a4c7d50b96 0xe3433a45eb91aa 0x176e2ed869a8d1f 0x1a92354c1a71585) (w 0x1b1651a83d10786 0x1b264bf89ef0eb9 0xfee19183fb1229 0xef2381c40912dd)) (q (w 0x1c661fe83bd86c2 0x1c0a38fc4450939 0x1b32381c3bf0b96 0x1dbe19182e70f0a) (w 0x250c36882e10ddd 0x5560aa86c08f7b 0x1c9e01d804d0e4d 0x174a3dfc77b10dd))))) (q (q (q (q (w 0x174e4098a5104a2 0x1b040da82f71179 0x189e2d786268f9b 0x8460ef82111119) (w 0x1f82403c0930d81 0x51c07180df006e 0x20a622386c08fc3 0x20ba41ac245040d)) (q (w 0x5ec0e187ab11b2 0x70e17a86c082f7 0x1b0217ac4a9079d 0x12944b8414f829e) (w 0x2bb438948418946 0x201409286da9097 0x2bda433ca510652 0xc1c47c486f8fb6))) (q (q (w 0x21ce05680e090e3 0xcb44ad8abd11f1 0x23b2433c8670602 0x178c006488586c2) (w 0x76c28684e88bc7 0x76e2a985970b42 0x221e00c85b50dd9 0x6e2d0801b10bd)) (q (w 0x151c2c1877d0be9 0x21b209ec13d140e 0x41c014813d0bda 0x41e3b78af68053) (w 0x4f64b489af0531 0x278453185c306c9 0x43404f81948beb 0xd8427b850101b2)))) (q (q (q (w 0x436234877681b3 0x8023bbc5530ae5 0x9aa42fc0931052 0x11141e7426b895a) (w 0x9a40b78220911b 0x110c360416f8c7a 0x223e2e589008c7b 0x12a043c23d010d)) (q (w 0x12e0b885310a56 0x8f64ae8ae10fa9 0x246a448c73d1011 0x297244dc40f05c6) (w 0x98a1cbcabf072e 0x1e8c1768591021a 0x22de21580889143 0x171443480bd016e))) (q (q (w 0x103c20483651142 0x159c02984690936 0xf0421f87a50766 0x154c2a6824b14ee) (w 0x1edc1ad82b5095e 0xefc45b42b58c26 0x14e438d44698172 0x1e9645f86c08a73)) (q (w 0x184c45a8a8d09bd 0xecc2bd44df85aa 0x254a450c8590662 0x3f4360487b90f6) (w 0xf042078a4481fb 0xf3c48b87ec916b 0x1fb62d187ec916f 0x882039c0730ae1)))))))))) (q (q (q (q (q (q (w 0x1cb2110c2f104d2 0x184c56d41bf837e 0x280c02b81f88ae3 0x208e2ce882280af) (w 0x19d2235c46b0e25 0x177c29684bd0ff6 0x130225ec9a90bc2 0x179433a838d0a02)) (q (w 0x12f42c185cf0c86 0x25fc0778299121a 0x12f600c89a9133a 0x1d5c2bb83af0709) (w 0x1742de85510972 0x26a44ce85e70c1a 0x161c2ef852704fe 0x2ba42f588ae80bb))) (q (q (w 0x105402e8713060a 0xa5c54481990826 0x26744bf818d032e 0x177c3e882811352) (w 0x364002405d8b0e 0x16c196805901a2 0x2a244a2869911aa 0xc1414f809512fe)) (q (w 0x23844a240058032 0x2ba42f78307000a 0xa7c04a85df060a 0x8744b440058032) (w 0x15dc1d789ed070a 0x18342de85510eae 0x1054002871300f6 0xa7c04986750826)))) (q (q (q (w 0x177c293852d00ba 0x162c140827f0fa2 0x164d4899d0b0e 0x1414d84bd100d) (w 0x284a002c773080e 0xd3c4e4405b8752 0x58c40480d5124e 0x19ac4a5861d02ee)) (q (w 0x176185808d012a 0x1b4203dc3f10da1 0xd841b840d58eaa 0x29a402940d98daa) (w 0xbac0ec81d50b3e 0x6ac35e8207099e 0xe406a80d90a1e 0xc2c03d834f06b6))) (q (q (w 0x154470825500c2 0x1b0408580c700b6 0xcb411682490126 0xc8c14a885f0d6a) (w 0x211a03dc3290186 0xc1c08787130d72 0x1ec068805900b6 0xd941968329045a)) (q (w 0x64061885f0d6a 0x8cc442870a80f7 0x4d400c84fb027e 0x217c35a80c5024e) (w 0xc9a063c0930186 0x31e09380c7061a 0x211c389804b0fa9 0x4d442f8365018e))))) (q (q (q (q (w 0x22bc0b8404b80f6 0x211c0bb87131296 0xdf429940c785de 0x177c1c8843d01ab) (w 0x161c3e886850d2a 0x36600282991296 0xe3a06ac37b01a9 0x10f42f0417189f6)) (q (w 0x1a1406a81710c2a 0x13ec1bc41718d2a 0x179430a838d0712 0x1ad400281710bbe) (w 0xe2402e41718186 0x17942e785cd0cea 0x24c36084470bbe 0x30c42f86b50cbe))) (q (q (w 0x197c1c5805c8333 0x173407488ac80bb 0x18740b181651522 0x3a42e786e281d3) (w 0x18740b2819900ba 0x31c06c829702e2 0x4d406580c50096 0x111c35a836500f6)) (q (w 0x25400c80c310be 0x12e04986c1011a 0x116202ec60d0e25 0x22bc194407b88f6) (w 0xc14470865f11aa 0x2014093813e818f 0x16a42f083290a92 0x4b421e40cb8b96)))) (q (q (q (w 0x1a0c348832d01aa 0x22bc316805b1446 0x17841c880cb060e 0x1782065c5cb0bbe) (w 0x3562e585a90a92 0x187a06cc18503f5 0x1d8411240e984a2 0xaf4115864c827f)) (q (w 0x12c42a684e882cb 0xe0c4ab41718a12 0x298403782cc8333 0x1cfa037c2d50512) (w 0x21ea0eac097011e 0x1ce20fdc9fb12ba 0x31c18280d5060e 0x2ec23683ec81ab))) (q (q (w 0x14387421d8b8e 0xa5e2338712800b 0xa7c10f87750651 0x12c14d85870bbe) (w 0x108a182c407000a 0x87c4c88305026a 0x224427d85df0b16 0xa6c2c3829f02ee)) (q (w 0xc1600c80050096 0x49c3be80cb0fd5 0xc141968327026a 0x162c0bb889109f6) (w 0xa6c14f87410b0e 0x6400284bb0096 0x13742e68af88097 0x297c0f9833f07b2)))))) (q (q (q (w 0x12ec02d80d50602 0xbbc4658751045a 0x2543ae800502ee 0x101c4bf895d0022) (w 0xf6202dc04b0032 0x2b842f685df0b9a 0x185c241816309ba 0x16c12b80610e4a)) (q (w 0xbbc46587510976 0x2543ae800502ee 0x25fc09c895d0022 0x16e0258019080e) (w 0x12b4255861d12b1 0x5dc177805b0b06 0x4404a875d000a 0x12c203897f12ba))) (q (w 0x744063833a80b7 0x162c40f822d09ba 0x26542c385df15c2 0x1d743a888cb1296) (w 0x192400284bb12ba 0x16c14c82810c36 0x12c09c8011012a 0x31e00c840712fe)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69825498636343),(2,125348688076825),(7,29139474128901),(8,3579064702804546494484),(11,4630945797),(12,974901),(13,1044961019644944517),(16,108312969625746),(18,3246811622151735681029),(20,11601985131855335637184769679861059513225297756184),(25,4827797863493787298636242756108390),(26,7969822195093433688197),(30,106115154387097),(31,86321394720812),(32,86321126219820),(33,112710479093804),(35,918820095353978925),(37,52780920643609),(43,20937592543553152504557237182979645470),(45,468410098931507225),(46,17248010336),(47,1513262256791060513),(49,70124486732194070666453036),(51,58335319812791835864408089),(55,77380329122719726585700533),(56,9445732885817342435424),(57,9445804952208547610721),(58,62870636635070971071570060),(61,3911137636723416375324),(62,1801489334743490581),(63,35666558697446785790926867),(65,14631002263),(67,972877036388499500),(72,16846094541),(80,60480052191273),(81,19608263128289557298964184887587971088),(84,215418191262929458797800980484),(87,9076770979995400216723),(94,8707894635969509474406),(99,468430990457872409),(107,31435871735624143372337174),(108,31435650271093774254186537),(112,7969822194543208087684),(114,100616656592982),(116,257520544789345293383466450968),(117,941360630995812422),(126,990895282853085212),(128,35738289102901),(130,38387896309796549945917471),(131,58337681351871520808796200),(132,1112518865701904428),(134,75565981279710535555997792),(136,60480052568134),(137,3247018786085058797576),(138,71333670860272776332451884),(139,75566055071195379098968215),(140,470472832268456844783858786454),(142,7047484990858535887001),(148,572010482681241625),(151,436897547735506969),(152,35736879603729),(157,463926293466456109),(158,819747494782476333),(159,584362711161498060632718368812),(161,88521357631584),(162,7969961819876625735833),(163,95668317397088),(164,106113677910112),(165,70126146961678702662951015),(167,88520954478620),(169,88521223315552),(170,106113677393948),(171,9076770962402073321622),(172,88520954880096),(173,106113677860960),(174,106113677795424),(178,7950996747799575637569955248349217),(179,2576168112700238533472990693408784),(180,11602029736067659326799610603258907861601730314244),(181,783718705347731559),(183,4746561748935847040430528307200044),(184,1108014716318695526),(185,1126035160867070115),(188,8449581669393976696985),(189,3837170494450901999641),(190,8052366703741283899272020667547652),(192,3800484178484284203040),(195,9445732883614561083488),(197,247727119315181573),(199,3837377653436489867269),(201,486445391383273517),(202,3837319122583380213777),(204,127558718603469),(205,7121271975399778410649),(206,9445723876415306342496),(208,99516876611628),(209,125905155678252),(211,99517145063468),(212,574459795531526292528778248295),(213,125905424130092),(217,99516876365868),(218,125906229436460),(219,125905155432492),(221,6641584561993418833965),(222,1026913085091373101),(223,37886811418587202190821777406763761708),(225,106115556016156),(234,32039854976023651869237269),(235,92919941062758),(237,98418036121702),(238,100616656707686),(240,100616522457190),(241,100617059360870),(242,819752450236145826),(243,783718705347706983),(244,819750800901554279),(246,292768064330965033),(247,30829305676288553679716361),(253,262473817284407002180029235216),(254,869295893421031520),(255,554003234286264358),(256,14765711456),(260,891813341801660456),(261,4353927053985891147817),(263,6778749005),(264,69217755483005449894387756),(265,9224444023324233981996),(266,95668988559405),(267,74357498213457430378758189),(268,128654538793005),(269,1108003719121911904),(270,7969961829223414095968),(272,58337349283465396929789996),(273,8707709976289287110700),(274,8707655929794820931628),(275,8707709976288884260908),(285,12819243169),(286,4685972949262955946028),(287,866596112242148767599620784158),(288,74355690216362675144237088),(289,972877037261103257),(293,106114550341728),(301,3837386673830488252424),(302,55617339971801877559967788),(303,106114751643692),(304,11879563308),(305,7121298997547969658976),(306,1108014713231712358),(308,106114751733804),(309,4353900032386247467043),(310,11879653420),(311,72240438993945642058694752),(312,12953460780),(313,1153052360249057324),(316,314473646569893875051563532364),(331,122610244370528),(337,1630295),(340,846777347407683628),(346,4848080273097438946541091955720288),(347,35667149065308140458106903),(348,98966247776308),(349,34088551759894),(351,869295345543512104),(353,92370050875529),(354,14647120164125271072791),(355,869295893421146208),(356,20937734520420077605894426706768920601),(359,4989995228812229313033366214991942),(360,4685941425712683933737),(361,77379886576523782224879660),(375,125905088069676),(376,106115557138476),(377,869294244153262124),(378,120960775897220),(379,103915996815404),(380,105565801119789),(381,103915929698349),(388,21103969149531002270681780361269288976),(389,15906676780),(405,3579082729848245305361),(412,77682560577619534917451926),(435,1630311),(436,14362927207),(437,977364688466264088),(438,963863239258193974),(441,12027745566500336467976),(447,222658218901580),(457,1153052361323290800),(458,1153052362061488304),(459,4827797863492864889367266189418593),(460,125358822801540),(461,5963320608758734235036160794886178),(462,15302434957),(463,15906521293),(464,19608222563471558257211526388998356996),(467,633895426002997624247709122656),(469,436899747295928337),(470,633891798967014090169494732808),(471,14027432032),(472,15089562766279528562692),(473,14026940512),(474,114912656490593),(476,3911160153072286081028),(477,7305734904285539663896),(478,2393586807955097382300294400630812),(482,828762947690086502),(483,120960709066848),(485,8154348190872022229128),(493,833265441161150488),(497,571992890361061405),(499,69825498456095),(500,1004417622379003936),(501,61026586763311),(503,609131789255712101706524459154),(504,125907236102188),(507,4685936913316762279977),(508,436879403981840409),(509,1031430429688012828),(513,53327991848977),(516,14564384864),(518,119311441272928),(519,14563876960),(520,119311374155873),(523,7969822194543207940119),(524,1108007568553853024),(525,8449437548707067396198),(526,7951019038278024659525579240570910),(528,3557007379),(530,1108009768114151602),(531,77378373745326616365760556),(533,1108009767845380251),(543,14832853088),(544,121510732996704),(546,14832738400),(548,121509793472608),(550,130307833151532),(552,4353868500592994476102),(559,21103969179243074555277377280701726750),(560,9224403479381037998243),(562,122610245099616),(564,74357276821027539138265235),(565,122609975935072),(566,122609976205408),(567,140202699120736),(569,1004422578033639521),(570,1144036915529629793),(572,141304291393633),(574,572024228724326431),(578,122610379268192),(579,141302211256416),(580,122610378874976),(581,122610110832736),(582,122610110439520),(583,122609573568608),(584,141302076940384),(585,141302076547168),(586,119311038685280),(587,1153043564894724192),(588,8191345279406278180960),(589,9445732885817342558304),(590,9445732885816805687392),(591,9445732883617782431840),(592,9445723876418527690848),(595,8781713156154108223584),(596,14161297540),(599,15369789542),(602,15772442726),(603,15235047526),(609,486445941139087396),(619,11275149415),(620,238713322386726937),(623,869298094457921632),(625,119687567288489461315674144),(626,131407277252710),(627,9076870068534930620518),(628,9076870068534930358374),(629,1071984267951915110),(630,9076843043636752203878),(631,34088551882774),(632,9076870065234516426854),(635,56631627538470),(636,8670771446647633502252),(642,3800484178484351279129),(644,15638241382),(645,128108473950310),(646,15637749862),(648,128108406833255),(650,9445732885816604360800),(651,531484686594924631),(652,1807979099599990407184),(653,972892975481552997),(656,6174449684),(657,7010591510958192271462),(667,15906725932),(668,1058471821681139756),(670,69825498456109),(671,15906480172),(672,1044961021389996076),(678,16040943718),(680,17114718310),(681,16040452198),(683,140203773485158),(685,55529901039657),(686,1144045712696524903),(690,1044961022799724708),(692,22542538801177),(693,200663959322640),(694,33249297426088779860983830),(696,869299194304798816),(702,27203635085147181099941906),(703,15301255197),(713,1112518866104737967),(723,69826908110910),(729,531454995149791251),(732,31132127499067310207008772),(733,3247018808627530489881),(734,17114783846),(737,16577650790),(738,16577388646),(744,4538389963632011264004),(745,436884901674197033),(749,490947891230908469),(753,8449415020263100268666),(756,7932928714642730197138),(762,1071984266005733478),(763,468422744456331281),(764,4501473953088140525593),(765,589330793883374830065118019654),(771,1153061708313116862),(772,6510190637),(773,240188176235921611682650202128),(776,141304358510688),(777,17248559200),(779,30224768984008544149979140),(780,213862125879372),(781,216056316706820),(782,218255339962372),(784,220459195646028),(785,224852409729028),(786,224853215133712),(787,311992930234457660347581276176),(789,3252489),(791,553999384854388791),(792,217706389553168),(793,257520848017082000808675057681),(794,26575937633),(795,2109583545926993434172950629785616),(796,1254504710997364850692),(797,3252501),(798,14832853020),(800,3252503),(802,74356059205296692592320662),(803,14765555891),(805,3252519),(806,1765464384605634593),(807,3350823),(808,4353931536691911606319),(809,3578961114515022086169),(811,468422744456044561),(812,262470491963567748312358780944),(816,3350847),(817,6936804533563103215656),(818,3252549),(821,3252551),(822,125906228920364),(823,4021867644610805334060),(824,4095654622005155168302),(825,217710416576588),(826,3911142140323983622172),(827,8560118012049812946988),(828,224307486343244),(831,216061149134924),(832,486418999882915869),(835,3837138964855463813125),(839,3911142140323983564828),(841,218256615301124),(843,572022031244861531),(845,67076988084277),(847,99517815996548),(848,9224480051571094864050),(849,999917878962176150),(850,125906229436562),(852,100617462030380),(856,490949539894239302),(858,14362542169),(859,122602459422802),(861,31435871735624144043450385),(862,1031425481080111148),(863,75566940555442764048277682),(865,71637267518371769517252786),(866,8449581671043579699381),(867,574464024742419781414476505113),(868,436898645435326489),(869,1062975417483559014),(875,55617339782617703566213207),(876,124806919266468),(877,29016618026729151119212568),(878,653663776060933011838156865540),(879,8560320698775344807980),(880,7010587006259187490918),(882,35666890743346461774700575),(883,238715522013962265),(884,8449478081654275063852),(885,1837535724955205722),(891,531454995149824019),(892,119857371897989),(896,9445804952204318916652),(897,14429446240),(898,4353827965996116385811),(899,120959433637985),(902,463922444571959378),(904,572010482547138585),(907,106114550341785),(908,292185889642956223425328898076),(909,1062975421308510252),(910,572022030640521266),(911,9445732879219534594144),(912,887266307102785553),(913,32040371597466401406992388),(914,436900846807425041),(915,7785345746606723506308),(916,968375087236792473),(917,56631627194409),(918,56826007559518022962085932),(919,5192886188118014228760866107220065),(920,117657945514073),(921,14462819345579271987209),(922,125907840032812),(923,55617081744409742328004710),(924,1807988108998335512592),(925,824247802519543940),(926,1941626),(927,3911115109376611991556),(928,3691421716),(929,77379960349964539169898641),(930,468429893160771625),(931,486445391383207977),(932,9445602264933125660716),(933,53330676531229),(934,31435797993665150828380184),(935,77379960349964539975245969),(936,53330676531225),(937,55528894382121),(938,125905423613996),(940,463904850171019305),(941,31435797790996570526941208),(942,3579073703406194540548),(943,8671001142324062609452),(944,100067035111527),(945,125358822801573),(946,29140413947945),(947,436900846807285789),(948,70125409069397757016703121),(949,1810540),(950,1941725),(951,869296443176157224),(952,14765719699),(955,9445795942806511280230),(956,130307497607212),(957,103366442524819),(958,4353900032388126728239),(959,100064081485887),(960,14497235013),(961,3911115109377417396240),(962,833265447134036008),(963,32040076422541273759055902),(964,97866870866067),(965,56631627382820),(966,833258850064269364),(967,1031427680909017132),(968,4353850486194484994118),(969,15235481796),(970,14765744344),(971,106115020169260),(972,106114751733918),(973,69218124471934517995831392),(974,869295345141883030),(975,9445777926760680521824),(976,129208186880102),(977,609136625364764877852272533606),(978,106115154485276),(979,34088551882790),(980,846776247694434348),(981,30240126828564),(982,77378373745326616365891728),(983,75566940541912720491044996),(984,58035376137028565107671084),(985,572022031244599351),(986,103366241050668),(987,1062977070777794662),(988,9445764404414980104236),(989,125906699329699),(990,869296439686397981),(991,125906699354293),(992,15235514584),(993,6778748973),(994,1062975417483051052),(995,810740302977589293),(996,1031427680908763180),(997,125906363785385),(998,69218087537905726451449884),(999,1062977070777671843),(1000,753715),(1001,7121289988697903636524),(1002,1040492),(1003,999917878962077875),(1004,106115154485292),(1005,12953460894),(1006,55012803315553413962596396),(1007,571992890495311913),(1008,65288783485263501212196960),(1009,1108014716520284262),(1010,9445804952206936621100),(1011,1044961022799323269),(1012,14765744197),(1013,4648863263041232551952),(1014,116011094679596),(1015,463926290647687204),(1016,884835),(1017,59380608049188),(1018,486445941273698372),(1019,815249949919035436),(1020,1071965574308085862),(1022,396339309344661524),(1023,436878303664775193),(1024,9076626847213795401767),(1025,7932955736791659724953),(1026,35738288889881),(1028,129757741351014),(1029,990899682778980396),(1030,69218124444912921037054054),(1031,53330676416541),(1032,463897152650002457),(1033,35737148137504),(1034,103915996053548),(1035,846776246016147500),(1036,999917328065290387),(1037,391847256133091353),(1038,16624427273292065200537604),(1039,3691421732),(1040,43985163067417),(1041,1130507972424163494),(1042,129207985578148),(1043,972885284001063076),(1044,14831845404),(1045,3837359664878651252753),(1046,135804451750084),(1047,30240126844950),(1048,1941596),(1049,29140413816857),(1050,72241877803954047448023176),(1051,8188076061),(1052,1031424932129742981),(1053,1031425481885761682),(1054,14362771575),(1055,3247018800378709966856),(1056,891813342875525219),(1057,69826907979838),(1058,9445602264933326987424),(1060,1040476),(1061,9445858986051112845408),(1062,6174449700),(1063,14831493156),(1064,30240126902313),(1065,12214247460),(1066,1071984266945257574),(1067,860244157367992361),(1068,106115691372688),(1069,40878466845031459660372780120577851494),(1070,1810559),(1072,9076798002144061104275),(1073,11073413173),(1074,55529028624425),(1075,3542067626367602917405),(1076,12282388612),(1077,16577659002),(1078,463904850171043881),(1079,7121298997546761527392),(1080,38386715529007054052532269),(1081,65288783485260201603522692),(1082,38387305910397901178519568),(1083,5192774760216220732791710104682648),(1084,9224480046622017118371),(1086,1810554),(1087,64986884076261718724296848),(1088,106115020169379),(1089,1004372544080232510),(1091,100067638763639),(1092,8523710556),(1093,29319771881897334705340461),(1094,118761350340704),(1095,69826371133527),(1096,125905088233574),(1097,7895602810553614147592),(1098,1112518865702125732),(1099,4353823444802960932889),(1100,32040113293503725050454061),(1101,8449478080003866566752),(1102,572022030372397118),(1103,16846127320),(1104,633896635297630513815019249760),(1105,32040076422541273759055895),(1106,35738289020969),(1107,1031442526261944453),(1108,38387305919409498479771664),(1109,314473646274745961624665251856),(1112,29140078370836),(1113,4989943235028163053393220659781640),(1114,14698094688),(1115,990910677895258156),(1117,3837233542096906035205),(1118,7084396500551491420312),(1121,468400752277372933),(1124,1765480877145907216),(1125,53330676416537),(1126,8818295833249102749794),(1127,468400752277348360),(1128,35737819144217),(1129,3837377657284981891077),(1131,99517816127620),(1134,3837319122586266050585),(1136,35736879570961),(1138,69823350825001),(1139,436884901003075609),(1140,55529028624429),(1143,4095654622005155168305),(1145,15906676954),(1151,31131869222130082455560217),(1154,31435871632023757810442248),(1155,106115557138460),(1156,3911101602428839280644),(1157,8412688190591131132041),(1158,454892702778204165),(1159,1062977069368344687),(1160,53330676473887),(1162,1031430430157873321),(1163,14765719731),(1164,1031433178601300070),(1165,1031443074273157284),(1166,125905155538988),(1168,77378373745326615426236561),(1173,468427692258304017),(1176,869298094457823328),(1177,69823350890549),(1180,53330676260889),(1182,14765670469),(1183,314468809833462620075262853136),(1184,38387305887873854989656080),(1185,6778429469),(1187,4990002658265853808806547877462162),(1188,7181475932),(1189,218256615178265),(1191,59380608049220),(1192,53330676359185),(1193,32040113293503725050454064),(1194,32071438946931713826949519468323864663),(1195,1053969871523299533),(1197,745501),(1198,794715),(1199,1031449121452834983),(1200,28110772063615235758661640),(1202,1053968221651796179),(1203,3247018800379179769864),(1204,12214247475),(1205,12148170884),(1206,463918594066292761),(1210,8227779338261244862486),(1212,876589),(1214,968374536876777616),(1215,3556974611),(1216,7248552027),(1218,8560158544446459527332),(1220,1787984580960362514),(1221,468429891147571236),(1222,125908847100037),(1223,55531981414441),(1226,119687235224578136406892576),(1227,65289890294415920385376392),(1228,7248191524),(1229,55528894341161),(1230,6778429485),(1232,50581091885081),(1233,53329870954521),(1234,118210789040281),(1235,129208187396260),(1236,876645),(1237,454892702174224403),(1240,869298094323474579),(1241,8523620381),(1242,70124486700667224745771140),(1243,1026919682362613907),(1244,38387305937407403442380829),(1246,16577691864),(1247,302093036734698111710867800108),(1249,56631157776466),(1250,70126146975193350909665413),(1251,572024229798092847),(1253,224307687669805),(1255,572009935274352668),(1256,101167217803411),(1258,116010826244265),(1261,3911164656671443402770),(1262,3837359664878516838408),(1266,1112518865903722660),(1267,468429893160837125),(1272,4685936917165052977193),(1273,463901001746030614),(1274,1787958191875989522),(1275,4685927911613991731216),(1277,6778789965),(1278,257522056869060610790890029060),(1281,4649079464410648657936),(1285,1941631),(1286,125908846796933),(1290,30240126902307),(1291,974956),(1293,391847256133115929),(1294,69825498636350),(1296,103366241099939),(1299,999917878962077879),(1301,463904850170945558),(1303,217710416633932),(1306,106115154485412),(1308,103366375415961),(1309,30240126771225),(1310,100617461989529),(1311,15705202892),(1316,272378244514519284621179805721),(1320,35737819275309),(1322,1062975420973605028),(1323,3984965149814424313933),(1324,14497120349),(1326,819750800968704165),(1327,396351403905458184),(1328,9076667383459068944550),(1330,56631426211878),(1331,8449437547608025669768),(1333,125908578615429),(1334,15301574701),(1335,57181383008297),(1336,6778363945),(1337,529896674200315201553494581381),(1338,14765711513),(1339,128658230165701),(1341,68916741675359486812274841),(1342,1031423831812808851),(1343,20273120522527922085387385567208423458),(1344,77378373745326615895941265),(1345,1062975418490331269),(1346,3557105699),(1349,57181383196717),(1351,99516138307731),(1352,269902968419188923580549472274),(1355,3579064697305511960596),(1356,9445795941159391469737),(1357,7969961819877565268121),(1358,59377185038377),(1359,7248551965),(1360,1126024166086426726),(1363,35738288906269),(1365,1126015367845797990),(1367,106114751668377),(1369,125909316288644),(1370,1648386740300103743),(1371,75869171848201439781527702),(1372,14429659229),(1373,968373437633732761),(1376,69825834000439),(1377,100617462030500),(1379,55528894308381),(1381,53332220157984),(1385,9445723876418326364256),(1386,128657693180000),(1387,15705284704),(1390,9224389965831564861542),(1391,4685927894021470134297),(1392,4095668131704727093292),(1394,65591937322412338755010656),(1397,6789226047682825166935),(1399,531485236082262103),(1400,1058473471150301353),(1403,7121298997547969486944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471332,get4 s2471332 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471332 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22423483e50f45 0x32e20880e70b86 0x12a400682f5070a 0x12bc0db81a312ae) (w 0x31c3aa82ef0a12 0x138c13e84310a26 0x16c4a58299132a 0x1b0446587510186)) (q (w 0x4404a875d1346 0x101c4bf813912ba 0x29da02dc0050096 0x10c428982f50196) (w 0x12a44ca84e304fa 0x68c010894b0532 0x12bc3db8177036e 0x1d44061875505de))) (q (q (w 0xc2c4d186c11196 0x257400880950eba 0x12c203897f0272 0x31e02d84f3000a) (w 0xc44068888f0155 0x12402c8ae10c7e 0xa0412c85df0c36 0x195432e89950b0e)) (q (w 0x12ec4a5881f0532 0x232c3a8822d000a 0x257400880950eba 0x12c203897f0272) (w 0x12602d80c709fa 0x1044217847108f1 0x110c3ca80e705a6 0x16642cf800d09ae)))) (q (q (q (w 0x133c0b0835b14ee 0x5dc30b84d5134e 0x13cc06384fd0092 0x30c191830b00b6) (w 0x268c36080050976 0x257400880950eba 0x16025840712fe 0x464d4891103f5)) (q (w 0x2412024c7790e35 0xa8c48c404b805e 0x24456a405b81ca 0xa243704091913e) (w 0x31e17887d2812b 0x66a065c5c504c9 0xc2c08440d585ba 0x58e25885388213))) (q (q (w 0x20320cdc26d0f71 0x8ec08a41b785b6 0x7462878af0822b 0x84201ac2e50069) (w 0x69c11041f38346 0x84620387fc83f7 0x52a110c581056d 0x68c36f414b8a1e)) (q (w 0x96616f87e08477 0x29ca105c5b70415 0x101454b4265807a 0xade2db8aee8547) (w 0x106a169c5ad0a2d 0xf43cd430580b6 0xc3630983a6860f 0x21ca19ac3351141))))) (q (q (q (q (w 0x1654167433b800e 0xcfe2d485ee859f 0x1b5a1b8c29108d1 0x14074437b87fa) (w 0xdf6283863681d3 0x1c721c4c28f10b5 0x16dc164438d8b52 0xe3e082841c8593)) (q (w 0x1c4a1d3c5c10e25 0x175438943a98b7e 0xf962eb871287b3 0x1c4a20dc5bd0e25) (w 0x17fc389441d8c1e 0x10f62a887128847 0x1c4a221c54f0e25 0x17f438944478aaa))) (q (q (w 0xc5e18b871288b3 0x1c4a233c4710e25 0xc74389431f863e 0xc6618c8712863b) (w 0x1c4a18dc31b0e25 0x155c38944698ab2 0x12b6308871288e3 0x1c4a237c46f0e25)) (q (w 0x180c38944b98c0e 0x145e3028712897b 0x11da29cc6010e25 0x179c2ae44778bce) (w 0x11d62f384748a93 0xc822a7c5e70bb1 0x179c23c43218bce 0x39e07386c088f3)))) (q (q (q (w 0x1b02079c0f30d81 0x10c360444b8896 0x5360a686c08087 0x1b020a8c1510d81) (w 0x3d436040418082 0xfe01f86c081eb 0x1b020a0c1410d81 0x112436044418882)) (q (w 0x54e0a986c08893 0x1b020a1c1430d81 0x3ec36042f785ee 0x3e607c86c081f7) (w 0x11207bc0f70d81 0x3bc023404581de 0xbee07782fa808f 0xbe20afc0ef02bd))) (q (q (w 0x144421e40ef81de 0x1446223805285f3 0x150c21e84a5056d 0x15dc17c857a8aa3) (w 0x14dc3f242f98916 0x54c220849c8917 0x13c423583648aab 0x12d625a84710a72)) (q (w 0x20fa2abc5430971 0x20a41ea455987fe 0x160631e87948abb 0x167e1b083ff06e9) (w 0x16b62078829079d 0x1a8a2dbc03f01f9 0x16f61df840908d6 0x148e16d82770a45)))))) (q (q (q (q (q (w 0x16fe173814d0699 0x1dda25bc4b710f1 0x47c08b45c184ce 0xf941ec8384822f) (w 0x1341908570823f 0xc5c28b404d809e 0x15242bc4321874e 0x216418983310766)) (q (w 0x15c62578adc8663 0x127c20f8a9b08ed 0xc5c42c83150766 0x14e22eac61302b6) (w 0x111c25c45d7874e 0xd2c13184890bb3 0x8122f3c613062e 0x175a0eec50d03ba))) (q (q (w 0x212c1c245d780ba 0x3022f5c05d023e 0x30607180dd081a 0x37618d831900a5) (w 0x17f64ea8763104d 0x17fe0aa89070699 0x372300c40f1235 0x91c2a481a9006e)) (q (w 0x6a605086ac806f 0x91e20485c307dd 0x92a1f7c2e315ed 0x176630984890bb2) (w 0x180e23583a90831 0x181623583a90a71 0x176612583190bb1 0x181e1d3831d0979)))) (q (q (q (w 0x15d2306c12d1051 0x12463b685730922 0x15d616e80d510dd 0x15dc20f84770845) (w 0x3f220fc76d093e 0x20a445b4477873a 0x11dc2ae460f85ee 0x263c1f1874c8c23)) (q (w 0xd2a1f1c005031a 0x12f230ac317095a 0xd2a30bc43d083a 0x1bba30fc27b083a) (w 0x259c231462d800a 0x1e0c344872500b2 0x18de4d489fb0cfe 0x1c3c2978501129d))) (q (q (w 0x34323834f141a 0x190e316828b051a 0x48c09682f701f9 0x149c3fa81da8c93) (w 0x9b414582270e5a 0x1642cf870a83b7 0xbfc39c850d0812 0xca446886771272)) (q (w 0x76c15082f7065a 0x192400e8021069e 0x191c28086fb073a 0xf3c1448a0d0e1e) (w 0xa2c146800d0b46 0x1c2a00ec62d0da2 0x2941af8939048e 0x22f4068837505ee))))) (q (q (q (q (w 0x740f580310a0a 0xa2438786fb0a02 0xd3c2d183cf07ea 0xe7432186490042) (w 0xa340068a0d0c8e 0x18b414583230186 0x1d444028828803b 0x4e43064059803a)) (q (w 0x17422184bc83b7 0x18dc21f8445070a 0x173c37d88d10e1e 0x1dfc196822d0bc2) (w 0x16742cb805905fa 0x18b420384310512 0x10fa02cc01d03b6 0x164024863d1272))) (q (q (w 0xa34006801d0b42 0x72024c62d0516 0x16841ad84d30eda 0xa2c146800d0372) (w 0x10c40248a6d0c5a 0x11ac28b401d803a 0x16623787988093 0xd840e2826b03ed)) (q (w 0x1ce2055c0ab0c3a 0x76e200832d0e4a 0x106c06e811f0c2d 0x1c6c3d7891c83ef) (w 0x1afa123c4b10346 0xa861e4835b10d2 0xf2618b83a70979 0x18360ad8613093d)))) (q (q (q (w 0x18942968a570dd5 0x189622e845b10ea 0x276c391807f0b1d 0x13dc2fb81c506a6) (w 0x151c22d862506c2 0x16ac2d385f30a8a 0xff437a84a509fa 0x21d41d286ba80ff)) (q (w 0x1f542188391093a 0x13f40ad86131092 0xd844df4637889e 0x13f445285f308b6) (w 0x151c31b86f10b56 0x28742d385f30a8a 0xff403f84bb0b56 0x22ec04f80aa80ff))) (q (q (w 0x19cc03081950c7e 0x167c1c388750cfe 0x116c1b088210062 0x169c2f985450a8e) (w 0x13f42d5847d07ee 0x1fe03f86ab07fa 0x17ea04fca0b094d 0x1b6c1f8826d0616)) (q (w 0x30c287809f0de2 0x184c42e849a813f 0x103c19486f102b6 0x1bd425286250cae) (w 0x151c227845d013e 0x169c2f985430a8a 0x16ac27d8361143a 0x1fe03f86cd07fa))))))) (q (q (q (q (q (q (w 0x1bb435580a507c1 0x1284075882c813f 0xd8404f815b081e 0x113c25e83c90836) (w 0x11ac37983fd107a 0xe7c2bb40eb8972 0x166c1ec8385075e 0x11bc3ed829701d6)) (q (w 0x14dc22640eb8972 0x1e0c03088ba88fb 0x20842cf83870772 0x1bb418386cd0062) (w 0x1bd4255823305fa 0x136c27085a7014a 0x117422d856d0222 0x16a427d8361067e))) (q (q (w 0x146419341118b96 0x245a0f6c1ed0f4e 0x6b4158803501ea 0xc74165403585ca) (w 0x6b60ae892081eb 0x1eb222ec15100a5 0x109c0a0815104be 0xc5c1d3806e884f)) (q (w 0x129e4d9890680df 0x14661d7824b0e3d 0x7da2a3c44f0aad 0x10f42bc83950766) (w 0x17ce2d788968aaf 0x10e225804301f9 0x11de41484771015 0x17ee2a180a10879)))) (q (q (q (w 0x18de1a4848f0aed 0xdd4113817706f9 0x10141a7839d13ba 0x21f4405437d8062) (w 0x149c1be85cb05e2 0x4a400082f10faa 0x1db42bb437d84e2 0x11bc437463f893a)) (q (w 0x1272321c41d0972 0xc6c3ed46478846 0x241c0a68347069a 0x37a324c41d05c6) (w 0x1282059c40d0166 0x275453d441f883e 0xb0e03582c28cab 0xc8232ec7db1501))) (q (q (w 0x150c1e4465f852e 0x20a420786108d07 0x1a162db88588c23 0x1a2613482db0685) (w 0x1a461a3831b04bd 0x8f42f04695869a 0x155a11ec5cb111e 0x9dc2868557895a)) (q (w 0x22c4078884c8d47 0x2bda078c251065a 0x11ac05f46b985ba 0xb2c41182910642) (w 0x52412581d90f3a 0x12b416d803d074e 0xe540fb40bf862e 0x181e22186068293))))) (q (q (q (q (w 0x11bc14b86f901f1 0x2b4c24d839d06ba 0x1574414814f00ba 0xf6425a40f9881e) (w 0x143ad44b58836 0x1f9235dc503031a 0x54c3fb86c30a22 0x1ed445e84950286)) (q (w 0xbdc45b84770fda 0x1bba0a1c05d1052 0x1c240a1870f0d76 0x1b443878a7101f2) (w 0x11bc242848a8287 0x11343f241538886 0x98423e82f8892b 0x1252288c46f052e))) (q (q (w 0x12e41f283d9063e 0x9cc1c244958bae 0x110c30246c18916 0x1c40af46c387b2) (w 0xf9421f81170936 0x102424b86c3070a 0x1c623585bd077e 0x106a08bc0ef1471)) (q (w 0xbfc25e8a030142 0xcb4193812505fa 0xc0419444978262 0x2b1c3764301824a) (w 0x1b6e4a186ee8daf 0x1b860a186df8e1e 0x45c51e80ad010d 0x146a08bc3a702ae)))) (q (q (q (w 0x125c3c1859b0a5a 0xcb4193812505fe 0x140c4d4895b0262 0x83e21d820e824b) (w 0x83c180c3010f05 0x26a42fd8125049e 0x45c37d813112b6 0x1c3c370805d081e)) (q (w 0x125208bc7090286 0x14c1d986c1052e 0x1bea092c31d063e 0x4b4196824f0602) (w 0x4c44ad89a90d5e 0x9cc0af431d841e 0x11bc288844515a6 0x50c25e84b9023e))) (q (q (w 0x7c452f415f822e 0x129426e84070f06 0x26a40af8543087a 0x83c19482fd12b6) (w 0xcb412b824f074e 0x140c18e86af025a 0x1c2408b870f0286 0x10f4092815e83e3)) (q (w 0xc741d381f10b56 0x1c3c0a18709022e 0x174387850314de 0x4964ad81d4822f) (w 0xac208bc1170da1 0x25d43fc41438f0a 0x29417e81c10972 0x6413f881b0be6)))))) (q (q (q (q (q (w 0x3d60ec80f482bf 0x10f43f183950709 0x3d20f8c41b0a1a 0xbdc15840f5874e) (w 0xc760d382e5049f 0x15e20acc159030d 0x1ec20c3c43d0a1a 0x212c0f8431f85ee)) (q (w 0x1c3c4a180f883e3 0x1db42c940f98dde 0xf6423484b90a72 0x2b5c0a384930912) (w 0x275448583cf01c6 0x3e4207811705ca 0xc7c37740f98d5e 0xacc00e80050186))) (q (q (w 0x1c40168892872b 0xcb417f873900ba 0xe54096880511a2 0xe5606181eb080e) (w 0x1f0c4bc868f1515 0x140429785df0b9e 0x1c3c08b839508d3 0x4b443344938e12)) (q (w 0x45c1ca8493092b 0xaa21cac70901f2 0x1bbc154c31f05ee 0x7400280c3022e) (w 0x1c3c234870901f2 0x69c56186fa88d3 0x6040f844938c5a 0xcb412485df0b92)))) (q (q (q (w 0x174297812d06ca 0xe54249805d00e2 0x30c38781170e12 0x21da07cc46901f2) (w 0xb0c060411784e2 0x17fc1a381bd023a 0x241c0aa82e30562 0x47612583488183)) (q (w 0x11bc0588ab70641 0x25820c0c61504be 0x6f6052855907fe 0x2420f8c2f100dd) (w 0xd1a1cac40f07b2 0x56c16e831705f6 0xa5c1c243ff895a 0xecc139848b0c7e))) (q (q (w 0x107a234c5fb04e7 0x5661d9815908d6 0x37412f815d08d1 0x2b5220fc4ad0636) (w 0x3ac25c844502a6 0x107c43284ad0bf6 0x107e38780f90a06 0x12b418d815901b9)) (q (w 0x1114569415982b6 0x110c4de84bc88d3 0xa5c1c283d902a6 0x124e07c84ad08d2) (w 0x12e424d844315a9 0x9c40ac84690926 0x107c353815b081e 0x1a5220fc0f9095a))))) (q (q (q (q (w 0xbc4256815b05c6 0xc6c13980dc8927 0x9ce13884ad0692 0x12e431b829708f9) (w 0x9c4139824b0632 0x124c35384ad0bf6 0xc6607c841f05e2 0x106c1ec84710979)) (q (w 0x11c62078158883f 0x3e424bc31b0fb6 0x562288c6af09bb 0x1c3a0acc31b0fb6) (w 0xe7c17c451b8e56 0x185c1c2859b0122 0xa5c28d841b083e 0x12b425c846f0fb6))) (q (q (w 0xc6428885fb01f2 0xc5c37d40918da2 0xc6613886b885f3 0x97c1a582dd10a5) (w 0xe7e0ad84ad08de 0x126c288c44315ad 0x634207839f0972 0x1bb21cfc15b095a)) (q (w 0xbe41cf83198632 0xbe607c870f0926 0xe7e0aa81c30691 0x1aac18b82711286) (w 0x1c3c07c84ad03e2 0xbe604882f90d5a 0xc5c16e815b0301 0x12b436786a7074e)))) (q (q (q (w 0x79c14786448303 0x60206ac0b101aa 0x60604880f905f2 0x1c3a060c0c10dd9) (w 0x13dc37941e79336 0x190c0e080b3087a 0xd1c483857510de 0x12b40f380c105ba)) (q (w 0x60407c815b0122 0x1832059c4dd0e1e 0x21bc321846f0ace 0x1bb420782e307de) (w 0x14c03581fc8183 0x298432282390162 0xb741ff834b0512 0x2cc4cd80c1074e))) (q (q (w 0x244256870f09ba 0x1b4407c815b0302 0x2c64cd86a680d7 0x11bc25c872b0879) (w 0x2ce256834b0fb6 0x2cc125872b03c5 0x2c435582d514c2 0x1a9c35683a7062e)) (q (w 0x24407c870f00d6 0x108c360406b8302 0x1272048c3b3052e 0x244058c63f0a22) (w 0x37412f815d0766 0x24607c84ad0636 0xd2c1a482f105d9 0x1f94245844c8167)))))))) (q (q (q (q (q (q (q (w 0x2cc125848f088e 0x12b4237829704be 0x9c405940c18186 0x30425c84470496) (w 0x30c07c84ad0122 0xf641c98ad48123 0x12b418b83c901d6 0x140c4a186f30aa2)) (q (w 0x97c1cf81f108d6 0x1c3c256831708de 0x30607c806b0122 0x12e41c284470a31) (w 0xc841ec83e5062e 0x30407c84ad0122 0xecc360409180d6 0x24604886d08183))) (q (q (w 0x13c40c0c1c10ad1 0x1d14251836503c7 0x624281852f0e8e 0x79e235842308b2) (w 0xecc21e87db0c7d 0x3740ae81e70e8e 0x79e29784ad0636 0x12f41b2859903c5)) (q (w 0x11ac3a3841b087a 0x79c0c4852f095a 0x10f20c4c70f01f2 0x12b40c484b90e8e) (w 0x1c3c07c81e70a5e 0x78e3b680ea8313 0x1ae03581890121 0x24627984f50aad)))) (q (q (q (w 0x9ca035c06b0da1 0x57435686ab11d2 0xb8418b842301ba 0x16da0c4c32f05ce) (w 0x23a437741e79052 0x3740ae81e70df6 0x1ac19782e1062e 0x20ca0f3c70f01f2)) (q (w 0x6240f386ef12d2 0xc5c035870f05c2 0x64c377418981f2 0x70c29781938d46) (w 0xc6c3cc870f0bfe 0x12b40358189035a 0x3020c4c0f901ba 0x3e418d80dd095a))) (q (q (w 0x1c2a060c423052e 0x6b62c386fb1036 0x1d413283a3008d 0x6b42ef40478f32) (w 0xecc2bb80470d5e 0x108c0c480c10a5e 0xbf438784ad08d6 0x1ac18d8799062e)) (q (w 0x11e07c80dd02ba 0x1e6425683b30161 0x3740ae806b0636 0x1ad2023c04701f2) (w 0x1ef203ac3670c06 0x9dc1cf870f03d6 0x64a058c0f9095a 0x11c058852f05c2))))) (q (q (q (q (w 0x2c638780f900d6 0x20b41e6859b0979 0x1c3c25284c1069e 0x123424785770a4e) (w 0xd2c22385d90972 0x1a8c04880b104c6 0x3e4256870f04ee 0x1852023c04700d6)) (q (w 0x1ae16d80bf04ee 0x122048c269073d 0x16430a40498752 0x4202cc4ad0642) (w 0x250c378401192a2 0x19e421c83b08163 0x257414187d1002a 0x14b43a9829f1316))) (q (q (w 0x140c0c689990a52 0x56023870f0dde 0xd72008c0110df5 0xaac3d480db0086) (w 0xbdc45b87ed07a6 0x1fdc06d824e8183 0xf4c1ce80c101fa 0xbdc3da87ed116e)) (q (w 0x1c3c00880468183 0x1cec16640118e12 0x6cc0d0874b05fa 0x28e416c828905ee) (w 0x11c3878a71147a 0x5400883a70e12 0x200419340118d5e 0x44368401583ea)))) (q (q (q (w 0x70404d82408023 0x4e4018856901a2 0x741578177080a 0x18b417b831f074e) (w 0x7438780c314e2 0x36e0088709008e 0x1c2406d8939008d 0x22cc2b440118022)) (q (w 0x4436840db8062 0x288446b82ae8023 0x576192816481f3 0x76c0e982b708c5) (w 0x5742d9822d156a 0x1fc40cb80990202 0x60c13f89531222 0x18ec33f89990e82))) (q (q (w 0x188434686730c96 0x16bc4c0837f0d3a 0xca4116831082bb 0xf7423d8457065a) (w 0x57404c807906da 0x19cc33c863b0cc2 0x10dc4c0840103d6 0xa6c2c28999032e)) (q (w 0x26a400c85df0b0e 0x13041a78a590816 0xc742f286ef0fe2 0x1e0a00cc6af153e) (w 0x257448881ed05fe 0x3941b081dc80f3 0x18ac36e86fb05be 0x1e431a826d03d6)))))) (q (q (q (q (q (w 0xa644f38177097e 0x14a42f087d10b06 0x176c20083ab0a5a 0x196203cc0190dde) (w 0x1d2c1d5895d045a 0x2662008439101e 0x14b404c831d00f1 0x1abc0f580190a52)) (q (w 0x44023870f0a02 0xaa431640198e12 0x7406180111272 0x663848019008e) (w 0xe6203cc4310905 0xd62058abb006a 0x1b6204cc99d0ddd 0x143421e84e702ee))) (q (q (w 0x4ec1b287f30836 0x275429780350a02 0x64384809905ca 0x46008870f008e) (w 0x1bb201aca511115 0x1c1a09dc6ad000a 0x1f0c5458431069e 0x1614372415d8a02)) (q (w 0x25437f85df0fd6 0xcb417e824d04aa 0x1abc50b81390ea2 0x440ae40958e62) (w 0x4600c80470e1e 0x11c0aec52f153d 0x4638780110032 0x1c5c30f80d500a5)))) (q (q (q (w 0x6616e8317074e 0x197406e40d5888e 0x99c1a541658636 0xd1455783468313) (w 0x241c0a1416582ca 0x26438741438646 0xd340a880dc8133 0x65e4838193868a)) (q (w 0x1e6406e8141068d 0x241c170819704ea 0x10740ae86d1032f 0x2614466872e82bb) (w 0x11a0d0c27705c2 0x1c3c04c801102ba 0xf9440184728133 0x1f6c0a4415d8b3a))) (q (q (w 0x10f420e814102a2 0x6b60a0845c8293 0x38c3cc87370e2d 0x102c3b1890b028a) (w 0x241c03786fa828b 0x1c3c538809880df 0x70c13485be8133 0x31403c80fc83a7)) (q (w 0x3241bb4079880a 0x1a2c334823f06c6 0x29404e89890c36 0x8cc0f7409d8306) (w 0x33c41784ef0806 0x24343d582a3013a 0x5ba04ec40504fe 0x19403481fb0a3a))))) (q (q (q (q (w 0x1d241a680dd022a 0x69c13482e105e2 0x64c0a6869080cb 0x64c13486a680d3) (w 0x1a620e81c300d2 0x1abc00882e70da1 0x1a604c801100d2 0x1a2062c4470ae5)) (q (w 0x57425c40698dbe 0x6406a80510792 0x3260c687ee80a3 0xb7406ac18d10a5) (w 0x1bbc38780690022 0x9c40c940698d5e 0x5760e1841d022b 0x4438780690db6))) (q (q (w 0x14340a440698132 0x4560e181148293 0x14041d280790139 0x13bc48685b9030e) (w 0x1bec4b48055007e 0xbf418b80dd0da2 0x9c420e81c30692 0xda40af870a80ab)) (q (w 0xbb41c2814908ce 0xcdc25c80c30df6 0x10742bb853f0916 0x504029844704e2) (w 0xb6c368407982a2 0x113c24083a500f2 0xcdc02984470972 0x154091814102a2)))) (q (q (q (w 0xd2202ac405083a 0x9c418b81c3083a 0xf242ce80da80f3 0xc5c1d38405088e) (w 0x5040a8834100a6 0x63417680790246 0x44061805503d6 0x11c034870f0132)) (q (w 0x15604c801102ba 0x1a402a89a3008d 0x198c0a140558dde 0x1e5c353406985e2) (w 0x1a619183db00d2 0xbc4171841d02c9 0x4404c80550d5e 0x27617086d080f3))) (q (q (w 0x15420e80650da1 0x1042032c0110132 0x202a0a0c5a50752 0x19a0a1c44b06b2) (w 0x11c03280110132 0x1f6437d404780f2 0x4404c8055008e 0x14bc023c7d50023)) (q (w 0x275448540558e1e 0x16d4464884280cb 0x266227833e80f3 0x420a4c5430b4d) (w 0x9fc1c641519092 0x596008870f02bf 0x5be498857f0385 0x113c24d84090e15))))))) (q (q (q (q (q (q (w 0x55417e88431436 0x15451d88290122 0x60e00885a90c26 0x1540c1816f0df5) (w 0x17b42dd416f8d5e 0x1e5c377418387c2 0x126a0b7c16f00aa 0x172c2f084311106)) (q (w 0xbf41798887081e 0x44136815b0696 0x184c1738055007a 0x14384416f82de) (w 0x1aa437741878d5e 0x76e02a81870327 0x76a0c3c1870ddd 0x1dfc40241db82de))) (q (q (w 0x57c37e41dd8e12 0x60a0f3c70f0de2 0x1bf41b082b7014a 0x60e20385a90e2a) (w 0xaa20f3c1e70021 0x1c2400e81ed83ba 0x1abc02a81db030e 0x17da0c3c01102de)) (q (w 0xb3c2a286250f02 0x172c1b0837b09b6 0xff4280840f0b52 0x13aa0edc0110e1e) (w 0x7640ed850d0aa6 0xb7c20782590452 0x3941eb83651082 0x1bc2072c1870e1e)))) (q (q (q (w 0x57e008870f02be 0x1943eb84890795 0x1e141218a750bfa 0x1bf40c3840f02be) (w 0x29fa0afc16f01ca 0x195437841d984fe 0x7342a281d90f1a 0x1c541b084f709b6)) (q (w 0x172c252836702be 0x1bf40c3840f0b52 0x440b7850101ca 0x53c308415f8e1e) (w 0x1e14032820c839b 0x57c28681e7034e 0x103c0b7805504da 0x1bea0afc0e5030e))) (q (q (w 0x5be00886ef1266 0x1db411287610a19 0xf3c1ce86770406 0xb942fe806513aa) (w 0x9b40af816f034e 0x3940c3840f00aa 0x151431240658da2 0xadc0ca83e1039e)) (q (w 0x172c252836109ee 0x1c3c00885a90a02 0x8d415d40e5814a 0xb443a88ab1192) (w 0x256c0de867f04f2 0x172c42489a9041e 0x29438780110b52 0x15445b402d81ca))))) (q (q (q (q (w 0x1540e181cc81cb 0x21642ea819c82bf 0x61e05682c682df 0xa5417686130699) (w 0x15413881550386 0x1c3c03281eb158e 0x184c342839e832b 0x15413881550386)) (q (w 0x19456381951052 0x55423b41958e1e 0x2a20cec05505e2 0x217407240a7814e) (w 0x15436f82f10022 0x101c016870a8153 0x1abc37d80a90812 0xb43ec86de805b))) (q (q (w 0x674377402d80aa 0xac2016c195005a 0xbc417189b1010e 0xb420786ef0153) (w 0x2a436b886500aa 0x1c3c02a802d081e 0x184c0b740e580ca 0x1c3c15989430632)) (q (w 0xb420780a902b6 0xb2054c0e500aa 0x2c2016c0a902be 0x2a6008870f15be) (w 0x2052072c1dd0d5d 0x17c012415f80aa 0x656016870882df 0x2384472893f1009)))) (q (q (q (w 0x26a4107895b032a 0x19400886af0e1e 0x23940988300833b 0x14a44ad815f0df6) (w 0x21c51e87d5041e 0x1c3c02a8771116e 0x26e455340878022 0x256c38780110f06)) (q (w 0x83c29488e50262 0x1c3c04380b10faa 0x10c40a840878022 0x194016819d010e) (w 0x242422d89c2810f 0x7141a989db06a2 0xadc27b859f0a8a 0x1c3c2818011094a))) (q (q (w 0x5bc4fe40b18062 0x22f41a7817706e6 0x19fc334867d1016 0x15410789a912b6) (w 0xc408980b10152 0x140c1fa84090e2a 0x103c35781eb0e1e 0x2054032802d010e)) (q (w 0x103c35780a900aa 0x2a6032802d010e 0x2c60088adf0e1d 0x1abc058887d0151) (w 0x172c0328087081e 0x153c2d240878022 0x171425183810706 0xd3c3c584c506ba)))))) (q (q (q (q (q (w 0x22f440581770366 0x15417b831f0fda 0x140c0f580871052 0x1abc00e80650e1e) (w 0x1bbc0ca8011005a 0x1c3c0ca80870d76 0x156c377402d80ca 0x103c2ae80c1069e)) (q (w 0x1c3c0438829005a 0x1f92016c06500aa 0x77c53040658a86 0x171c144885910fe) (w 0x2a6432870e810f 0x54421880c10ddd 0x1abc37d80a900aa 0xb434d870e8153))) (q (q (w 0x512058c0110b96 0x1b343b786f3077e 0xb400880010162 0x2a437d805500d2) (w 0x26dc39640a98d5e 0x18f404180ed078a 0xc5401f80fd01ee 0x9c41a1831310b2)) (q (w 0x53416e803d0fb2 0x2a435780550386 0x1c3c06486fa8107 0x2a440b86ee8153) (w 0x20c02a81c30646 0xefc48580e28107 0x1b343b786f30816 0x1bec0008165029a)))) (q (q (q (w 0x154016808300d2 0x6fa034c6af0022 0x18f407680070016 0xc5401f80fd01ee) (w 0x9c41a1831310b2 0x53416e803d0fb2 0x1abc03480550386 0x2e06a870e800f)) (q (w 0x140c02a837d0ddd 0x2c008870f005a 0x5a2005c6fb000e 0x15444489490a5a) (w 0x1c3c008802d0b96 0x20e0b286fa80d3 0x1e2054c01301a5 0xb4008813708f6))) (q (q (w 0xb1403e80cc80f3 0x1bbc3cb86d080fb 0x2e005808300aa 0xd4c01380a90f15) (w 0x163c14282870c3a 0x19cc33f807900fa 0x172c20285a90c42 0x1c3c25280110002)) (q (w 0x9e01684370866 0x11fc17e81230d11 0x1540088453113a 0xafc3774079805a) (w 0x16da03ec00b00aa 0x109c2918859067a 0x20e02a81c305b6 0x2a601685db0e1d))))) (q (q (q (q (w 0x112c058c63d0709 0x2c36880830196 0x172c05485de8107 0x12944f340c98022) (w 0x2ec12e800c8197 0x89c1f980230082 0x2040bb835f019e 0x2342c7829d0736)) (q (w 0x1a434980770006 0xefc2e3844f0196 0x19fc385864f071e 0x1e44aa86eb0ce6) (w 0x9c420281c305b6 0x15425285a909ea 0x177429685271292 0x172c19182b30192))) (q (q (w 0x1c3c008802d000e 0x2c03e80830da2 0x1543ec86ee8007 0x63405484c28083) (w 0x63a03cc70f0a06 0x59c3c188d30456 0x41431980690a5a 0x26ac03c85dd1292)) (q (w 0xc2818041031a 0x1c3c00582b30646 0x1c01684050b52 0x1bf2001c0110b96) (w 0x1bf2003c00502ca 0xd8c49583091282 0xcfc34b86730cd6 0x1c042a185a7111e)))) (q (q (q (w 0x172c01685a900aa 0x1b4438785010022 0xc38785290a5a 0x1ecc376400b8a4e) (w 0x1c0418e85430de2 0x11e42d480550da2 0x1060018011005a 0x104034c0a91091)) (q (w 0x11e4293800b0d5e 0x11c0018011005a 0xa1c461817c8017 0x19cc32881c70462) (w 0x169c44e88ef0ce2 0x16a401685030606 0x1c3c29685290022 0xc00587090df6))) (q (q (w 0x1c22005c0110faa 0xcac39c40418006 0xc0c0138129064e 0x271c00e831f0dda) (w 0x30c20280070082 0x442e5802d00aa 0x1c3c00185290016 0x19fc3268328800f)) (q (w 0x1bb4181889d138e 0x1543688041063a 0x2c2e5802d0b52 0x1abc387852d0a52) (w 0x440348011000e 0xc7c28286ec800f 0xf8c02a80c3003a 0xc38784f50022))))))))) (q (q (q (q (q (q (q (q (w 0x27c402588a8804f 0x44168802d0606 0x1bb442e80c08097 0xf8c01386af0096) (w 0x14a429680070e12 0x13d4001801100aa 0xe023870f0016 0x27da003c1930da1)) (q (w 0xb4472895107ce 0x1a005c0110e1e 0x104005800300aa 0xc03480108007) (w 0x10e40a84003808e 0x17a2001c003005a 0x102c05a833b078a 0xa003c03d05ba))) (q (q (w 0x19b4366400b8976 0x46001830b0f8a 0x1b4437783fb0005 0x6f439986c6804f) (w 0x117c37781af0d9e 0x1024029836501fe 0x92c186849b0766 0x9e440485c1089e)) (q (w 0x1f544bc85270cfe 0x1784218843b086a 0x172c2d489b30c26 0x4600180110a12) (w 0x15e420383a5025d 0x10740fb827b0aae 0x6640138011087a 0x4600184af0a12)))) (q (q (q (w 0x29741b284670ac9 0x13a42738539009e 0x10f420e81f7023e 0x12bc28481990836) (w 0xad42b940278006 0x184c284830b04e2 0x19b4001402d8006 0xdd431e893c8083)) (q (w 0x1e84276835f070a 0x141c01885f90382 0x66420283bf0b86 0x11e0018509095e) (w 0x17e41c281c10f41 0x11c20885810a0e 0x30c25785090332 0x9c2e580410006))) (q (q (w 0x178c3c7404783d6 0x172c3dd81b50f92 0x50c058404b8006 0x1eec0068163141a) (w 0x156001878f0f92 0xf4c01080e714ed 0x13b42cb8595055e 0x141c2fc81c10f42)) (q (w 0x3ec3dd84af0a12 0x20a4100836502aa 0xc483804b0b96 0x11e02381eb004e) (w 0x1a60f589b3004d 0x14c1a4810d0709 0x159c25485910f42 0x92c52e80330766))))) (q (q (q (q (w 0x170418681b90f46 0x14240cc86131012 0x8041b287bb095e 0x212421881eb0006) (w 0x9e422787d50a4e 0x21244bc895b0876 0x1a42d485cb0096 0xcc2b3826e8097)) (q (w 0x20242e0830d054e 0x7ac1b285090c26 0x1f5429388490862 0x9e422782010006) (w 0x25e44ad84310876 0x172c02582f11092 0x7ac01380690b52 0x4600886ef008e))) (q (q (w 0x3e2019c7cd0005 0x12bc28587e7035e 0x2b0436740478006 0x1cf4365404b8da6) (w 0xc2e5804b035e 0x1a647387088097 0x12c384877f1149 0x12e00886ef0082)) (q (w 0x30c17b80470065 0x1f6329870880f3 0x25ac04a811f1541 0x149c1ab807d0dfa) (w 0x1f9c0d786cb09a2 0xc06184af0a16 0x1b4c32986ce80fb 0x10f4273407d80fa)))) (q (q (q (w 0xc20d84af0a16 0x20a410083650da2 0x17aa03ec07900fa 0x12bc28481990fc6) (w 0xd94040c0030836 0x1f403488290402 0x20c4365407980f2 0x24e421c86d3035e)) (q (w 0x3bc023407d8006 0x1b4c24a86ce808f 0x1c22023c07d008e 0x269c2f5407d9272) (w 0xc25785090332 0x17ac02e84b48107 0x15a40e085090332 0x1f4257808302ee))) (q (q (w 0x1e402080470006 0x4600886ef0096 0x11e0018509134d 0x47c2738aa106c9) (w 0x12bc284843d0332 0xa025c0030836 0xe5c27440798eaa 0xc2c21e82ef0332)) (q (w 0xc20d84af0a12 0x75c4e8800c80fb 0x1f9c0d782e1136a 0x20e00184af0a16) (w 0x1f9c53e88810019 0x23600184af0a16 0x129c00182e30f7d 0x25637780110d5e)))))) (q (q (q (q (q (w 0x6e40d2885d05e9 0xb8c04a8601081e 0xc37780110d5e 0x20e0418026812b) (w 0x254041808d004d 0x1a7c15640838dde 0xc33686ee811b 0x6bc53e808c812b)) (q (w 0x12bc28587e705ca 0x14f436940a98006 0x2c43ef87088163 0x14f437e40b18152) (w 0x79424840b18162 0xbd456b87a10a9a 0x14242b281b9034a 0x22d420780a9095e))) (q (q (w 0x1abc04a80b10006 0x20e37780110106 0xa2c1b288a70019 0x12c27385a3051a) (w 0x106c2578509087a 0x1bbc35780830006 0xb6c18240118022 0xf9432f40838006)) (q (w 0x10ac1c24095895a 0x21a43f180ad0f12 0xc2c1b2871b017a 0x171425785090332) (w 0x46c23a40a98006 0x46405b87da8163 0x1edc19a82630042 0x1f5429388090b82)))) (q (q (q (w 0x14242e585c50712 0x26cc26f80030c26 0xb543d281b70b52 0xa05bc0030512) (w 0x6bc00140bb8e86 0x32628780028183 0xa065c30b0005 0x12cc00140cd8962)) (q (w 0x34e26a8002819f 0xa06ac4d30005 0x133400140e3899e 0x3be1ad800281db) (w 0xa07bc4c90005 0xd5c00140f98996 0x3f6263800281f7 0xd5207fc53b0005))) (q (q (w 0x2c29941058016 0x4660d28002821b 0xa08dc1b90005 0x67c00141298362) (w 0x51626880028287 0xa0a8c5350005 0x1f9c001415f8d7a 0x59e350800282cb)) (q (w 0x19ba0b4c8950005 0x2454001417d8016 0x63e4f28002831b 0xa0c9c7350005) (w 0x29dc00141958ebe 0x67e52a8002833b 0xa0d2ca6b0005 0x1f3c00141a78d4a))))) (q (q (q (q (w 0x6c64b28002835f 0xa0d9c98d0005 0x1d3c00141b787e2 0x6f635f80028373) (w 0xa0cdc19b0005 0x2c4df41bf94ce 0x7363e58002838f 0xa0ecca830005)) (q (w 0x23cc00140bd817a 0x776404800283b7 0xa0efc5090005 0x20e400141e5895e) (w 0x7be4e2800283cf 0xa0f8ca7d0005 0x159400141d183a2 0x7ee0058ae083ef))) (q (q (w 0xee20a5c14b0005 0xc1400142038016 0x83e3748002841b 0xa0d1c1a30005) (w 0x150400142298476 0x8c638d80028457 0xa084c1090005 0x5e400141b5836a)) (q (w 0x8ce3c7800282f3 0xa0d5c1ab0005 0xc1c00141f383e6 0x8e63628002846b) (w 0xa11dc79f0005 0xbbc001423f9076 0x90e41280028483 0xa127ca990005)))) (q (q (q (w 0x5c4001405b80b6 0x97615a800282e3 0xa00dc01b0005 0x58c001426588c2) (w 0x6660cc800282c7 0xa134c89b0005 0x2c11e426f9122 0x8f612380028017)) (q (w 0xa123c5710005 0xa8400142739566 0xe4af800284eb 0x10b400680ad151d) (w 0x2dc37741e783ce 0xa2402540b78022 0x2de00886ef016e 0x9e6077811b0289))) (q (q (w 0x1b4213dc2d70da1 0x1a4106c27b041a 0x60427640698d5e 0x774204817706ca) (w 0x1f542188527079e 0x1714254820d1092 0x1abc0f281df04f2 0x862034c04100d2)) (q (w 0x21540ba80470aa6 0xa240f2811903c2 0xe12020c04103be 0x1ca40f383650fc6) (w 0x12a4034824705b2 0x77c0cc82790082 0x12c14485c503ca 0x4437780b70512))))))) (q (q (q (q (q (q (w 0x1060bb88528023 0x772023c9690ec9 0x4402087d50a4e 0xb603c802c8083) (w 0x1dc006843d0be9 0x1a9c3ae850d02ca 0x21441fc819112ba 0x1040f28241103e)) (q (w 0x119c217404b8022 0x1604006841101ce 0x1a625483e50c7a 0x12e00888630095) (w 0x1bea05bc95d0d91 0x1a8c013404b8096 0x39e0258041004f 0x16f408f80850b49))) (q (q (w 0x12a4006808106ca 0x26d40a281d701f6 0x106c0f2850d02ca 0x1442886a6810b) (w 0x39c17580850e12 0x10400882950482 0x9c37e40858096 0xa5404280278276)) (q (w 0x21602580410022 0x2042f586c306c9 0x2060f2819900ba 0x12c0428863004d) (w 0x9e00882950082 0xce2025c50711b9 0x1b4405c85690382 0x3b40bb81a30042)))) (q (q (q (w 0x20c2e281df0482 0x2160f2823110d2 0x84073c3710339 0x1cc07681a30a9a) (w 0x7940ef81990482 0xdc400640738b8a 0x9c04280728277 0x5162c08384810b)) (q (w 0x7940ef81990fc6 0x21420883650b8a 0x21600889a3004e 0x2120b2c0ef0e0d) (w 0x2c404440858196 0xefc09d80b91032 0x1c4404240b18522 0x4400287090022))) (q (q (w 0xa5401640858d5e 0x4400280850e12 0x21543e380208277 0x77c12e826f01da) (w 0x172c041829503ca 0x39c1b241759416 0x39e2e281e501da 0x4ec00281750e11)) (q (w 0x1abc0428011004e 0x68c27c8384810b 0xf04254819303c2 0x36c09180428277) (w 0x67406a8177070a 0x4ec2d283d907ca 0x17144d181c310d2 0x7941188405062e))))) (q (q (q (q (w 0xe12021c0830da2 0x18f40b240db87ca 0x16941488385001a 0x9c2e281e51556) (w 0x2144d180db147e 0x214021853f0a6e 0x4414a802d004e 0xb600880050e12)) (q (w 0x10e01680b70021 0xf2423784e5128d 0xf1c1e9859b0642 0xe1414c844504fa) (w 0x3b406a81770f8e 0x20c14a85c503ca 0xc5c256841f033a 0x3fc0138085012a))) (q (q (w 0xc5c256841f070a 0x10c0138085012a 0x14384802d0022 0x2a2002c6af0022) (w 0x9e0208005000e 0xb60ee87c70179 0x14003803d06ca 0x440138a0b052a)) (q (w 0x6d451e40078082 0x2a40658072804f 0x1c0208479000a 0x121c242857a800f) (w 0x8741f6826114ea 0x2a406580b5077e 0x1420785c503be 0x12003c041000e)))) (q (q (q (w 0x149c016404380b6 0x102c016c7d506ca 0x16e0218295000a 0xe140dd81e102e1) (w 0x694434842503ee 0x1405a83bf07da 0x7940cc80430b8a 0x16c016807383be)) (q (w 0x1c0088043052a 0x10fc24d40078082 0x1e403e402d852e 0x77c0404041800e) (w 0x1492020c0070082 0x119c0fb838501f2 0x85c149886107a2 0x102c1df8aa1096e))) (q (q (w 0x139c274811f06ca 0x79421e81df0332 0x4414a841b000a 0x32020c041000e) (w 0x47c118823d01ce 0x32c120885509ce 0x79421e81df0332 0x10e02080070836)) (q (w 0xd94002840b00e5 0x79421e81df09ce 0x10c00882950836 0x382002c0070082) (w 0x6cc1e789970e4e 0x464d981c2800f 0xe12020c1a70561 0x45a021c4410892)))))) (q (q (q (q (q (w 0x2b40d3405b8c26 0x1aba039ca3d02ae 0x3341c24079816e 0x138c2a2830e80fb) (w 0xac09b865b03f2 0x42c40e861b0c3a 0x21b44f986f707d6 0x62c0bd81cb0142)) (q (w 0x1b4400285ab09fa 0x314029402b8d5e 0x10740c440818fb6 0xc5c16e803d0032) (w 0x25ac1074019800a 0xa6a041c2e3018e 0x162042c4210afa 0x81a02cc0bf05b6))) (q (q (w 0x88c01f87610072 0x6dc0d5822701de 0x1413b81c30196 0x1dc0b282728153) (w 0x149c31c843101c6 0x6440bf88490536 0x2dc14c87d502ee 0x1bbc06480a912d2)) (q (w 0x29d438540779366 0x42f080ad8862 0x1de03b86fb0b96 0x1bec20083230055) (w 0xa2015c0770dde 0x4368870b1572 0x30c19186fb0802 0x1bbc00285b109ae)))) (q (q (q (w 0xa64d9802b00ee 0x206403e84290111 0x3ec43480b10172 0xd9c0b28707001a) (w 0xae00285c7077e 0x2164029897d0241 0x6b401f842d084a 0x6540f982270a9e)) (q (w 0x33c14781a304ca 0x171c1df80cb04e2 0x8c4058800c807f 0xac225863d00fa) (w 0x32c1b385c7007e 0x512015c0050022 0x59417a8193032a 0x2174208801104e2))) (q (q (w 0x1e44d980290056 0x2bac38540118dde 0x141b389a505ba 0x82a008c0290022) (w 0xa6002870d0b12 0xae1d2824f0d99 0x57417680c90151 0x32c015403f8022)) (q (w 0x1bb4097841d00ce 0xc3b4402b8d56 0x15cc07183b5088e 0x3240d5819b0456) (w 0x268c35340038196 0x14c3ff86ae80a7 0x1074138800300a7 0x1004008803f0056))))) (q (q (q (q (w 0x15dc1f484b88007 0xd2409181ad088e 0x70c20e80cb04e2 0x4400183170802) (w 0x2ec11583b48057 0xb6c06481ab0336 0x1bbc20e80530196 0x1e401580110006)) (q (w 0x110c01b40038dde 0x32413b834b0e5e 0xae002841d05ce 0xd2417e87590da1) (w 0x53420e802b04e2 0x140e186fb12d2 0xac3b286d0807f 0x1bbc01f8969029a))) (q (q (w 0x1cbc2238716807f 0xb9c06482770056 0x152a015c005083a 0x27d4050869907d6) (w 0x1bec3688053800a 0x1f4404785cd0532 0x4421c85210bc2 0xc377803f0056)) (q (w 0x1074028402b8022 0x1418b82dd007a 0xe00880030056 0x74c04888590151) (w 0x184c0cd83b30192 0xae12180368023 0x29d201fc14303ed 0x1c0c37940519052)))) (q (q (q (w 0x4436840778006 0x2402240798006 0x1d8412281e9044a 0x8c0af820705b6) (w 0xd3c1d283b306f2 0x66c0d585730476 0x32c30980c9036e 0x289a004c00504e2)) (q (w 0x1b3c0fd84090132 0x21243ea8a3b12b6 0x13ec00486a70b96 0x1403c800306ce) (w 0x1b5427d80088047 0x1dc03c80030046 0x11941c24009800a 0x6ac11d84190486))) (q (q (w 0x1ad435380c90212 0x184c1b38009080e 0x2600282710006 0x341df851f02e5) (w 0x2bc1a58205006e 0xf4173857303de 0xd9c06481090356 0x1b4400282710196)) (q (w 0x8e0ad8613081a 0xb9c2b9802b0695 0x1b5406481ab007a 0x9c4004815b0046) (w 0x1400186130196 0x105408787868013 0x15cc2a1833f0be2 0x1f544bc83910a4e)))))))) (q (q (q (q (q (q (w 0x142d585cb0bc2 0xcc40a883348047 0x184c11a8931000a 0xde00187028057) (w 0x1b5406482770045 0x240018613006e 0xe441a85488013 0x8e00280ef0486)) (q (w 0xb4c21a843b02f9 0x1e442487d5006f 0xa6a03bc0050012 0x1ab404982b70b16) (w 0x17b40884079800a 0x1bb41b085bb013e 0xf5c35a85ab0d56 0x75433a407d800a))) (q (q (w 0x212440f874102fe 0x2263ea853112f2 0x116c04480790ce9 0x14c42b985430bde) (w 0x1f5442489790a4e 0x184c2d585cb00fa 0x32413b802b000a 0x24c042402b8006)) (q (w 0x14ac29887910cea 0x172c3ea83610bc2 0xc01586cd0d4e 0x241eb86b50b56) (w 0x4fa015c00500ee 0x8ec1d98205008a 0xf417381ab00c6 0x184c064819b0022)))) (q (q (q (w 0x1b4400282710196 0x2bdc17e807e8023 0x1b343b782770b96 0x5242b9403d800a) (w 0x142d587d50a4e 0x9dc1738af705fa 0x34a031c6130192 0x15bc1a7857502d6)) (q (w 0x2b941b7885904ce 0x126c24e83a50766 0x1b3c16e837b089e 0x1e443ea85270112) (w 0xff41b088490862 0x56c2d5806309ae 0x1401e86130022 0x2600180090056))) (q (q (w 0x4600284fd0759 0xae002886d0df5 0x1f5426c81fb0351 0x2cc4ad81231092) (w 0x9c401582fd073e 0xc00281eb0c26 0x1aba015c6ef0012 0xecc032403d880e)) (q (w 0xbf418a88590be2 0x42031c0cb0c26 0x268410884310246 0x289a032c0310126) (w 0x7ec1b585ef089e 0x1c2c3ea80651092 0x9c4031839f12b6 0x172c2d583670c26))))) (q (q (q (q (w 0x1bbc0048003000a 0x42015c03d0056 0x10c4357870b0062 0x1abc20380118bc2) (w 0x49430985cb02aa 0xa7c29585310502 0xac0c28a9d0532 0xae00480030dde)) (q (w 0x9c42bb85430221 0xf600286130196 0xf44248791139d 0x1aac0018821074a) (w 0x1ad400485ab06c2 0x196002802b07ae 0x19fc012867d00bd 0x19408989790e7e))) (q (q (w 0x17e442481c50f22 0x12c1d28387007a 0x1aac1b080311042 0x13f42e585ab0006) (w 0xac1eb86b50012 0x55402d403d800a 0x18c1cf404b8386 0x12c02dc61304e2)) (q (w 0x7ac2e585ab0006 0x1782025c0050012 0x172c02587d5006e 0x1e4201bc0050056) (w 0x2a14092867506c2 0xa7c29585310bc2 0xf401b8185153a 0x242e585ab0006)))) (q (q (q (w 0x1401583d70d6a 0x25a442b86fa8057 0x184c138805b073e 0x172c2d586ef000a) (w 0x6c41e74037800a 0x144c4248431081e 0x212421d87d502fa 0x37a01bc03712b6)) (q (w 0xf60ad840d016a 0x2324129802f03f1 0x1c2a017c0050396 0x25a416e803d0e32) (w 0x14ac09280050b56 0x212414087d50a62 0x1bbc0c28299053e 0xc00284fd006e))) (q (q (w 0x1552004c02b0012 0x1b0c06e83850766 0x47c256846b0092 0x141b386028057) (w 0x15b417e8546806f 0xd8405285bb013e 0x16437680370de6 0x32413b823b023e)) (q (w 0x1b3415c86ab09f6 0xc00484ad0b56 0x16640714037800a 0x374040846f0a2e) (w 0x66c08481ab0766 0x1b4406584ad0192 0x63a01ec0030012 0x145c025c49d0abe)))))) (q (q (q (q (w 0x1db432340598972 0x3741d9824f0af2 0x17e301870a80b7 0xe1414b83e500b1) (w 0x5dc0aa88290486 0x32413b823b0532 0x16a02cc969095a 0x1202dc277095a)) (q (w 0x16c02c406380ea 0x1fa202cc0c902aa 0x18a41c286dd087e 0x23c1b0861b0486) (w 0x5dc0c8817f0d66 0x13ec40f8a3b0e82 0x6441d04065800a 0xa6c14f858b0502))) (q (q (w 0x1bfc4bf809306c2 0x16ac27d80650d5a 0xd9c02c8603000a 0x8ec01e803700c6) (w 0xc00484ad0192 0xc035800504ee 0x15da01bc6d10012 0x92408f83af01fe)) (q (w 0x17ec40886f30c0a 0x1aac37681cb12da 0x2994385403d800a 0x14c30181cb0956) (w 0xa6c049808f0d5a 0xd9c08a896910a6 0xf40238005095a 0xdc0f584ad05da)))) (q (q (q (w 0x1c7a01ec0030012 0xa41c2824b089e 0x15dc2a18443088e 0x1bcc1b08821074a) (w 0xd9c23e82710c06 0x1452023c005095a 0x11ac361802b0086 0xa2015c155095a)) (q (w 0x3ac24e8543089e 0x1bcc0aa84ad1052 0xd8441083a50056 0x18c27e802b0de6) (w 0x1435580030012 0x111c17d811c8057 0x10e18b84ad0972 0xa42a181e30aed))) (q (q (w 0xc5c2568043089e 0x188c33381048053 0xa41248687119e 0x167c41083a5070e) (w 0x180c37983610226 0x1aac01880470056 0x18c01b84fd06ce 0xc01e8095062e)) (w 0x14c0050012 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69825498636343),(1,12953485409),(2,102),(3,544758907175861736877006725266),(4,12953485439),(5,69825498636332),(7,29139474128901),(8,633873662755258976260047159337),(10,4989928379747691700901810633252900),(11,4630945797),(12,869295344135118974),(13,127555362431109),(14,12013019161),(16,108312969625746),(17,4848070358997068278903886048264319),(18,3246811622151735681029),(19,100617461899308),(20,106114952921140),(22,9445719372815678816352),(23,118479416263637380901478441),(25,7084364968206199521308),(26,3579073716051920740397),(27,106114952921128),(30,106115087368344),(31,1044959372995010723),(32,103366442524818),(34,918813498284212253),(36,9445858983856384753760),(37,5192908473156112617530665479700576),(38,7121289989247122530400),(40,118207768428572),(42,103366240075804),(43,20937592543553152504557237182979645470),(45,70124818841141392318644320),(46,17248010336),(47,108860107653206),(49,83571340214361),(51,58335319812791835864408089),(52,66194666053600548794146844),(55,9445602259981631406108),(56,77379185420062662083739677),(57,1108004267871346841),(61,3911137636723416375324),(65,106115020038188),(66,3320756235979477721108),(67,64986884076261718925533328),(70,828761848245534852),(74,986394433548173408),(78,106115288703016),(80,60480052191273),(81,19608263128289557298964184887587971088),(83,26296165925650568700887044),(85,4427076335508567340624470352860677340131295236),(86,10268418134),(87,9076770979995400216723),(96,12148088997),(100,1908905),(101,1941548),(102,1925347),(105,129757942939812),(106,129757540286628),(107,31435871735624143372337174),(108,31435650271093774254186537),(112,7969822194543208087684),(113,129757943185572),(114,864791194214850589),(116,31435613377605626633723932),(119,1613957),(120,2398315445104255729693),(121,103914654621724),(122,6789226075725204103294),(123,15637979301),(124,15906414757),(125,1679557),(126,15906660549),(128,35738289102901),(130,178125984538628),(131,58337681351871520808796200),(134,1639370194860736556),(140,12148056227),(141,12148056197),(143,16845996158),(146,3911052046337445175317),(148,11342749829),(152,35736879603729),(158,819747494782476333),(160,619038331958331145776362668129),(161,11342749859),(163,95668317397088),(165,815244451555352679),(167,88520954478620),(168,1941739),(169,77379923429475132065447980),(170,106113677393948),(172,7969862739584237944928),(173,106113677860960),(177,15771672620),(179,1126035162545143986),(180,135805525328036),(181,783718705347731559),(183,6815127337913860801816953469739013),(188,972883635002056857),(193,529896371968671116471589928985),(195,7121271975398905897056),(198,106115490029737),(199,135805525622948),(203,9445602259984517677084),(205,140751448383532),(206,15705260229),(207,129757204865188),(208,2854811199519739638055003376606106393057706081),(210,14497235077),(213,11342749740),(215,129757942816931),(217,14765719685),(218,12148056108),(219,13154721836),(220,9445795916418567708817),(222,9224480042223970853042),(223,828761849051029640),(227,36876591398278577418453036),(230,12282405033),(232,15772065961),(234,32039854976023651869237269),(236,129754721591429),(237,1941722),(246,3894673308785881739462054716473369),(248,99517144965267),(249,824256600089059372),(251,127558517211300),(253,499959488263700524),(254,869295893421031520),(255,554003234286264358),(256,14765711456),(257,477431043625361412),(260,891813341801660456),(263,869295895300423724),(264,22542136057876),(265,9224444023324233981996),(266,95668988559405),(269,1108003719121911904),(272,3837386676579804274711),(275,8707709976288884260908),(276,1044959372994961452),(280,129757539770412),(281,103366241173548),(284,972885284605059253),(285,1153049061714428000),(287,101167217918098),(289,15771967652),(300,7969817694243189366880),(301,3837386673830488252424),(303,106114751643692),(305,7121298997547969658976),(308,869294244891926624),(309,4353900032386247467043),(310,11879653420),(312,12953460780),(313,15234908292),(314,9224480043873775165623),(331,122610244370528),(347,60480052543575),(353,97318054699145),(356,2555846084481821022857085363781657),(359,522466313918388742342398632006),(361,59930565206103),(376,106115557138476),(378,120960775897220),(379,103915995889692),(395,106115691372670),(397,106115691176062),(435,1630311),(438,963863239258193974),(445,6789226047682825142359),(458,137998977974368),(463,77378373754329411734568988),(467,16577388670),(468,16577650814),(471,14027432032),(473,14026940512),(474,114912656490593),(477,7305734904285539663896),(478,2393586807955097382300294400630812),(492,16846250110),(507,4685936913316762279977),(518,119311441272928),(519,14563876960),(523,7969822194543207940119),(526,17248559230),(528,3557007379),(543,14832853088),(545,16040943742),(546,14832738400),(552,4353868500592994476102),(556,135804652871806),(562,122610245099616),(564,1153040265621274720),(565,122609975935072),(566,122609976205408),(568,7121303496748006621280),(572,141300130111585),(586,3542067626367602892825),(587,869299741711646816),(588,8191345279406278180960),(591,9445732883617782431840),(592,9445723876418527690848),(596,14161297540),(598,141300197212256),(604,1153052361390276734),(606,9445859000902036734078),(619,11275149415),(651,9445859000900962992254),(656,6174449684),(670,69825498456109),(676,1076488965479981159),(693,200663959322640),(704,14698610716),(719,3837386685926525313032),(723,69826908110910),(726,115458989359132),(744,4538389963632011264004),(745,436884901674197033),(747,9224444015624162623584),(755,66800272805683662351745120),(763,468422744456331281),(764,4501473953088140525593),(765,131400095686697),(769,118210788573280),(771,9445858994851031670910),(772,6510190637),(773,240188176235921611682650202128),(775,972877031757152284),(777,17248559200),(780,213862125879372),(787,311992930234457660347581276176),(789,3252489),(790,12080128025),(791,553999384854388791),(792,217706389553168),(796,1254504710997364850692),(800,3252503),(804,869294244153507868),(811,468422744456044561),(812,262470491963567748312358780944),(816,3350847),(818,3252549),(826,3911142140323983622172),(831,216061149134924),(832,486418999882915869),(833,9445858971761287086191),(847,99517815996548),(852,100617462030380),(856,490949539894239302),(858,14362542169),(859,122602459422802),(878,653663776060933011838156865540),(883,238715522013962265),(898,4353827965996116385811),(899,120959433637985),(912,887266307102785553),(928,3691421716),(933,53330676531229),(936,53330676531225),(940,463904850171019305),(946,29140413947945),(947,436900846807285789),(949,1810540),(950,1941725),(952,14765719699),(957,103366442524819),(958,4353900032388126728239),(959,100064081485887),(961,3911115109377417396240),(968,4353850486194484994118),(969,15235481796),(978,106115154485276),(992,15235514584),(1000,753715),(1002,1040492),(1005,12953460894),(1006,55012803315553413962596396),(1013,4648863263041232551952),(1026,35738288889881),(1031,53330676416541),(1032,463897152650002457),(1033,35737148137504),(1034,103915996053548),(1039,3691421732),(1040,43985163067417),(1044,14831845404),(1045,3837359664878651252753),(1051,8188076061),(1058,9445602264933326987424),(1060,1040476),(1062,6174449700),(1063,14831493156),(1064,30240126902313),(1070,1810559),(1073,11073413173),(1076,12282388612),(1077,16577659002),(1080,38386715529007054052532269),(1082,38387305910397901178519568),(1094,118761350340704),(1100,32040113293503725050454061),(1103,16846127320),(1105,32040076422541273759055895),(1106,35738289020969),(1114,14698094688),(1136,35736879570961),(1151,31131869222130082455560217),(1155,106115557138460),(1159,1062977069368344687),(1163,14765719731),(1177,69823350890549),(1180,53330676260889),(1182,14765670469),(1184,38387305887873854989656080),(1192,53330676359185),(1197,745501),(1198,794715),(1212,876589),(1215,3556974611),(1234,118210789040281),(1241,8523620381),(1246,16577691864),(1249,56631157776466),(1251,572024229798092847),(1253,224307687669805),(1255,572009935274352668),(1272,4685936917165052977193),(1273,463901001746030614),(1281,4649079464410648657936),(1290,30240126902307),(1299,999917878962077879),(1301,463904850170945558),(1303,217710416633932),(1306,106115154485412),(1310,100617461989529),(1316,272378244514519284621179805721),(1320,35737819275309),(1327,396351403905458184),(1328,9076667383459068944550),(1330,56631426211878),(1338,14765711513),(1346,3557105699),(1352,269902968419188923580549472274),(1359,7248551965),(1377,100617462030500),(1381,53332220157984),(1394,65591937322412338755010656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471332 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xb22015c271073d 0x1f442ef80110722 0x161c2c686af12f2 0x18c256802b0eca) (w 0xdc0028155062e 0xa4004803d0006 0x10ec1698a908023 0x256c29085df0e16)) (q (w 0xa7c14d86030b0e 0x1abc002809312fe 0x1aba015c00506ce 0xa4008802b0dce) (w 0x460018009006e 0x32413b805b020d 0x12e2014c15b03d6 0x299417e85890d6e))) (q (q (w 0xff406b8221057a 0x1427d85ab06c2 0x10340ac84b88057 0x17ec01586f308d6) (w 0x12b401486cd0396 0x2112014c0050dda 0x12b406482e700b6 0x54c3b8403782b6)) (q (w 0x58c10984b9001a 0x11a41c2844307b2 0x12b4065840f005a 0x97c238403d82b6) (w 0x29a01ec03d0636 0x73c0b483e10e42 0x5dc0c8817f089e 0x207c25c802b097a)))) (q (q (q (w 0xff40a8844307b2 0xb436a838506c2 0xd9c301840f08d2 0x21440ad84ad0b56) (w 0xf424b800509ae 0xf409e8029006e 0x440048029006e 0x56c00c40298006)) (q (w 0xc00480110052 0x241c3bd80408007 0x2744d980030013 0x52c04640118006) (w 0xb8c36881f10182 0x15200cc0050006 0x1aba014c003120e 0x13fc016c5cb0bf2))) (q (q (w 0xa637d80290396 0x464d980050022 0xc00882e30011 0x34a004c5cb106e) (w 0x149c0dc85730046 0xb8406085cb0bbe 0x4606482770006 0x6436880090c26)) (q (w 0x27c41fb88a28047 0x8a017c02f1456 0x8ca014c0050052 0x11400f80d50b42) (w 0x9c42bb8227075e 0xbc4309804d0196 0x150c0048003036a 0x7e00280230142))))) (q (q (q (q (w 0x256c1c8867f005d 0x151400f85df1092 0x13f400485cb0142 0x1bec00280290046) (w 0x76408c82f4803f 0x149c2188269081e 0xb8c2e585df1092 0x26004801f0006)) (q (w 0x3240d08583106d 0x16ac00180c1032e 0x1b440028009083a 0xa00fc00509f6) (w 0xccc02d4023831a 0x6c15640238046 0x8c131804f0072 0xb840648277037e))) (q (q (w 0x1b4400dc0030182 0x23fa00fc009003e 0x19c11785f90b0e 0x72c27e80a11022) (w 0x7c00486af000a 0x141b3805e8047 0x8c256802b0012 0x7c05081cb0a86)) (q (w 0x7e37d80050012 0x1864101867b02dd 0x8e1c3897912b6 0xc3a00cc019003d) (w 0x1d64330810b046e 0x17943e889cb0582 0x20c324843912b6 0xc19180a10396)))) (q (q (q (w 0x6400f85ab0012 0x6f2014c6fb000a 0xd2c24f83d108b2 0xec03684a9054a) (w 0x46408d81790586 0x9a420781fd116a 0x56c00182e3072a 0x7c00c81eb095a)) (q (w 0x10ba004c0090052 0x1e940044019887e 0x172c41b801f8006 0xc0e680088053) (w 0x172434181fe805f 0x1bc01784d7106e 0x29840e082b3083a 0x2401483a7062e))) (q (q (w 0x184c014c0050006 0xde0148200805f 0x83c008802d0da1 0x13ec004828905aa) (w 0xb6002802f0006 0xb3c43a893d0bed 0x724385836106f6 0x25e401b802d0382)) (q (w 0x16c442484310876 0xb5410780110da2 0xc27d801f0512 0x460028009005e) (w 0x342bb83b3010d 0x5440b381d90a3e 0x22343ed83850172 0xefc23684650436)))))) (q (q (q (q (q (w 0xfd435a8a270b8e 0xb5401483670022 0xbc00180090512 0x3e42bd4011800a) (w 0xf3c1e98ae501ee 0xc51a802905aa 0x12a413385e70012 0x12b451a811902d6)) (q (w 0xe9c18b82cb0052 0xc00482d50512 0x76c0ec401f800a 0x7c001800905aa) (w 0xa400d8009012a 0x46401040118022 0x9a420781870472 0xa4001800905aa))) (q (q (w 0x13c2a440038022 0x3ec1218573076a 0x66c0db81ab04da 0x2600280c90196) (w 0x18b4008c0030e11 0x8c4e7401b8d5e 0x11e429e8008803f 0x14f401940218006)) (q (w 0x6c00889390042 0x60a010c0030d5e 0x38c25181cd0402 0x21243ea84310a4e) (w 0x32400280030182 0x8e010801b0d5e 0xa600180e50065 0xa414488150465)))) (q (q (q (w 0x7a014c0230036 0xd842cf88210f22 0x212421882010e2a 0x8c36980310052) (w 0x8420385b109f6 0x7e00180050d5e 0x7400d86a903d9 0x8e00186af003e)) (q (w 0x2014014c8710659 0x6742098675025a 0x25e4293853101a6 0x8401188490faa) (w 0x324060801f0d5e 0x2502011c01b03a2 0x1b44385813105a6 0x1f54402885d0402))) (q (q (w 0x14424843b12b6 0x84011801b0066 0xb6001801f0d5e 0xbe00283bd0da9) (w 0x238403d80a30e15 0x16c4100802f1026 0x21242e589c710ba 0x135c3ea853112f2)) (q (w 0xbe00286af080e 0x4b4402895b0051 0xb43ea8531005e 0x7c35780210046) (w 0x3bc034819c803f 0x8600f81af01a6 0x175a011c16d0429 0x1742014c44307b2))))) (q (q (q (q (w 0x178429085e5012e 0x74357402d8842 0x6c00882f70466 0xf040a08580805f) (w 0x744010838501fa 0x47c00d80c10192 0x1c1c368801f01f6 0x93412a860b0862)) (q (w 0x1d444ae8813065a 0x4400e8139005e 0x160c3be87ea8043 0x843574033800a) (w 0x8449c80108043 0x3cc02540218d5e 0xa5c00c85170972 0x8ec08f83850782))) (q (q (w 0x92417e805d03a2 0x20a419683290192 0x3040088021003e 0xd8452440198036) (w 0x7c528870b1406 0x1427d801112f2 0x6409a81270df6 0x80406081cd055e)) (q (w 0x84414801f00c6 0x4400e801b005e 0x96c0e587ea8033 0x238409380311022) (w 0x1b441288813114a 0xbc00f801909ae 0x71a00cc0050022 0x1bec017c3610c5e)))) (q (q (q (w 0x13ec4ad85ab0e16 0x180c0da8ac3000a 0x7c00d880506ce 0x1400880190042) (w 0x190415980aa806f 0x297c318808b0fba 0xc412b821101a2 0xdc26b86d1004a)) (q (w 0x16ac1968805045a 0x4400c812d003a 0x8400d8063036a 0x1bfa00ec005003e) (w 0x177c24a8583056e 0x12e40c785430a4e 0x47c1c282970a2e 0x2b0c06481d10476))) (q (q (w 0xcb4124801b0182 0x174038880505fa 0x44096801d003e 0xc00280210032) (w 0x7409688130da2 0x6635780110032 0xadc53281c91405 0x16ac0e385830b9a)) (q (w 0x6e002836109f6 0x7607787930461 0xdea00fc0c30031 0x422a86fd05be) (w 0x21242188a750e2a 0xc00280190da6 0x2c10486ce8003 0x241b386cd1266))))))) (q (q (q (q (q (q (w 0x429e80050032 0x84a000c00308f2 0x340ce844307b2 0x694057858107a2) (w 0x32c1d483bf0816 0x26002801906ce 0x128c1d2890f056d 0x6ac1a780e306de)) (q (w 0x32c064826d036e 0x86002836109f6 0x4c382826b0c71 0x71c2c3829b0532) (w 0xd8422880210d9a 0x242d5870b09f6 0x4e000801f000a 0x8b454f838b0cb1))) (q (q (w 0xcb424185cd00c2 0x4cc4ae88370e96 0x4e00880130872 0x1604139803f0019) (w 0xefc20581a5015e 0x1400c83670752 0x6401a836c8043 0x1b740c8800e804b)) (q (w 0x412007c01f06ea 0x1994315800f002e 0x941b08a2f001f 0x32401084fb0c12) (w 0x144bc895d0dde 0x3c1b083ba802f 0x182444c8a2f0d9e 0x25e400b86cd09ae)))) (q (q (q (w 0x7c002836712ba 0x600880130002 0x161c14c821f153d 0x43778837101e) (w 0x620080110026 0x3e00c80ad1091 0x2600780090e15 0x6c2c284571385)) (q (w 0xd8427e85ab038e 0x20ac228800b000a 0x16ac27e800906c2 0x432004c0050002) (w 0x17343be810f0ad6 0x2a7c3b38acb0b06 0x4cc41b83290262 0x427e80110012))) (q (q (w 0x362004c0050b56 0x13f438486ef04a2 0x40048003000a 0x1a7c11f40018802) (w 0x640f8814b05ca 0x4004c6d1000a 0x3e17b80548017 0x28f41b08a750dfd)) (q (w 0x13842f081770862 0x72411b803303ea 0x1400c87831282 0x254430488a50ba6) (w 0x204c095895d12f2 0x13f42d5800f04a2 0x189c37d400f800a 0x204c4a885cd004e))))) (q (q (q (q (w 0x4cc42487d10bc2 0x2c008800f0872 0x600c80050002 0x14ac2988a150249) (w 0x1e4a005c6810e82 0x103c12181f7033a 0x3e00c8001116a 0x96416f884901e9)) (q (w 0x10c443186fd10d2 0x50c094800d0ee2 0x64000840f0da6 0x32400740138006) (w 0x1bc43698013001f 0xf0c00340138006 0x103c02885ad1052 0x1a00bc0190002))) (q (q (w 0x420787710402 0x7420b40078032 0x4207800b13e6 0x640f582b3002e) (w 0xba4003876d000a 0x1bc400981eb0566 0x754042401b8006 0x116c0a7843b038e)) (q (w 0xa424c85cb1092 0x144c4e183a5089e 0xd3c0ce83b706de 0x16ac20783d5079e) (w 0xd841fe8001116a 0x352010c019000a 0x9d429281530046 0x110c01480cd0c0e)))) (q (q (q (w 0xe1402e83a707b2 0x10c43b684451092 0x269438a8a850042 0x13f41b3801b0dfa) (w 0x437888b50026 0x4e00280190006 0x1bbc254884f079d 0x3c0bb81430252)) (q (w 0x3e00c8001081e 0x1b54005895b005d 0x4041748603002e 0x1b341b382b31266) (w 0x4c00084d70b56 0x32005c003000a 0x103c3b8802102c2 0xa6200bc0190002))) (q (q (w 0x23c16986b11522 0x1dac29087d112b6 0x7400b84311052 0xff4000840f0196) (w 0x6e00c800506c2 0x420781b3002d 0xb441440178032 0xeec00d80170862)) (q (w 0x1b3426b800b0d9e 0x7c0008367001e 0x204c0f9400b800a 0x12641748123028e) (w 0xdbc04d83a501c2 0xff41b0844f07be 0x4c2d586f31386 0x80400584fd03d6)))))) (q (q (q (q (w 0x1dc40d9800d122e 0xf3c1db83d5069e 0xc00c8001081e 0xba4003400f800a) (w 0x158c25040038006 0x8a410981470ac2 0x544000840f03e6 0x3c407440078032)) (q (w 0x5e002818509fa 0x6740078003000e 0xf5448b87c1001a 0x103c3b881b3113e) (w 0x2c0f588b50026 0x1bea001c0190002 0xf440ce81530052 0x5dc2e6819f0c4e))) (q (q (w 0x4c442687d10bc2 0x103c42e801700ba 0x10c400588b50026 0x1bbc00088290eda) (w 0xe0018019000a 0x256c0fd40078012 0x183c2d387d51092 0xc2d58001081e)) (q (w 0x9c3bf80050032 0x2600c80110006 0x26f418180730df5 0xc207885d064e) (w 0x2400c82510002 0x1c2a004c0070022 0x140e585fb0056 0x9c003805d0df6)))) (q (q (q (w 0x400183670c06 0x2e00c80050012 0x2840e58a5100ad 0x94427e83270206) (w 0xcc435400d800a 0xd842218657097a 0x11a437f838507fa 0x16ac207805d0092)) (q (w 0xe5400384fd116a 0x40c17e81230002 0x52000c0050032 0xa2451e83a702ee) (w 0x25e4006800105b2 0x13f40018813064e 0x1400c800704a2 0x880090016))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h29 h30 h33 h56 h58 h60 h62 h64 h74 h93 h100 h106 h120 h122 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u3 := (R (R Z3907 u29 29) u93 93)
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u36 := (R (R (R Z4053 u29 29) u93 93) u100 100)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471332 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1012,(R u60 (R u36 Z2240 36) 60),Z3258⟩,⟨(R u1 Z402 1),(R u57 Z1244 57),(R (R Z2460 u64 64) u176 176),Z3703⟩,⟨(R u7 Z710 7),Z1559,(R u60 (R u36 Z2661 36) 60),Z4043⟩,⟨Z871,(R u101 Z1891 101),(R u57 Z2922 57),Z871⟩⟩,⟨⟨(R u65 Z71 65),Z1123,(R u101 Z2310 101),Z3324⟩,⟨Z499,Z1315,Z2487,Z3854⟩,⟨Z754,(R Z1605 u93 93),(R u101 Z2742 101),Z4142⟩,⟨Z895,(R u101 Z1940 101),(R u121 Z2943 121),Z895⟩⟩,⟨⟨Z290,(R u71 Z1171 71),Z2359,Z3425⟩,⟨(R Z545 u67 67),(R (R Z1365 u28 28) u155 155),(R (R Z2562 u58 58) u178 178),(R (R Z3964 u29 29) u93 93)⟩,⟨Z787,Z1651,Z2798,Z787⟩,⟨Z917,(R u121 (R u106 Z2096 106) 121),(R u121 Z3038 121),Z917⟩⟩,⟨⟨(R u7 Z344 7),(R u120 Z1212 120),(R Z2406 u39 39),Z3612⟩,⟨(R Z596 u74 74),Z1431,(R Z2619 u179 179),Z4002⟩,⟨Z811,(R u36 Z1773 36),(R u120 Z2890 120),Z811⟩,⟨Z958,(R Z2195 u171 171),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z958⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1020,(R u106 Z2250 106),Z3262⟩,⟨(R Z436 u74 74),(R u121 Z1265 121),Z2465,Z3752⟩,⟨(R u7 Z720 7),Z1571,(R u120 Z2674 120),(R (R Z4050 u29 29) u93 93)⟩,⟨Z877,(R u37 Z1907 37),(R u57 Z2926 57),Z877⟩⟩,⟨⟨(R u36 Z157 36),Z1129,(R u101 Z2317 101),Z3352⟩,⟨Z512,(R Z1336 u122 122),(R u57 Z2497 57),Z3941⟩,⟨Z765,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u62 Z2758 62),Z4152⟩,⟨Z902,Z2026,(R u60 (R u57 Z3000 57) 60),Z902⟩⟩,⟨⟨(R u7 Z304 7),Z1182,Z2370,Z3500⟩,⟨Z551,Z1388,Z2583,Z3979⟩,⟨Z794,Z1656,(R (R Z2829 u39 39) u56 56),Z794⟩,⟨Z924,(R u106 Z2148 106),Z3105,Z924⟩⟩,⟨⟨(R u71 Z365 71),Z1219,Z2412,Z3644⟩,⟨Z638,(R Z1442 u124 124),Z2642,Z4012⟩,⟨(R Z833 u145 145),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u120 Z2896 120),(R Z833 u145 145)⟩,⟨(R Z969 u67 67),Z2217,Z3225,(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1050,(R (R Z2274 u100 100) u124 124),Z3300⟩,⟨Z451,(R u121 Z1277 121),Z2475,Z3810⟩,⟨(R Z728 u143 143),(R Z1579 u29 29),(R (R Z2697 u100 100) u124 124),(R (R Z4060 u29 29) u93 93)⟩,⟨Z881,(R u37 Z1913 37),(R u121 Z2935 121),Z881⟩⟩,⟨⟨(R u36 Z161 36),(R u7 Z1145 7),Z2329,Z3385⟩,⟨Z525,(R (R Z1340 u74 74) u122 122),(R u121 Z2519 121),Z3945⟩,⟨Z772,Z1634,(R u62 Z2773 62),Z772⟩,⟨Z906,(R u120 Z2053 120),(R u57 Z3010 57),Z906⟩⟩,⟨⟨(R u71 Z330 71),Z1193,Z2383,Z3519⟩,⟨(R (R Z571 u28 28) u140 140),Z1392,(R Z2591 u122 122),(R (R Z3983 u29 29) u93 93)⟩,⟨Z798,(R u36 Z1724 36),(R u120 Z2837 120),Z798⟩,⟨(R Z938 u3 3),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u57 Z3116 57),(R Z938 u3 3)⟩⟩,⟨⟨(R u71 Z369 71),(R u120 Z1223 120),Z2420,Z3663⟩,⟨Z665,Z1537,Z2646,Z4019⟩,⟨(R u65 Z851 65),(R (R u36 Z1840 36) u164 164),(R u120 Z2906 120),(R u65 Z851 65)⟩,⟨Z976,Z2221,(R (R Z3233 u64 64) u191 191),Z976⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1073 u69 69) u93 93),(R u37 Z2284 37),Z3318⟩,⟨(R Z462 u42 42),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2483,Z3821⟩,⟨(R u71 Z745 71),Z1588,(R u37 Z2712 37),Z4073⟩,⟨Z887,(R u101 Z1936 101),(R u121 Z2939 121),Z887⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u71 Z1161 71),(R u62 Z2345 62),Z3412⟩,⟨Z535,Z1358,(R u121 Z2532 121),Z3955⟩,⟨Z777,Z1639,Z2786,Z777⟩,⟨Z910,(R u57 Z2076 57),(R u57 Z3014 57),Z910⟩⟩,⟨⟨(R u7 Z340 7),(R Z1205 u56 56),Z2392,Z3551⟩,⟨Z581,Z1423,Z2613,Z3993⟩,⟨Z802,(R u106 Z1756 106),Z2847,Z802⟩,⟨Z948,Z2188,(R (R Z3155 u93 93) u126 126),Z948⟩⟩,⟨⟨(R u1 Z389 1),(R u120 Z1227 120),Z2435,Z3670⟩,⟨(R Z700 u74 74),(R (R Z1550 u93 93) u126 126),Z2651,Z4033⟩,⟨Z865,(R (R u36 Z1844 36) u164 164),(R u120 Z2910 120),Z865⟩,⟨(R (R Z995 u28 28) u148 148),(R u60 Z2229 60),Z3240,(R (R Z995 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1017,(R u36 Z2241 36),Z3259⟩,⟨(R u65 Z424 65),(R u57 Z1245 57),(R (R Z2461 u64 64) u176 176),Z3742⟩,⟨(R u7 Z713 7),Z1560,(R u60 Z2662 60),Z4044⟩,⟨Z873,(R u101 Z1892 101),(R u57 Z2923 57),Z873⟩⟩,⟨⟨Z141,Z1124,(R u101 Z2311 101),Z3327⟩,⟨Z500,Z1316,Z2488,Z3866⟩,⟨Z758,Z1606,(R u101 Z2746 101),Z4146⟩,⟨Z897,(R u101 Z1941 101),(R u121 Z2944 121),Z897⟩⟩,⟨⟨Z293,(R u71 Z1172 71),(R u106 Z2362 106),Z3427⟩,⟨Z546,(R (R Z1366 u28 28) u155 155),(R (R Z2563 u58 58) u178 178),Z3972⟩,⟨Z788,Z1653,Z2806,Z788⟩,⟨Z919,(R u121 (R u106 Z2100 106) 121),(R u121 Z3039 121),Z919⟩⟩,⟨⟨(R u71 Z361 71),Z1213,(R Z2408 u39 39),Z3613⟩,⟨(R Z598 u74 74),Z1432,(R Z2620 u179 179),Z4009⟩,⟨(R u1 Z814 1),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u120 Z2891 120),(R u1 Z814 1)⟩,⟨Z961,Z2201,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z961⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1021,(R u106 Z2253 106),Z3263⟩,⟨Z441,(R u121 Z1270 121),Z2466,Z3753⟩,⟨(R u7 Z722 7),Z1572,Z2677,(R (R Z4057 u29 29) u93 93)⟩,⟨Z878,(R u37 Z1908 37),(R u57 Z2927 57),Z878⟩⟩,⟨⟨Z158,(R u7 Z1135 7),(R u101 Z2320 101),Z3353⟩,⟨(R Z519 u3 3),(R (R Z1337 u74 74) u122 122),(R u57 Z2499 57),Z3942⟩,⟨Z768,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u62 Z2762 62),Z4153⟩,⟨Z903,(R u36 Z2029 36),(R u60 (R u57 Z3001 57) 60),Z903⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1183,(R u106 Z2373 106),Z3501⟩,⟨Z557,Z1389,Z2586,Z3980⟩,⟨Z795,Z1657,(R (R Z2830 u39 39) u56 56),Z795⟩,⟨Z926,(R u106 Z2154 106),(R u62 (R u57 Z3106 57) 62),Z926⟩⟩,⟨⟨(R u71 Z366 71),Z1220,Z2414,Z3645⟩,⟨(R (R Z649 u69 69) u93 93),(R Z1443 u124 124),Z2643,Z4016⟩,⟨(R u65 Z840 65),(R u36 Z1819 36),(R u120 Z2902 120),(R u65 Z840 65)⟩,⟨Z970,Z2218,Z3226,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1056,Z2276,(R u120 Z3310 120)⟩,⟨Z452,(R Z1282 u93 93),Z2477,Z3811⟩,⟨(R u71 Z736 71),Z1584,Z2700,(R (R Z4064 u29 29) u93 93)⟩,⟨Z882,(R u101 Z1933 101),(R u121 Z2936 121),Z882⟩⟩,⟨⟨(R Z162 u3 3),(R u7 Z1146 7),(R u62 Z2332 62),Z3386⟩,⟨Z526,Z1341,(R u121 Z2523 121),Z3952⟩,⟨Z774,Z1635,(R Z2776 u56 56),Z774⟩,⟨Z907,(R u120 Z2057 120),(R u57 Z3011 57),Z907⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1194,Z2385,Z3545⟩,⟨(R (R Z572 u28 28) u140 140),Z1393,(R Z2592 u122 122),Z3984⟩,⟨Z799,(R u36 Z1728 36),(R u120 Z2839 120),Z799⟩,⟨(R Z940 u3 3),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u57 Z3117 57),(R Z940 u3 3)⟩⟩,⟨⟨(R u71 Z370 71),(R u120 Z1224 120),(R Z2430 u103 103),Z3665⟩,⟨Z681,Z1538,Z2647,Z4026⟩,⟨(R u65 Z853 65),(R (R u36 Z1841 36) u164 164),(R u120 Z2907 120),(R u65 Z853 65)⟩,⟨Z982,Z2222,(R (R Z3234 u64 64) u191 191),Z982⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1075 u69 69) u93 93),(R u37 Z2287 37),Z3319⟩,⟨Z493,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2484,Z3823⟩,⟨(R u71 Z746 71),Z1589,(R u37 Z2714 37),Z4074⟩,⟨Z891,(R u101 Z1937 101),(R u121 Z2940 121),Z891⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R u71 Z1163 71),(R u62 Z2349 62),Z3415⟩,⟨Z538,(R (R Z1362 u28 28) u155 155),Z2541,Z3959⟩,⟨Z778,Z1641,(R u120 Z2791 120),Z778⟩,⟨Z911,(R u57 Z2080 57),(R u57 Z3015 57),Z911⟩⟩,⟨⟨(R u7 Z341 7),(R Z1206 u56 56),Z2394,Z3608⟩,⟨Z591,Z1425,(R Z2615 u179 179),Z3994⟩,⟨Z803,(R u106 Z1758 106),Z2850,Z803⟩,⟨Z950,(R Z2191 u171 171),(R u62 Z3166 62),Z950⟩⟩,⟨⟨(R u1 Z395 1),(R u120 Z1228 120),Z2439,Z3689⟩,⟨(R Z701 u74 74),(R (R Z1551 u93 93) u126 126),(R u60 (R u36 Z2655 36) 60),(R (R Z4034 u29 29) u93 93)⟩,⟨Z866,(R u37 Z1875 37),(R u120 Z2911 120),Z866⟩,⟨(R (R Z996 u28 28) u148 148),Z2230,Z3253,(R (R Z996 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1018,(R u60 Z2242 60),Z3260⟩,⟨(R u65 Z427 65),(R u57 Z1250 57),Z2463,Z3745⟩,⟨(R u7 Z714 7),Z1562,(R u36 Z2663 36),Z4045⟩,⟨Z875,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2924 57),Z875⟩⟩,⟨⟨Z155,Z1125,(R u101 Z2313 101),Z3328⟩,⟨Z503,Z1319,(R u57 Z2490 57),Z3868⟩,⟨Z761,Z1614,Z2748,Z4147⟩,⟨Z899,Z2011,(R (R u121 Z2945 121) u122 122),Z899⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1174 71),(R u106 Z2366 106),Z3469⟩,⟨Z547,Z1381,(R (R Z2565 u58 58) u178 178),Z3974⟩,⟨Z790,Z1654,Z2817,Z790⟩,⟨Z921,(R u121 Z2102 121),(R u121 Z3040 121),Z921⟩⟩,⟨⟨(R u71 Z362 71),(R u120 Z1215 120),Z2409,Z3635⟩,⟨Z626,Z1434,Z2627,Z4010⟩,⟨(R u1 Z821 1),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u120 Z2892 120),(R u1 Z821 1)⟩,⟨(R Z964 u67 67),Z2205,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1022,Z2256,(R u120 Z3298 120)⟩,⟨Z443,(R u121 Z1271 121),Z2468,Z3754⟩,⟨(R u7 Z723 7),(R Z1574 u29 29),(R u120 Z2680 120),(R (R Z4058 u29 29) u93 93)⟩,⟨Z879,(R u37 Z1910 37),(R u57 Z2928 57),Z879⟩⟩,⟨⟨(R u36 Z159 36),(R u7 Z1137 7),(R u101 Z2322 101),Z3382⟩,⟨Z522,(R (R Z1338 u74 74) u122 122),(R u57 Z2503 57),Z3943⟩,⟨Z770,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u62 Z2770 62),Z4157⟩,⟨Z904,(R (R Z2035 u39 39) u56 56),(R u60 (R u57 Z3002 57) 60),Z904⟩⟩,⟨⟨(R u71 Z320 71),Z1184,(R Z2379 u126 126),Z3505⟩,⟨(R (R Z569 u28 28) u140 140),Z1390,(R Z2588 u122 122),Z3981⟩,⟨Z796,Z1658,(R u120 Z2833 120),Z796⟩,⟨Z932,(R (R u106 Z2164 106) u122 122),(R u62 (R u57 Z3110 57) 62),Z932⟩⟩,⟨⟨(R u71 Z367 71),(R u120 Z1221 120),Z2415,Z3651⟩,⟨(R (R Z651 u69 69) u93 93),(R Z1444 u124 124),Z2644,Z4017⟩,⟨(R u65 Z843 65),(R u36 Z1822 36),(R u120 Z2903 120),(R u65 Z843 65)⟩,⟨Z971,Z2219,Z3231,Z971⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1070 u69 69) u93 93),(R u37 Z2278 37),(R (R Z3313 u124 124) u126 126)⟩,⟨Z454,Z1288,Z2479,Z3813⟩,⟨(R u71 Z739 71),Z1585,(R u37 Z2703 37),Z4071⟩,⟨Z883,(R u101 Z1934 101),(R u121 Z2937 121),Z883⟩⟩,⟨⟨Z181,(R u7 Z1148 7),(R u62 Z2339 62),Z3388⟩,⟨Z529,Z1353,(R u121 Z2525 121),Z3953⟩,⟨Z775,Z1636,(R u120 Z2780 120),Z775⟩,⟨Z908,(R (R Z2059 u100 100) u103 103),(R u57 Z3012 57),Z908⟩⟩,⟨⟨Z334,Z1196,Z2388,Z3547⟩,⟨Z577,Z1421,(R Z2593 u122 122),Z3991⟩,⟨Z800,(R (R Z1737 u33 33) u42 42),(R u120 Z2841 120),Z800⟩,⟨Z945,(R (R u106 (R Z2169 u74 74) 106) u122 122),(R u121 Z3142 121),Z945⟩⟩,⟨⟨Z386,Z1225,(R Z2432 u103 103),Z3666⟩,⟨Z694,Z1540,(R u60 Z2649 60),Z4028⟩,⟨Z859,(R (R u36 Z1842 36) u164 164),(R u120 Z2908 120),Z859⟩,⟨(R (R Z992 u28 28) u148 148),Z2223,(R (R Z3235 u64 64) u191 191),(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1076,(R u37 Z2290 37),Z3321⟩,⟨Z496,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2485,Z3824⟩,⟨(R u71 Z748 71),Z1597,(R u101 Z2736 101),Z4078⟩,⟨Z892,(R u101 Z1938 101),(R u121 Z2941 121),Z892⟩⟩,⟨⟨Z284,(R u71 Z1167 71),(R Z2351 u42 42),Z3420⟩,⟨(R Z540 u67 67),(R (R Z1363 u28 28) u155 155),Z2548,Z3962⟩,⟨Z779,Z1642,(R u120 Z2792 120),Z779⟩,⟨Z913,(R (R Z2086 u33 33) u42 42),(R u121 Z3036 121),Z913⟩⟩,⟨⟨(R u7 Z342 7),Z1209,Z2401,Z3609⟩,⟨(R Z593 u74 74),Z1426,(R Z2616 u179 179),Z3998⟩,⟨Z804,(R (R Z1761 u97 97) u100 100),(R Z2858 u103 103),Z804⟩,⟨Z952,(R Z2193 u171 171),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z952⟩⟩,⟨⟨(R u1 Z396 1),Z1235,(R (R Z2456 u64 64) u176 176),Z3690⟩,⟨(R Z704 u74 74),Z1553,(R u60 Z2656 60),Z4035⟩,⟨Z868,(R u37 Z1885 37),(R u57 Z2919 57),Z868⟩,⟨Z999,(R u60 (R u36 Z2231 36) 60),Z3256,Z999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1019,(R u60 (R u36 Z2243 36) 60),Z3261⟩,⟨(R u65 Z431 65),(R u57 Z1251 57),Z2464,Z3746⟩,⟨(R u7 Z716 7),Z1563,(R u60 (R u36 Z2667 36) 60),Z4049⟩,⟨Z876,(R u37 Z1906 37),(R u57 Z2925 57),Z876⟩⟩,⟨⟨(R u36 Z156 36),Z1128,(R u101 Z2316 101),Z3351⟩,⟨Z509,Z1325,(R u57 Z2493 57),Z3940⟩,⟨Z764,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2753,Z4148⟩,⟨Z901,(R u36 Z2022 36),Z2999,Z901⟩⟩,⟨⟨(R Z298 u69 69),(R u71 Z1175 71),(R u106 Z2368 106),Z3488⟩,⟨Z548,Z1384,Z2573,Z3975⟩,⟨Z791,Z1655,Z2824,Z791⟩,⟨Z922,(R u121 Z2106 121),(R u121 Z3041 121),Z922⟩⟩,⟨⟨(R u71 Z364 71),(R u120 Z1217 120),Z2411,Z3641⟩,⟨Z632,Z1437,Z2641,Z4011⟩,⟨(R u1 Z825 1),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u120 Z2895 120),(R u1 Z825 1)⟩,⟨(R Z966 u67 67),Z2214,Z3211,(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1047 u5 5) u29 29),(R u106 Z2262 106),(R u120 Z3299 120)⟩,⟨Z446,(R u121 Z1276 121),Z2470,Z3756⟩,⟨(R u7 Z725 7),(R Z1577 u29 29),(R u120 Z2686 120),(R (R Z4059 u29 29) u93 93)⟩,⟨Z880,(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z880⟩⟩,⟨⟨(R u36 Z160 36),(R u7 Z1139 7),Z2325,Z3384⟩,⟨Z523,(R (R Z1339 u74 74) u122 122),(R u121 Z2516 121),(R (R Z3944 u29 29) u93 93)⟩,⟨Z771,Z1633,(R u62 Z2771 62),Z4161⟩,⟨Z905,(R u120 Z2051 120),(R u60 (R u57 Z3003 57) 60),Z905⟩⟩,⟨⟨(R u71 Z321 71),Z1187,Z2382,Z3506⟩,⟨(R (R Z570 u28 28) u140 140),Z1391,(R Z2589 u122 122),Z3982⟩,⟨Z797,Z1712,(R u120 Z2834 120),Z797⟩,⟨Z935,(R (R u106 (R Z2166 u74 74) 106) u122 122),(R u62 (R u57 Z3111 57) 62),Z935⟩⟩,⟨⟨(R u71 Z368 71),Z1222,Z2418,Z3661⟩,⟨Z652,(R Z1445 u124 124),Z2645,(R (R Z4018 u29 29) u93 93)⟩,⟨(R u65 Z849 65),(R (R u36 Z1839 36) u164 164),(R u120 Z2904 120),(R u65 Z849 65)⟩,⟨Z973,Z2220,(R (R Z3232 u64 64) u191 191),Z973⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1072 u69 69),(R u37 Z2281 37),Z3317⟩,⟨Z457,Z1296,Z2482,Z3820⟩,⟨(R u71 Z742 71),Z1586,(R u37 Z2706 37),Z4072⟩,⟨Z884,(R u101 Z1935 101),(R u121 Z2938 121),Z884⟩⟩,⟨⟨Z184,(R u7 Z1149 7),(R u62 Z2343 62),Z3390⟩,⟨Z531,Z1355,(R u121 Z2529 121),Z3954⟩,⟨Z776,Z1638,(R u120 Z2783 120),Z776⟩,⟨Z909,Z2064,(R u57 Z3013 57),Z909⟩⟩,⟨⟨(R u7 Z339 7),Z1199,Z2389,Z3550⟩,⟨Z579,Z1422,Z2594,Z3992⟩,⟨Z801,(R u106 Z1755 106),Z2843,Z801⟩,⟨Z947,Z2170,(R u121 Z3143 121),Z947⟩⟩,⟨⟨Z387,(R u120 Z1226 120),(R Z2434 u103 103),Z3668⟩,⟨(R Z699 u74 74),Z1543,(R u36 Z2650 36),Z4029⟩,⟨Z864,(R (R u36 Z1843 36) u164 164),(R u120 Z2909 120),Z864⟩,⟨(R (R Z994 u28 28) u148 148),(R u36 Z2228 36),(R (R Z3236 u64 64) u191 191),(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1089,(R u101 Z2304 101),Z3322⟩,⟨Z497,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2486,Z3825⟩,⟨(R u71 Z749 71),Z1598,(R u101 Z2740 101),Z4141⟩,⟨Z894,(R u101 Z1939 101),(R u121 Z2942 121),Z894⟩⟩,⟨⟨Z287,(R u71 Z1169 71),(R u106 Z2356 106),Z3424⟩,⟨(R Z541 u67 67),(R (R Z1364 u28 28) u155 155),Z2560,Z3963⟩,⟨Z780,Z1647,(R u120 Z2795 120),Z780⟩,⟨Z914,(R u121 (R u106 Z2093 106) 121),(R u121 Z3037 121),Z914⟩⟩,⟨⟨(R u7 Z343 7),Z1210,(R Z2404 u39 39),Z3610⟩,⟨(R Z595 u74 74),Z1428,(R Z2618 u179 179),(R (R Z4001 u29 29) u93 93)⟩,⟨Z805,Z1765,(R u120 Z2888 120),Z805⟩,⟨Z954,(R Z2194 u171 171),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z954⟩⟩,⟨⟨(R u1 Z401 1),(R u57 Z1239 57),(R (R Z2458 u64 64) u176 176),Z3701⟩,⟨Z705,Z1558,(R u36 Z2657 36),Z4042⟩,⟨Z869,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2920 57),Z869⟩,⟨Z1002,(R u36 Z2232 36),Z3257,Z1002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
