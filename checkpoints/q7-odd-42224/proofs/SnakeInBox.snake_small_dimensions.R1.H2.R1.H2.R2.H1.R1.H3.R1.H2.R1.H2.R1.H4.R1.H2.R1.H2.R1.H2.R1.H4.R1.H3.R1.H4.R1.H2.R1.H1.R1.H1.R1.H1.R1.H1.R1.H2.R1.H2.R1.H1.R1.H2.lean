import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3506485) (lf 548899) (lf 548899)) (node (lf 106113677910173) (lf 139652204838996) (lf 106113677910173) (lf 106113677910173)) (lf 106115691389089) (lf 876643)) (node (node (lf 9887797121271134814221) (lf 3457383) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 126455045701766) (lf 1794253) (lf 15906726061)) (node (node (lf 15944596496389) (lf 16912539772) (lf 15944596496389) (lf 15944596496389)) (lf 4228243495) (lf 51132995624981) (lf 8389615723)) (node (node (lf 50031738724379) (lf 13087703092) (lf 50031738724379) (lf 50031738724379)) (lf 7986274327) (lf 68725987057741) (lf 3457285))) (node (node (node (lf 4630585349) (lf 3473729) (lf 4630585349) (lf 4630585349)) (lf 8265006124671624773784) (lf 5167980613) (lf 1892455)) (node (node (lf 1433745) (lf 3539315) (lf 1433745) (lf 1433745)) (lf 10920940892388331913224) (lf 14027432133) (lf 16040943791)) (node (node (lf 117108525703317) (lf 126454038577176) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622121) (lf 122060287918278) (lf 16846119099)) (node (node (lf 88521223397517) (lf 123157785346106) (lf 88521223397517) (lf 88521223397517)) (lf 105015911211163) (lf 139103322218653) (lf 3358995))) (node (node (node (lf 7231862348606289805445) (lf 3260747) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15235113123) (lf 1646665) (lf 7047274537)) (node (node (lf 5436219409) (lf 3473791) (lf 5436219409) (lf 5436219409)) (lf 1053937981860438178) (lf 1695943) (lf 130857723101360)) (node (node (lf 10256524826167014998022) (lf 138548935098396) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 434227) (lf 1777865) (lf 2089087)) (node (node (lf 2080595991) (lf 1695811) (lf 2080595991) (lf 2080595991)) (lf 4362592287) (lf 15101321435) (lf 3326235))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (lf 3557072901) (lf 8560262142083443769540) (lf 15906726059)) (node (node (lf 5570256915) (lf 12886007872) (lf 5570256915) (lf 5570256915)) (lf 130303739125901) (lf 15101206673) (lf 2056371)) (node (node (lf 88520954929301) (lf 98967589650476) (lf 88520954929301) (lf 88520954929301)) (lf 169328347856932) (lf 14832853203) (lf 70927023841377)) (node (node (lf 18144022470681) (lf 126457259802696) (lf 18144022470681) (lf 18144022470681)) (lf 140200551866543) (lf 70925010313249) (lf 3506473)))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1335429) (lf 1335429)) (node (lf 123708011454623) (lf 138553901154406) (lf 123708011454623) (lf 123708011454623)) (lf 106115221553312) (lf 15772475619)) (node (node (lf 95118293049477) (lf 3342701) (lf 95118293049477) (lf 95118293049477)) (lf 57727112241189) (lf 1794243) (lf 15906480301)) (node (node (lf 46730922074117) (lf 10200875032) (lf 46730922074117) (lf 46730922074117)) (lf 12819243183) (lf 51132995510293) (lf 8523833435)) (node (node (lf 102815008792731) (lf 116560312827956) (lf 102815008792731) (lf 102815008792731)) (lf 1396180759026647062) (lf 68725718556701) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (lf 1335331) (lf 5704884293) (lf 108203214782563847118798886)) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (lf 32438613270563) (lf 15906480325) (lf 140203773485287)) (node (node (lf 99516339626117) (lf 94568469331996) (lf 99516339626117) (lf 99516339626117)) (lf 35737416572945) (lf 122059885166742) (lf 70926889492573)) (node (node (lf 88521223348365) (lf 12885450816) (lf 88521223348365) (lf 88521223348365)) (lf 138001260044443) (lf 139103053652125) (lf 3227927))) (node (node (node (lf 319495) (lf 3227987) (lf 319495) (lf 319495)) (lf 29139809902627) (lf 44535120437257) (lf 15638257865)) (node (node (lf 14026940557) (lf 10201653272) (lf 14026940557) (lf 14026940557)) (lf 26941055131685) (lf 53331750395977) (lf 974947)) (node (node (lf 711652314142883974) (lf 12482723880) (lf 711652314142883974) (lf 711652314142883974)) (lf 483379) (lf 14564368585) (lf 115457138711704186634747998)) (node (node (lf 6375858207) (lf 15033172035) (lf 6375858207) (lf 6375858207)) (lf 4228341807) (lf 140202833862815) (lf 3490077))) (node (node (node (lf 79791760605864921497911300) (lf 3440993) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 94569074278532) (lf 8560262142083443769480) (lf 16846250155)) (node (node (lf 12013707411) (lf 13422362631) (lf 12013707411) (lf 12013707411)) (lf 792728653582860428) (lf 5704933395) (lf 137454121795762)) (node (node (lf 119307817394325) (lf 13087637548) (lf 119307817394325) (lf 119307817394325)) (lf 169328347742228) (lf 14698569883) (lf 3162371)) (node (node (lf 18143888220177) (lf 14228774996) (lf 18143888220177) (lf 18143888220177)) (lf 1144019321196232862) (lf 106390194929471084095471648) (lf 3260715)))) (node (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 680003) (lf 7315677253)) (node (node (lf 139271) (lf 3285391) (lf 139271) (lf 139271)) (lf 26940786647049) (lf 5436448837) (lf 69826438324327)) (node (node (lf 83417800140907063963435012) (lf 105563317338136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452267) (lf 12544200348022960848916) (lf 17114833147)) (node (node (lf 120409073885339) (lf 139650057355316) (lf 120409073885339) (lf 120409073885339)) (lf 12953526425) (lf 139103053766869) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3408201) (lf 11074084997) (lf 11074084997)) (lf 2886000675) (lf 918844288368394372) (lf 128108608643271)) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (lf 96218878664867) (lf 15906480269) (lf 16040960233)) (node (node (lf 7822122132367603810436) (lf 10469531676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702701) (lf 48933972287513) (lf 1711436586065690716)) (node (node (lf 990879889489084564) (lf 13893107776) (lf 990879889489084564) (lf 990879889489084564)) (lf 1126004372998013082) (lf 9298154428528259072156) (lf 3408153))) (node (node (node (lf 1368199) (lf 3473749) (lf 1368199) (lf 1368199)) (lf 29140078370853) (lf 99135754527523827993837576) (lf 7449976939)) (node (node (lf 14027071633) (lf 1105960) (lf 14027071633) (lf 14027071633)) (lf 11068532859376786292772) (lf 12396576851988690042896) (lf 1007699)) (node (node (lf 48929945346069) (lf 13422362664) (lf 48929945346069) (lf 48929945346069)) (lf 3959840787) (lf 14564270233) (lf 115457138711701987074490430)) (node (node (lf 14966595743) (lf 16912449603) (lf 14966595743) (lf 14966595743)) (lf 69823216705567) (lf 9371954918371161129118) (lf 3391779))) (node (node (node (lf 684626317392527492) (lf 3375461) (lf 684626317392527492) (lf 684626317392527492)) (lf 2751782947) (lf 745549) (lf 7315742765)) (node (node (lf 12013756563) (lf 1695879) (lf 12013756563) (lf 12013756563)) (lf 1062944631225090188) (lf 14295916691) (lf 15638143161)) (node (node (lf 7969714099905612644488) (lf 116559775957036) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167217918100) (lf 68725987057755) (lf 3252619)) (node (node (lf 53330676293661) (lf 15436734566) (lf 53330676293661) (lf 53330676293661)) (lf 70922862583841) (lf 123709890961569) (lf 3440941)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (lf 123705863905425) (lf 1728707) (lf 1603340847951921188)) (node (node (lf 647215) (lf 3359091) (lf 647215) (lf 647215)) (lf 10920940892388331929636) (lf 7315497029) (lf 13503516619794991923246)) (node (node (lf 99516339626131) (lf 10201194520) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 972894631594852500) (lf 17114816747)) (node (node (lf 1286173) (lf 109963645616186) (lf 1286173) (lf 1286173)) (lf 11585104751532957909034) (lf 139103322218709) (lf 3293455))) (node (node (node (lf 13221601413) (lf 3539273) (lf 13221601413) (lf 13221601413)) (lf 11476967587) (lf 12027628456416746422278) (lf 1071984270166769830)) (node (node (lf 3288473609) (lf 3359103) (lf 3288473609) (lf 3288473609)) (lf 129205167038635) (lf 647239) (lf 15906709713)) (node (node (lf 7822230220957885309060) (lf 13892812828) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879686289) (lf 14564368537) (lf 16980590828)) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (lf 35738356244527) (lf 69825498701855) (lf 3522841))) (node (node (node (lf 40133852209157) (lf 3490139) (lf 40133852209157) (lf 40133852209157)) (lf 3557105701) (lf 119311039013063) (lf 7449960491)) (node (node (lf 1543675923) (lf 12080701492) (lf 1543675923) (lf 1543675923)) (lf 97318390292621) (lf 123709085556881) (lf 679987)) (node (node (lf 10330573015638421454868) (lf 15033172008) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12550824099) (lf 6107586587) (lf 140204511707326)) (node (node (lf 12819095703) (lf 13422420040) (lf 12819095703) (lf 12819095703)) (lf 106115691405471) (lf 53332690051105) (lf 3375401))) (node (node (node (lf 24740152582149) (lf 3506533) (lf 24740152582149) (lf 24740152582149)) (lf 6912532515) (lf 876611) (lf 7315497005)) (node (node (lf 29138736029715) (lf 15033491552) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 1744981) (lf 15571026104)) (node (node (lf 1269787) (lf 139649520484396) (lf 1269787) (lf 1269787)) (lf 4228276247) (lf 68725718605853) (lf 3326211)) (node (node (lf 53330676293649) (lf 17047347326) (lf 53330676293649) (lf 53330676293649)) (lf 1441222253865320480) (lf 1013431976446263456) (lf 3375413))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863954589) (lf 126458870415456) (lf 123705863954589) (lf 123705863954589)) (lf 106115624272048) (lf 811043)) (node (node (lf 95117487743109) (lf 3506535) (lf 95117487743109) (lf 95117487743109)) (lf 126455515504774) (lf 1925325) (lf 139104127639725)) (node (node (lf 29139004497941) (lf 17046683655) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 46734814781461) (lf 8389615707)) (node (node (lf 10404224882845128286226) (lf 109963242962996) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1396149972701069334) (lf 68725987057693) (lf 3482023))) (node (node (node (lf 2483134469) (lf 3506497) (lf 2483134469) (lf 2483134469)) (lf 8265006124671624773776) (lf 5704851525) (lf 57731273252903)) (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (lf 1400875) (lf 14832771277) (lf 17114718439)) (node (node (lf 99516071190661) (lf 138548666662936) (lf 99516071190661) (lf 99516071190661)) (lf 35737416605737) (lf 122060287918230) (lf 9372081034554964132026)) (node (node (lf 121506840682651) (lf 126456320278586) (lf 121506840682651) (lf 121506840682651)) (lf 138001528610987) (lf 139103053717709) (lf 3195157))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (lf 8338730055520019054755) (lf 40136939708425) (lf 57731273269289)) (node (node (lf 82209907429036952849055752) (lf 3506559) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1053944579064430763) (lf 1827023) (lf 130857454665904)) (node (node (lf 10268893331) (lf 139648446742556) (lf 10268893331) (lf 10268893331)) (lf 3959857203) (lf 1777817) (lf 70927023726655)) (node (node (lf 4228112411) (lf 1695939) (lf 4228112411) (lf 4228112411)) (lf 8523358271) (lf 140202833862875) (lf 3375389))) (node (node (node (lf 40134926082057) (lf 3342687) (lf 40134926082057) (lf 40134926082057)) (lf 99517413499043) (lf 7969930299079227113608) (lf 16846282987)) (node (node (lf 82814444134824463330082835) (lf 1597447) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318390243469) (lf 8265082710607389065360) (lf 1859795)) (node (node (lf 101715094462613) (lf 102266124582956) (lf 101715094462613) (lf 101715094462613)) (lf 169328347856916) (lf 16846135515) (lf 70927023841345)) (node (node (lf 35736342749209) (lf 138551887888456) (lf 35736342749209) (lf 35736342749209)) (lf 140200551866527) (lf 70925010214945) (lf 3522857)))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 1597573) (lf 1597573)) (node (lf 88521223381137) (lf 139653412798566) (lf 88521223381137) (lf 88521223381137)) (lf 1597507) (lf 15504007331)) (node (node (lf 112711552966797) (lf 3211631) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663433) (lf 1925339) (lf 139104127393965)) (node (node (lf 46732801155093) (lf 94568200896536) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 12544200349672429731908) (lf 8523833403)) (node (node (lf 120407194837147) (lf 123157382692916) (lf 120407194837147) (lf 120407194837147)) (lf 1396180759831953430) (lf 123709890978005) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (lf 2617548835) (lf 5704818693) (lf 108203214755541699262988326)) (node (node (lf 1695903) (lf 3375485) (lf 1695903) (lf 1695903)) (lf 58827831877675) (lf 13758931085) (lf 140203773485231)) (node (node (lf 117108525670533) (lf 98966515908636) (lf 117108525670533) (lf 117108525670533)) (lf 11215841098488869093392) (lf 1777753) (lf 14020102025499227553884)) (node (node (lf 121506840682645) (lf 13087801408) (lf 121506840682645) (lf 121506840682645)) (lf 855786745484361882) (lf 9298167940976811344076) (lf 3277079))) (node (node (node (lf 581639) (lf 3375445) (lf 581639) (lf 581639)) (lf 2751766563) (lf 48933166948361) (lf 15638257865)) (node (node (lf 10805715081) (lf 10469212167) (lf 10805715081) (lf 10805715081)) (lf 59926672416811) (lf 53331750395921) (lf 974931)) (node (node (lf 1253401) (lf 12885426216) (lf 1253401) (lf 1253401)) (lf 417827) (lf 14564368537) (lf 115457138711704186634747966)) (node (node (lf 10805829787) (lf 15033983072) (lf 10805829787) (lf 10805829787)) (lf 4228341791) (lf 17114587355) (lf 3522845))) (node (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (lf 98967120789636) (lf 8560262142083443753096) (lf 9224444023324234498218)) (node (node (lf 14161191059) (lf 13422878792) (lf 14161191059) (lf 14161191059)) (lf 1062946280693907620) (lf 12470404363979179180050) (lf 8523800679)) (node (node (lf 119309428007061) (lf 109962706092076) (lf 119309428007061) (lf 119309428007061)) (lf 101716973740181) (lf 9224371956933029675162) (lf 3187075)) (node (node (lf 35736342732825) (lf 15033172047) (lf 35736342732825) (lf 35736342732825)) (lf 1581121) (lf 106390194929471083827036192) (lf 3309867)))) (node (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (lf 123705863938193) (lf 811075) (lf 7315677221)) (node (node (lf 253969) (lf 3309935) (lf 253969) (lf 253969)) (lf 57727649128485) (lf 6241787981) (lf 61030076833839)) (node (node (lf 86321931657363) (lf 10201096216) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 12544200349672429617172) (lf 16980599019)) (node (node (lf 120409073868947) (lf 105565599039546) (lf 120409073868947) (lf 120409073868947)) (lf 105565532881048) (lf 121510733455517) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3424585) (lf 13221568645) (lf 13221568645)) (lf 6644129827) (lf 954873085387358340) (lf 1071984270166999238)) (node (node (lf 3288473613) (lf 3473789) (lf 3288473613) (lf 3288473613)) (lf 102816082665643) (lf 8707854109071898083468) (lf 16040960177)) (node (node (lf 7822230220957885309074) (lf 13087506460) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953460911) (lf 53332287234073) (lf 1711438235534458972)) (node (node (lf 990879889489084556) (lf 116561118134336) (lf 990879889489084556) (lf 990879889489084556)) (lf 1126002723126591642) (lf 9298167940976408625308) (lf 3424537))) (node (node (node (lf 1630343) (lf 3490133) (lf 1630343) (lf 1630343)) (lf 24741763391493) (lf 99135754527527676485877768) (lf 7315742819)) (node (node (lf 14027202705) (lf 11543085063) (lf 14027202705) (lf 14027202705)) (lf 11068532859376786292748) (lf 12396644407632502292496) (lf 1007667)) (node (node (lf 48930482233367) (lf 647208) (lf 48930482233367) (lf 48930482233367)) (lf 12550840499) (lf 1794139) (lf 115457101795695841518534718)) (node (node (lf 10671579287) (lf 16913031292) (lf 10671579287) (lf 10671579287)) (lf 8523341871) (lf 1843297) (lf 3424547))) (node (node (node (lf 900799099506311300) (lf 3391845) (lf 900799099506311300) (lf 900799099506311300)) (lf 3154452519) (lf 876621) (lf 68726792478765)) (node (node (lf 14161240211) (lf 14227767303) (lf 14161240211) (lf 14161240211)) (lf 1062946280693858444) (lf 1794259) (lf 1900760)) (node (node (lf 7969822190145161576596) (lf 123156845821996) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 828761849185206420) (lf 53332555816989) (lf 3260675)) (node (node (lf 35736342700049) (lf 16912449615) (lf 35736342700049) (lf 35736342700049)) (lf 70922862469153) (lf 1013431976714764496) (lf 3457325)))) (node (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (lf 123708011454617) (lf 1859779) (lf 1603338648525766692)) (node (node (lf 9961593105864873607174) (lf 3391859) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 89464347790445215167578120) (lf 5167947789) (lf 13503584176538449985582)) (node (node (lf 117110136283283) (lf 13892780056) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 990910679573102740) (lf 17114816731)) (node (node (lf 10478164982626875818004) (lf 12482895930) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 11585104751532957909018) (lf 123709890928797) (lf 3326223))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (lf 15235063971) (lf 12027736546106338197510) (lf 1071983720075411622)) (node (node (lf 5435957257) (lf 3383707) (lf 5435957257) (lf 5435957257)) (lf 102816082649251) (lf 778319) (lf 15906709681)) (node (node (lf 1237015) (lf 116558702215196) (lf 1237015) (lf 1237015)) (lf 12953460881) (lf 15101272265) (lf 16980590812)) (node (node (lf 2214846491) (lf 139650862661696) (lf 2214846491) (lf 2214846491)) (lf 35738356244511) (lf 12913153249393756454942) (lf 3195163))) (node (node (node (lf 40134925950981) (lf 3211615) (lf 40134925950981) (lf 40134925950981)) (lf 2751766533) (lf 128107668906183) (lf 16040960235)) (node (node (lf 1812111379) (lf 12482723847) (lf 1812111379) (lf 1812111379)) (lf 130304007577771) (lf 14027432081) (lf 13651140118577370775602)) (node (node (lf 10330573011789929414664) (lf 15435874344) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12550824083) (lf 8255135771) (lf 140204511576254)) (node (node (lf 14966579351) (lf 13893173320) (lf 14966579351) (lf 14966579351)) (lf 140200686117051) (lf 53332690018337) (lf 3408169))) (node (node (node (lf 24740957921293) (lf 3539301) (lf 24740957921293) (lf 24740957921293)) (lf 6912598055) (lf 12175328519692063703106) (lf 68726792233005)) (node (node (lf 46730922074131) (lf 15435874311) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 48933972369477) (lf 15571026104)) (node (node (lf 32437673631771) (lf 102266661453876) (lf 32437673631771) (lf 32437673631771)) (lf 3422871575) (lf 53332555767885) (lf 3350935)) (node (node (lf 87045020344130017658339344) (lf 123159530176596) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11806492703664705503264) (lf 1013430876934635680) (lf 3391797))))) (node (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 106113677910169) (lf 138553498501216) (lf 106113677910169) (lf 106113677910169)) (lf 106115624272032) (lf 7181492323)) (node (node (lf 95118293082253) (lf 3539303) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663461) (lf 1794255) (lf 16980484301)) (node (node (lf 46731190542357) (lf 17046757502) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 51133264076821) (lf 8389615675)) (node (node (lf 10404368998033204142098) (lf 12080242740) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396180759832051750) (lf 68725718556749) (lf 3514795))) (node (node (node (lf 4630618117) (lf 3522881) (lf 4630618117) (lf 4630618117)) (lf 8265006124671624741008) (lf 46734143692805) (lf 61029808365607)) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (lf 32438747504683) (lf 15906513101) (lf 16040911023)) (node (node (lf 117108257235077) (lf 139648178307096) (lf 117108257235077) (lf 117108257235077)) (lf 26941055115281) (lf 118761350283414) (lf 2072701)) (node (node (lf 86322065875085) (lf 138550948364346) (lf 86322065875085) (lf 86322065875085)) (lf 138001528610971) (lf 121510330736797) (lf 3277077))) (node (node (node (lf 73735) (lf 3178833) (lf 73735) (lf 73735)) (lf 1351717) (lf 57729259986953) (lf 7047028777)) (node (node (lf 10805715085) (lf 3539327) (lf 10805715085) (lf 10805715085)) (lf 1053944579064422562) (lf 1958095) (lf 129757943038128)) (node (node (lf 10671562903) (lf 11543085096) (lf 10671562903) (lf 10671562903)) (lf 3557187619) (lf 15101272277) (lf 69827243663455)) (node (node (lf 4228112407) (lf 14227767363) (lf 4228112407) (lf 4228112407)) (lf 69823350956079) (lf 17114603743) (lf 3391773))) (node (node (node (lf 79790579942186610048679940) (lf 3375457) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 99517413499013) (lf 8560226109437932765320) (lf 16040943787)) (node (node (lf 10134659219) (lf 1105987) (lf 10134659219) (lf 10134659219)) (lf 130304007577741) (lf 1728595) (lf 1859763)) (node (node (lf 101715631349911) (lf 105564659515436) (lf 101715631349911) (lf 101715631349911)) (lf 1387137825643986964) (lf 14832853147) (lf 70927023611969)) (node (node (lf 53328528793625) (lf 139651399532616) (lf 53328528793625) (lf 53328528793625)) (lf 864796144299262110) (lf 106390194929471084095537232) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 106113677893785) (lf 139654889193596) (lf 106113677893785) (lf 106113677893785)) (lf 565315) (lf 15772442787)) (node (node (lf 918820095555379332) (lf 3244399) (lf 918820095555379332) (lf 918820095555379332)) (lf 57727649128487) (lf 1053962173398220994) (lf 1135037413930401964)) (node (node (lf 46732801187861) (lf 98966247473176) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 12544200349672429731860) (lf 8255266875)) (node (node (lf 102814874558611) (lf 126455917625396) (lf 102814874558611) (lf 102814874558611)) (lf 12953526453) (lf 139103322218715) (lf 3227913))) (node (node (node (lf 78582687194285503361908741) (lf 3342663) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2885984291) (lf 117111478853765) (lf 108203214782563847118569510)) (node (node (lf 1695919) (lf 3391869) (lf 1695919) (lf 1695919)) (lf 10994736874783114616866) (lf 15906611405) (lf 140203773452463)) (node (node (lf 117110136348821) (lf 102265050841116) (lf 117110136348821) (lf 117110136348821)) (lf 11215908654132681342992) (lf 53332287332425) (lf 1711438235534573676)) (node (node (lf 121506572181645) (lf 109964048269376) (lf 121506572181645) (lf 121506572181645)) (lf 1126004372998078634) (lf 8265136760400524181660) (lf 3326231))) (node (node (node (lf 1122439) (lf 3391829) (lf 1122439) (lf 1122439)) (lf 29140078338083) (lf 99135754527527676485877828) (lf 1908937)) (node (node (lf 11879456905) (lf 10470088732) (lf 11879456905) (lf 11879456905)) (lf 59926403964965) (lf 53331750363153) (lf 974899)) (node (node (lf 18143619768341) (lf 548904) (lf 18143619768341) (lf 18143619768341)) (lf 417811) (lf 15101272265) (lf 115457138711704186634616894)) (node (node (lf 10805829783) (lf 15435874371) (lf 10805829783) (lf 10805829783)) (lf 8523341883) (lf 140202699612319) (lf 3178785))) (node (node (node (lf 110511187370117) (lf 3514795) (lf 110511187370117) (lf 110511187370117)) (lf 98967590576260) (lf 647245) (lf 1941613)) (node (node (lf 10403111059) (lf 1695751) (lf 10403111059) (lf 10403111059)) (lf 8707655931444491223180) (lf 1745107) (lf 1040503)) (node (node (lf 101715631349897) (lf 11543371820) (lf 101715631349897) (lf 101715631349897)) (lf 101716973625493) (lf 1810525) (lf 3195139)) (node (node (lf 53328528777241) (lf 15034081376) (lf 53328528777241) (lf 53328528777241)) (lf 35738356162593) (lf 106390194929469984315408416) (lf 3375405)))) (node (node (node (node (lf 1597603) (lf 3440955) (lf 1597603) (lf 1597603)) (lf 123708011454621) (lf 1614019) (lf 7315431461)) (node (node (lf 647185) (lf 3342703) (lf 647185) (lf 647185)) (lf 57727649128457) (lf 7315529805) (lf 69826438324271)) (node (node (lf 99516071190675) (lf 13087473688) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 990910679573217476) (lf 16980599003)) (node (node (lf 981871590655615122) (lf 12482797626) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 139103053766813) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3457353) (lf 10000375941) (lf 10000375941)) (lf 87650737709102135901454371) (lf 954875284410613892) (lf 1071984270166999206)) (node (node (lf 5435957261) (lf 3506557) (lf 5435957261) (lf 5435957261)) (lf 102815948431523) (lf 1695823) (lf 16040927441)) (node (node (lf 7822230218758660702340) (lf 109961632350236) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751766673) (lf 15101272277) (lf 139105067180253)) (node (node (lf 990878240020267148) (lf 123158187999296) (lf 990878240020267148) (lf 990878240020267148)) (lf 1564735) (lf 1826911) (lf 3473689))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (lf 3020234789) (lf 99135754527527676485861384) (lf 7315742763)) (node (node (lf 7674638256168252833928) (lf 11543830572) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11068532859376786243596) (lf 14027432137) (lf 811091)) (node (node (lf 48929945346057) (lf 1695784) (lf 48929945346057) (lf 48929945346057)) (lf 12148170915) (lf 6376087635) (lf 140203773386943)) (node (node (lf 12819095707) (lf 17046683715) (lf 12819095707) (lf 12819095707)) (lf 8523341855) (lf 53332690051153) (lf 3457315))) (node (node (node (lf 900803497552822404) (lf 3424613) (lf 900803497552822404) (lf 900803497552822404)) (lf 6912548903) (lf 745551) (lf 8389501005)) (node (node (lf 7748434236364146507923) (lf 14228185172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433647) (lf 1728659) (lf 1900728)) (node (node (lf 7969822186296669536392) (lf 126455380754476) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 99517749035156) (lf 68725718605909) (lf 3285391)) (node (node (lf 53328528744465) (lf 16913129596) (lf 53328528744465) (lf 53328528744465)) (lf 1441187619047604256) (lf 1013431976714764448) (lf 3522861)))) (node (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (lf 123708011454609) (lf 1613893) (lf 1603340847549022244)) (node (node (lf 1187975) (lf 3424627) (lf 1187975) (lf 1187975)) (lf 10920940888539839889416) (lf 7315628109) (lf 16040943847)) (node (node (lf 86321931657349) (lf 116558433779736) (lf 86321931657349) (lf 86321931657349)) (lf 26941189365801) (lf 14967054547) (lf 17114816699)) (node (node (lf 10478164982626875768844) (lf 13893058618) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 11585104749883086422042) (lf 139103322218701) (lf 3457297))) (node (node (node (lf 13221666949) (lf 3195211) (lf 13221666949) (lf 13221666949)) (lf 11476983971) (lf 15503794375) (lf 1908841)) (node (node (lf 3288604689) (lf 3408255) (lf 3288604689) (lf 3288604689)) (lf 129205167055019) (lf 909391) (lf 130857723298000)) (node (node (lf 1677910035) (lf 123155772080156) (lf 1677910035) (lf 1677910035)) (lf 864788446912544912) (lf 1843417) (lf 139105000063196)) (node (node (lf 2214846487) (lf 13422362691) (lf 2214846487) (lf 2214846487)) (lf 69823350956091) (lf 12913288357932668928030) (lf 3244315))) (node (node (node (lf 22541666230281) (lf 3244383) (lf 22541666230281) (lf 22541666230281)) (lf 3557138469) (lf 119310502125705) (lf 15906726115)) (node (node (lf 3422724115) (lf 12483354682) (lf 3422724115) (lf 3422724115)) (lf 95119232770189) (lf 15101206729) (lf 2056419)) (node (node (lf 10330573015638421454856) (lf 16912449576) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1482805) (lf 104576584825608357357961242) (lf 140203706269886)) (node (node (lf 14966841503) (lf 116561655005256) (lf 14966841503) (lf 14966841503)) (lf 140200686117039) (lf 53332689952801) (lf 3424553))) (node (node (node (lf 24740957888517) (lf 3359079) (lf 24740957888517) (lf 24740957888517)) (lf 127005338427555) (lf 1695949) (lf 13429788191944845393964)) (node (node (lf 29139004465171) (lf 15436144742) (lf 29139004465171) (lf 29139004465171)) (lf 7449485359) (lf 48933972369429) (lf 2056315)) (node (node (lf 32437539397651) (lf 105565196386356) (lf 32437539397651) (lf 32437539397651)) (lf 4228177943) (lf 68725987057749) (lf 3416479)) (node (node (lf 87046200935750735069642768) (lf 126458065109076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1441222253865205792) (lf 1859683) (lf 3424565))))) (node (node (node (node (node (lf 1204357) (lf 3408183) (lf 1204357) (lf 1204357)) (node (lf 123705863954585) (lf 139653010145376) (lf 123705863954585) (lf 123705863954585)) (lf 106115624206496) (lf 6913024035)) (node (node (lf 112711552868493) (lf 3244397) (lf 112711552868493) (lf 112711552868493)) (lf 22542605918217) (lf 1925327) (lf 16980484269)) (node (node (lf 29138736029701) (lf 85772107743256) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 48933972254741) (lf 8523833451)) (node (node (lf 10404369013426501148690) (lf 13893009460) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1396180759832051734) (lf 51132995575837) (lf 3522821))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (lf 8265006124671490523280) (lf 4899512325) (lf 108203214782563847118798918)) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (lf 58827026571307) (lf 14832738501) (lf 17114718383)) (node (node (lf 117110136316053) (lf 10469310492) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605713) (lf 122060287819926) (lf 70926889607261)) (node (node (lf 121506572230805) (lf 139650460008506) (lf 121506572230805) (lf 121506572230805)) (lf 102816351084699) (lf 139103053717661) (lf 3211543))) (node (node (node (lf 188423) (lf 3211601) (lf 188423) (lf 188423)) (lf 24741763391523) (lf 57729796874309) (lf 1908967)) (node (node (lf 11879456909) (lf 10200743943) (lf 11879456909) (lf 11879456909)) (lf 1417261) (lf 1712209) (lf 1007735)) (node (node (lf 10671546515) (lf 12080021544) (lf 10671546515) (lf 10671546515)) (lf 3557187603) (lf 123709622493337) (lf 69827243663423)) (node (node (lf 6375596055) (lf 14228676692) (lf 6375596055) (lf 6375596055)) (lf 69823350956063) (lf 15101321375) (lf 3440925))) (node (node (node (lf 79791760533807327459983364) (lf 3408225) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 98967590576290) (lf 8560262138234951729288) (lf 15772442795)) (node (node (lf 10403094675) (lf 1597575) (lf 10403094675) (lf 10403094675)) (lf 130303739076749) (lf 6107603027) (lf 1728691)) (node (node (lf 101715631349909) (lf 11543273516) (lf 101715631349909) (lf 101715631349909)) (lf 1387137825643986964) (lf 14967070875) (lf 70926889394241)) (node (node (lf 53330676293663) (lf 14227767375) (lf 53330676293663) (lf 53330676293663)) (lf 1144019871287591070) (lf 106390194929471084095537184) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (lf 123705863938201) (lf 581699) (lf 1053968771877191842)) (node (node (lf 918828891648401540) (lf 3260783) (lf 918828891648401540) (lf 918828891648401540)) (lf 57727112241161) (lf 1679437) (lf 1957999)) (node (node (lf 46732801122309) (lf 102264782405656) (lf 46732801122309) (lf 46732801122309)) (lf 12819226795) (lf 12544182333624451366932) (lf 8255135803)) (node (node (lf 120407060603027) (lf 138550545711156) (lf 120407060603027) (lf 120407060603027)) (lf 12416622745) (lf 123709890977949) (lf 3195149))) (node (node (node (lf 10000343173) (lf 3375433) (lf 10000343173) (lf 10000343173)) (lf 6644080675) (lf 117111747289221) (lf 108203214782563297027211302)) (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994736881380318609451) (lf 14832738445) (lf 9372022478413690945710)) (node (node (lf 117110136283269) (lf 105563585773596) (lf 117110136283269) (lf 117110136283269)) (lf 106114751783085) (lf 53332287332377) (lf 1711438235534573660)) (node (node (lf 720662262378037388) (lf 12885549120) (lf 720662262378037388) (lf 720662262378037388)) (lf 1126004372998078618) (lf 9298167940976811344028) (lf 3375385))) (node (node (node (lf 1237127) (lf 3424597) (lf 1237127) (lf 1237127)) (lf 3557072931) (lf 99135164195684672269221896) (lf 1925227)) (node (node (lf 11879587985) (lf 327687) (lf 11879587985) (lf 11879587985)) (lf 59926672416805) (lf 12396644407632502292552) (lf 1007715)) (node (node (lf 13745439023113) (lf 1597480) (lf 13745439023113) (lf 13745439023113)) (lf 3959840803) (lf 15101272217) (lf 115457138711704186097745982)) (node (node (lf 12819112095) (lf 15436636262) (lf 12819112095) (lf 12819112095)) (lf 69823216705583) (lf 17114587295) (lf 3359011))) (node (node (node (lf 110511187435657) (lf 3539297) (lf 110511187435657) (lf 110511187435657)) (lf 1368103) (lf 630851) (lf 8389501035)) (node (node (lf 12013723795) (lf 1105999) (lf 12013723795) (lf 12013723795)) (lf 1062946280693907596) (lf 14698586323) (lf 974951)) (node (node (lf 6789122479188201341064) (lf 13892943916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167217918116) (lf 53332555817045) (lf 3227907)) (node (node (lf 35736342732817) (lf 15435874383) (lf 35736342732817) (lf 35736342732817)) (lf 70922862583857) (lf 123710025212113) (lf 3391789)))) (node (node (node (node (lf 873787397950718084) (lf 3522875) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677861009) (lf 1630403) (lf 1603340847951921220)) (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (lf 10920688686960707141640) (lf 6241755205) (lf 69826438291503)) (node (node (lf 117108257235091) (lf 109961363914776) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 990910679573217428) (lf 16980598971)) (node (node (lf 981886983952621714) (lf 13087752250) (lf 981886983952621714) (lf 981886983952621714)) (lf 11584834533905444192282) (lf 123709890928845) (lf 3260687))) (node (node (node (lf 11074117765) (lf 3490121) (lf 11074117765) (lf 11074117765)) (lf 11208532131) (lf 1630279) (lf 1044962122311188646)) (node (node (lf 2214731785) (lf 3539325) (lf 2214731785) (lf 2214731785)) (lf 129204227498147) (lf 663631) (lf 16040927409)) (node (node (lf 7822230220957683957892) (lf 10469629980) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953460909) (lf 1777877) (lf 139105000063196)) (node (node (lf 990879889489035404) (lf 126456722931776) (lf 990879889489035404) (lf 990879889489035404)) (lf 4362592315) (lf 69825498701915) (lf 3490073))) (node (node (node (lf 22541666164741) (lf 3359067) (lf 22541666164741) (lf 22541666164741)) (lf 29139809902597) (lf 110514274869385) (lf 7449960547)) (node (node (lf 1204243) (lf 12080021511) (lf 1204243) (lf 1204243)) (lf 97318390292645) (lf 15101206733) (lf 811059)) (node (node (lf 10330320810210796666888) (lf 14227767336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12148170899) (lf 6376087579) (lf 140204511707358)) (node (node (lf 14966579355) (lf 17047249022) (lf 14966579355) (lf 14966579355)) (lf 106115691405487) (lf 70925010329693) (lf 3522851))) (node (node (node (lf 1155085) (lf 3457381) (lf 1155085) (lf 1155085)) (lf 3154436131) (lf 876623) (lf 8389500973)) (node (node (lf 1220629) (lf 15033171975) (lf 1220629) (lf 1220629)) (lf 3288719403) (lf 14698569875) (lf 1769656)) (node (node (lf 7969822190145161576584) (lf 138550008840236) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167217803412) (lf 51133398294557) (lf 3293443)) (node (node (lf 53330676293657) (lf 17046683727) (lf 53330676293657) (lf 53330676293657)) (lf 1441222253865320496) (lf 1013431976714698912) (lf 3309873)))) (node (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (lf 8264866511433774596240) (lf 46734412161093) (lf 1603340847951675428)) (node (node (lf 1302673) (lf 3473779) (lf 1302673) (lf 1302673)) (lf 10920940892388331929608) (lf 7315496973) (lf 17114718443)) (node (node (lf 99516339658901) (lf 123155503644696) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622125) (lf 14967054535) (lf 16846250171)) (node (node (lf 88521223397525) (lf 116560715481146) (lf 88521223397525) (lf 88521223397525)) (lf 94905178124557991190806554) (lf 123709890863261) (lf 3490065))) (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (lf 12013887651) (lf 8486430125394151096454) (lf 7047274569)) (node (node (lf 5436088337) (lf 3441023) (lf 5436088337) (lf 5436088337)) (lf 129205167022243) (lf 1712335) (lf 130857723297968)) (node (node (lf 2080579607) (lf 126454307012636) (lf 2080579607) (lf 2080579607)) (lf 1466419) (lf 15101272217) (lf 16980476124)) (node (node (lf 6375612447) (lf 13423370312) (lf 6375612447) (lf 6375612447)) (lf 4362592303) (lf 12913288357382577569822) (lf 3277083))) (node (node (node (lf 40133852274697) (lf 3277151) (lf 40133852274697) (lf 40133852274697)) (lf 3020201989) (lf 128107668971721) (lf 16846266603)) (node (node (lf 1812127763) (lf 12885426183) (lf 1812127763) (lf 1812127763)) (lf 130303739125925) (lf 14027399313) (lf 2056403)) (node (node (lf 10330573015638421438472) (lf 17046683688) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1387137825643986964) (lf 14967087323) (lf 1148555359906676926)) (node (node (lf 1318945) (lf 123158724870216) (lf 1318945) (lf 1318945)) (lf 140200686117023) (lf 53332555735073) (lf 3457321))) (node (node (node (lf 9887797121270329483268) (lf 3408231) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 95668720124038) (lf 1679555) (lf 16980484331)) (node (node (lf 46732801122323) (lf 16912449543) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 51132995625029) (lf 8523849851)) (node (node (lf 50029725442067) (lf 12080144436) (lf 50029725442067) (lf 50029725442067)) (lf 7986470935) (lf 53332555767837) (lf 3449251)) (node (node (lf 88521357631641) (lf 138552693194836) (lf 88521357631641) (lf 88521357631641)) (lf 106115691389105) (lf 843875) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x117c4eb89f9161a1c4c5c4838f124a257c3428a8b020a283a545c0630a6227e44eb8b5d0e7e281c2b681f716fe057c426ca8b10992e3e30f8b8d959e1f6a5c4c71113ae27e458686850dee108c22f86e1171221dc3c1885114de14ac289856d0e7d2e2622f86e1171209141b74b8b8bfe185a5c4c7110c7a108c5c44b878c7a108c22f871113ae27e458686e1071a0dc41b780f7048a1a145ae873f140e15b45bf88510f0621dc5c4445f8e22275c4fc8b0d0d0a117a5bdc52f03ee0562514c10d10a715fc5bf445f8e221c4c4eb89f91322117c0868a0e8f0b150c379445f8e221c4c4eb89f908be283a3bfc61b0daa143a22fc7110e261c5c4d389d713f22c344c8834306c620043c288530ffa1dfc3e38b87140e28a45bd86f708be153c4924b7b86860d8c400878510a62e1c5038b7b0de62c444f2834306c61ffc3c1887712be108c31e82591713186c2ff864714152e1e2bf8b7f170b27945c1c64d170315043794b7f8a5a2de25bec4d70bf52dee3788b7288bf1bdc37a845f0a7a281a22fc52b0afe07b4289819d083a108c03b84b308be27925bcc4230a25283e4a18a0f0e7d2dde1c88b758a861bda5b7c1ed16dd2dce29e86f296e314c45b7c06302bd2db62a786f696d7042c28748418d161cfa3bac47b0eea21025b4c08b05e52d9e13983c907092d96186823d05892d8e43687b696c328f43d94b5f8ffa1ffc3bf8783116221dc39886cf0c312a0e1a18a78840f081c5414b5d8e7e1ce43898a28844f192c1134b5b8dde09d41c24a73880610241ef8a7296b31c141db872d14b60fda5abc04700920e225aac61916a71b3c3964b518c8209d414c4b4f84ea190c14e4b4d8ece07dc54e872c84db042c1b4426784ce00241364b4b81ce15940ca4b4986a60dba5a3c0cf015d2d162e084f30a412d0e2e187569683077c1fc4b3f87860fda544ca8910212cf62778514967729144554b398dba1d6241dc33b066602ba3b5c76b107611ea59bc34306c12cd62ff8618966722a43b64b0b8dfe1cb2578c8a511611d4639f873b0cfe1a145854227887a2bc437186368443088404f8226816f02e405b83fa8e9f1d44363874e96631c2c1cc4b2f8d9a1b4c3a64b2d8d9e1b4c595c61b165328d41b04b279162213e452884e964b1bb41e6838696471b4c3974b218caa187258fc83d08f51f263c287c88efb1df4426850e963b0f841f180ae963717143ad4b19856a0eca58bc121162b169c276851696271c5c38e8a0c95bb0f5c56e4aff875e0ecc0e78afe962319343794b0f8e221cea586c71316171c542464b0990fa22aa583c3dd07be02ba582ca870a1d2c0e15a82ea96030d6c1ac801695ff0c3c0574afd84c60dd23e2c8af0f892bee1fe8af995820da257bc66d0ada1cda57ac4a9094e1cda579c7110e6d2bc621e852495df1bfc576c6770e592bae382872e95d31b443974ae7912e22ca572c21b0a9e05da571c415082e119a570c36515bf28d430d408d85d20bac258808c95bb0f640574adb90ee225c4284ad990da22d256bc309039e02ba56ac7830ffd2b4e25f84c108d12b462a886fa8f971e243e547f3912e1fca567c8af10e52b361ed83ae8fe319dc16a87f10c3d2b2e3438738894311a423384a108692b262c48730958f1e9c3ddc8a90f751fbe45787ee958b0d5c08a837095332a644264ac387ea0d7c560ca1910391f9645487e4938f271c00b4abf91ea27a40574abd89ba17ea3f8c7f110eb229443a4abb932e237400b47e98f7e22443f44ab9876e292a55bc87d10c92ad652287d89567075c0ca4805900a22ec3d74ab1813611ec3c98aaf915220f2556c9e11557191c3794aa9883a1462553c4a90e7d2a7e2a28a9e954b1c5c551c5a70e752a863888738953f166428b4a9d94b60ff254dc82310d721b443548ad8bce22b454cc8af10cd2a5e276852491730d5c08d8370901f1e24407487d917622e20e9c87d0c5103b60e980ed02912a5645f8809914a2022549c2750c512a461c686f4951f13b429b852090071e244014a8d89da14823fdc7fb151722bc3d848998db61cbc44c8a89917622aa543ca651001045e08b84f10a2d2a162c4872e950708640574a8187221bd253fc8990db501a604d80690f22229c3c54a7d825a0dd253dc08505e51e6e416877b81361dec3cd4a7984a20d8253bc08501a929d612e836094e708440574a718ece29aa537c0f706e129b612c836094d707dc1fc4a6986861cc41b18a67943e22c2532c78510a5298e1a1836294c30bcc17782390589297e52d83f894bb07dc1fc872f14b7207452cc8af1159295e29b86f694ab152c37b4a5389c217da528c6ef0bfe095413a86190c52293e4388a4d917621f2525c6ef064609d41fa8a49870a291e40d8a4591762012521c6b701a92906003801104d128fe11d860e947b229440f4a3b833a066c03e817d02f628e6001809b0eda22a43c9477180061dbe3b8876e946f186451ac7ff1467225c43b4a3189e614a2517c34106c520963c48824945b16442d1848c945722bc4264a298b1a16742464a27813e02841f24a2581ee0dd2511c00308f61dbc451883e9443166439b4a1f8efe1ff250ec7050e59286e4028386943322bc3fd4a1787420bba109c7190e361232101c213040602ba50ac999133e284e211850a942309d431486d70709283e2ca85a90919) (ReplayFast.packedGroup 6 0x10ea21cc4b9087110ee207843a8873103c21c448d91ce123200ac0150919002e005848c8027004c24640179396005a44ec9d3002d226e48a8016912f26ac00b48919302005a447c9cf002d2206499801690db275c00b4861929e005a42cc969002d215e4df80169093270c00b481991c6005a244c489002d105e20b80168817102c00b44198832005a23fc47f002d105620a80168837106c00b477990321de23e0c8190f811eb640c87ac8137218404d400390c2000a3b9c8910ee520de448888e89d7228c27547a991461ea2415c8a31055209e4548b1e8edb22a43b647a391521e8a3c7c8a90f1d1e1e4538786846b209c11a402d904e00b23f1c8270fc51fd641387f48fa322943e8479d914a1e72419c8a510651f3e45787ce8f2b22bc3ca4813915e204a3d0c86d0f411e464368790906b21b441b4799912e1e62061c89701851dde44b87768faf225c44047d5912e20d22aec8bb0ab91e7e45d879e81c722ec07146db913e1b6a3e9c8a10db51f4644e86da8f9f226c36d455d90ae15723d0c8590ab913ae42484ea846b1f5c11a479f8f9e08d23cec7d304691e663ea82348f2b1f4411a40e38f42038a061c79d01851e463cf80c281371e6404d47878f22026a3c0c795013500b63c3802c8eef1e0401640038eee000a3b9c77300051de63bc8002960312245804beb97d630a25dacbf917f52eb60238bac907b12f441e4ae388262ed2545c52d1515128657184a094a319045284069808a01a25f5c3371825089e2a0822695fb0d5457e4b2586922c92572c39115c913ae20884ea8d3712f434d44d1896e134234cc4bd0d3116fe25d85be8b7712ec2dd4067808a019a032c04500c910ee025843a8873012c21c44d3896e134a267c4b7099d16f625d85bc8283011c0a04073809a01ca038c04d00e1138e25f84e28293013c0a4428380a20a0a13fc05104fd174626185d0886310542184433882a10ca51fc41b147d183e20d860e8d5f1314357428180a20a0221fc417087d01d6026807496970c445f541a7834e2d2a076c04f01d931562ff862898a72ec43974bef8b8a17d2599c7ab0f2f1e5c04d4aaf8282000c59987a690b716245f7447b8b7611ec557885a8edb1db40014c51858a0ba2627c42308a1313613a829c989704ec2924c49856e0baa56bc68f0c51205e4138816902322ec40840cf819e2b5a623c8b10e6129fe45d8a7e86630ce419880ae988b0ad41d64a778e3e0eb2037c06f14ed310e0c2876f80061dbc3de483d88f61a6441e88a9111531061d082e8987f158c2af875a987b2b541b14c3b895a12bc1774b27964e1cba61cc71f05720eb261bc69f0eb130d612c89089867128c25686c0986302c45584c299852304a617c3db0eb921ce45788730c3d30b62118c2b9812142a614c71d07b60ccc41d818907560ebc1ac8beb0eb1309e35186be8f9b1f3404d41fb813607ec3e6c791114e1f32612c0a1013e0fa250dc8bb14352fbe0868bee98471bfc3974c21887a149a3cbc8910f2d2ce633682f287631a8c59c8be287570ec437083aa983f12b42d54c1d86822d6a580c565183606bc0448b009837158c2b283ae94ef137c53b4c19810a06ba60bc6890d81301637f874c97f72fec6024435882a10d260ac3b5080d304e1ed84068c93192435186c283a722ec0e94c118d3e303e34086c08fbf0d943ef8298981b2d443ef836498170c6c3604c098daa140c30d4c078d1e1b0a3fec6ff0ff9301636186c5095a196c2464c038d1e1d2a600c5610abe14825ffc4a7094611825fec34114f12fee20a841708c12fe626284bf0d852fde3978bf58da2142a5f9c6cb0a1916ce24585aa8b5f16cc24085ae97e31b343658bda97df1ff41b14af18276148a4cbc6a30ead084e38e899704251ff63fe8af10e5d2fb609d85b50a452fae33282c097d30d0c1b34be791621caa5f2c6ff0ec21d323b4c8a70ed2000a3c6c8a30f192f8e351863297c3149429384f30ba11be632386f897bf1bbc5054bdd8a7a148a5edc36317b32a1c2864bd78e0a2f562c1872e9087210c23d4bd38ff6055a5e8ca4707f12f3e297810b177d2f361a98374979719342a686f2979305745b083fc978f17fc3208b51171a18625e2c64d0df12f0e3268ad0978315b439d4bbf82be1fec1b14bbd899a114a22ec52308ba14a25ddc8690bd92ee636986d70e622ede43b8618976b18143038a22976715f428646fb8c9a153437d4bb18da214325d7c34106c12eb609f813d14712eae12c8ba986820d925c5c42317152e9e1b28ad58db214323efcad50fbd2e963988b27964e14325d1c53d0ded2dbe19a832f015d2b9e395887795ce21da56cc5450ded1ee62998b6e8f6f2b643db47b3914a1eca3c4c7890f711e4e3c9809a97431fec0af4b9f8a6e1bca5cec39114a92e6e0968370945b152c28b47518e2227e438989d708be280451687509733192c3794b8581160bc222fc71108be2e123c1c7830fbd2e5e1c786f6972b0e341b74b93871a2d7632686f4961b28f415047dd914a1f72545c10516dd283e1a483b704ea2d6c55a829e88bf2a2c3888b5d08be275c4fc8b0d0e261bd41c78925020a1a145074b9187f628f651e87dc95171c445ae845f13ae27e4586895f0dea0e3c1c68685124a2a2c4dd483f907e11ea5c4c1eb07f12e1e3ef88970f692d763888b871376)) (q (ReplayFast.packedGroup 6 0x28ee03181050afe07b43dc87af0f621ed452288110f8a1e0c0ce8c6700f628ea55ec5b50eb510ee295853d157a31d458f80630876318a58fc1ed0afe04140af87af0f621ed43d98a4510221f14515878310d2067428985e70bda01ec03e840d09762c7c4c188d718e52c7e1c686f50e76101431e8751076a319c58f8bfb175931d60f6857f020a237c4d489af135a018c3dc87af0f621ed43d98a4510221f14515878310d2067428985ed00f631ce2238c67147728ec638c3c917f52af64da8abd18c5310e2a083230a5631b449688cb126e24c449a83b700c60fdc40d881f10462914408887d0f661f744358bfb0a7a24f40fb8c6b02ba03ec084813f063a30e661c885d827e2eb43b884cd10ba17b42f5856f0b7d0c761a486ed0e162cc41cd874d0552155c621406998c201a46388c7318ea0c7429886f7162210ea63ac94718ba252a639c96118ba2592638c90d18ba244218ecb11063931be1528a3898b7017402b8349148a20441c28bfb177709c45d64b3584aa2cd258fc15b100a2c923cdc4250a250c763cd831d12563174497479b932631744bd431d863a26e462e898e872f1ecc5dd431d820a1bcc37b843b00c61e6c0f681e103d22af42fd831d02b61ebc5228c5a863b131c31e831d072e0f3458f431d80c61f644178c6708a6115420784b9084a2eb4139831d053d0e5e023806306920414522881117f62d6c13b8453107220c43f18a2b18ce0e5c03e842504a600b21cbc04718de0e344bf8985072d31be02389a9135e0e5a3cdc6f70876018c379810502be1ec4515879b10a62af2633c271048e0a723cdc10500c6057c3da87d50f5e2044522863d0bf6131c22a84250f36316e5928b1f88be1ae439b479b8faa018c22984b9081e1e0c023813f0f360f241be829f053a0c941238bac8f370d245fd8b5b0f352af64c5838d13691e6e3ea845304ee0c9403d80c2887726b41c6898284ef12e43cd843a80d331840348abd125224b4483892706460d241db853107ee09dc49a4abd8b0e24242988b1112a1161e2c3896312160d241db8b890a62206c4b58aad948a2d6c379864b12e9161e191858718ce243a2c3c32303d614c41fe881f0fba156c4cc86f30c96268c12a8b508ab70c8c0f583fd103e1f743d9881d159e206c5228531076e2284556855b173228222adc349020a156c59283870706055c22f86c9051e0a1c39b866d0c31156e0aa8c5a80d3156c0348929125a249c1918349076e0fdc13bc81b148a2d6c5cc893e80d311042c389451292254c467894d12120d241db8b89020a07ac40d881d103e291440887c514562b3c3d9815902be04fc55e8c6f072e01a41548277163d31be00f80210de618f43bf4abd80f606742bf8abd12b1161e63482a712c60d241db8b89103629145ad8aab12e90a9e08281eb06460ff440f87b302b2057c02e80570fba0a9c1db83bf06fa26544cd8bad048e1bcc31e8298854f04140f5832307fa207c3d9815902be017402b8045103a28ac3f7879d054e0d2c63742a79336265409e8323020a2eb43b88c6f0db214342c38577107e0954153867105a131be0f58a4b1732268a3cec1eb020a0c8c1fe881f0f66057c02e805702b2206c4088a45069222845fd8c6f04e2091c15483850d921e72637c6f30c9627bc4e68bac8ab7156c494892d124e0c8c1a483b707ee206c5228b5b0c632aac49f455b98de25144a3894912a6233c4a68951121225741a483b7171204140f5881b103a207c4088a2b0f6605640af813b00b2017c1cb822905522184598835709ea117c29286e9087e18c43794397827a04141a48779175a0a941cb83990ab61b44386850d0b0e210a637cc6918db04140f58c6b98d60edc4b189990646018c1fe8b6102bd31ae1fc881b103a207c52288110f6605640af805700c601744de89d912d626645fd8349175a09c412382a9070a1b243ca4c699216243c1918c6786920edc1fb881b148a2d6c555892098c3267c4c4891d12ae27fc49d897118c21e444d98c65871a318e39f86f50d7610223c8c52b13ce27141db8b8903d60c8c40d881f1046291440887b30fba2fec2a0853d13ba27ec03187b902ba04043c88c3917591e4603d84cd0f2131864b8893b12ae247461489b318bb0e3437b4c2986920edc5c481eb0646207c52587dd13fa31746144c5f827609bc1134c5d80c6316e3798c598c7a315e12a82a0987309c4123829698532e644ee4c138dda0e125fdc34904e60a9458fc3850d8e0e62566c38d06e12ae64a9894d1471275e36f851693a727244f588f71471273e27085fa93970ad453b8014938f0d6c61c801293870d044718363137f286440349ab8e4215aa4c0c35b06b212224b4c345068e1dc2454c72111520eba4a7c71d075924ce38e8acc865f0cbc19a891595ba02bc0c483aa915f159439088af11eb0d641d948f18dbe1462473c259124d238e1a0838691770d041c248af8e421224454835b076522a60c98488914f004c44f48a58ee219d441f48a385de0ba43408015001609aa450c3491571005e47c8016913b240444e489b9192226a44bc8e1112d224646c8890913f23d44e3488f91fa223a440c8cd110121b6482886c90c32344430485991aa216242bc8eb10ad1236478848c9033010c40c441780a6105a205c8e5081510fe260843e909323c4424443b8972) (ReplayFast.packedGroup 6 0x7dc3f48a0498530d04614899f121e042c61c8963132e0c8c1288a1915f620740fb83f713420ed41e189a708be2c6a61cc99d18b130a61a083b70b0e30a461c899714f225c261cc3b70ff22864522881d16b623341fc897503ee1fa44b94c2992162fee466881d143229e24cbc10b06c51fa629e8aaa863b06143f482ac831f325c4904093923630a2034c06913fe248c4d2898f031e25dc0498c8b1281024e49183b7119a206c522881117f6208c435881f0fba1ecc43e832313e6274447f89ff03320c7429585410a7a278c502806303ee05740af813d0212024c61c431d876e0d24466881b148a316a049c31d0126321a0c7c3b70692248c4ff818f128207ac0828b891036207c52287b316b62dc450489e3051b192c5c0418f989e27fc1db8349124627cc4e888ff132e14ac0c78b5b1412150429e89e3140a018c0fb828d141a108c32386a305ca06dc07b811916e222743da860b0faa2f8c21b864508a10b96042808b09c61b0c17286bc851b07dc03183b706921bb4592828d070a0fec1398271103e20843d9815f01ee04240db8bad00ee1334061418f831e2c7a42ec6dd0ead1e76385874b073e0bfc32c809b11261a620c7ca45103620340cc83b7124627fc0fb83fb06360ca4190879d141a174c4358b630a5627d44f989d111fe15044f1806316e2057407b80fb021206c40db885d010a022c11484e3113a30440c780128f3b202445f880d16c6202c3c18807102614ac1a489f313a223fc376870b0e9a1d2c2dc85b701361e5c2a088930f7e278c3ce806316e20e7c0ae81090cb22eb434c822d169d265e16383b70692265c62dcb5b155628224cbc3b71246202c4068a450f062d8c435881b132e28343798c5b17de281262dc63d13e6274447f81f70a5e0fec19086470c9a28244f1827500c62dc40ae829d01f60424125885c932f202445f83b70dda1c2c4cb874d140a16d42fa479186aa098c1b740f183620dc4078835511390a36298806306920edc376838504e62c9409f8b5b06520a34643827702121e424cbc809117e1bb41db870b0e9a16d43a58a45103620345b18807102606641a4892313e623fc0fb852f0b7216dc1fd83290642026c3cb87eb0f7e1e741cf8659055a08a44cb889c80d3161c0344c59854e31fa627c089188704a40db4c29854e320a556c35702320dc24cbc11909ea06c407685228f3b061406d813d02b11e460af84250f6a1f5422846b98c8a313a2c3c6870e7d156e32c800380061fac15642a78e761cfc38987150d16002a034c069054e156c2c3897a8ab731842ad89610b0f04a40db803706ea1b8439d455b876e233440d887d1022291439d8c8f0ea10a9e2ad892d12c6267c48781eb188604142c382a718d5156e03480190ab6242c48e8907132e31a22adc3b70692156c494897103d62e2463a81050b0e206c5568c6a8ab7156c62187911275156e61487510e6e0edc1a488cd103629145ad86f30d72156c32589fd127e280c297879c8ab70edc466881b148a0d245ad855b0c611ae635c85fa98530edc466881b10fa204452283490dda1c2c5928b570e961d3409e813f097a16d46468c2918861e42614c3b70692233440d8a4516b6207c3ee83230bea1bcc2ad864b18b2273462d455b8ab630a42978c6c991b24c418e4c29985224ea2adc9fb127a156c636406980d2323423e80a3015612144c3808f036e06cc08c8196991b323439d873f0e261c543428c7c991b3244630c90b1226231c1db88cd103621f44088a450692066439d873f0dfa1d443368c61164a323406f81c104a60c7264bc6470de9323e1db8bfb06922d6c376870b164a1d2c3a6813d027e323a648c3b70e761cfc36e86fd0e261c543a88c91148a206c4668685192b004c00a885899231bb41db834916b62c941c2813d027e09bc1398c9112ea191c34286370026005420b4c938c8e18d2648c8cd1036204443e874b191e1d32563c185158e050262fc38518be0e1a647c70b033231845988557055606143df88370d3132361918c6107ee05e440e81b30fde01dc16a4c6186460fdc1cd8813103928961228a24919b0c8c1fb406998c201a446a88dd119a2324645c3b71886156c3ce8c6c99132d6c55a8298990f0f343768349164a2eec1c24c858a82260a641c73b0e7e1c4c38a868b19030054009889a98ff1cec39f87130e2a1a2c63ec01500262aea63dc015002622025f9c10502be056402b805d18f615fc2f68513096e10345dd8bf3070931ee4e489eb140e2eec6094c7996b631de55589fc98c71cec39f87130e2a1a2c453c015114d01a6630806918c6251c4a4892712ba31dc632894a98ef2424082852b076e07ac5c4881d103e208c51587b310d6057c2a0853d12a225642bf85ed0892144a631c06918c2318c4bb8961121631d4632896498eb24a4295854118d9318e0348c6118c6248c487890d120e265c6328910932f15041db834906460fdc40d8a4516b620445fd882310d621f42958917132e31ce29e891e932f24841db89130afe07c42f685e7099216d4639892508be265a639c3490dda1c2c598874b0b6e0aac41e4c6398c2310c21d4bbb84e62eea21dcc63147610ec4a04c639476318c21dc5410875318e4958c65125d28ee4c989a518ca25ea21dc43b13c623fc4e889f31372263c1c686f50c7a28ec58fc53d1409))) (q (q (ReplayFast.packedGroup 6 0xbf441e4c1586363052631c65918c52d9e1a48b669a0b0d2409f8d049a671a7c38c87569a6320fc30187709a5f232c4988ab09a5b0df414f4d2b86420f141fb4d298fca1e4a676c36f06ee0d5c1aa8cec8eff2b3c515842b04b61dfa693c34916b50cb604d87f706593496273850a9a471a543a54d21920627545584d1f91ee27245584d1d865207cc1fe41e583ca04fc0ae4d1b83820e6a68cc93d023204a400b423394fe08cc1cf4cef882210342854cab8c0633ba4b6ccab19b22ac2469c96d11a6259c5584cc7998e1cfa68bc24704e20a6268ac38517760e1a689c1f30f01344626384dd13c6018c6484d0f80ae096c1504d0d8da21c3438784971085342e150822b053d3426214867c9a0f022c2594d0587960e1a681c0fb0a1d34064fa80150016004c44e4cff8b6a1d3267ec715114f27a44534c818e2a1c4c48d800b190133ee3428a5099f3135c2fb4cf780ba07a40af4cf58e261c546304cf3876a1d62678c3d507a61e4a677c24b0c3133b60948aba99d701740f9815e9903246c3898715190133a60f883f899cf0a6400f829e99cb0464094889a99c70ef44664cd186923342670c56f0bcd0c66023804502b90a06140831899bf124c24885128837106420d86e899bb12dc25d85ea99b7126428944978a1a125c2874cd9882210342874cd796c6057a66ac1e307760fe21dcc32107720fda669c32903e60fea2aec4e70ade16dc2ae4749897a12ec3a44cd18822104c53f4ccf869e33321e8c70b0b720f42666c24b0c06302453f4037806e33244ae4ccb833a144c03b841d0081332639f873b198f1c4c38a8685197f255465f4cc58d1e18d2661cb25100a2dea660c26506ed32fe00580150026218265ec10b04b232ba65dc343132d32e640e83f6996f131c2f54cb589ce15bc28643d187a21d32453c00b114d2e261de8b8899670ed434787589963186c43d8879100629941b286d916d529464d88a50995f14c43594cad8c9a2662654ca63077a32a263dc00b18f532ae023804502b532a656083f8994f1a3c3194ca5905625a421c83650c4e328e3eb87fe95f7094457d4ca1878a0f1c3c04c9f8a7a262a64ec5ff0c8218623b5c4d10ed6211264ac1050afe32545454c9b959e20c264cc87b0c35320e3438c82992b1ec45158b7e98c3261c6304c9384aa1862648c42308a9323e0fb81eb1279322e515851298b314bc082857f0a192f765968a7e896303fc0878a22818f108c30d40938ade15ec4214069899a13245f9403780d2024c4ff8923134a00dc0638a0d17ba12c45024bdd924627fc4d282590a5e042c1a483650ff220043ff8a4516c629943c18a3317ba31645c189e288771bbc13a864108753166031815b06fa191414e4bdd96b6282414686b313c528ee13a843b8bfe18aa078c2fd1759031e085834913e6274437683cd01e2281429780c716b62c941c28a09027609bc11389e30876215443d82590d671914211877e88770d243c4880317de0d9412b8c86818f201c50c80c681e30f3438586ed069214f42fa85b50e9a231440180c784b20d9201bc9b9131e0e3401b86b3141a1bdc48089f50812101458383df066a031c4bb843b036e06cc0948119113a065c1aa871b0ad20dbc11d86e8806f03dc082894101e206dc01b83768d6726941e6870b0dda26e44c7838d069227cc4e888ff1746281429786b3100e20344048a2b16c622fc5f7874d0e961bd4323864d1412278c34b869116fe15ec5f946b396b6325c504409380d2024c4c9899f121e30e451d89630682042c12883650ff21ffc522878317ba316437686b298fb002c63e46b3876a1cfc39d84070dba0c6c645838904de09d44d186bb0d6618d2646c52b0a621bcc325899899170df414b829900c618f462fcb8113312f7661c896304a20d040858365100220d45b187f910fa291462c8b5b13461bb41c3838518be04ec137899900c614c45b8873b0dba1b7c37e874d0e9616d4347852917ba18d421b89a10c7a17742294c75937e0d92635c09b0f2e1fac3df82ad18c706141cf4bf38b6e16e45584bef80ba07d40af435f82be056402e8bac812701a40498c6b18ea0d7a071c4e9027a038a1afc35f18d920de5558a02896314f45f7435f86921bb43858837054e25c4128835f100e22f45ad88bb0e9627f4137868f0e761b74649435f93d20d7450c881306be12c4081893a854f27a41538c62906f1c2c37683490216161c4cb87f910022914408887d16c629944358b5b164a22ec3a6874b027609bc41b8975044e2aac4b5853d16e225cc2ec8b7e906f1bb445d8273164a04fc09e834916b61c2c3a08b3107360aac34c88370aae217c3df85bb17e60612641c96f0d0a320a5f9c52f0ba607b45f94c838016325263fc4e90a1931d61e68c6d8ea21cea635cc2918ca31a64c3873f0e7619fc342871518c30054009800b1121316e21186450c3d316622f873a989f15044d64c2993621cfc39d87130e2a1a14528c0150026002c44b409392223194049890b123a30a41da83cd124a117c39b87590d1e19b43518a51124130a6486809312160d2453c87f9148a21f45ad89210e761b7437e87510dda1d2c45d868f04de324a258c73f0e761bf43898715073605e40d881b3006a12c4009813480d301a41a08c2913fe248c4d2810b076e298c3fc8a19148a20745ad83f91412) (ReplayFast.packedGroup 6 0x1fea59ac6d50c3926fe36286bd06161aba439c1030f710d7e12c8c9c82732524439899306be19343238999134604e433686871b8904e64df890f166a26846cf8139182a267a1afc6f30a5621cc4c98b35137e243c4ce8c910cda19fc342868718fa258c38a832304aa2f1c4d1835f134e1a8c62fc5cb0ead0d7e4d083c314d6206c40e881f148a2b3c3d987dd064626840fb899513361bb41af864518bd0d7e12a82991a2e343c30c82a104e60d7c36b814f070d3246379852b137e243c4398993166a26846ed87390dfa1d443b286ed14d6206c40f887d10661d2c34785410a6e1af44cc899f098e018c3228c909bb721cc4c983c31bb31d4439c49bf937e375e4cc8da98c9a36a24dfc9bf134637562a18aaa896315bc2bd84b09ba718dc11b8314937f374c4cf8a5510e6264c1c7894912f6190c37782750bfe26fc53683b507861fe44d38751149a2b5e56b87589ba717fc31f842316ea0e3c4a4897b1ba3096456f8a6c9b9f07c408683fd1b9b2b041b14a6d868229b26e5c549173136a62a886f2987330e44b14da78a5a17b26d2c1f707f5367e4ce8da50cfe1a146cf8da718f91fee1b487fb0f7132b61c886f690e721cc5bb890e98cb1b7c39c487390e6252209cc99d0e7e1ce42ca85a91b5104ce099800702712c56389873890e72cd44d08b1512f60e3437b8a570a82267c4cc8873182b32544964873995a0e3460a863d19da09146e58c650e7e077c3368b710f62108c4394dcb848a2cd44d0899d0ada16542d48c7d0e261ce43368d8e995b0e344ce80f7020a0dc449686e106ae0d5439d8739157616542d4867f00152c5665680f70206042c496899f0a6e2c52656cc15195a2cd44d08c150c8e268c31e899513362eac6d5c3410a6609d437780631b921fe440087ff148a2d8c3c18b5b17de2d3c14f824904ae0bec5d64c15952225ec60a89a30de61bd41c8890f1292150429b8999191b32344cf4c15970230545cf899e982b266437a8391121e25240318275166a26842998a9112f60d046d5810b1b962d8c0af81df132e1fe43ff8a450f062d6c60a829e9b97042c4008baa9b930e24402815a9b5736ac4d189490c8a36f614689989b5719044a44b35974636f46d5899f0722243c4a4838d12f6372c3ff8a331b92267439c873b0cda16742c68c7d0d062cd45b94dcb82162eaa6e4c99d0e2a1c4c63e859d1b6f1a1439f4dab8a8a16646e48db71b5537262cc873a9b8f15143794c8d8c8a108c6464dbd9b7a2dca6e2cdc112c5370e08589c29b830c8c6b84dbf95b6142a6decdab0d0e36ac336899312c6252412a8323178e36ba6ddc25d175d2cd64b1863d1b76108c4cc864b12922cd44d14dbb92c618f430f8255129136e627685149b6f267436f87150e2614542548c7c991b3234658c10b196136d62118db38c3621ec4018bae909b07ac286884d02b126fe1c7894912f6096413a8341070a26fc1b04db194fe1fe26d7c647134536b628886d50c3536ae4ce87390e7e1c54389859d18f936a63898c7c9b4f1c5439d4da58e721cfc3898d9f933a16446cf4da3871e2db26d0c81f07e928f651e829e961b2c341fe4d9f8b4631f26cec3c11b37079c1fc4d998a5e0d040858bb31b2f2a1c1b14d9583ee2f3a524c1f70dde29741fc86d31491364e522838490531b2c274862b0eda20a421c4d8f884619145bf8adb0c3d070e1868d8e803f041c00f815f0f622864515836500562daa010c26106c9007e00f8021038531161ac8c449b230d6c0c683ae9b171bb40868d8a9b1f08f41604d8d8de6191c326843e94d71d945354d8b8786270a6c4c34107860e1a6c3c53d1b0b171429085270dbe13d458d81d90291360601d81309963096465886d70daa070e582836480ff066c0ce81c300fe1e3c3c94d11887220ac41f47b59b02041431e86470c9a28244ae89e30a62018c21185ff0dde09d4658898f0f6a354c4dc838d17451ed62ff87af0f621ed45268acf0f061f543148617053e3444347866d181532c612c8cb09b0325746c08a049b072d8c435815917da179a6c0cc950c9a278a6bfc1cd029135f626e846a9af71f5c4054d798a2a145c6bbc03d086135d62cb8b7c8203015c080815e9a7b19c469e4d7386960d343b64d7184aa2f1a60bc33909b6305a6b7c5470b8a2a3254eca9d0e651aae35587589adb1bbc13a86290d1e33cc1c24d3b871a34ea6b5c7b310d135a619b84069acf0e346b14d65946622cc3964ccd848a0a5a633c52d0afa1cbc4588875109e22ac211864516fe35746a2850b0cea19bc36c86cb09d230244218ccd04b61de2129c0630c861bbc13a8b4f18ce0e2414f8253064a2eb26b1c3370811358633b8c92862b18dc319831504fd357e287884d02b5357621186451ab7185c36a850a9ab313742a685fa9aaf0e6c06f8d5587320e6c32a81850f82210a6a9c10503d62dc26a2c4e70aea35143974d519746280a6a7cba312e5350649f81291a81353608c83749a971f544284d498cae29fa0f0c17b03c2066a6a3c52f176529762be8a5c8abb06042ae4d459162213c2854d43876a1d7268fc9eb1a3d2d361918b4c9a8324fc08c888e94f70cd453d4d3f89d2143a69ec601192534ee2028409066a2c1a1ddc1bd038e179a0ddc3bb03760fe269cc1290232227a69bc22f05390d461a884e90f9d06ee0dd839a9a6b)) (q (ReplayFast.packedGroup 6 0x1e4c2dc874c9c5b1cac45888750c3a140c44c4e2b898a130c3ab465b8cb61aba714c47d097e130421a846085ef07e41f68399045a0bdc51c470d8f2e1efc55881850e1a0e6a713c1f71c39041e083805902bd2cee1a48b5b16761cba21ac033086937ae29886451bd53896003801104d5388e086810312392f5637f8bd49c430d4c1d74c7b943229641b086d30e6124e649c8c7a9c3f2a642f24d7989da14d42cc8d78968f072c5a34e1d80c614cc0af4e1b8e2e1c846804e19861e0c4c1214e17815602b41f4453f891a004c00a8419082e171429485210a7e0522624c68118913856380866f0e5937fe28786d50c2d34c63008d308a7314e454b45798af237fa356c6ad07ba1d6256fc5170a2a03dc20e8adf06d1384e1df87809b7b0bf417c86289b5f093c3b84dab84b2187a676c5a90d0a1cf265ec2111979333634e86090c6932f610080ae811f06c40d784af011d32362e28756982b1a8c3ab81dd0eb1062e0c5856a967f1b3c3984ad5948a28ac56a838692932c243a5413982722522574c4ed0a6e145a50ac7010ce61cb24cdc763167d266642f85be932b0854204492d94b228ac2be876715d2351a46ec10701f21db2308c27304e228e2109c1db029104e610989a31b7a084c4d18647173e184409c899311ba0e344bd8213191a268a46ec6f51b5e084e5c182750dde188409c89930c2223744cc843f00c624b437b838d12f60d0412c8b4f0fb21f6c5228a2b159e0e2465e813b042524b613a89990c8614dc29e89a1125a25ec1a08994925b267c09c89930c22018c1c68c15142a24b43ed829d048a33b24cac6111332190c29e89a10a6e267c4ca899b021636ac4cb4213952e267a09cc139134a084c3b389a10a7a3332685c6470761333609c89a504261d8c4d38767134218440a588dd0de61934323843f1b09258e66683748427084c4cc896317012f8e0fb8a498a5e15f42f348db9ae61e4a066c54d09ba1184234803300e2032c0668d590bf2157c5da43b18d460ec45f186390c160c4c13f42139a160ca4190896314921bcc29b88db1346190c1094a4992c62e7c5244ab78e9a2adc2f34e1189da14dc5478a971b9a076c28b855f0ba1292668583290642258c3088139134a267c46d89a304ea2dcc52489a091b718444cf853100c6236c310864508462dcc4d081f7142a1ec4418815d08a204fc13b4a15827226944cf857d0c8a1844298844111b626544cd8a2b159e2dfc50a8d5d021203ec2738c090cea37a6337824b1445342e32289630de614dc6f489630c221bcc295806311b626544cd899f1a1620e41e189a712c61844379852b076a018c10984231346114421b83b09bd318440318963027226944ca899b1c22267c2988b73134207dc2be8da5103a207c4118a2b0f661f74419886b1bd2057414f85ed099a2eea708c963173d383e14f8ab5071537a63088109084a056c228850f1bd204ec21b8d2d89ca1492685c3c1077e1e243f18c0b053e342c0f9837d0f26334e0ad8cb781f604243b6496392c636ba605c7890fc634b40ae49638c7a184446d899513361bbc13a864d1332018c1098963104a203c3f18cd3070a0e2c14e829f06960d3409f825b064228e24b1c63d0c9a266410985ff0c22018c31088dd087e09d43778139134a26544cd883910de21ec44288c51ac218a44b1868f196e269c60286970b6a2a3c4cf853108462e2c30d84550cda096c12584c71c1e302c14f4e0f8fb21f74522881f0716334c5d64cb78c9a26643088139134a32dc3ab8a8f0dbe1bf44cf85210a7a29744d04cb7933a172c65b86810d1231f2109c5ff0c22018c13a86ef027226944ce88db132a266c1da83c3134e3834437887b110a358431489630d1e1d643ae82130d1232de2da899d11ba17142e789a1066214cc0fb8cb70d8138361e083bf101e1f8c14e829f04b6092c1948bad0f2635cc1c44e0b8b8a382629e85269c0f375c45b872e9c0b09d41e186ed117638064038dfb943229b26ebc341104a200c4078dfb07ed18464878dd70c22252264dc617193611326ffc7030e5d37f6397872d093a15c441f4dfb870a0a141b04df98dda1bfc1a08dfb070a0a141b087f9143e21f44588df89bf71bfc403880914b222fc6fcc72f0bb23012308c90f1bf20e3c4bd8139134a191412c8a6d0ff220043ff8a4d14ca1e0c5198dfb0a9637fc7008b5f0c2237f4701c6ef04ea2d3c221862a9c0337fc20e856d1b7137fe30d85ff1bfb2aac4d14dfb888204e44d2899f0846186c36a85ff1346191c379852b0a9e28542be89a09bf32dd44874df78c8a09642118b2d18cd37d61fb83fd1b3a0efc0fc8ab09be70ca40fc83fc9be3191c5cf4bd397a60da25d0cba106d137be1b48361020e25a26f6c54916210e5e1cb815e97b3042c5ec88b71162200c4278c3c97b3042c591872f132e1b445ec4de98a5604e44d285130afa37a26f5c423196137a629e89a09acb096430f8b2d1ac92c165828368915b22b43974de790fa2f926f2c3f916c205726f1c2f31bc30ba433082c49a97352c22a4ad1871e2b426efc8770e65377658583c314bd376e12283749b9b149429081db01ca0522601c87d180537166e68a6a95372a6c2f54a999532142a64ec7071939367e22686271a2f29344174c9d8e122ac2648c13b0a4d305637a89490c9a32544cc47fb8206) (ReplayFast.packedGroup 6 0xb9c00a88f503123b7c7654ee1956a2d4276fc00f00122c6434080149dbb1d8c585488783ee018c443438b84b226321c1c38b0d9a0e0a76dc7ff143e28cc4588b5493970b9c15a89cb05e1386e45e874a980730ec2d54ba7821615f4297872b116e22c4401884f174d272e15a82e705de0ad4007832f04c6191c37a86f30a860e4a11dc2e7056a003c0048b1913960bc41778245046e08ec131831b065e0cc476681890dfa1c5c70d8b130756263c4ae89b9076a033c76986ed036606bc504859f01ee191c5028bab0c6a1d9460187f89db31b5c3648384994b1bac2ff82a11a1e01746528ca09da70f0c7694ed7948a21f46c48ed597da1d323c5cdeb13591da63b4878a9da72d4455a8c1c93973b4473f42e7801e002458c808b05ce272a63dced318f6251c5e3898c98f70fdc63d881c9da725745e38a089d9b0d6415a83ad07660754173800f00122c64769466b86b23b3415a800f00122c6433589cb0756022c0c48ed386623b3a335c00f05ce19ac0678ed303aa0cc2769c2b5001e002458c81b311ea169400a4e1992b2262c76389b48cd70b9c1ac8ecd056a003c0048b191d9d0b9e15a800f00122c641ac808b010a005456e8b1d0c1a23d438f81d507ce386418b82e70cd53b46345868300293b3e177868911453b361318a7c9d0f0d047438b5a9d970cc41774ec99a563a42763c3f71d8b2b045364ec38e223b0639c84ad0e752ef60308bbc91bb3aa40ad88dd0f253afe1e68c128b67120c2d94ebd9432296459183629d770d4c1b84b1983221c844c08b189d73042c286477f82121dfa75bc0fb18fd253e1ed894e9d6b0f5c1d54eb38d86129435f4eb18e3a38ca757c39102693a762be8e9c9d5b15f42894eab8cfe1cfa754c1f500ba0572753c09b11253a961eb82bd07593a8e37d83910199356e33b84231ab53a8638c8c369d3f28ac5d34e9d8cee097474e48f58e3e23d274ec70517d2299c3984e9b85660ba274cc72103220eba53bc66114ed3a5e2ca873a9d2b19fc39c446b8c9a11aa6f3ca6b1bce206a749c68916d13a4637f8e1516161cbc33a857115611f3612b82490ee11ab631c86330dba182c356827e83fb1f340fe4da18fba3682747c26304ca2272746c7b512813a2e1da83b70eb63a1638e81389c832cbc5ad4c578a2e390471f4b918c8a315a56bc15d100a0e2a443cb91053d19f64f988ff13a22b5c09d86f30c7a193432389e3087e28244ae85ff1d16263c37b838d071e26e449180630dde09d40ed89ff084614c4546883910f6221422a861b171618a424a825504b6092c328867d110e1dc41a680fb1b912a3613a86ef00c6383474241db89da2a346e681db1c7e001c0a44e8b8de6191c504895d0c9a278c31e8ad702763a2612c85ff06821bbc13a8389100e202c56787830fae380e701861a97bb19045ee4e87901e21ea6c4c6ed1b112b5e5888ad697bb17fc37782751756328c3154ad793c63a0c54b852513fe1b9c27286df0de61bdc31e8647141225742ff842315ae248c1c7898f0dde0d04536825917ba1fe256bc4230bfe18f44f989d100c637ac298898f071a26e456b8a251d0b09d43778063101e1f8c5ad838b169e0a7c1a5825b06520c845d64a2590aa21ec2878a250c352b5e13a86ef0bfe27cc47f89d1076a0f0c7068a0d110a2b5a741caab087d3a061378cc49cff1a243408d009cfb06440da4e7b85721a0434e866a935706444d54e798cda1a1c30c825d12f120a62088828909b04144264d11881e3442071c0fb01c5064e0068192953f13b454f4c7d8e3a1c6438d8c7c9c8f1304262863890531b544144e038c86380a46dc04511b5377e2068e4680d312ec0344ddd8c7e377a6c6c7631bb91846024861094231bbc5084a5d8ece29725f9c4bb17e5344625d8d109a4327dc6904d2f926e34ba55cc8cf1571272e1ac89ca97c71d9c5f140cd8c9a03326a2c0531b191c3e3818d448abb1c3c2ae40e3869a038a0c9c72103252e2e31f8b8a9c5338a45694d4d86ae353213bc04b04ed34e60968d3899cb047c6724c7d933a31f270dc71f1c3510fe029843e9cef06dc0d88089031a21b273ac1f90f01395e4fc800b1cad236e02e805711b531d61a0810b18ea0e22739c80f0fa521362c4884c9ce304ec02a80f702e939be3f182989cdb29fc4384aa981ee2aa2735c2b9076539a61db89c29ccf22c45754e658d061ce25e8cbd111752cee38283b71675398e43b87309cc32d840ac4e5f84c621b272eca670e65396e2c585970029396621382610c35395e4fc8015002621b272ac52f0ece2f662be8bd89ca7207c1fd44b38bfe18fc30c40838106001c01f803105ae0b7c1d780d50966068c0ca4e3587ae0ecc11c82c09153018c2998e1d02ba00a406c87788327064c1ad8011000e122c4548e3507653946211850e88b714a422d85229a2316dc6884d4b9a96142a727c5a90e7d393608288529c9713340fc85ec9c9306340da4dfd9c2a37f2723c421084e288a32dc6c50cb61b0a722c40908060f7465e4e3b890638ea6adc7311162213c43a8d5a9c87147c3ab4ddf8afa377c5c54bf7945629645fb4e418b4a164c0054e3f8a32145c253843086e70d5c08c8372878b1bac1e286970e9538f60f889069c77122c2d64e398e2e388271bc66f0cea210a71ac30f058138ce1ee8e318d4e1d62717c6ed19e2)))) (q (q (q (ReplayFast.packedGroup 6 0x20ea103c071040d29ce0388a7295ff01c457f4add80e22b72057c071015d080e0388202978f28dc1b04b7b8dde26da0cbc1af036e15940cb4b418d4624fa28dc08b05d230ec01d81b6885f150433e412b825610bc28d4b1f8ea22b2a57ac0711836004c005848d08352b4e12788a493f3042c5bd49f58a2a00f428b49f18a2a145c57a8d7693db1ce4343894493d31c4c65f49db8a5e14c44ef496f8d9a042c4b786cb0a623ae24e0c64b12a11ff63fe83609363182438f8e7a933b13cc4d54995821615f45f8498784b21b2c366810b1bd60d944f189df100229946a3496f950e0d924aacb1f0cf9246e5c6861a91eb0a2c0ae44938bce124c2f548ed959625c2443c7170e7511ce36486cd08de11cc3b682af046913161de83f88987108c5b544c1876a2d0225fc5430a4d12d61158a38885b04a404481b48587124c558429b9c6a0eba10dc7cd12d203fc1b140ad8c061e7a055c23d04fd01c625f84c500e2086c14d89b10156246c1c78955130e10b412c89f10d820c6c0568ed313f102ae03884bf098a1af410d86f10296130405584c30a42149c27a81488537086c03884c1097e130c2628391071a1af44aa891b130e19344ed8deb11e9086e26284bf00e2086c4d886bd12aa1b0419b896f04aa191c4f885ff0c9a276c18d863d0982130c5ba891b00c62a3c4f484230c3621ec3f182750535086e63e8955098a12fc03884b513ea1af432389f104ea0b0c32689db0d820c6c31e821b13f21d9437b8543110e246a216c647085912d64aa8c7d0ece131425f80710d7a19344ed83eb138223b425a80ad13f21bfc6068c6713d102b605680ab098613143ae8e2b0e3a0f923c6c25106d1019e033878d0f0115261918b508587130c26282c2890f07e43bd448585ba06ba23ec2750705070e1a48ebe80e325540e1866d090e11f4038868d090a1aec32389f115a626544ce83490a922ca44c3454992de152419189b1071a100a4cac64713e225bc05589950a9227b419189b0932b26544c34ad38436191c4f880ad01560ed41f38e1713da261c743835e93db1c5c1a9873b0766069c56642c3876a0f0c16145499ae225ba242c96f04aa19b425f84c50d860c6c2168bc713e110b626080ad098a10b2038c9550982121405684c50d0e39fc03889f10c8e10b63198e470c1609fa038c66d00e1028e12c829c80e326544c389ed13b6193456880710a8238a2038c4c1014612fc2a4846115a610b403849ed97f230bc4d887630dfe130426188f5097e130c5c58c1310ea27b4458872b0ada14f42f94c2f932a261c5fc84bf098a0cdc1c686c30c9a276c6178c7d974627b2617c6ff0ec2304c60689e8982715f4573cae71715303626084c3151d2fe623e89f91c5631f460689f117f23862606c9f91c561b7426084c50c8e18ca5fcc9f908fa38ac63e871d0dc2130c262875d076a02b405586410bfe0f9413a86ef06922e5412286191b2621c24cac35f10f6200c53648f5951e27a2424c327156117de1a083c318250b86413831f064e1e4a161c75d13f1086e3888e2a8387121405684870546086c3438c8305860b040e1823f047219b44aa825505c2391c4f885f710f61f8c5fc831b16a117de4aa80ad01460d7c4c3836f17f20e3419e42e192aa19b432389f10c9a276c1708edf1b8226c2170c25510f61f8c17089b1169e018c5bb891a85c31fd412a832305a1086e243847d04361a3216dc99b14b62c2a10dc2db17f227d416f8c0d056a3b2c336821b136225542fb82e113d218f44e088ed096a19344ed8b8b084621ec6b28a8d130e246c1a9838f06dd17de3b189f90e3a38aa170c95505c222dc4018a6d130e0d4c1ba811b025e2122170c72d16161bf447a421b8cda0b7c16d82e1185e27e437f86ef0c7a17fc26084c312aa09d432689db1dbe21c443a8a45149a22c43148a8f13d2086c39587430ec20e0c4f6813b1c11086e242848708fa17dc10d891b1bd616242be8987127227b41c689949dbf0d7c4c38ecd86a62e52617c4c3098a30ba765c9f1090e11f434682db0c8e2fe22fbc56d090a121c25f84c308fa101c2fb83a113da06cc765421b890a121c23e821b041a27b4765c583127130364fa82a3015a121c4ce82c5047e08e411e8ecb13623b3460689f09d9b3b345ca89869d9b19b47664ecb933a1c146068ecb13e13b3663d89549d9725541db834916b60e6440988069c33261c63dc34316530964594835e981b191c7234b198b52165400a49cb8b421cea47ac4c509861d5c4fc408f85ce003c00480af0312023a183c3f714b62bba173c23b11ea1a244e5423b91ea003c15a82e704760cbc58c423b801e303417382b5047623d41838c7b019e0c6c1da894b06720cc43448b1d03120bc44af81af04c61d8c07b894707ee32e65608a2e98f70ad458c4c0d91ea003c15a82e7075606241d2c33116310c1e15a800f181a0e9418383aa981b23d415a82e716331a2417743a591ea0ad417383a50d120bc21d2c00f019e0c6c1da88f5091e08ec33582e7048a098c76686fd0e3a0e940d981af0ada167c07b8b1918f625f44db8341181931ee392876718f632e44c68989132219bc70c4cb99d7a32e270cc6eb0bfe190413a8b510fb21f6c526887d145618ac3a68b7f1a212c664da8a070ec63862183c18906610a0e183828291eb003c0048b19056a) (ReplayFast.packedGroup 6 0x1ce42ca867f197d3c8e32284b1100e22f445d874f0d1e09bc31c4a378856186a020c089036e06bc0208565146d3c8632c8bf29e3f108c4b54f1d831a364436f80f49c83291443e8e4099cf1e5c1948ce69df313d477c4f1b9c7e00fc28c4f19978a279278bc64d08d13c5602681749b630d0c6d84bc78da61b3c5e34b2f87f2206c40e887d14322cbc1b042f78eca0bda789c68f0e9d0bde1de82f69e0b06247824d618bfe19046b042f786862094401881705ee0fe268bc5db07f133862db8ce095832b04262477d9a2e1142366c87f08461df20ffc1ff0d9933fe27286d119fe14a270dc7650e960f143488bf28e8b1b3c3a286289b7f17fc2118dbf0c35181630286910f9e386a6d8cdb1166d3c4656586870e261c5439f85a91da53c3e38b87390e763b0433f85951da53c3619882f29e171c5c39c4c3d943228ac61e4f0986460fdc40d881d10fa28645978a7883f702fc0fd4f0787ee0fe419481fc9e0b07fc0d745eb8b52395a249c3fb092617ac194876a9e0700340c68c19015d3c063428c609dff099400b4efd87ee0fe419181f11251366e08e88909a5334a415643c7878e366a650c78119420c841fd42f7966e298c1fb825705ed12c62118acf1456096430d8c2b0d66180430184b09857108c5678a2b18562dfa77dc1e70bcd21de43b861e960b09642118b0495832b0459b4e758226047444e4afb904a0fda1a2c32315f5037637f87650afa1cbc45b8803115621f41b0836901ba0d14087876d0ee21e4c65085b917c90bde07f82f68f9b1d943858343077a0e6c40a88111026287c40d88bd06c234ac1fc83d10f9a39d26abc26304ca21b268dcd1b1aad2f865f0852703ae07440d74ef9831a03d270bce170eb52c06005801516013bd638c871b00293ba613b84528c93137c3244e198b9e1d7270bc5cf015d2ede5db872c95b71c746c84a37894e16aa1c0c217040a02ba0c7c18f0702150c65683818702385c3238a810c8e0e0451b8923186a242414686f316e6245c29b891f123a15f456d8ee8946f386414683811212245c3228c350d922a843368a3714d938661c08e19192d2b6e56d8ef09c330e447764c5f8e36317a012c49b004a01fa70bc6ef12412c06009889a8d9b082c057418f831e3bd45808e17087e38642a186f70de618f412c86cd083a108c71584ed152e058c28c4b019baa063a4d5cb01135514fe005853e9def25cc3418ed29deb36a40c74be78afa2f9a709c7cd1c25063e1c0835d07261bbc0c74ef38e221d62595c6cb0d92185c56d851080df0ce4105806e81a71af406986be8d9b1b243668b2a85ef079c17b4ef18d96108c296850a97bf1bb45ef4eef8dda26ea776c6ed12493bae4088b309dd31b247744ca983e232a2774c645018d3ae675c88b68d5319dc5af463b8d52182431d4ee7801a00144474ee59b9a14622d1c5a31da53b8e0c88ed29dbf06c40da81cd018a089229dc53b0bf13b4e009800b002a005a768c4c70d813b3e00980150016223a095c5a5025532363518c8c9d0f3b6c1b04cfb802a215a4e0c67f19f5265602780530a49261e35380ae885f10bc4ae899513c51fee76789e487030e043fd8987174639124cacdeb13fd1fee3fd898707021bdc2958a571c6a265471547fb930e3a1c4e087fa9d0f261c1c086f70a82385a4b7cb8b15b6130a3fdc6ed0ea21cec2b683810dea1fec743825d12de38aa767c95f1bd62802765c75115453afe3888e878e721cec358867f1906157c3ab4a3193c62b2c4b549c18702295a4c3c381192d23762e58a30870335dc3fd86cb0d9a270429586f10702255c5b9810b17b625642b6857d161e25721c0c8dd07022704378854116e63a1a46ec3810216270429586cd0d962f6c2b686f10ff6174c5c08b0f130d0e064e086f10a5635dc4f388f3138a096453688010ffe2dcc5c08b630f0627ec4ee80630c8a079414e8273070209c446e4eb9900629e2743cdeb13bd39ee18d83f49cf337ac6274e5b8e221d5a723c6a30c6927066bb86cb0d9a1bcc7238957132e1bbc400895b14ca130c4e04e478de635dc5558e2b1bd6193470b4e458dde280a71ac6ef141138ae37789fc898714c42614e29903e0fe26bbc5371aed3866377895a9aef2aac0a58ded1aed385e37789e09c1337044a8863f12b53706322864113c1364e27789f0953707dc54d83f89aef10fc0edc4ed03b6149269dc25d04b2251258fc56d15d1084e10985208ff71bb44af87fb1a752c6631e8b728ff71bb43fd8a07163e25e43668a790ffe28cc6bb8a010dda2c626bbc7510d9228842a2866d0de618f464947fb9a761bb43a886cb0d9a1fec500810b0a5e2f045ed47fb8d9a1bb458f897912be29e43ff8a3304a21d443648ded13ca191473c87370b4e1fec4a14b1f8dda2c7c69dc6ed0dde282c3f486ed141a1bbc50586cb140e36646f88a00963337ac5e589e480e301c458c408f80e2023a173c07105cd08ee038823a874b01c41d24c5780e2315a65ec0711da131f60388ece985f01c47224c0d80e2396a335c0710cd52d1e0388b468a7f01c429f4bf980e232f25f8c0711a75002e038800a802701c400949c780e2271a5b7c07116dd0cbe038832e914701c4451491580e2245200ac0710029033e03880ce963b01c458e4b0780e22c1a5f5c07117d50cc6038833097c301c45f0483b80e2)) (q (ReplayFast.packedGroup 6 0x1bcc3b2864d12a2108c29681750ada2cbc2c38d3a82eb2adc2f386d1153100c62a1817500610d7e1fc881d14b22f520bac17506be2e5c4c4435f8eca0f0c674881b0417291460e8c7682eb1d940f883c3197215fc0ba814b15562e5c4c682750b7216d41e188d712fe1bcc31e864d083e293c6bd874482eb0f0c3b2817519d2206c7208c7682eb05d42bf83c303e21d945558b970de626343268e411306219429685e682eb0f0c0f887650682373c597828517a105160ea81948063150c018893b028a082c0ba42f782463302105c20b0c6105160188543028a05d65cb892a828b24ec498893711960f0c3b2834106be0bdc5fd8941027224a4036c717159500c61e187650a8600c403689ff0dfe0514602874b0b6a05d44c4838f1e821be45e2813913fa10fc1a4852116b613942ff8e7282eb16dc4ff89e7138a0f0c3b28e051bae22dc76e8c230ca216042ec882717a2222c1398698828b27fc4f389c511e60f0c3b288c5117a20944078a591bae26247a08139078e3a42036c03100da150c0ba8ac1148e1bfc25d8765028a0e3c37c8bc511f6273463389e0828b1d941e185b50dfe15f40a588d712fe23644c68c210c8e1e940a289828f4b15f437f83c30eca14b43d2880710ce392c3d6872b1162213c43a8d5c8f5b16e42db84bb0cde19d45f9884304e61eb41c28383069a0502610c9611e6a1cba560c5b90b6a0f0c3b2814b15821bfc2be8b3b02723d0446b897f083e11043208a4f100e202c52c87d70e5628ec33786751a21107e4bf88d70c4216d41e18765130610fc29685270a4204ec272847d100e20344048a2b10d622fc2858e4b083e386a560c6210296274447f898f071e3d045e281390bfe293c21f83490e16201c29084e50f9d18de5cb898e82eb1d941e1834117f60d7c4bb890111fe27442da854304162824323817513c6051621e806f184214840a286e3015e0c5413e863682eb16e425d83c30eca14b4211864502e62074403883110ce22f46c488bb04e605d2105c3c304150d7e1e187651c0d01b6018806d07861d942a1835f1e8a291a3d2c52d0c8a1e92523c98f141217561c786f886bf0f0c3b282751c8222ac24881391e820d7c4c744918e16070c54a874c86bf15f4611406d8eca12c41e1834117f625dc4f988ff13a20bdc09c82e71cea150c0a1889d01120d7c50486470922278c020c43d00da2f84774804102ca1be2248c35f07861d9429684230c8a3c8c0b98437103a201c4188867117a362445d82731e5e3cb21afc25907861d9460e86410922201c0b9835e89630f0c6eb88c5180905ce29684b080630f0c3b285430062175409c870b158223143a685b5148e26245888aab02e627f2523c11f071e1f347988a4715e12b061a483c3101e31e22eac031063b1c5c39d8ec10e72165433f88a68493175429040318eca150c01885b504920c7409c834907862b04522881b19c62e5c4b08acb15a33c9c6344ac195e22d6c7a687cd823e0e3c1b8431d84921c5c7a54249806216e42db84bb07861d940a5834115a204e43858dd7118a1d2c1248f3b164a2d9c5ad831d0fa610442748ac70f990c763b286570d32225424382591581092638583c306822fec4038a451432204c40d8a63175e0e6c1cc8d2b01fe092432c831c95a3150c38b876507860d045fd820b15563cca2eac6e30629082e12c834104ea307432085ff100e202c50c8acf0fae2eac3a28c090f9d05d62ea8f2c82e70d042da862104ea307421f8807101614843eb84e50c8217fc3a287ce80630f0c3b285431e1204e41a4870b0e9a23144078b2516b604ec6eb8f4d023e0e3c0b98377155a0dc40ba820b06aa00c4039888f0c97192c5684f4d955626320b9c11f071e05ca784c7171e123d2e7a08f4999da1cec39c85950cfe3182784c76507863c2438b873b0e72165433f8c829e8f0d6c0c68e6b0025086e3b286ff0afa1cbc45b88251a56200c3c0821b01b93d162be8c05117a29646114f41823e3d027a1c4e917b50bde3b2870b0e9a0bdc4624c5584ea31523fbc27503850cae04d87f706552c0e1318b029973043465c83f8949f17fc320827516b611f41a6813b0282149c3d384371ae618ac5278a369dd3128401f8466946f096c51b4af1867e1b9c57883868e1309941ba45d58bb217541fd832905163ba2248c641183a17fc4038a19159e2eac283861a86bf0f0c13a8641183a17fc403880b101a29144048a2b159e1f5c435881b117e0d7c30d862b0c52124432884291a21124e05d85ec8287044c0a144918e9a1d3c36887070e121a5c24981e70921168e2c885a2822b0d4c1c7871706e20dbc1d68115024608e444b4f41871e3aea79fc10d145d121e0f384869e7b297c6114bf597ea1d2a79dc04700920e0a748cb6713360ca47484f39807210c279bc7390b2a270279ac8b7104a2332799cacb12e907ee2f381fb0bc9050e1ad81431df13cc6556837106ee0d5444f88cd04ca25c2703c6ff0afa381a797c451089a0a2c2ef83fa9e5b392c1dd827708a2113414584c907f632742ee874c9e570d6c77c4f29839e0f9a3d2c423145630ac5bf850b0496096c27487730f4a0442793c5a919e912460fc877b193a024c2f284910a15339e7888972838f293452283c304ea2d6c720847d14220d2c1a681c70d2e05043d387ab19ce1db2792c73b1d82) (ReplayFast.packedGroup 6 0x1d9c6ce857d13ee27544818e150e5e1ccc38186751bea257c3a3c3290e8d1da64af87671b3a37cc7098dd685c31d9c6ce857d0e66285433d82e11be91d3e53a86771cb912d601388e301b212d23a3c3211a41193e018864f078e26423a2c12310d9193e018864f0a96257c55586f31bda282c21f863d13ca3a2436dc13b152d193e01885430c9d107e07f8d97083d193e3278a0108be2b2a327c95f137625e41a08a790ffe1e0c128832316a22aac505463780c21842312cee116b512d61fb83f9117602f417c84b48c0b1d8c37f83410786181431287f911562ebc5178edd1846009c07f85750b0a2294571822b0fa6203c2fb462586820f0c522887d14fe17dc312874a8c6329d45338aee8bb71d942ed4609830a1f0404945df89e222c22edc8ab116e21f44128d171809044618d83f680531d942be8c23116a21ac24388b1109e33bc1e186ff115621f43a58363116e20945228f3b1336079c17e81110f261b646b98bb30052142a2eac1f1197113c643a884f166a142a126c4f1049904461c28111070d13c6385834107862914408887d1b120e6c1e8874d01be155c563424d8ff2206c5178d9d01fe0932243c5b91df50086087842b00422a1c2894457966605020fcc0ff1e85079e0fc83fb018217b2010c10f004104461b181110a1a1b440f3874b0f560c0c3cb411186c603640a087a70f561e8c3cb8111060600a45fa441f81fe34fa1b1c4bd09761d3a126c7f9103628bc5d783f7021e0934193831f147100c6018836313160f1e2a18b9686c700c44da89590786150c5558a0306bf380460e432d835e06c404582dd115e16aa124c7e3038d050e5918b5a80672aac4db4031806200cc4a5854309da2e5c4be86f30c7a193432389ad087e26dc6258e88807f291443e8ed511c500ce01f83c3006625740a18041124d050e01f80330eca00c4090895d0dfe150c2768ae90ada01cc4a38115024f22ac397403f806600c42a1803f02860f0c3b284ed024e206c0b88a47008224ac2ea893e824f18dc674892b024e0e3c57486f91d7615b449f8b3b0271050e2a18031006600fc1e181210eca13b457485a50b2601cc630898f0286206c522887d02e230144c685b50c122bc403286e906921c7c09c414382422ba42c985a518c2193c4c288d70ada13b428c899507861d94466896107ee0fe4695831b090e22540a181390dfe0f0c59d872f0d3225220a1c1430cd60ae420a8089114501ce1c78a56807f0f0c019803f1d8a1d946748073128104ae33586e70dbe13bc2788419075a04ac0fdc2b9001501ce3b283f71bf20fe201fc3c30062048457485930b4a150c27680330eca01cc01f81390e1604543fc8a6c807f04842768519132a050c33584150112002c01f82b90d020bc2039c3410eca01cc40d881d022a286437f8a7912ed01ce3b288cd07ee0fe46fc8976806701cc0188543162e2e5c4938033128d05161d68145076501ce2a18b970062150c58b84ed0eca01cc1e18175103605c47a6417599d224aa0b8ca451c822fb423e411587863b5a039c54300622c5c08a863100670f0c276876503e20fe440d881d148a28646c48a2f027603dc292852315d214642af85d1013e07440b8803308ae01ca08ac3c30eca30744038a451432206c77e86871e1604e467488e7166d036e34c883d112a132c3bd4065948a21f41c38bed180901060f8876506bd00c62a18031129626cc03283b5079a264c02087611372045406d897c808300c44d9894b11be26a44d7854306c626e437f804112fa0e3c5e28c6713590106018834113660d8c4dc86ff10b624bc03283cd1326252c2be83c705ce0b1c1e983d511be26a44d785430296050c44b8019023a022412c8175136e191c02089ad0a5a1914211817303f61f6c41885b5065a092421b844d177a01a4308866f01fe363a196c299053a018419640418112047402041fb8a5a05cc43381fa82eb0d0413a864102ea201c43f8389147604ec21b8be082eb19042ff82590682286456781750f9d0f1e4dc89651d721cba1b1c031136601941da83cd132604544be894b0a86036a0bacc091755036e1a088df135226bc55586f3136e18f432689ad087e09642ff8e89084605cc09d861b10fe14945198c5509ca1d1c36d4065806226cc4a58543155626dc46f89a9135e2e5c379897d0c7a193460e89ad02e6201a018c5430eca00c44ab83c300ca07c465c836280cb00c41e18957129a254c3b285430296249c032895d0dfe15f40ba8947071e3d0409c83490e5e22ac4588bc50df2204443e884f12a2256c1cd8c0507a2304c5bf855701b619d46aa41758afa1bfc1e187650e5e22ac45b88b1148a21f4412884f1b1217dc602874b07f20f1c18181f90bb605d2032c031124e150c03285b515561bcc326843f0a421b7c79240658062150c0328363972e251a032c0310a860194555895a80cb00c42a1814b00c9079e274814082eb233c4a987810f52050407f8c7e80cb255c1e1817503f2079c3108341119e25344a987650de618f43268951087e17fc211852d0bb2107c2bd85df0e8a1fe44178871175e0d8c22a8e59049e03fc3b480648e8b0d045228a7f0bee09ec64e441f8a5a107c425850a8bb3139436885250e9a04ec462880f11c5107e29681f903ce0f0c3b28a4510fa17dc3a6827b0da232742648e1e82eb))) (q (q (ReplayFast.packedGroup 6 0x1c5c0fb852f0eca140c432887d06c607544f6450386a603dc1ba81050e2e07dc297876519ba179c2da81d5128a249c57e82650982239c7a3886083ab0424190879307f2206c40e8a45145633bc17a40bb8e2e07dc297876507f6206c40e881f10462094522887d14562b3c3d987dd10d60c6467084870bda075426580bb02be057467789ed06f703ec0848363052e09c41bd8771107e1c1c300874b0fa61944281861c83ab14bc2f68ce106320d8c1a98717090a03dc082810903aa0dd46778e39075a03b411c8a3914de053c3c94a3986a6251449382651df22182242c52f06320d8c0af851319be103451c41d58a5e0d8c1a9871701ee0414084837519de07543c982f594de27b20eac0f70e2e0bd41f38f2903aa0ecc0a78945090a249a0a7c273052e053c1c14a6f9ae63452527c73b0e2e30e251cc4491471291e3228c2a947313444238845104e1e1c3838d22933b0c8c5c8499581ba262c42481758eca228c49583c31706260c7268855104a05d24a4c3110d5d239e2ca899c914b2e0c4c148a395a23d22424c0311212212448f87ad120e0f0c2bf87651706245c3228c2b103a33a2424c91f0a5a1ee65c189168f5b193c3a9cc810e9b16a46db424d80c20a8206ec03101ba24444da89b30a5e09344dc876117b11d16390819113020eba126c0dd0bae0932304c68b14a1093606e894b01ba093401889b5136624443a2892f0c120f344c947458a5e042c2bf82e10f621ee407c46098e2e037479b8886849b037412685d784b2252a262c5a90b2a2942126c0dd136600c448889b50a5e042c4d489af049a09b43fc8801102221f45b18a65196a13142b685e10afe175c0ac888713261c2c1a18b3107361d4c32c81c101be1822262c031122226d44a5826d10022994297810b0a262e0c4d684250a1a1b645b187f9148a26a44d78bef1a29093606e8031122226d44d9826d0ff22004408887d12962d8c297810b11be26a45f7824d0ada15ec44389930e160d0c598874d0e960bfc790424d821614bc5b18bef14ca32d446f89af0a1a3adc27286d90da21d343a585b9098a09344c9839b1662061417f87bb0f25093638b824c898b2d8c0f687b9189e360a126c7390cda2ca46f589b7051a26b207ccb8313590376018824d01ba24744fd89ff078603e224eca15109103e637f876513ce27144798a6b1bce206c40e85b710fa286452c874b1dba308c328849d107e37bc41f824f04c222944b480f91b89037612680dd098a28141e1810b145e1bfc3b187f9143e21f440f88b10e960fe41fb8edd18460bf40f981e3093a19442ba8d1e8e7b1d8c49e8c8f0d2b162479e44c5849a03741e1874484af1a5441f421b80ae057a06ec031123e248c1e187650afa308c455887d180a16e445a886b116e209446389131232242469585db03ce037412b821a896b28bc25a8bae849b00c4126891d13f607dc3b2873d02721c2c1de8343098a206c40e881110fa2864598874b05fe19644e288f314c62cdc127826101f20974001473d93f60c7449d810307861cf23d1cb710f451eae191825115f20fd23d3c4e709d20612126c031049a1e923a3c73b1d821d1a3d2c91f12b237ac3d1cb8313bd1da6673893c849b0f0c1264747983616b2126c24d0e8b042c39ec3411b8919ae2148512849b0f0c12680310cd6243c39e890715961a1c39f85a919011cf63b28e23195117562d4859516010936018890b0baa19ac4878765118e244c48c824c8bab1d942ea466b80621d9433585d5120d19ae38b864f99da1cec39c859509e319fc58044c18b521a2c39e42e194323a7a0fcc34703f10b26208840d138a2dac489403180620b242a5812b172e2642095c031025622dc4018a6d12bd04ae3278031141a26ec50384c105c2160c095894285c30b844dd44c186821d9c4fb89d51206285427885810ae21302278c767142a0d044fb89d512061cbc39987030cf613064af8a790646287c40f8df4825700c44bc864f141a26ec1a082c90a96281c3b389f713aa066409084f10ada16042b881170a2e130440d881d148a204450c8baf048a04ac4d383b70e0a238c68d872c82572414335812b1cee21b479480cf01123a6a260c1210a96145c27283410ece367426089a7076e1c141fb872d12be1d1c6eb86530fa51306482866b0256130473b44f1941a26ec50382e18ece27dc4ea89030e5e1ccc38087030cea257c5368a1f103e36743a38df4859300c45038a010ed226441c782c90a5614b478c42c98062281c4dd864f141a28043b4899105c222d443588b1116e20944558811148a0e3c3b389f713aa240c3a289790f4619dc3b38d9d0afa0edc382834916b20e1c0f3839907360c7c3c082a90592037c3b8842b09e11d163b38745128633a41db89a706a62b141b8836f0246397a3a2c745158a355a3d1c9a71e82250c0f883fd0646257a3a2c11f06ed0b861c7857d0ece1cbc38289a71e82250c0f8857d0ece1cbc38289a706a61b44170881d145629bc5d942e18afa1d9c3978705134e0d4c399866d0e0627dc4ea890305c20ff44bc831b16062b143a283708ed300c43278a0d1402281c2be89bb0ece27dc4ea89030ed2207450c8a591d7a2ebc3978733021e03fc380870315a51da60188a01140e26ec3278a0d13ee275448187a3116e200c5d78a2f01fe1da23d1ca071376) (ReplayFast.packedGroup 6 0x1d0401880291246089c3d6890680e306b42ca8071197a0adc178422787d61d0401889091232244c46383c30eca07c42bf848502721c2c1a48ce91036208c522881110fa15744358b2516ce070c5ad8b3107a21d2c09d826f1242196411380db1b4e245a242c3eb0e8200c4484802912460dec38b8acb090900de1bd8245006e0dbc1bb835706aa11e41f587410062189409c803712120aac49340378c4a20dc09c82ab0a5e07dc1e1802906f609143b2836f06ee1b84373835706aa03dc4158cc30e0e1e8c09d8769006e04a420b85290b6a2f042f3403783ee1d9429787070f46337407b893100520dec1f58741006213e41108131006e00642b68c870926335c40647698ed2250241bc62502720f0c1bd824507d61d0401883491226231c385876506de0ddc1ab835519ca226c483801919d2206c522881110fa0e14592839b07a209c406f8aae8c4b0dec2edc2451691121612a890a805300a437f848480531c941f5874109f20f0c01444938a5e1d944988291090e3692242c3c314b90dee3a083eb09f212141e1837a890b0f0c3a083eb09f2124c2ed439f8dfe1b0c362868f0cda18943a5437b81ba000441b85db00620dec2bf89410ada1d9429781f713a223fc4ae87a319c22e0c4378323065225dc242839f027121be4ae89e300c61d940fb83fb103e1f7432282a086f725740fb89d111fe1e8c29787650bda33844f98b8306f6278c19484c910cb095c53547a383ee14bc3b2886510de291443e88250f12369410d84ca873f1d9427f82ab0af60d2438589f311fe27440fb852f0a06095c6d28321073d13fe6828a9507a10e7e56788130f2e2ac43df860106a21f3c0c284ff16420e7a12bc52f1036207c12b87b30435140e40387b10436321a265c76506520c8450d448585ce1e8c1738353179a099444e818d1dbe3be210dc1090435095e43e8a451a2a286c369834d06961d2c3b8825686f714bc28181f70eca17b467083fb1036207440f8825148a21f456787b30fba1214084814f1436017475484cb06f5121640f87b3103a28ac40d887d03ee14bc3b289310909176e1e18001005300c406e8923008215f43b28c230bb600a2424c8af180520de1e18031131e1bfc52e890c8f4704643b4c12911391896584872a8bbf108c2ef872a89271bfc52e4001909200043b483c312b204140f5849312e60c8c1fa881f0f661e8a249c95903d606644738acb0e2e26841a484930c4a20da473c31b15961a1c38b87150e261cfc2d687c1987612bc61987bd862229823b4c3c30002256449e88490ed20c8c78789a10692189450186471556124c0f981e30f7a018c5c089de8f7b14ac47b89c913d615044ef864517221f643de8a4516ce1e4a249c52b07ea207c3d987dd0a82124c03189de8f7b1f643ed8a450efe29ba249c15d05420a5c09d826f04ea280c113864513bd0d8e73083fa855715fc08283bd05550c0e2bf8105055707dc29787650555024e0388db7002900064248001078607dc2978765012604142bf82ab99d2124c2434093953204e40fb87650a5e0fe4411886b19c2207c3d983190e16206c43e874b07a20d8c4088a4506922c940e18b3107360c0c15587bd027a06143df87c10f2e124c498894d01251ef60fb876507f2206c408834916620aac52281c304621c2c43e839b0a5e208c4358ce1103e1ecc18c83d106c6042407d818504661ef44b3894d0ee1121e411886b03ee14bc3b2848711cd2a6638b81f70a5e1d9454c8995064624c41fd881f10461ecc4358159027e2f044734a998e2e26545e0896694370d8c68a8a6f0da638ba4b3c1f70eca14bc19183fb104621ac670881f0fba1ecc40e8acf103621f4412870712ce017475482970bda392c09d826f04ea132c1bd89ed937a089c4e649959e4a249a4b3c52f0a0607dc38381090eca0c8c1fd881b103a207c522887d14561f741b1814f0f2633bc537400187860002498c1f717de0ca43d98e52846720442b7857b0afe042407d850119a2024c41f87710f820d3c0c28232917f13fc30e482b92620464094840a8f3b249c4a282e7023211e60948860800300c44248995000202ee2b680b78e761c543898c830e7d00060fb852f0eca02ec09c870b156e16dc0008479092602dc54c81e68927207c41187b310d6124c0af44798eca14bc0fb8091020a0e5c02e832907f6206c40e881f1046209443e8a2b159e1ecc3ee886b02ba17b42658cef06f50e5e493894515961a1c39f87150e2616a465f4001817604e43b281f7000229aa0eac9ed05ea1d940fb83fb171216e42db84bb064232843cb87930f7e06140ea42f59596259a0eac82b069216e425d870b0eca0bd43088771100e202c40488130fae22fc3ce8e1b0c0e132421c86410c550006297870b156e16e42db84bb1036207440f8823148a204443e8a2b0f6621ac3a5831911ce041408480fb00021c543898cef1906321c4938e4f197d0006385834903860c0c3c982f5000211e463540bb83ee14bc3b280bb03aa121c50d80c101720e5a54ccd6b02bd121e3b285b9090e2adc4338a3994562ec250dc0bb143621bc4128a6a943707540fb876514d6239e29785ed19c2206c40e881f10fa28ac3d9848483ab1c5c0fb852f0a061c1c0ea832913d91c1e023804500922b5a281c1f70eca16e4243813f156e21943698a1a83ab)) (q (ReplayFast.packedGroup 6 0x1a6432b861c86f70d2437f8a45102221f45b3839b0e9630142ab883c86c71e745e6432d85ce06dc0d88089031a2242182c18d059a06c2181c7211b210bd6031829e85bb299c1b4415384ea0f0c37f80010ba60b7469583f91a3a078c3bd882d10c6054c17a88ab16161cbc2c28ab10ca2194c3a588c51182203c3eb8a110c5e190c21c42f58b7639020a9c57509ce1cbc4558a4508fa054c0a68b2685bb1bfc40d881d148a21f47208a5908fa1d2c397813f0d2216142ba847a847708ec7738d41179a0994447818d059a39240d8808b010a2bfc39082aa859b163c2cf82ab9e8e1c7c0094287955a00a41b7837706aa11e20dfcd2b07f206fc78341c79036207c3ee81c684bf1edc0ac425783d61a52119ca5b150908be03e825f00b200b464c4225884617fc4098acf044a0e62113c59d0e6d08965c582cd0c35079e5778677116221d45c541d58226366a0bacaef0cee095443b414f8b0a209a0a3c5750e5d03d62ff86411925032e2ac84e9030d00a64a2826504c62182000c02900022562049c1f30f2500060008255012502ee522887d03863a043a5409380521d041f584f9000209141e18031123e25cc0498a051e221a1c5658c8f11ce3c2c39f8715027216b41a484af07ea0bc440d82a31dd5024e01489730e820fac27c80dd1316000412283c30062247c47b88f913d61d8c37f873d033235340498d19002e2f3404481390176308c396856d0cda10b40db82f105e60c145a3409387d61d040188029123e0f0c39e81990dfe1d8c4b989c911ee27ac17380cb027100063a083eb09f200a41e18031123e27244f58001140a1d8c37f873d0332024c09c8147119a206c40e8a4510222964611872d0b0a15d41a480f4828f00a43a083eb09f200045028093027200c448f83c30e7a066437f8763139223dc4f580cb8692032c05dc8ab0176291413881c28197308c39685850aea032c40d8a45102203d668d8b2481971d8c4e488f713d633546958d1d0cde2ac205dc3490dfe1d8c45588b7148a204443e8825164a2d9c6828b31073630143a58d1d01be19642ab8c6a81270fac3a08029078613e40008a050ec6024c191830681271d041f584f901ba00a44c583530062247c1e18001140a1cf40cc876311f225cc1738d1906ea099400b818d065a077c06b80cb01ea15b404980ba81eb063476f8e4901ea022c36f84f71e8d032e01483eb0e8200c448f83c30e7a13e406e898b06a606641738d1906ea099400b818d019502ee05d836281af04ec77c40bb82b202ec56a87ae812713e401488f90e820fac0008031123e0f0c502873d12e603744c5819905ce34641a9837504ca005c0c6832d03be024c065c5311df2051c4ef8edf044a028406580d107ce306c0ba84a7138d024e1f58741006200a448f8109078613e40008a050e7a25cc17380dd13160d4c0cc8d1906ea099400b80d70dfe1d8c4e488f703aa024c1fd881b103a207c522887d14b21f74602874b0e56053c5a8866f0cea1a6441e888d111615543b88d730c061f42049c97305ce005c0c680d7072a28141f58031123e272447b88f913d60c6c190832903ce2964395866f012606e41f380a1061e089442481b0812723dc4f5879301261f9415741e7900e02ec537813f0f2507561f58741006200a448f8109078613e40008a050e7a0b9c06e898b06a6066468c837504ca005c0c686ff0ec6272447b88f913d63c746c883ab02763b7c39082dd056616ac0d784a70946073405780b1019607541fd881b103a207c522887d14b21f74537847d0e961cac0a7888b0cde1a620eac0bb14562b3c0ba89df0c8a30b20bac54108d502ee40387b111ea0e0a049c9c911ee27ac3c9861113a629bc6b986030f32202a015c66f0c3100a61f58741006213e406e802b121a00a40ba898e806f228c495402b8056089c014895d06f6091401b81390556024c1ba86e11329024e0158227006e04e415589270052257408c812910c2249c4ca87130e2a024a01bc227078600ac014895d0e2e0c0c4ca402b844e14bc0fb83c306f609143b2802b02721c2c15581e706ea0cfc38384ff006e206c40f8823148a204443e87b310d62c945b381c316b61d243a5821b19c204f4138828702be334405d85ed0a02352411940bb8ee6036c3df8c62806f089c29781f7078600dc015813906f609140f383750dc21c1c3b28da5119a0a44142832905ea070c2488ad70f46203409e8b63043602ec0ea85ec83cf089c01581390a5e07dc1e1837b01ee29ac40d881f148a1ecc0e1828702bd00ae01b822707860dec12283530e2e0dd407b8bc10a5e07dc38384930056057c2068c8b0f6100de113852f03ee00dc1e1802906f609143b288ff13a227cc3d183d102721c2c1a484ff04ae03dc07d810906ea079c280822f1b4a206c43e823314fe195c3a5422f86921c2c19083290f26140c65b822f0f9d079e3728765027213fc1a4870b03ee179c2da81e71036291443e81c315e22d6c3a5826f0de2331450441e793e6274447f81f70eca079c650824b0ee1095e0fb87650a5e1e8c6708931005615ec12b8da505220a140af880503850f460148765044e0f0c0fb852f13a223fc3d18ce113e60dec122835306ea03dc498802b0af62192015c7650a5e24c40fb8493090e057c6d287af0f62291443e8a2b099600ac289422787d6) (q (ReplayFast.packedGroup 6 0x24a001c341132d0006001800102a605b40a58225128e042c0a088010ffe299451980cd12a214c421185130ada2dcc31e8dff045f19b439f4141997609b409c81411a7508960b6814b000600040a984f9019a0a144a8813904ae249c1438aab1a8a256c7048b45045e08944a2422f959607f44f442258bfe0d2408281eb077a1c2c211822f044a207440383f51a0a070c5928327063e09e409e8ab8850f14f400042578b42331c4e5416d800600040a989090a9e13e45558d4512b605b42ff89511c12108c6d189471b66097469d814102720e5c38580010682153c6c5810d0276298c3fc8d2d14fd050638b8f0b03fa1a0c39d858d197d000e00080030a9a13e414380cc80070b3400081530282000c21a8139068a0e7c000825904da1fe4408870b077a0d0c1cc839b11d2276408587ab054a078c0f987970f7e1e9c6d885ff04ad0d1600081530282000c166825904da1fe4408843502721c2c1de834307320e6c3ff8a3311d22764085872503d605ec1a28ac306420ca43bd88890fd209644f08e090bfe31ec30d86551a1110d6166800102a6000c3928717047624d40f58a31068b0b3400080030282096413687ff0f06042c19187ab068a1d0c3f4825911d226f44ec810b13c2382465242cd828237ac0014141800600040a98141130613e416689350b42272c39f8eab0e2a1a1418542cd873e052c14282cd02710e7e3928a3112d61c4c38a81fd0617004c0058cfa859b07ac45082578fd227820a0c00102a6050400081bd0272235c4bf825712c22b2c0fe8cf484af0ef438584230c8a018c29880010ba60c8c12a8b910fb21f6c3f087dd14562b3c41a881f195e187c22a83f5199e32dc33c81f3108e134a0dec4230c8a14c438b823b125604146a987b114562b3c2898af71bfd050627c814b050a04e403186450846050412b85a113961cfc75581bc84af0b3412b8928859b191415687e9127d0a1638b835304762b2c39d87391d82163433f801300160054134813106e9095e0fe82570e760b3439c42578e261c5449c41fd8b3a21020dec7150cda320c1918255171e2e420a0c3c303d604146a987af0f621ecc5228a2b159e207c0e18caf050a0fd2001c00102a6000c1cf854f1556095c1ae85d31c0a23ec4f789cd071619142118a6d165a0f0c1a08db30ff220043ff8a1f0daa180c3008a45102229943c18a33103e36242fb8dab04e619b40a0842306462e4433c83f500c206f40fe8ab1021a0c2a001c39f02a600042a78aab0006368c4c640038002000c6d1898287f70c8c6b8866d0e71000e32182750786000421185ff055a0fec3438f0b02721c2c1a481c3100e202c4098acf0f9e0d443eb83991716186c51b84111476315417f86550496012c00143fb9b4625821cfc00102a60e7c48589170c8a108c15687e912410e7e3438acb0e7e167464042ad8bfe0c8c12a891b16a10506785813907320e6c15681c101be1f9c3d48140861715dc28842cd8d06163449c423b8b42221a0a9c00102a6079e2e9895482a7054c0f3814b06ba00041f58174840f0c6c35f41e783ce054c3b1800109f22424166864d09ba05b402983c3040e0e7c45b8927104a08ea166c0011212153c55583c3000224242a78953129a233c3b1895b087e181427285210b6a17620f3c1e717960002143cd4502d9081e26e864d1616308c336856d0d8a1af46ac830b040d05b626e854d0c9a1bec230846902da10d45ff8d5883cf054c0f383fb1bd627843b1846a83cf079c0a9403f807e1fe20f3c0010a7a2dcc6a2863d0c8e079c12bce0513c1079e0008ba30a7a1d8c0f382590846095c2b682870b6a12c2143c52702ca17d212bc6ff0ffa1cbc36b88b110ea186a0f3c6ff0ec6248461a85ff0846186c43d8875100622c41b0836918461b6428289191226231c61a864508462c146b2870f021e03fc33a866f1a6220fc30d89691cd9054e0008153128e368c066800116e61d8c00086ff1b4624244a883c304ae249c2988953129a18f4323895b087e108c2ff81e70e1e0a1c3788b45059a04e41a484790dce13945128a7f1132203c40b88710b0a2c9468d8b8a88f3148429285b50276301454a8b24859b249c4a283630f3a0b34014415387f6054a16dc3930de90b0e33a866f1a6906fe3bc8e3682a706fc0a5800102a603362a68d45019908ee1fc823b03be163c6ac423b89ba153432683f707f20c6c0ef8bb51ab1054e0df814b00020fac0a9817587262e8a0a9c00107862dcc31e876308f21d8c12b80010a62108c0ba870f02a623ec4f789cd05b619d4337823b02720dec16141538846018c2988763090a012c20784b902a512163be8a3a859b0b3423dce4901160aaa11dc353127e08ec4ba447993c211ae4ec89bd11d2054a161c0630ec6206c41788ab1a3a3354695845518463854161425f83d6041412f8a84837f0fec0df439f8dfe1d8c2c48a85073e22dc18d8afa87f7191c5b98000837f0f0c1fd898d12fe235c4c287630c82071c37f80010ba606fa1fdc3c30dfe1d8c00085d307f60e3c49088c71226246432081c7037f0fdc1fc8d2b0652092454281bf03fa30140de88c5101e11f21fdcba3000109264558249116d0f9e0f18d1287a3250408c876885b70f0c37f872d1b1a0b6c45588b103c607cc1908a4510fa21d43bd879314de1d2c44a842b04b6) (ReplayFast.packedGroup 6 0x10608a83c3008200fc0fe81bd027204043b2855d13f504060fe80630aba279c4e289fb03ee14cc23089710b0e2b2c2b685630e26229c2d4893b19d2206c40f8823148a1ecc43581011c96321a0fec55d13b906f638b8acb0aba018c4fd897103ee118208ac0410a7a2dcc555863d03fa08ec00084b1007e0f0c020828500c606f409c870b131223cc4f389fd04b2124c1a185ff18f604543fc87ff10221e0c5198b3107360a7430d865501c215641188dde8477063c3758f4c837b018c3928717047606f40c78001127607ac2308490837b06f44c44285930627740c7800083fb01045b9863d0a7a2aac01f814b0e8207bc258800103fa277414289fd12e2018c09c8323141d12c62768d790b322a9c28a449384b22cda0fec1fd15961c4c67e4461864636845c8437b82062e821b6c43f1c21076e29b8e8303b50c1e29480ed0ad50b0e33d86731085095e2ba84e7164d02ee3c3884509a501a637680ba8083010401f835d00d2052c1f5853707261be4161412d8d121b12032c63d0de50106020895d007e052c0348041049a10dc1e1853708c213b44f1864503ce28140fb8e290a66018c3d988331c4e2aa4228404180d200fc032853704ae13b43b1894712b207dc1e186ed07f201046f3881b124e16d4522812d15e23c6c53e425782960a1c12640658ec601a401f836d00ca27844c189bd07861bb41e289df03ee01045358d8d126a206c33a866f025a0dec29b84ed1e362f3409c406586da00fc3b1806902960fac031853709da093421f82870df20e4c03283c30dda0c1c12b853303ee379c5f68de484af191c49e8973025a315c28c8f1b0d02333412b80ab05e1019632286ff0ec607ac1e186ed1b1a01041fc86750cde23dc4e489eb1036207440f887d00ca29643ee874b06960d342bc8d351086343c3bc43c58a8a2aaa1b6c03f00d2052c31082c3887e093629b81da837f135c3448d068373191421086751ac901a6376803f0372000447989e7138a27744ff895713f6018c2998069049a096c12583c303ee1d8c6f28de71b1a04f42db81be849b27ec03189ff0c8a27144f388f3078607dc37f876306da379c6c68b0d0e9616dc161420b86ee0dbc1aa8d3880d30f0c0fb800113ba14cc32286ff0ec6018c4e289e711e618842658275087e20e444288c515ae11ac5f283c5027604f434885b7096201a40b884550696377a0e3c677169906e63a081ef038e00fc0a5800111e6279c4e289dd13fe255c14380630ec61bfc12d8645078614f455589fd099609d44628c05078a16d429385210276139427a8e0f02e205241948d7303721e4a0e3c741038e07be3f48bde838f00fc00089dd13fe255c1438763078614f40318aab13fa2d3c3ec8a451c8211f42da8c9082cf0b9c69c4127865207ba08dc329049904563858492807f046c08a8127038e00fc0b385430415145e19183291a51092602d86368417063c3a083eb02560a1c555820b1411059e01f811b022a049c0e3818f0e820fac09585431c0a25742cc873b0b321c4c38a89d715b232fc0b38d74807f046c08a8127038e150c01f41c78e820fac3768031038e263c1f587410dda00c42a182870417295c54f8163152d071e2a18f4d128e19041438a550ec626144bf88d70a86092454b8c2302c62c7a093c115024e063c000854312ae0f0c0c7800114da082c3fc4127823615744c441158236071a01fc6ff0ec613b401f81150ada049a0e3c1c7121100fe37f8763031e13b457480f7007d071e1f58393121a071c70285ba838f24340c780010a6e247208dc55d0236168a0b8c5ff1ce62d6a08dc38f123a0e3c0b8891f0eca046c49183c31212246448988c70a2e14dc55589210c82071a28bc7ad19d2241a218c685190105c61c7811b124615142cc873b0e7e1b7c64084a90a29046e1c789090236247c1e187411dda0104483812d07860104483830712161bfc3b189191226231c1b68be50b6a14dc2768ae90a4615b42d2859302761cbc58088ab148a05c459289211362243a1b6c763118a22f44128a591be63674764411b8a8a0e3c484811b019a2aac490876309da145c78d856d179a2cec487411b871e24241e183071216151437f87630e823bb448c8913118e04bc08d836d050e033448b86450862206c0e3887d12421d2c323860b194d10c63b183c307f2266c0ef831b1aea31242188b01181a2cf2183c323060d168e2d1874107d61bb45b680308b771be449045a38aba168652b891c823704bc08d889a8aef012c024862a8abb1bb400042cf97160b3c30d45578cea185a2aac6670482183a281c00b002a106a24ec4e70f410c7e18f849c8107120404144ff8c7e36fa235c6ef08d504560c7811488e71f9423944cb8c8a2a32041c09f010505ce3228172881b103445440db897a036a06bc35b01ad12c63658cfe8957063c6eb4493831e36c2248c8ed13fd121e2098d30860f1d8c183448585ce39da20fc18f13850d1e1a3841e88f31d9c674431d954a0c72235c64118a911a63b08bd488c31d8c33e4435831e39a21dec6431d110e7e0c78c74872f063c6e14345831e238a186c18f1175075608f81d4859b16642d142a58d0e39fa143c53d1a89095e2558f3881570c3405542258ada14420f7c1ef07f905b66b9838682a7161433a872a82830d0c09c403f878600fc517409383c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c1fe881d14b2051c411886b007e02ac00d804700f219dc54e4079807e006c02383fd103a296405683b50b76024450a81470b0a01e2056c6fd15d901e61e083bf07fa207c3ee87b31042206c1a983b5007e0ebc01481791086209c55880e3108e017405685310a0a133c0ab80c306fa01e414b82470ef102b602e83fd103e1f740a88bc901ee0d8a055c52f0afa29242d181c91331024602383fd103a29640a3882310d600fc1e080910a5e15f452485a31331024601f809081370d4c03f80ab0759011e00d832305f60c9c01f83c10136011c03f809106a60ed405683ac808f051c023867b0e6502b629782c7076a22dc45888b50f12213c435831919de29243bd87930b6a218c2df8cb5196e08a45a5875f12bd024603f809081572d2c3ac409b80360c8c01f807f0afa02461da89591636257a023c323129a233c18f402993922c6c4ea401b876a00a4023881d00360bec1fe4047820a011a00dc029020a0ed4023881d00360ff2023c5890f8a29640cd8a8502f21bf47104025963625ca00dc3c1007e0ed41ca8029003614bc2dd85310b120414023832908de1e5c3df8235116e22c43e5884f0336067406580250a21011e0148589020a0ed401f8047116e1f2c0cd81791c4201fe38e895e808f00a454287010da21b3c37e83c1003614c4297803f0b121ccc1da85bb020a0d4c237832b017202cc710819d0cea0eb40bc87c30f8e0a8c07187b3109e055c288837d0c2a10ac048401b8b12041400d83fd103a28ac52c8bb11509006e04d80470b12041405588b711621e243e5884f02be067428980b90036126c03f40ab8136011c2c48105150a1ccc5d888550f121f2c0af819d0172006c24f807e8137097c368884c80530efc1e08028805724b44338a48805300ac22380ab030600fc1da852f0b7614c4014846f046a22ac45b88b1116a20941fe88750f122934522831b0a5e00fc1da856301361fac3c9839502aa0a4c0ab82af00ae0a44145829511b602b41c4876d0d92038c30c81790cda3884581871d03de3462149c8750f120554337860102ae0a4414a8618846b051c70a85e71561060e01f852b076a00a468e805d0652207c3d987dd02ae0df4032829e815700fc1da84470a5e16ec1a9802b005211c404d87eb0f2614c41ca846f015622ac45b88b1116a291452688250f1221d41fe815502ae015c14588db071208d43b680e302f2388438e81ef140d055643a884f007e14bc3cb885f0b7a1efc0aa837f06fa0de409e8e0d03060a4c24384730b0a19d42148b350a21121e3818575093911ce43a8ab10bea19bc30087d109f61872238cd1d00ba0ca440f87b30fba0d8c0ab4447805600fc1da844706321ec449685ba888f00ac01f83b5005205443cb885f0f0e21142238151007e15f449687b110ce2dc45f185ed0b7e11c4268444782a2026c3f58395076a00fc05588ab116e22c44128789109e21d40ac815f043633641be8379175a0ff411ac291052a02b4655866f055d02ae0a385e7015505466758b611a3900ae1e0802a8123051c591879f144500ae01f83b50052042407d8395012200ac29785310a0a13f42838151116e22c445a887508de18442dd809b0f2632dc22387eb0bee08d41258472888f00a408480fb0c220e543cb809b0f2632dc42f87bf0fd617dc11a86030b7a060c36387a1088d11be5c189bc888f1e4c65b8ab1049619bc30e4151828e1cbc39986fd0e0219d46908b1b1a3d00ae048803f076a00a408480fb072a054445588b7116222d44128789109e21d41fe83190f2e026c3c987bf0fd6060c015846f0b0a18446b98cb7046a1e2418c837f09a611ca015c78906321e1c422879710be1e4c43587e3021203ec2438cef0c2235cc65b802b0bda2924268806302ba0dfc2df870309ce1c3c44c84471a6d00ae3c483190f2632dc0848d7301f6184404d87eb0f2e217c11a86c70d921b2c1bf85bd02ba092c3d0829500562ac211ac3950c06092c11a82af0e0219bc716448786321e4c526810901f60ed42be85750a12140424385f50bee29fc1bf815d05220a542a445f7869635cc4e9855d13a917d604d88930dfa1c04690869b1562347c2358c8d139905460a885e78b0a176633a873282a3051c04883b506a6054439787330dfa1c0433683af075a34bc4698189031a0ad4234881908162ac22ddc9030aba23da0a8c57d028e0ed401f80ab9c2a34842ae8d1e8123042407d8353076a00fc0a580910052347440d881d148a29640a385bb0a620544282872f16461ccc36386fd0e020ebc1d68675071203b4055827104ea27b451145bb807e0ed407b80291a3a207c3ee832900ba0d4c1b18bc88b4729640a38a2b0e5e1ccc5fb8cef0e0212643ba436386fa258a014c92712be2b6c01483628ac725e44b9855d8e3a2c6a0a3c703028d1526243861a869f0d3c1548b3089a70a440ae40418e3e0102258c3c3090e186c6f4861689231c7c7354469800a02241328f0c88c3004c098443185ce223a1e1c5751a490db6218873e86d304341b4432d801a001444d42dd83aa0cb2142c385070e09ec13c8bac847709542a442319d2a0b3439d41fd87f625ca01fcb83007d06f64ba82e70556223a08ac46902060b72020c661076500fe020803f029615740ed8956820327ec6f5898a8083045401f814b0e82010429b8aab06d9) (ReplayFast.packedGroup 6 0x1c643ae863516ca3b4c513831304fe3acc11b833d0d122e120a9c01b0e0a29741a488f713d627247228a03167605345ad85750b0a0ca41908807148a204c52c881b03761c343968ab10ca60d4206bcb8313b6006c38e835302aa054c3b389c913d623dc47c89df1c8a280c0318275029a0c8c1f9897315ae0b9c03c841b1a32035a0a6c64304ea018c00d829f1c1e1f643ed87dd027a29145268a2b103e2d6c50883f50db20d2c0f9814d0a1a143c24b8575084a2eb43498a2282a71c740aa8b8313b6054a0aacaab0c8e1a8c72183b082a70d4c0a889c913d623dc4ef8a03084619142ff84cb144a215443d88b70da213a451b81530961054600d809b096e12ec54d41078296041c29780b2820f052c08387670165041e0a58953013602ce03f8958815b297c396409b803600fc04d40ab8b3e33e204dc1f70afa29741fc86d30d8e1c0c40d881d104629142d1886b070e217c5f1813f0b7d007e1a18bda803700fc00f84f9076a006c506845f076e269c055809b1322000c40087ff14ca28cc056866d17061a1c4f28979098609742118b34815b117c39c409b86a638e43a381911d82026c39c40ab807e007c1db89a707d6006c506845f076a052c0ba83530e763b0439c858d013729dc72b401f8156007c01f845f076a1d6c1da80031002042c53285cb17063bcc34f8ec30e7602b400a800b002615b45bf8856803f006c04d83b7003d026e00d83b5016614bc055800310022d8c1da801b016627e41be813d068236540fb8a650ff229341e083bf13e623fc085818f196a19f474587590a82172c347869f0d46278c6808a09020e017c2478ae30ef620b404d414f876e26820a3c60f0dd104b634285a915e5030e24680c28197139c28640c38026140a056cb1b015902d665a896c81570edc05540b396362812055c3b5003602ac00f81390eb61d642e5869f016a0d4c05980f7020a032c76080c281970d4c3ac869f0d4e1d6c33e89410a3a2b6c37483ad06ea090474782c0816b263c7618c6081671d6434f86a30d1e1d6c2e58353016607dc05a8ec301871cec00a8af4816b2e0c33e89e31c6a28244ae851d1c3a09d432186e90f5e17f40e940b3940a02b63ad87591d82172c34f8ed281572c6c00fc7110e3a269200dc03f003e006c4c88e55140e0fac27c814b07261bec3fd409989b60ce409640299d7a207200fc3b7003602641e083bf02721c741da801f0da21c0438180290ece1c9c3ad8759131623e4353810b0006200453285cf0a2202bc21480aa80531c0c380875b0eb21a7c35380291caa23e42e585cf1da602bc24780ab8162347a014c5b511b2261446b897f131614bc2be8be310ce29645fb85cf0e6602bc24c8c30803f006c04c83c1077e04e438e83b500521d9c1f8875b0eb2262c47c868f0d4e1a8c50185cf015e02c400f852b0a622c444ef401f91ee27ac3bd882d000620045b187f9149a0d04085818f177e05641be813d01361b54303801f13a5026e3178629088a10e2014c01b013204e438e83b5077e0f0404d898b0a5e00a204dce55000627ac47c89c911ee287c458875b0eb21a9c2e780af016208d2014c98b03ee00a204cc3b50aba04e200dc01b076e04e204bc6411ac20954737887a812b052c03fc53d050e3612015c75b0eb217244c340298afa2af4456401b876a00fc00d84bb13ee1c74014807f13d607dc04a8937020a00aa04ac07f13d600fc4fb871d11de11dc23a846d0132025c04a83531b22026c4698c4500f2106a04dc1f70a5e33744338a590afa024633b873280ff00fc2ae89f6803700fc0a5801b0ece00a438e807f140e03344f28531013600fc00d8767005201fc38e814b140e03344f280630a621c8438f8e57091e240c1f783f106a613e42cf83bf078219142118c0b1072115405d80b5012225e403c8433037d024612a87f080530fbc3b383b5007e052c0148a07019a2794298895f00c6024404dc943020a16246a987b114562de2048c95f120a0d4c74c8d91075e0eb4151809b10da01e404889788137062415d82bf0482005405782030dd2167c529851d16f902460948375048a19dc5c882d10fde1f6a014c767076a00a404840938ace2aca048c353075e0eb43ad87590ace075c332819501ce03cc1ba86e90d4628fa014c3b5033200a41a983ad01221d641ba8239169502461a983af03120eb474c814b025206940cf875b0eb20c443328b4b16363b4c0078241015e1ba426d8b830a3a01d452186f280f304a438440478d1211a2012c54100471934250401b807e0ed400d81df03d607dc01180250e3a1c7c3908a0712f2250c72b82e70b3e022c24281b301ce04a4436402586a60eb40128a0712f2250c62282b91d32364472b804710d900960148024808f167c0458c42805331141a98b1b127a23e468c8d910e12106a011c07900360fb40fb81f303c607ac0ef83b5007e0efc2dd87970f021dec3c9885f0b7a008c38e871f0e42281c4a18e570a7a167c5be40238b760d4c01483af075a05e4151804700460d2c123827105a21fb43f9879f11662d4a03cc3b500360fb41df803f03ee07cc0f185bb07ce024c2dd877b0f2e217c2de85bb058e0d4c03f894d12be0ebc1d6809b02f20a8c1148023008f0b0c0a384871169008e0118147142a053c3994023915622dc07187f50ee20b4c01182d08037)) (q (ReplayFast.packedGroup 6 0x357c512884b10a204fc3c487e3149a1f545198b71053e115430b80bd1b7a125405d4285824a26cc488897d1bd6252a092c2870882093201ec12512fa04bc4d9802f007a0c7c4da8351135a0f1c4888531084603dc14289b9025224bc2c4851310a228cc1438035007600644a5853d155626dc19e8d6112c90cf61e3891100c61914298842301ee162428988550fc61e244d789a919ee056c29e8d871b9a2eec4dd84e5053e1bfc5d2831b167104961ae802f007a0c7c4da8351135a0cf44d9812507262b621a8c54d06c50cf62eb80f70682108c14289b906ce2004532833d0daa130c28889110b120474497433d81ee0c7c4da8b1915c10a1618f89b5007a00bc07b833d12fa0d0414289b30a7a2aac4db85ff06a20d8c4d684230c7e2b821b1c64d1af90d462eb897c850b15141428599138213bc4fa433d863e26d41e382870a7a2d146e689c118c90c7e18f89b3024a07ba193ca1f0da2311a18fc31f12fa0c9c488832b0c9a1e2c4a5432b9222252c73c86f2864f00f401780f7023a24bc193832b10aa200c79f432b945226b42a88467129610dc21e8bdd136d0c9e326894b135a2eac5438852863f04a44978319878e24444a58c9501f109fe1e3827e8627264c183c24517990bfe380866f0e550b965158a5918a5088e38e862106a60fac1c78da30f9a2b141b7837100760b9411c841b009e013404e80a50446150c0bb42e586a60e3c1b78ac50f9a1c741d98145091615a451f86e885a719dc2ef42cf8e362d0a161c34314e90afe15c832f05dd0aee5fc82b31d690abe2348089085a072c0db42a58a5e2f6206ec18f0ea21c4406e42a1807e280400d8924852f02e40514295879e0e6417f874a81d3039c0748490852714dc6dc4291985226e2145c67f16290a162a2859914421b7c28a427f8062063c4be427b8cee2d5213cc04f1e29097e4b282551295091e1db8d26846f1c6c2b5423384b20a82116c4bd1d4e1a6a113c81f1066114a10dc5931cf903b60768149039a06ba101c767076e2f5c52d847883fb2bac5338a6283e7006c6bb895683df37b40ed41e7979627ea0f1c53713f5074e1308dae839304a408c886c837f298404280ae831717340c541b58af615bc2848548832b06d406281b082eb1ad42f941479af611aa059c35b0165035e27985cb0a4502ce173818d09ea12440a340598d1e11aa00dc03f00b2006c0598a0703ee035c506845f1596257c4bc832307ea207c3ee8b8313ca018c5c840b3807e01640f7895f007e2f2c4f280630a620a1c4ea890513ee240c00d853d16e62aac31e8a0b0846132c13a82ad107221ec442897908aa2e2c23584c70cda1a3c360831b0662383c2e38c90812b02bc58e8e3080b302540ba805900362e0c0aa86fd0e2229740e989e2812b05d404a805903d6006c0a586470d462e0c0598c5f13be05546a987190f663b4c40f8e7b1d6505d65c1809500b200fc0ba845f159606544f0895107f625aa0cac19512b632545014195807e117c0ca810503d6006c2ff8c9510a63824211894510aa21444128a33059e0fd20cac1fd12b105d604a8b8313b6016408281eb003606540df81c902ea074e64a895c839304144e489eb11ee28144ac85890846132c42a8512837f277c06b89e2832b280c06b8a0882eb1d9c0ba402980520fe20bac58907f205d451c881c83071394294409b8a52116c21f407f9636171472d83171a6632340c1819500fe0f9404d81d9087e14a437384f3018506560c185c51a662c6c1f1853f0b1a1cea0c1c685044d05d611983f882af165477b415393be37ac4ac41518af619aa0a6c13b0869017e27985cb060d016604a805f007e016422f84f9124e1cec7608acb0b5a24a42af83fb16821d5a096c67f1da5017e02c803f08be017a03fc1cf07c9017e0968b0f0e72165433f8cbf0016004c00a8c8307f6223c20b8d0a80b301fc02f898f03ce28140c789d113e6006c1a080031b2a1fe4522830d170609bc4f1810700b22822055c0ab1a663b3a04dc4dd0b8a14ea02fc07f00be026c00d80d71316000c3fc8a45061a09bc083caab0c8e1a8c31c86350a3e217204dc2871a15017e00d83eb0296017c04d80d71316280c00187f9148a30744ac409b8a9a0e4c37b405f8036026c4ed80d713be262c7228a03139227ac47b810b06820e5c001813f027a1fe44008a45106a299402c830d177e09e413d81f313a6109402f40d78ece053204dc43f0296361a02fc5130b0a02ec22a8623089d016602f8059050901fe04d807f1282079c06b8b83134a281429781f707d6041c55586470d46342c62f851f02aa1d7436e8719144e18d45b28d0106263acc13f833d046e0b9415282f0820f278c031834913a227cc47f801b141238d413a864316b62b5c507880b101a04fc09e832906421e0c5b18793169e086c125876c81af2e0c01f807f1626026c0f38a050a5e07dc00d89e302aa018c4a08353141238d413a864315ae04ec06b832312ee0b9c03c83d11e56227206bca3d07e9026e4ae807f8296035c49b807f127a1d9c297809a81af041c04a80d6829b14bc0a840d780360fac5c189db01ae04e43828a5d139227ac47b89df0692018c0ab8e451406054c13a814d16b60ca419083f3100e202c4068ad710261e0c5b18399169e086c1168bac82af2aac32386a30762055462f851f0dba) (ReplayFast.packedGroup 6 0xc4e097898d068228bc07b81af037a29e44ad430794121d9c2b6812f0ba626340c789ef139a23ec3368c1f0e6630fc45588b7076a291441288031b3a12d2167c5950b520c6439c421b92ea086c0dec97511fa0224042808b037a2c743a2421b824223f410d8f0506620bcc34486811d9d048e091837482eb0b3c2e18174825f04bc0fac07303dd04be4fe812f136e006c19e412f871a04ba06dc699112a16dc2dc80db107a16042f681f50ef502a605080a9043d0a6e1a9894e81c729145b387810ee205f407142779b6e069a097cd51025e25d419e89ef11f61bd437b863d0c9a14ac4ad89e104aa018c52b89fd01761ec43ed883103ca2e4414e86b9064a0be413b412f825e27f4183833d1746041450181ed0dee15044f08e4d10aa1e245b8895a834f1c543898ece80830d4c75d8b4907b2069c020829a825f22e41898791025e0dda19ec3c712410c1e183893e86572e0c4f0431f8666100a18cc67f1d9d05a60b486f6825f04bc447431596de02bc0428de114f50c4e1328263111d0c1e55687911a82330444742f587362a2439642db807e282a16ac2bb03650a56390871f1d9d0a4647d89ef0e0227343818ab10b021d9c50f88b10bb1097e0f6837a82d7063c2798521168a172c095416382d6058c292416182c2358210bc4090806085c56e417b8e160e6c598817b02fa31ba115c6470d461ab20b0c6771cc5036614a8027079a2c940e18b310e960364115855a81f305840728d7e81e305041b040ed8e321aaa034c67905aa126c30f40479d0e2f1c36b8bb680670a444be83c7170600cc0ed89b280670a444be83c71222252c5c189ad00c600cc4da804700d2097c32382af136d00ce07c829112fa252c1e38911170626b4298806300660a1c3f489b716f603c413a86f11b0a26ec1578245060e097c0768993125e0d241e681051b921c2c0b8813b1a590abe2ff84230c8a246c5a7429186ba252c07c83930f0a18f4323864d136e26b412c8a6d0bfe1fe43ff8a4d0f0628cc70142858ec218c207cc2850dee26b464b89b71296237c4d780f9078e244452b853d136626d4092804704bd03e664b80f9136d0a1664b89b71296193407840f98bfe295c4d98423129619144be818f1bd60964488861b0a8621ec13a80f881f71a0c30440f98682200c40787e317520e24738829c808f03e4142804700d203ec4be428581f211040a5803311be26bc32389b7087e37ac64a897d125e049412283770de203b2092c0630a5e2d3c05d87da81db2bf46a68375112e1b9c04480ed0a4901a61e38911008e03c44db86f30a5600cc46f89af00c602ec122830704be264c57e83750dca1b8418a8155159610dc4dd89b90d721c2c1e6876100d220ba05dc6450efe2b3c51580ba81f7237c4d789a902e502ee52386b301f606d2023c5d301e226dc3798033100e1ec43ed8831117a04944dd8eef017625f42a089ad00c62a2c02386dd0dc214ac1ba82851ba5011e49780f1136e1bcc01982af0d1e1a7414889b90dfe1d843a583b5079a264c1a98e9906ea0ebc6c883ad14a2062411c8b4b008e225a157c541135a0abc31c826f0c8a070c189829c855f14ac142c4370d71049607889b70fb61bcc3518d0b0a82147c4d680630eae1bcc2a089ad01e226dc35186dd0e321c6c7238a5104de3acc18d8645053d03c6379852b006603c44be83c7122209d40928b81135a190c0318537136614f44da8285067e1b6415787db1bb60a72157ca2b18b20a444dc83750afa091427f428581e225f45c08285078e24444d680630c8609d4019880710fe1f6c5ad829d048a2f341ba89930dc217fc1e68d6d13750a1637980f112fa0f1c4888b81135a14f44da8537136604942958285192a0a4649784c518510a1652c8a2b136a24444d989b90afa3adc1428731055e0a4421183c2855f19d44dc4291945615f408488df135e26a43378a230496291a084c1090f350a162be86d1142509fe26a89be824b03c44be8275078e244437981250e321c7c32f86631376264c35f81c30636202c3c18c4f0c860bd2092ce9501e225f437989b9024a26e4379852b00660d4c1ab83551326225c29e8b830a6e1c144da85b3135a26cc2be86430632356c49789650d020aba092c3c7122214ac0198375048a14f45c18537136a26b44d9857d00c62d3c52387da81e31bcc5c089ad0a6e150c4d98deb122100f658e80950eb6075c1d74033806626b432686f3189e00ce092897d078e11040ed89b304fe26ec092897d12960f1c4888033136a00f407b8c95125e046444b80f116fe15b42be829081e308a421180630c8a14cc4d789a91096215442880f110fa1e243ea89b71c3a2fbc0f2845508a2191c30585e30bba10dc13b863307a63c4a13fc12512fa0f1c488894b00c6191401989b50a6600f407b89af135207bc4d98423192a24bc08c8897045209fc5bf885101e21f544db84510c8e10dc1d8427f8ada15f458789b881e309d42ff884b10aa214452687890fc628cc2358bef02b60a7c51b80f0824b03dc4a580bd136e191c6ea832b03de26ca05dc35d04fe0b6a019c0f701760f1c2a7897d129600cc05ecbab0ffe28cc3c1864504b217fc5ee8b4f0886186a05dc285050e244409289b30a62108c2e980f711be26bc29e8b7317462aac5bd8dcd0c7a0dac4a589b709ca09d403185ff0a1e))) (q (q (ReplayFast.packedGroup 6 0x36a46e086a8822f1c743ac875b022e2d2c1d683ab06b6024a08bc01106b2024c1d7408780d625d406680291406151c0438175007e282c08b871d0eb21d6c04983ab075e08fc5a54175810e00a450185970b160a54767803f186e282a043c12f131a01fc5048029140623f401f8a0b163a0d04043856d1b8e18f44ad838b0d5229e2043c0291406033410c8547139d01ae0ba806b019a00a450188fd007e282c58e854f043213642fc8755182d01ae09780cd0052280c47e803f14161c74622868909ae00ac19c8219010e0354179806b04d505d60148a03007e282c10d8dc70052280c066854f052a23f40ba8ecf0d3e34cc3ac85c9163a0cc42708c0e82eb162c0ba421b927e04bc4c6807f141227f42c4810d12b60e2c1b488010ffe29945198029140603342a7812f12b60e2c3798bcb0c7a27842118dac80ff00fc50587110052280c1f5807e84230c5c35740cd819a256a09ac1b7026a0b52066c9210052280c10889fd043603344f0421b825e37ac4c642118052280c06681da83a715f457541a7825e0e2c4ad419f83a620fa09ac133029a039c0c481a5026a2dbc01d8c41080d05360cf82ba81fb1024202833515b902d6089811d0861023e381825680530cac097898d12b6096404789a3068602d449f8361100229945b18029136e21cc5148921173a27f205ac0b514121d340d380fd0e7502d60a689fd025e263404789a30686256c12c8029136e063c4f788fd0e0a15f41b087f91002287c5228b6314ca22c457587310ec219dc33a866f141625d419b8c2f07222d9c490852f021634145f780b4829b08440a68a088423169c13b8aa2829b05346f689e0829b04bc4c6895b04b2023c4d1834306c2287c45887ff146620045b18705005226dc0a68975066e07bc1068391081105364ad8645025e263412c8029136e27bc4e688fb0cee34f413d8dab19561cc42f084210ae2210c5ce840d1241023e01489b711fa05340dc839112b6023c4f0843f025e26344908deb049a27f20dcc12704222fe456e831e824f101410d8408811f00a44db814d11fa08cc56e808f0666049c38f8ea50d420af41ac8280824f00a44db88fd029a08cc56e808f0666101c097898d0c9a049c1a081b90d8a1afc26a83111d9e06441d541b99412053401489b711fa06e43468ecf03220aea0dcc029136e0ccc097898d1d661a243538975050a282a047c029136e23f40a681b904662b740978bf9122a35a412482c1002200240478ded0269092601489b7029a23f40dc823315ba2fe46b4897517d6282c48a8921025e26344ad82590cc23c2c6f68a0913fa1d8437f8677174d08ce47e80a10676084426f8beb0c9a196a0dcc029037226da10dc33b15b906e61c88bc282ff2ee45af8a78829b24fc0bf814d025e263401489b7066e25d447e883b07b20ccc18d895b04b210145a3838107562484151810317561ffc3f982d10cda19dc7858a0882ff24fc097898d12b6096401489b711fa053410b89210682040c1b2880116c621cc195414d970627840bf892103da05320bfc029072226da0a6c12f131a256c12c81b4824f1c5c167888681fb1ce42ca8318812b2c1c70b406f97f20aec15981a105dd01a62768a2c80c30d0c1ce4029812a27f44ad8ded13c201bc49f81f1025e26344f789cd1c1209645d787ff143e1e0c40f802901fa01844ba832304660a641fa83c104910186097898d012a27f44ad825900de24fc0f88ded13c206d44908baf0ff229142a5843f00c21b6c1a24061825e263412c8baf143e22c440f89ef139a23ec1e083bf076e268c0368a090ece38542bc81b9024e2ac2014c12f131a02544fe895b04b201bc49f81f11bda27840da8921175e287c458881f0a96382421f89ef139a23ec0308975029a28243b38583005238542bc81b9024e36741df8ab080c309645d78a1f103e1ffc51987f30f0620043e481f1064601a469e823305320fd4030805b06020f043088ab10ae605fc0cd414d825e26340368a97029a268a0dac53300c60dea04ac12f131a01bc49f810d145e20045328b8314522782037c06f012a27f400d8785124101be097809513fa01bc4d1898d13de23ec31e864d12b6278421182590a5a0d1c59b88010ffe299451986b3021e30240da850a812b04bc4c6803f12b601bc4d183431d96282404a892104360e2c1b0421b943e207c1db8a70812b1d9c03789a30e0a04bc4c6895b1bda27841a1819913de27342a586f3076e0e2c31e84ab092606e476d88b70ff22bac52288110ae2346c1a2406f807e282c097898d00de37b45528a090ece256c04a854b02421bcc1a0838b0c7a0d8476d8677043613b478d409583de01be4ad89fd003624846d489e100de221c5048767025e26344f789cd11f637da037c5d3007e282c38e82cf060e28243b3856d13fa04bc4c682910b56128c257834100de27f400d8921025e263447e83b507c22c740ff895b17f625d41738339142e2da406a81af005e09aa037c12f131a23f401f8a0b003624841a0871d1b2201bc04f8f05007a04741ac888e80df1d9c00d8921007e282c38e812f131a27bc4e688fd11f602544ad874f1bee25d403789e0852300fc505871d059e28243b3856d13fa006c490812f131a23f42b28c3f076a0f8458e81ff01620c4c3fc8a1f148a207c458830d1b3a0fdc39782f90521) (ReplayFast.packedGroup 6 0xb5211ac005057d00f6002803c842f001415d41ff800a07fa109c005042d06fe00281be835300144d541a3800a0e920b9c005185d04ae0028bf8824b00145f840d7800a2602067c00516dd032e0028488815f001419740a7800a11fa052c005019d02760028b1c81070014583406b800a2faa029c00506610146002883a809f0014539404d800a2bfa023c00515b9010e00280ae804b001425184ad011206240d18b6f0a360bcc50b82b307520e9c04180ae8047006c44f8537000a006c44f814b0832105420b8ee4801f084c292400d97621cc2002c04700a601340078005001a009444d804310ae15440114043813a029c0528abf001a00140078025113604941c78391001e00340028891031e032c095886100d6014c027854301ae149424686df00a6014411a8275001e001400680cb002e239447780430d3e1d640b983b5100e0c32092c00f001a00140128b7511350096002800f001a2184012800f001a001404e80a7014a2afc00d88970196005c477804316ba215c6f58c95112222041348125048a09545a4837710b2359c19b81a91bc50096007800d000a027405380a5157e006c44b886100a601341c688911bd6009442b40cb814e029404e8053009a003c002804f001a21840658ae511363a8c42b824d17462afc1c68deb1121032e007800d000a225c01f80cb10d90846310821084ff18844a4427d8c421552014c64b005108ae115802884f7391c014409b8c42026a059c6210165041e083802882ab05540144279878a00a213bcb99005109a664b802884af188470442498c4238aa11fc649005108d631d802884671884141421b936200a210cc3b10051083e6668028841b372c01441fb982a00a20decd0b005106ee6138028834f2aac0144183851a00a20bfc27d005105de352802882eb182c01441378d4600a2097c621147d043e310860e81ff188421f40cd8c8e00a2035c00f000a003407f88d1019a032c035810e819b14f407f406b801a03fc03584a5095a17ec10a8005001e22040ef804f009a2b9419680cd11d6014c0318a970dee227c1c68531020a23641a08bbe81ff01ac25284a900a6013407f88eb0c9a119207fc09d014e029407f8137157d03fe07f800f000a003400b806b0cda006c47086850d122344134890111aa09546f5857d11b2363c1c680f706ed03fe4648543119223440ba88eb025e03fa0bac06b094a12a4029804d0aa2118a07fc00f000a003444b803f10da191407f413780d612a42568292825f0e445ce804d000a013c006817704f23174106813682370f6c38e875880d701ac4688645019a23aa087c897007e2412035c0a7014a0274035810f157e04bc0ba88eb120a00fc4708b9d023504be04e80a7014a043c6f88abe821f01ac482803f11c223440078053009a043c47e86471556325c2958391071a0cb446c8deb196223ac20e84d508c9043e0358905007e2384310817511d6043c46c817f01ee042c4648391025d05fe05e88d0821f01ac006800f000a241401f862102ea23ac4708481014a05fc26b80170ba22344029804f021e12fc464417f80d600340078005120a00fc310817511d623841c680a709061abc46886ed09020294029804f0d820cdc46a82690bfe108c12a8b490c362aec5d1887106921c2c2e8818314fd05d6241864d04fd04be2a1827880d7014c0078005001a2344685802901fe0334475812f173a227c03588d902df150c62e406b872201340078005009e003403580bc825f003c002800d0196005c07f80cd11d623440298d0b00520cb40f7889f021f23bc021800f000a003464a81251102091412a8859066e2da2066c4d50a82033207fc00f000a003444b80ff11d637b426a80cd113e154400d832c81ff043c0298d0b00522344007800d000a225c2ff812f113e006c21188c9071e03fa097c053009e14e408dc44100a60932087c00f001a001444b80531a1600a446880a7014a027437a864d11d6043c196801b03de2afa087c5ff001e00340028a55113e108c1e380ff9ba22362066c053009a3c5a065c053009e382a05ac353126502ae1a0810d17b5021e2ba80ca80ff018c626406b81ee04340b7820d1101011e029804f0a6e2a5a015c015058900a6066802916ee26da014c07f141200ac4d18705025e26341a189ef11f601ac014895b1c12124c1c580470ff2287c3378a451022207c0dd83b9076e3b1c186839904e2145a014cded13fa00a44f0806b00fe282401589a30e0a04bc4c6834313de273447d895b1c12124c1c587f90ffe287c4088783103e22c40dd83b9023608d2014c0291406033403f8a09025e2634035802b13461c141a189fd10b624fc10781a7166e356450f856d1ccd01ae01589a300fe28240148a03025e26343b18a0b12b6124c40087ff14ca28cc03589fd179604bc4ad838b131a03340148a0313de23ec4f08e090846186c6d586d50e5219d4288810f01fe04342a4893f0aa6083c2e280aa80d703340148a0300fe28243b18a0b050e35ba015c2db0e3a00a450180cd00d6083c097898d00fe282447e895b0716153c6d48e09010e02d42b689cf163a00aa05ac67702fd021e0148a03019a083c09788fd12ea06f405a82e7035e3c1418281b703220cc4447859f03f631f2035c12f131a01fc04389fd019a282449f858900d625d479f895b0716)) (q (ReplayFast.packedGroup 6 0x7bc4f3430985f62e0c4ec84b9096e1bdc52b852b13ce17fc211811719361bac3368dd8860f0bec3218b8313b10c1614386c485f70bec4fb83018e22055217dc153130a00fc14589ae85f308943ab40db8ec2036a17ac1531bed0516320814482e31bbc0b842db8e0a0bd203fc64300fd04061ed8100843f174c10f42d78ba616b216ac5d30b550b462e984e28443174c11042cf8ba61742166c5d30b5d00062fc8000858b17cc00042c18bf6000210ec21d000108261048000857f170400042bd8b1e000215dc58d00010a662f88000852b14d4000428d89c20002143c4dd00010a162f7800084f3171c00042778b92000211dc5c3000108962e28000842b135c00042118b3e0002106c59d000107f62cd800083c7153c00041c58a7a00020e1c215000101ae0358eb1025506c60fd804282ef09e4000415382ee254c0a9891913b206c46f589e6836303b4112417781da060a0a9c29301db03b44a9412d94da328c23540ed8c82063c2ff825901da328c5d74117897a12e425b85ff0c7e108c6cf40ed897212f43134017899216042f64001802e0a1c000401792b22e0c4ef80ff002e262c1de813b000213e40f18a96815f0b5c05740dd81fa080409580cf07ae100a000c00113f6005c4c5814b12b227ac47b829300cb29b43ff87830ff2291412c85ff0062190406e8db2806317fc12c86431b6900064fd891f0002005c096898a800300c400089fb123e006c4da8337127a256400b898b0216054c03289a102ee06e420383b5183a201c50c828480cb005c4c5895904ea00c419b8a630ff2291460e81c3076a281c6b480ed0255000608b89fb0002247c03281538c9a054a032c9fb0002247c4fd8b8102a500060008f3f021a16242a1806512b2200453282590ffe28cc3c187f9148a36b44ac8259029627ac47b84230856277c0338276832b38cc04a4177806201bc10b86890d023b8a06cc3430e0a063c57581fd0ffa22ac522881110fa0362026c195009a06c2018c031022f005c4c541019d62040408b414f8a421d7407f8136820304ac035403192e60404000895917fa1ffc519817712b22ff43ff8783038a0ed40c789b50062053c38e823b01d107161a0800114ea1ffc51989591ac2071410681da838b0d0448f800114ea1ffc51989591ac227ec096c18302a503b63538c5f01da1a9c7598ed2820304b41a0895916b603343798543020105de6b08b7702030d7448f818313be076c080412d868225cc4038a1914f22562074c1370eb102a605780cf05b20624140401782ee35dc4fd801b136a0e340a5829912e61e440e2801716920dbc1bb812d006a358c19b80a91bc5005e6bb89fb003626d41c6828d052a0a644b98265025a0dc43c8801701ce07143a0814b1ac60cdc0548403039e010c06883e901d2084460b86c11da60b7c39083b2838b0e343c88199155a3bfc0e242999aee27ec00d89b512b20a3400082950dfe0e346b08871148a0a642c4893d03721fdc09c429b869231c4129429982c2000214ac0011aee27ec00d89b5140e0a4462e852b12b20a34320838d11ee27244f5823902720a541da86ef069205c45ad84e9100e28ac567877f16ba277c2118b8b0cea12c214ac001080609d418d8097066e25ca11cc38d1d9a0f6c14d871d04710a461c686fd0e0a04e476683db053608e6201875904720b5c5a5428d9aee27ec00d89b505170e34134427f8b12356a112c537034d04b61aa8357002d0006000898b025a05de1e3891e825b05dc4da803f140a1d4400d812d13f505de000898b071a2dd4000898b071a1bdc0bb864d00022a444c541e98cda091439c86e1172905de502800113160e3448f827f0dea18f44ef89fb0a5608942b681e9127a27244f58959051605dc5ca8ecd0dc20d5c09c8739026219b400c8063020a108c2898b2b109621544288a450f1228cc5b38cab039905de48f827f13be28144ac828b03d2089401d813102ee2902145c06313f600044c5838d06ee0914157826884ff0894502822f85160b32112c28d140907a6502828d140a16a42ca828b1da505de71d8687066e2a8439c8f0b0e2a16b42578c3b1866298413f81768247099409141d9826e1d5a096ca05140e2c3c39c8ec10b2204b20e6c15f02b607a45d640d38eb21d5c35f80d303ba027418483e4829305240ec81cd080d055e02383ae81bb10ac0334001845e27ec502818f05220fac00080dd140e0a540ab893d12b2043400d891f031e0004503825906d21fe440087ff148a29943c18a33053209dc4ef84230c8a187c30d866d0daa0894579429984b223dc4f585ff0c8228dc30d842300cd055e4b984c1161e055c39c4295845e27ec14889591b761ffc3c1801b123e08ec14942778aa209da149c543034d0a464da8b77045e1e944fd428d8e7e1cec38a87130d0a3b4a117ca0512b20a2c166888702720d0c143822f16510a1e27c81e3034d0a164da838d13162eac4ac41c5871a0ddc5ca83551a3102e65d1898a80cf09d41a0818f071230740e28b5101460bec05c8066828b09d42ff8341031e042c1cf8ba917ba1f7c09f87f90ffe10e45268783105a36f4051805d0ef500260048011071a3aba09ac011056a0b9c0a24005800a04d20a6c005029903f600280fc837300140dc4127800a049a04ac005012901be002806e8507001418a4281800a) (ReplayFast.packedGroup 6 0x48c44f838f158903f605a809301be03d407380f30e3a388405287250abe30cc16a40f3812602d407989b30b6a0d4c3b380f50e3a039c1d98e21056a0ed404e80fd127611e40f88583103a208c52c886b0e6617a433684c7022b014c36040fd9a72306207ac0e9136503ce4d9835303ba0ebc38e80e8816b024c1a980b501be03cc1d7872101fa0b3c0e880f481fb024c06f80f307560acc07a8209043a010a07ac38d01f9037e4ff80df0abe0a9a079c093016a280437680470162077406783b50b6a271437f838d01fa084c16d80dd03be2474167876117ca24ec2a988bd1186160c52c886b156e1cac17f85e90a6619d415b40938ace075c04982cf01d226cc067838d05b503a601f8a0081bf27fc38b80de81cf1d5438e835301260eba064c3bf0349024e38e856706a604d40eb8093013a1d541d0831700a61b0406482ee81bf27fc39c8ec10d06229a049c71d06a60eb41d782b9012601e456d889e81271d6c04980e701e60dd4374812f01d1036e336868701ea25c2002c12701be0e4448e8957000a09d406d87ff0f062e0c4ee80630c86028a06dc95714da049a002c1a7038a09245008005024e0d044ab80db13fe1d8408a863112e104563b083cd0e160d0447989c5058e03642c185710b0229b43fc8a1f148a20444588b25047a287206dc0cd01b625c419b8acb0d0e161c38987150d8a128c45340db800a036c09380df12ae09441248a01079a0d041c8891d138a018c16186450ff21ffc52288110f0628cc5988b91064a0b2c0a984270c3d001606f895707222474093899f02fe00144ff871715960c7469d893b03da06d406dc18313b900160bf824914021d844cf812701be0d044ab8391123a0964318811512e224ec19b80051ad201bc10b8191062d00164cf812701be0d040bf824914021d84318897104360e4448e895704b2045449d86ff034e14ac066818f06ba23cc4e283b5008e10040428099000a229c2b68565035e03dc5d587f91002287c522887d10d622c41868be50e960bfc13980da81bf09a45bb80df076a247409382491402255c1e683d3133e06e449d8e23040a25c419b8402840b0d044e2878d0ff21ffc5228783046e2d744ee40df92ae2d7448e812713ba096406f8c1c824f049c4cf83290c9a27744ab8249140226241c682690dd608142018409076a073c5bb891d184a0a6c12283130416087a14dc275069201fc55a8384840b049c4cf832912ae18f44c4838d04d20924500831b066e25c412a8118824f0ca432689dd12ae26241c682691d9a0d4c0dc812706e2091401d80f705360cdc0288a41040a04c214dc1df0806084c023891d043a38745c3807e8493092414d83299522262214dc95706560ca4041833b04921b0c26f89dd1d661bd4379829b0456317c28f8d33114d0ca612483290e361c64453832d0eba3acc2e78050865b255c195c68f025a04da194c95701d21d64347812c8537255c1c8891d071a2624031864304ea028c6fd87da849318f4066864d12ae277407f85ff04920e441c686f1123a2624031827506820ef4051813b0fb214945228a4d0dbe35b2124cb77123a03344ab864d13ba0ca44b8829b00c609542ff863d049209d45a787d9148a29343148d6d0d1e0d2408d899e8537271438e8711133e27fc6b0887110f6291440887e305350ca619b840908060f6c04183dd01a203146088a6105f60c5a190c1c50de50c7e3828a68862f1a2434088a686230c3c02142f1844a1d6a16dc0fd08060874023404d85ce0d4c69c804d08f601e444f404d8e42064402642d9843a0cec203419f83c62e5a076c0ed033d01960768064853703b414d41cd81da0732033c0ed00cd0516076814481b703b406d40e381da038a0bdc0ed02f50ade076876a817703b405d42b181da12c2151c0ed144509ee07688da84a703b4265424381da37f2120c0ed0c2108f60768d1a846f03b4129423381da319a0dfc0ed1a1906c60768d14835b03b467841a581da2ac20c5c0ed12d905e6076877a82eb03b43c9415381da321a08fc0ed175904661a483cd04ea322206fcab500fd030e49d8997120d00160028d6900e30214023402b8066047c08b81190252006c44d82630056248c0388586805700ac08f801b0252046444d82e7121e00fc48487050cda0d541318925076e0d240a980df100e204c52c839b0e5a1cc40bc87670ada1a243408ef5018608ec11b875709ca05c409b40df86920edc4638b5b02ea090c137838301be1d9c0bfc1c5034d037e0768349076e0b6c5ac81c101be0ca41908456805700ac0948119023e006c44d835504c600fc492817f12461c44038873a82ff006c173890f121200fc492815305e206b40bf41538e0a0d241db82a3047a09040a9417f85b2069404580851dea05fc12186e30c1a00542e5823682ff08cc0bf81b08057047c00d81290232226c1738263007e249417582f316d20ac415b81ad00563bd40df84f30315054e1cc881510122d6c066827a822f242c00d896481db054c18b89e701da27cc25c84b70dee1bd4295863d17062764211844d10620714515857d1de2045c066415382a60c444c24319871a295a18bc5370de6054c4c2864d00e6076a18ac2251a650c4e1c68309838a1bda183c20d0e7d0bee3588c5e81db254c18382fb01da26141848311871a0e3c4d789190036)))) (q (q (q (ReplayFast.packedGroup 6 0xc8c75f40db888203fc3ec87db148a2b3c23e80c702762a5c4c4409d807e0272034c069013b32b44be4069876a05f4220803f1322069c37b86f301fe251c13a8069012e01f409080db051a02744bd8705069203d206dc2c501b609dc3aa823b18c21a2408a41218286048204bc323012d050e35a8215050a1d5c699871b18c1048606d812104ee157c3aa805318663182090c44101fe00040b2852681b71a0406d4069807e26441da8767024219b433b807d00d215b459d8139013a0ce40a1847907f224ac0ef82e7010a285c0ea81ae80d3048433b807d0ece00fc4c883b500d22cec09c83e1013a060449584790287206c40e8a4514b2050a0c0c2e703fe02140ea81b680d315f42c18069131104863b3803f132225fc46b8ddd131206042b6858300d324ac090806883031d9c31f83b516761ccc09c88ab116e22c404e8a45149a209443a80b116b611ac6ce83f7096632ac1a682fd02ea096c3b6417d9622260a0bdc2750dde0e2423e834b07a60f540d6827b19a505b63b086ff0a5a15f412a82d282af1d8437f884b109e21f445888690e961cac2f6868f0cda3b42027c947192a013c495414d89d2139c15140d383f604dc35f805101a5024e385839b069e024a096cb2912a104a61dd83c1070d009e36a84e90aae0ac200ec01d004e0a7208bc1c30811044e2c28cda80fb2514096807d022625845c18deb12d5044e4a2807d029604b408b838d04d22e0c4b5807d00c6052c08b838d02260abc64a824512520ddc1b9836f02520d5442c412d92e235dc03e411d9c9a214451980c703d22e2a089c1c50de62514066864d01fe25ac0898d4f088201f40a5838d049a25846f58970822701f40a58965022e00fc4b889790a6e1bcc066864d011703fc045407d9216150c0d3807d12e2242c3798b970c7a193478f85ff12c234ec6d9407d9216152c03e81a70c9a25ac0898b9d12c9044e2ff807d0c7a152c4a2803f12f22e5c4b08d3b017a04b41af8db301ee1a3c1da841d11e21d62079c5910e2a364a03ec54b0de501ee03e807b015f0d2405740eb84ba2b82072c66f0cea03b206bc8010ffe29945198dfe81ab19d40d240c78bfe18fc06340af869e05ea054c58905c9022e14a84ed01e5022601f845e80eb0cdc6f182e9061e100a038ca0d0ea2110429b822f09da27c2017c2551ac22e3403f40259ae605b41c2813d04e21db2010c2e70042120c24582ab10da02243408234804300840548025029a00bc72b872103220a04042808901ae055a017c2e7011606cc0c6818910da00ec28d802f05e60acc25280d5008500960108485042e072c09581a103220acc0d18e568043009410b8075095a395c2b0855f004206a403881ae804301d42568e57057a009410b8181140215b417380f7039204744c889250a5e0d040c789d5004235a44af83b5008e096405882e1100e06c203ac07514f6011c19b817c80eb009410b818114020b9c12280af038e011c1ec8085035e03dc0e4803b132221b408980eb01ca2ea44008a6503a2395c10884a3059e035422e807483a315b415e855f0a4615045bf89e4804b06440128e56838f02bc0378406804b0b9c0c6802510d906062d285931cad05f61738b6905e60bac04482b910da0c0c72b4167958a0bdc3c8886c828f051c33f8dd882a70a1c2a082c0828f31b42ca85ea826b309410f411d823a044c436412f845e1cda02fc71b1802017a091ca010246267c38e804d131228040968cb306bd048e320804d131209644798343025a29b41af8275165219443ff83cb07921e0c116829716a103f611281c50a4103a6326830481b71a7c69982770229026610083d9080d01361e38005136600fc026897112ae247404c8b8313ba018c4ce87db159e35844ff875101b61ce204cc1a7000a26cc01f8a01019a08640e28957009a25c4180851f13fe076437e81c6812705f40c082a2809b024c336804d133e00144d9803f14022a844ff89570e0a0d241db809904d203340d38137037a0e3c29586bd086e071422c891d098e2774538864500c6089a04cc95701320f1c48e4099800a26cc5ad8a45103600fc5008a71038a1bdc07e86f281270d7404c809281bf082410e80cf0106100a04cc0df013201344cf803f14022a844ff87050ece255c0748349076e0c8407ec6f10c9a033407f80f582e21394079c2250a4103a601f80df0132280455089ff0ece0c22073c0b50811037e1ae80df140200fc04940df86ba024c026899f076e0d2404c8aa113fe1c144ab872d115622dc522882516b60fdc0668137040d02d617982eb018a073c18840ad8f7a0bba04cc0990d0e27fa052c12507ba02946284099862e01344cf8957069200144d9803f076e280438d8099047607643ab8b5b0d1e051a04cc00513660edc3828767015a1cb40fb88ab123a29141c7824704d101361ae804d0127049c4d9404d81d20d4c049837502ce24ec1b7838f123a08e44d98957009a1c743ad83b50eae1a3c47989c503b22b2c23589ff110a2094129847903ce2772049c26304ca227c026871d0eb602743ab868f047226cc4ab835311e627140ec8d330446043c235891d0dd2221412984f713ba229c3268098809b0d4c0498491009a02d438e80e7047638844538c17013902d605a80f4809b02d404980df01ea1c741a983b3056a03cc07e804d0442) (ReplayFast.packedGroup 6 0x3ce27280fc81d7213c458884b049e09840c7870506862b2453f866f0cea0532073c87b10aa043435940e1856601f2060c40f082618aa05fc0cf080d024e342830680cf2a8439d82bb01f5007613a846b04b22214401880f0fc62eac00e806680f701ec016873b0b22010203dc02d1d8213c439c4041871a1bd41c6802d0e721cec04a8acb0f5a1aec358805b080610240e7804118be04d202dc73b1d820b5a016c02d03de2472016c0950ea6241c2bf80bf00fa1c5c48783490e2224941e68c81091e1b844638913121209545c189170a5a108c0608d8f0a2619c44258855102201ec049805b0059030607b810d159a243205fc71719021c4c05dc68b066e1f042c340b98daa13ec27484e701da2b8204ac09506da1cea04ac0950cfe08346408738814f1d9c0e940958576025204ec34301d502561068b0081032b6c1f18f0280d32c3c74a85d4809309d4034804905160092024c09d00d2025405c80a705122ea43ff8a33100229945b1809d00d202540a5828f04e60124002852f196a057c0ad8151059207945f781ed027a062c0ba82410c021e3c215861d0eee19c404040b982160012053c63d0641027631e8b9e80d302540a580690c7a027204fcded13c902760198b9f05410256034863d012a00cc01f87851249025631e8a811702191448b40858dfe19dc398406984de09d4083405f93ba15f44f1403783e62422013c38d1ace0c6401382cd05321bda013c79103862ab40d5837704ca029c06582d4804b00244c8803f12fa00944a3802704d222941c8890d034e071464a892b12fe235c451898f0dfe1d841194027804a04840d34025914a110407a802503b62622012c947004e09540124027914a03d44868115128d009601b89470496096c01280b901ea243408288a50a6202744a38063088203fc004899112fe1bc4013815b039a04ec34b852508d613943664027806e03d44868947114a18fc00489910f5e1ec452287f7004d00960048991007e25f403e8337006e229404e894701ea2434031863f0dd625fc46b892b0386228c08b8407131e1bc41da8275010a02545228a4d013e017c05f8a11004a1f6c09f8697053e03040ba4037914a02744a380f5121a018c2ff863f00122644375844112fe235c01b86f103b6262464a82af1256092c12d88a3131e15f4034809f148a293426680bf15261a5c08f403781ea24344a388a50012264401f897d11ae295c4c480bb10fe00dc03e805901c100de07a890d128e2294004899102da095401b898e81c3229431f8a571312108c4a380f5121a018c29988d70012264401f897d017620c422a84c7066e1b0433686871716263c43a86ff0ec22f9a05dc533159e02ec5c5824504aa19b403e833701ce100a04ec009132200fc4be809d16ee243204ec321029600244c8803f12fa17fc452863f0dd611044bf88d703b626244a38c9500c624ac157825500fa0cdc451898f0afa01a404f8a4d098e301c5494027959e28ac452853112fe235c211877f195e394412a8027013a263a05fc8a500c614c4004899112fe235c02f809f0f6205740d380bf02f5017e3228531084628ac567877f00bd027e03186450a62108c6a58455106228ac567877f004d025603186450a62108c4bf88d70ada16142c4892b03860b042638455106228ac567877f004e340c158408580c61914298842312fe235c417806908aa15b42c484c71256070c16040698c8a14c4211884b10e2042402fc0270a15013e3778a45149a18b4315868f19e63b62004c04f0dee013c03489470726013c0be8441034e03fc034809501e62434031802f00fa0cdc0ed805f13123254157892b048a002438c8084812b013c034890d01c2251a027c04f012a027c4be86f50806014435b8e18809f013c2a1890c809f013c090c5371311013e04f897d01060cec1ee80950242260c02781c482432d7404ac09512fa027e29b85431312006c4864095928e327c64286f1012a04dc10c851f18be34cc3ae8c6107fe3aca04ac391121a018c070802f00fa14dc19b8989055e3254122892b00121c6438d80859d263182004c06b1c6604ac04a809f010a0a0c0088009032d03ce64f894702fa069c48680f3003625f40178121025f0cdc03e412182fa110407f80fd044a13d40a4852681e705f422089890116069a070c98f0e22038409089890a6e37b409780f30cfe3c02090c98f01c21c44565807d04aa327c0be81a7022b018c15740e181c2229207ac54300d103864c7871111ae14cc4a3806301c2262400d897d159601f412a80bb10621ae421b822b006f031c43c8a651c9a00da070c14b0882076a04ec07d0272293c38b82bb041a3994630406980d205f4220897f11ae069c04e89910de61bdc4a3839112fa03d44c7811512f61c141a483b7048e05c440384e5102629640a7822507361d9c11982430ab20384275411584ea263c04b807d0bfe18fc4bf88d70e3a1d643ad868f0d621a9c34f86b70b6a11ac442887f11061f8c567886b188a0bc43b3811501aa24ac0ff82dc822b15b461f8c61095e0bcc122829d0c36112422585e481ab21fc52c8885104a1d9c2c184791be636743998e150af20efc06a40f593221bcc77987510d621ce206dc423055901a6034898f013a2644379894701b6095475f40db82fa0ed437b839112fa251c0d380db16a2)) (q (ReplayFast.packedGroup 6 0x295c08a80048047008c3ac83df00a2005a011c01500120e3437a86b7002d005600a839103de00142118441002e0ffc028812f0b9e04043ae8139026e17fc12b802b0216027200ac35d0882295c13480050bfe095c5bb8015006a00aa00bcb7700821ee4020890900460e3400481ef000a1914211802b026e03340dd80170236317c3368b01027236ac08f8a35150500ae220802a8083008c1c6800903de001408580411bd601642ff863f006a10bc388819304ba009a02cc137019a06ec00b811b18be32fc09c8315023e19fc74e895c808307bc002810b00822eac01e87f9045604dc0838a4504de069c186851f1a8501065c18950807b042c5ee804b0079008e0f780050046002400a82690bfe2d7412b802b006a23a44a8803d84b2051201ac10b068237ac2988423119e25341a38a2f15c2200406b8a650cde19d404380ec8057242461a8917017a031c086887b120e200c03580f0802b00240f78005002a2424491871104d22e0c3278917120e043405e4015801207bc002810b085e1c441348b830326097400a8027818e28d45d4402383de00145c1831304d21bd412b802902e6009c74680228053095c62e852b00260a442be81611ab62542013c71115420bec02d402398ba14ac0098907122e0104491829104fd005e09b80cd1d65005648b88e9028a2542005c0150015004e0098023002e0e340b4817d002d008e0098017071a06a40118ce503ea013407b8067120e009c44d8357172a0914014891710a6214451980c704d100a65c98016804f004c00b838d035203ec01a8b4900e9008e00b838d16ba009c033814b03ea005c1c686f5009a008c0d4801301ee09a409781810806077c1da80f90056071c02f80288057068c03680b7032602ec0d5871505ad00a6375852f0ec21bfc0ab8ab71a8e16d4272809a804f005c1c686f5029606a40fa804d002603dc0338027172a1b840148b7f10a209a4097818114662e2c201866d016900a62b6857d0e76071a013c24503ea01342118017071a1bd4033852f029606a400980f704d2031c43c8a6516fe3ab42b680b7038d008e033801303ea005c1c681a902962d740118269025e060407f840301f2009c0b988dd07ba020c06880c502be02940a680fb02121182013c1cf039204d2011c017071a07d4026806701ba08e44af8943192a279200bc033007e005c3a88192802f07d4026801b002600ac1e3890900ce241c0f8857f1226231c15080f712461d9c011836b0406035409c871d007a02c40ad8059122e14b411980a9011e1b4c3638701103a201c4338129002e11e2011c9091226231c0fa804d00ce1bdc5ae82690a56245c11986d10e0a13fc2ed81388027004c1c6837701f60dc41ab819710c2008c44d81f5113e019c0138881192a2d7442b4027802600a4013838d06ee01e40ae80cf040206da03cc013032e0e341b8835706ee03ec011841701961b9c033840902e6052410082cf0a5100a6009838d01160dc2011c16f002707d402680330026006c1e389088027019c0cb80890afa1d9c009838f158a06b475d840b103204e43828b3b046600a442b401380ce02243b3857d0026006c463891300f204e41a9871d179a008c01e8245120e02c40ad81f101aa016448b852d0846291c119870f103a219c38083f91b3a005e00b80c880b3193426f823f00b21b0a03cc01b1226231c3b3857d076e029c3828b3b116e08cc0de81a7026e0334412891708b2044436140238026065c1a9871d179a01e401e80230142056c0c68081076603440a786c501660332044c01b017e248c0448192817f065c1c78ac5035a0dc444e808b8dc2064a009c03f03ea0a841c781668017004c00580238046226a033c0df017e1d04184838f01161d44118809500ce006c026408b824a02fc079804d0a6e2c44045412581e605dc02640f381be049407941d1844a11ac21d868f086e1d5c0e5c6df01f903ce184838f18e602fc37981cb06120e3c491890901be244458881a701fe074409c83490e0a0edc079817083a30d4c38e803d051a056c11282f905e2000435880b483970c241c7890901be244405f82450396073658881a7122e031c4388a45149a091c23581390d1e1c7417c41cb871e31ca092c01b0065037e05f838d01be04920e3c9230f6a0f4205fc313017e071c01941a38e26068a0e3ca570dee078c15040bf871e02fc0d9c1ef054102fe1c6803280fb02fc03e406780ce01f205dc0bb00f90206040807c804f009c03e40df81be01f2010c02100f90296052807c835f0b6c03e416782ce01f2056c0ad00f901d603a807c816b02d403e40dd81ba01f2080c2c7020106b617b807c83531e4403e41a39cca01f2037c06f00f906861638a40832f2bf403e406d80da01f2059c0b300f901e603c807c83272b2c03e419185ce01f20c5c2c7032506266b4807c824b049403e41819ac601f20becd6700f905ee53d807c819f033c03e416d987601f2029c05300f9057e608807c811b023403e415d85c601f20adc33900f9054615c807c829f0b7c03e414d94c201f20a1c2ed00f904ae163826682430bac03e411f8d0201f2084c68900f90416343807c81f7099403e40e58bfe108c296857d03f2377438780e51b6503ae38285890a2621544278803116203ac5f440f58e2a3a5a075c0eb0c262b22027c04f0ff1) (ReplayFast.packedGroup 6 0x248c00a8001124a00fc019838d004a242437f8bfd143e22c433b801b1592070c483401b8012025449180150002249401f8033071a00944848bfd143e22c43ff8a3304a219dc042856d02a6316c48b4017917e1f4a00ac3090036002400a803314ae001448988c7002e00bc37f802b0ec208cc484401b802a00cc00d8269002e00bc00e87610dfe00ac2be8035004a004c33b8ae6806b15f43b0810b16fe213c4588c2280631d84152401d802a00cc00d86f5019a18f40158531002e00540198423006237ac085894d119e00d4097801d035e249c0758138806b042c2ff842304ba19dc57086d912dd00c600a803306260092017c6f5002e00540198a57000a00040048925005603344af8deb004a00bc009402b96ba00044f2801706121d840048917002a00cc0158025054a006a015c017000227941848761002609a457788b110ea35844a8401d802a00cc0978116802f1bdc0e28017002a006c0194017802e257400a8033002e0074015802504d213e40048cc90062265408e8b5d12a100c600986e10e261c5439a8acd06de32fc0d0803b1c9e04c2015c015006600ac036819303461c5405d8cbe8057042c13485ff002a00cc12e8b5d0dea18f44a88423018e027443c813914ca06e47268926803b005c0048908802f00540198009002e248c016864f04d2064c483825516ba245c2d080c710f2299403d8a290049005e00b80150066007452b8b5d000a278c2978269005624d40dc80f5027200c41a1812d0cda393c39c8713061500c600a8033126a06e409c826911d20014012801304aa1c2c32085ff04ea1fdc1e68349100e202c0b8877f0fae20a41548794805709a432080150066001429789bd11d200240cc803d004a004c028825502721fdc08c83cd100e0c94409877f015d008e036819303461c5405d830a803b0074012801304aa0054019826914ae0454093401d802a00cc6f5801b94ae001200bc015006600240008925141a09a437b8751028e2e0c4af852b0326250c4f2806304aa005c12f8024802f00044f2814712860024492811d00550056000800914ae0a82004cda90011002e33a84290b0a2cfc30e400996ee002c0008033007e27944af86450012051c4a180151402108c296857f002e000401f81471286096405586d51b65005601f800113ca152c03981a7006e0092004c001006600fc4f280151402152c03981a70012009200ac033000200fc50687670c8a108c00a8017804a004c1c782ad04d1005650689d512060bd2005c00103c62ddc019803f12be067c01281a70066000401f89e5001303fc1de813b00622a5c0914001801600041e380088003005c5c180010e2200542ff8257003625442118db304ba064a00dc0010e222e0c00a8257002e002c0a5825900ca012c01140158526002a000c0170016052c5c1800111d2150c4a88065034d000600b80010016006c00a803317060a4c29687670afa108c5fb887f031e095c01a801d018100d629687670afa108c5fb887f0bfe063c2bb80e48037150c33e40178016006c03980090a96069c0a58b83002a00cc01a88e912a2005c1af868f076a0edc7428758806b006c0058073001200d45c1854b034e00de07f86db077900d65c1800b0a96069c07f807300122954000801509da058c547816b15d22a5c78d8e3f0a32173c09d8039094e32fc75083b5068a201c50c8dbb00a6057c08f814305a20544513401d84ea253200dc95700161d04091829280171d040f780370016048c4ab400b802a00cc000800b03de00742be80350ece024400a8033001607bc00e801b121200dc01a88b110ea358201ac0150066002c0f7801d0036242448988c7170600043b3803500260bd40044037806e1c740aa4037802a00cc000800b03de00743b3813904d20e4c020801280170054019804f027200dc0f7800a806f1c4418e801b00d1002e005801500662e0c01a863f009e04e403680590726013406d803680b300540058033170600d4027813900da0004028800904ba00dc018891d127607dc0da405196923aec0d08d80809f07bc000801500660edc1a4800b00a2004c026801b006e1eb402740518016005401983b70012014448e835f03e5002e38880150066033406981d90cfe1a142e5800a80a3002400a8033170600d4388819304ba18fc21185ff1b65013e71e8a4a808300dc33b8a1d116e20941db88cc803b248c00d89fe802f190400e400197060c2400b801500020e4a01ac91700362772000c00105e2078c0d380ff039500061da81e3034e000400b835f001100060008015006607cc0d381e3121100061848015006607cc07f890903c603f411286df0eae149c37986b502ca0002011c275009e2eba00bc19f002a00cc0f7804d003631cc00a8033009a006c0cf8037002609540e64015802a005c37086fd0e22008c009838d172609a44a889e302c20c4c4f1805f0b062e6c49a40238012008c5c1801512a229b43fc8a4d0642074406640238012005c38e81390e361c6438880151706254418589e3091e2ddc48b8023005707bc00240298cee04ba011c57d137a23a40c7852f0216366461e831f09ce201c3d88b671a0a2fbc33781a4802f005c19d8194802b0054004831300461c4400a8009071a09a4220802b14ae00a4002402b96ee248c00a80090026257412a838d04d2))) (q (q (ReplayFast.packedGroup 5 0x94711857f00160e5403688871e1604ac12e878d095a0b8412f81f910020b5c3d8804500aa015c3e48a650aa6062c0ac8ccb03360b2406581c1030e08a43b7400f800e07b4297857f001600541c68025031e04e40a08cbb003e2f3c3fc88010daa0114031805700ba1f240ce81e100ee003c008812f0046068c082864d015a1afa008c25d055209c43cf400f8822038a005cb830012007400a838d004a00244848007170625442998341031e042c005895d001e20043ff880314ca28cc5bf8e510ada1b4436a80b704ba1cfc3368016801f00540048909071a000c012400b802a0024484838d004a001c000803112bd001e5c1801b00260094013802b06822544000895f038a00a400481a701fe17fc01785250a42003c09d80ef04f20afc00380111c4a00d4374800b025e00dc10e828d05b23094160806d074605b42d84037825e010c04680e10cd232fc04987228017009c002801b0026009400581c303120ed41cb4035825e09f4087865d024100be01380050036004c012818f0016139436f84c30326212c21786ff14fd00ae0e2800b0036004c0128027005200146f5803d034d00a600481da804f006c0098025001600240008033007e0a844af853702ee37b432082590bfe03fc4f2806309da2a5c56f813b03fa250c0f5810317a5006e00480010036009c019803f054201c404f4027970605fc00a838d004a002c00480ff004e00a401e824d000900a6013817f002a0e34012825d001601fc3ed8a19002a0e34012834101fe002c004824d000a042c1b2402782fe00541c6802504ba002c004895103b600140858026803705fc00a8001003600941c68033007e257c13a809680370d74005801500120e4c190864d003600760ed80048037097413687ff1466006c5198d608037031c4a8400b8012002c48e8537034e00540008925007e00cc1c680250682242404a8923165200a400480150002249401f80331212002c48e8537034e19042ff838d004a096413a83411dda29b459487f90ffe19b45268783146603a431580a30c36110c48b400b80020024492803f0066006c0978095124600541c680251212096453687f90ffe287c5228811146622c4005801d120e070c0c483b506be0c341a280cd04de0124107802b16be36ac2b6842302a6245a015c3b5002a00040048925007e00cc1c680250682025449186ff122619b4362828d042a011c58081390aa608f200ec009012a248c00a8001124a00fc019838d004a24245368a1f116209643ff8a33001620045328803003604bc1a086ff1226231c2c4810d159219b433780e9122e108c32280e70172144200dc009012a) (ReplayFast.packedGroup 4 0x940068deb001500460028007001a14bc00a838d004a042c00583410afa00445fe832717b500460038005001a00541c680250006000400580210dfe1d8412c8ba6801b001c0008009124a00344918761000a15f400a838d004a0d0461a87fc800700040048007002a0e34012800b000a0d0409c8011000624944638913001a248c2be876101b209443fe400d801200b43274003827200440048007002a0e34012800b000a003c1a0818f021614bc00187f9100229144088b6314ca2d5c5b38d0517de32d4164817502f21eec0df800d079a2c941cd813d03090036003852f0216000c4008a65196a063c3fc8a451a0a287c45888110002051c506857d1b3200343d3811300c2195469040118002002400a8007071a00940058005001e0d044a1870b079a241c297810b1196063c061841f0ff2200409e813f148a20445b18a6516ce0e6c5f78cb5030a1eec0ba400f802a0e340128341000e00040048015071a0094002800f002207b42978e230016004c0188bbf00c6279401e8182802700140008009002a001c1c68025001e10bc008c92512460d0437f876110b5003e00a838d004a00247118005000e15fc005800f005a064c3c68801170629945bf8916801f00541c680250012388c002800f000e07b4002852f001200541c681990266)) (q (ReplayFast.packedGroup 2 0x2d8c5f787f9148a0d040c78019003619dc008401b802a0e34012800d0006004c785842e803304bc0c8809900de01f41da8047036205ec00c826a802f0914128817b025e011c0378406802719b4008800d002a0e34012842f0026003400a838d004a002c00286850cfe03d401e81830615004e0028015071a) (q (ReplayFast.packedGroup 1 0x7bc0058015071a00940048005001e000c4838deb007a060c49a4003801200541c68025000a001c006852f0216002c0018013002e2ea44008a650592) (ReplayFast.packedGroup 0 0x8009000606cc01940038012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 6 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h43 h50 h58 h84 h91 h94 h107 h120 h122 h123 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3569,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z787,Z4139,Z787,Z787⟩,Z1638,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R Z271 u5 5),Z3789,(R Z271 u5 5),(R Z271 u5 5)⟩,(R (R Z967 u84 84) u91 91),(R u101 Z1891 101),(R u120 Z2783 120)⟩,⟨⟨Z451,Z3936,Z451,Z451⟩,(R u7 Z1146 7),Z2124,(R u57 Z3110 57)⟩,⟨⟨Z609,Z4021,Z609,Z609⟩,(R u27 Z1361 27),Z2343,Z3334⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R u1 Z39 1),(R u1 Z39 1)⟩,Z807,(R u50 Z1724 50),Z2594⟩,⟨⟨(R u71 Z321 71),Z3841,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z996 u28 28),(R u101 Z1932 101),(R u120 Z2836 120)⟩,⟨⟨Z479,Z3955,Z479,Z479⟩,Z1187,(R (R u107 Z2217 107) u123 123),(R u121 Z3150 121)⟩,⟨⟨Z680,Z4058,Z680,Z680⟩,Z1487,Z2371,Z3401⟩⟩,⟨⟨⟨Z87,Z3666,Z87,Z87⟩,(R u65 Z856 65),Z1818,(R u50 Z2651 50)⟩,⟨⟨(R u7 Z344 7),Z3884,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z515 u43 43),Z3978,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u57 (R u27 Z1239 27) 57),(R u124 (R u107 Z2257 107) 124),Z3211⟩,⟨⟨(R u7 Z716 7),Z4082,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u27 Z1559 27),(R u107 Z2409 107),Z3449⟩⟩,⟨⟨⟨Z160,Z3756,Z160,Z160⟩,(R u50 Z884 50),Z1865,(R u101 Z2736 101)⟩,⟨⟨(R u1 Z405 1),Z3910,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1112,(R u120 Z2057 120),(R u121 Z2941 121)⟩,⟨⟨Z573,Z3999,Z573,Z573⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2307 101),Z3267⟩,⟨⟨Z759,Z4109,Z759,Z759⟩,Z1594,Z2451,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z794,Z4160,Z794,Z794⟩,(R (R Z1658 u94 94) u128 128),(R u121 Z2525 121)⟩,⟨⟨Z290,Z3817,Z290,Z290⟩,Z974,(R u101 Z1898 101),(R u120 Z2795 120)⟩,⟨⟨Z455,(R Z3940 u84 84),Z455,Z455⟩,(R u71 Z1163 71),Z2135,(R u57 Z3117 57)⟩,⟨⟨Z628,Z4025,Z628,Z628⟩,(R (R u27 Z1365 27) u28 28),Z2348,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,Z811,(R u50 Z1729 50),Z2616⟩,⟨⟨(R u71 Z330 71),Z3868,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1028,(R u101 Z1937 101),Z2843⟩,⟨⟨Z483,Z3961,Z483,Z483⟩,Z1199,(R (R u107 Z2222 107) u123 123),Z3172⟩,⟨⟨Z689,Z4065,Z689,Z689⟩,Z1493,Z2375,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3701,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z866,Z1831,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z364 71),Z3896,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1077,Z2022,(R u57 Z2920 57)⟩,⟨⟨(R Z540 u91 91),(R Z3983 u84 84),(R Z540 u91 91),(R Z540 u91 91)⟩,(R u57 (R u27 Z1248 27) 57),(R u124 Z2263 124),Z3232⟩,⟨⟨(R u7 Z725 7),Z4089,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u27 Z1564 27),Z2418,Z3456⟩⟩,⟨⟨⟨Z164,Z3760,Z164,Z164⟩,(R (R Z913 u84 84) u114 114),Z1869,(R u101 Z2746 101)⟩,⟨⟨(R u65 Z421 65),Z3915,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1123 u94 94),(R u57 Z2074 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z585,Z4004,Z585,Z585⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u101 Z2320 101),Z3317⟩,⟨⟨Z769,Z4115,Z769,Z769⟩,(R Z1605 u91 91),Z2459,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,Z798,(R u37 (R u1 Z1677 1) 37),(R u50 Z2547 50)⟩,⟨⟨(R u7 Z303 7),Z3823,(R u7 Z303 7),(R u7 Z303 7)⟩,Z982,(R u37 Z1906 37),Z2817⟩,⟨⟨Z461,Z3945,Z461,Z461⟩,(R u71 Z1171 71),(R Z2142 u58 58),(R u121 Z3132 121)⟩,⟨⟨Z635,Z4033,Z635,Z635⟩,(R u124 Z1439 124),Z2361,Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z823 1),(R Z1761 u114 114),Z2623⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,Z1050,(R u101 Z1941 101),(R u120 Z2886 120)⟩,⟨⟨Z488,Z3966,Z488,Z488⟩,(R u120 Z1212 120),Z2238,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z701 u94 94),Z4069,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1497 u94 94),Z2380,Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3712,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z875,Z1842,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z369 71),(R Z3900 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1098 u30 30),(R Z2034 u56 56),(R u57 Z2924 57)⟩,⟨⟨Z550,(R Z3987 u84 84),Z550,Z550⟩,(R u57 Z1254 57),(R u124 Z2269 124),Z3236⟩,⟨⟨(R u71 Z740 71),Z4099,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1569,Z2432,Z3479⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3775,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u27 Z919 27),(R u37 Z1875 37),(R u50 Z2760 50)⟩,⟨⟨(R u65 Z430 65),Z3920,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1127 u94 94),(R u121 Z2100 121),(R u124 Z3098 124)⟩,⟨⟨Z594,Z4008,Z594,Z594⟩,(R (R Z1337 u94 94) u122 122),Z2332,Z3322⟩,⟨⟨Z774,Z4123,Z774,Z774⟩,Z1616,Z2474,Z3530⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,Z802,(R u101 (R u65 Z1703 65) 101),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u7 Z316 7),Z3833,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z992 u28 28),(R u37 Z1911 37),(R Z2829 u56 56)⟩,⟨⟨Z472,Z3949,Z472,Z472⟩,Z1177,(R Z2167 u122 122),(R u121 Z3142 121)⟩,⟨⟨Z652,Z4053,Z652,Z652⟩,(R Z1469 u30 30),Z2367,Z3388⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3660,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z843 65),(R Z1787 u43 43),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z340 7),Z3880,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1058,(R u37 (R u7 Z1971 7) 37),(R u120 Z2897 120)⟩,⟨⟨Z492,Z3970,Z492,Z492⟩,(R u120 Z1224 120),(R u107 Z2253 107),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z705,Z4077,Z705,Z705⟩,Z1555,Z2392,Z3439⟩⟩,⟨⟨⟨Z156,Z3739,Z156,Z156⟩,(R u50 Z879 50),Z1849,(R u37 Z2716 37)⟩,⟨⟨(R u1 Z389 1),Z3904,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1105,Z2052,(R u57 Z2928 57)⟩,⟨⟨(R Z569 u28 28),(R Z3992 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u121 Z1279 121),(R u37 Z2294 37),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u71 Z748 71),Z4103,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1582,Z2439,Z3508⟩⟩,⟨⟨⟨Z259,Z3782,Z259,Z259⟩,(R u27 Z932 27),(R u37 Z1883 37),(R u50 Z2772 50)⟩,⟨⟨Z443,Z3926,Z443,Z443⟩,(R u7 Z1135 7),Z2117,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z599,Z4016,Z599,Z599⟩,(R u27 Z1353 27),Z2339,Z3327⟩,⟨⟨Z778,Z4131,Z778,Z778⟩,(R (R Z1629 u28 28) u30 30),(R Z2486 u128 128),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3570,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z788,Z4148,Z788,Z788⟩,(R (R Z1654 u94 94) u128 128),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z285,Z3791,Z285,Z285⟩,(R (R Z968 u84 84) u91 91),(R u101 Z1892 101),Z2788⟩,⟨⟨Z452,Z3937,Z452,Z452⟩,(R u7 Z1148 7),Z2126,(R u57 Z3111 57)⟩,⟨⟨(R Z620 u5 5),Z4022,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R u27 Z1362 27) u28 28),Z2345,Z3335⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R u1 Z41 1),(R u1 Z41 1)⟩,Z808,(R u50 Z1726 50),Z2604⟩,⟨⟨(R u71 Z322 71),Z3854,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1023,(R u101 Z1933 101),(R u120 Z2837 120)⟩,⟨⟨Z480,Z3958,Z480,Z480⟩,Z1193,(R (R u107 Z2219 107) u123 123),Z3155⟩,⟨⟨Z682,Z4060,Z682,Z682⟩,Z1488,Z2372,Z3413⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,Z859,Z1822,Z2657⟩,⟨⟨Z360,Z3885,Z360,Z360⟩,(R Z1073 u69 69),(R u101 (R u71 Z1999 71) 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u107 Z523 107),Z3979,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u57 Z1242 57),(R u124 (R u107 Z2259 107) 124),Z3220⟩,⟨⟨(R u7 Z719 7),Z4084,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u27 Z1560 27),Z2411,Z3451⟩⟩,⟨⟨⟨Z161,Z3757,Z161,Z161⟩,Z895,Z1866,(R u101 Z2740 101)⟩,⟨⟨Z410,Z3912,Z410,Z410⟩,Z1114,Z2059,(R u121 Z2942 121)⟩,⟨⟨Z575,Z4001,Z575,Z575⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2310 101),Z3268⟩,⟨⟨Z764,Z4112,Z764,Z764⟩,Z1595,Z2455,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z795,Z4161,Z795,Z795⟩,Z1659,(R u121 Z2529 121)⟩,⟨⟨Z293,Z3820,Z293,Z293⟩,Z976,(R u101 Z1901 101),Z2799⟩,⟨⟨Z456,Z3941,Z456,Z456⟩,(R u71 Z1165 71),(R Z2138 u58 58),(R u57 Z3118 57)⟩,⟨⟨Z629,Z4027,Z629,Z629⟩,(R (R u27 Z1366 27) u28 28),Z2356,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z814 1),(R u50 Z1732 50),Z2618⟩,⟨⟨(R u71 Z331 71),Z3873,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1032,(R u101 Z1938 101),Z2847⟩,⟨⟨Z484,Z3962,Z484,Z484⟩,(R Z1205 u56 56),Z2223,(R Z3179 u58 58)⟩,⟨⟨Z691,Z4066,Z691,Z691⟩,(R Z1494 u94 94),Z2376,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3707,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u50 Z868 50),Z1833,(R u124 Z2681 124)⟩,⟨⟨(R u71 Z365 71),Z3897,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1080,Z2026,(R u57 Z2921 57)⟩,⟨⟨Z546,(R Z3984 u84 84),Z546,Z546⟩,(R u57 (R u27 Z1250 27) 57),(R u124 Z2265 124),Z3233⟩,⟨⟨(R u71 Z733 71),Z4090,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u27 Z1565 27),(R u107 Z2420 107),Z3458⟩⟩,⟨⟨⟨Z178,Z3762,Z178,Z178⟩,(R (R Z914 u84 84) u114 114),Z1870,Z2748⟩,⟨⟨(R u65 Z422 65),Z3916,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1124 u94 94),(R Z2086 u43 43),(R u57 Z3010 57)⟩,⟨⟨Z588,Z4005,Z588,Z588⟩,Z1317,Z2325,Z3318⟩,⟨⟨Z770,Z4118,Z770,Z770⟩,Z1606,Z2460,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,Z799,(R u37 (R u1 Z1678 1) 37),(R u50 Z2548 50)⟩,⟨⟨(R u7 Z304 7),Z3824,(R u7 Z304 7),(R u7 Z304 7)⟩,Z983,(R u37 Z1907 37),Z2819⟩,⟨⟨Z467,Z3946,Z467,Z467⟩,(R u71 Z1172 71),(R Z2143 u58 58),(R u121 Z3136 121)⟩,⟨⟨Z644,Z4050,Z644,Z644⟩,(R (R Z1441 u84 84) u91 91),Z2362,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z830 1),(R Z1762 u114 114),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z337 7),Z3877,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1051,Z1957,(R u120 Z2889 120)⟩,⟨⟨Z489,Z3967,Z489,Z489⟩,(R u120 Z1217 120),Z2241,(R (R Z3184 u30 30) u58 58)⟩,⟨⟨(R Z702 u94 94),Z4070,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1498 u94 94),Z2381,Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3713,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z876,Z1843,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z370 71),Z3901,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1100 u30 30),(R Z2035 u56 56),(R u57 Z2925 57)⟩,⟨⟨Z553,(R Z3988 u84 84),Z553,Z553⟩,(R u121 Z1268 121),Z2276,Z3237⟩,⟨⟨(R u71 Z742 71),Z4100,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u27 Z1571 27),Z2435,Z3481⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3776,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u27 Z922 27),(R u37 Z1876 37),Z2762⟩,⟨⟨(R u65 Z431 65),Z3921,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1128 u94 94),(R u121 (R u107 Z2102 107) 121),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z595,Z4010,Z595,Z595⟩,(R Z1338 u122 122),Z2333,Z3323⟩,⟨⟨Z775,Z4128,Z775,Z775⟩,Z1626,(R Z2482 u128 128),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,Z803,(R u101 (R u65 Z1704 65) 101),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3835,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z993,(R u37 Z1912 37),(R Z2830 u56 56)⟩,⟨⟨Z476,Z3950,Z476,Z476⟩,Z1182,(R Z2169 u122 122),(R u121 Z3143 121)⟩,⟨⟨(R Z675 u30 30),Z4054,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1470 u30 30),Z2368,Z3390⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z847 65),(R Z1791 u43 43),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z341 7),Z3881,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1060,(R u37 (R u7 Z1973 7) 37),(R u120 Z2898 120)⟩,⟨⟨Z493,Z3971,Z493,Z493⟩,(R u120 Z1228 120),(R u107 Z2254 107),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R u7 Z707 7),Z4078,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1556,(R Z2404 u43 43),Z3443⟩⟩,⟨⟨⟨Z157,Z3752,Z157,Z157⟩,(R u50 Z880 50),Z1852,(R u101 Z2729 101)⟩,⟨⟨(R u1 Z392 1),Z3907,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1106,(R u120 Z2053 120),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z570 u28 28),(R Z3994 u84 84),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u121 Z1280 121),(R u37 Z2296 37),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u71 Z749 71),Z4104,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1583,Z2442,Z3509⟩⟩,⟨⟨⟨Z261,Z3783,Z261,Z261⟩,(R u27 Z935 27),(R u37 (R Z1888 u5 5) 37),Z2773⟩,⟨⟨Z444,Z3929,Z444,Z444⟩,(R u7 Z1137 7),Z2119,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨Z602,Z4018,Z602,Z602⟩,(R u27 Z1355 27),Z2340,Z3328⟩,⟨⟨Z779,Z4133,Z779,Z779⟩,(R Z1631 u28 28),(R Z2487 u128 128),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z790,Z4151,Z790,Z790⟩,(R (R Z1655 u94 94) u128 128),(R u57 Z2499 57)⟩,⟨⟨Z287,Z3792,Z287,Z287⟩,Z971,(R u101 Z1895 101),(R u120 Z2793 120)⟩,⟨⟨Z453,Z3938,Z453,Z453⟩,(R u71 Z1158 71),Z2130,(R u57 Z3112 57)⟩,⟨⟨(R Z621 u5 5),Z4023,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R u27 Z1363 27) u28 28),Z2346,Z3337⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R u1 Z42 1),(R u1 Z42 1)⟩,Z809,Z1727,Z2607⟩,⟨⟨(R u71 Z327 71),Z3861,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1025,(R u101 Z1934 101),(R u120 Z2839 120)⟩,⟨⟨Z481,Z3959,Z481,Z481⟩,Z1194,(R (R u107 Z2220 107) u123 123),Z3158⟩,⟨⟨Z683,Z4063,Z683,Z683⟩,Z1489,Z2373,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3689,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z864,Z1828,(R u50 Z2663 50)⟩,⟨⟨(R u71 Z362 71),Z3886,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1075 u69 69),(R u101 (R u71 Z2000 71) 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u107 Z526 107),(R Z3980 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,(R u57 Z1244 57),(R u124 Z2261 124),Z3225⟩,⟨⟨(R u7 Z722 7),Z4085,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1562,(R u107 Z2414 107),Z3452⟩⟩,⟨⟨⟨Z162,Z3758,Z162,Z162⟩,Z907,Z1867,(R u101 Z2742 101)⟩,⟨⟨(R u65 Z415 65),Z3913,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1118,Z2064,(R u121 Z2943 121)⟩,⟨⟨Z578,Z4002,Z578,Z578⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2311 101),Z3274⟩,⟨⟨Z765,Z4113,Z765,Z765⟩,(R Z1600 u91 91),Z2456,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z796,Z4167,Z796,Z796⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2532 121)⟩,⟨⟨(R Z295 u69 69),Z3821,(R Z295 u69 69),(R Z295 u69 69)⟩,Z977,(R u101 (R Z1904 u69 69) 101),(R Z2804 u114 114)⟩,⟨⟨Z459,Z3942,Z459,Z459⟩,(R u71 Z1167 71),(R Z2140 u58 58),(R u57 Z3123 57)⟩,⟨⟨Z631,Z4029,Z631,Z631⟩,(R u124 Z1433 124),Z2358,Z3353⟩⟩,⟨⟨⟨Z61,Z3651,Z61,Z61⟩,(R u1 Z817 1),Z1753,Z2619⟩,⟨⟨(R u71 Z332 71),Z3874,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1046 u5 5),(R u101 Z1939 101),Z2850⟩,⟨⟨Z485,Z3964,Z485,Z485⟩,(R Z1206 u56 56),Z2234,(R (R Z3180 u30 30) u58 58)⟩,⟨⟨Z696,Z4067,Z696,Z696⟩,(R Z1495 u94 94),Z2377,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3708,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z869,Z1839,(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨(R u71 Z366 71),Z3898,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1083,Z2029,(R u57 Z2922 57)⟩,⟨⟨Z547,(R Z3985 u84 84),Z547,Z547⟩,(R u57 (R u27 Z1251 27) 57),(R u124 Z2266 124),Z3234⟩,⟨⟨(R u71 Z736 71),Z4093,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u27 Z1566 27),Z2424,Z3469⟩⟩,⟨⟨⟨Z182,Z3763,Z182,Z182⟩,(R (R Z916 u84 84) u114 114),(R u37 Z1873 37),Z2753⟩,⟨⟨(R u65 Z424 65),Z3918,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1125,(R u121 (R u107 Z2093 107) 121),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z589,Z4006,Z589,Z589⟩,Z1328,Z2329,Z3319⟩,⟨⟨Z771,Z4119,Z771,Z771⟩,Z1614,Z2461,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3593,(R u65 Z33 65),(R u65 Z33 65)⟩,Z800,(R u101 (R u65 Z1692 65) 101),(R u50 Z2560 50)⟩,⟨⟨(R u7 Z306 7),Z3825,(R u7 Z306 7),(R u7 Z306 7)⟩,Z989,(R u37 Z1908 37),Z2821⟩,⟨⟨Z469,Z3947,Z469,Z469⟩,(R u71 Z1174 71),(R Z2164 u122 122),(R u121 Z3137 121)⟩,⟨⟨(R Z647 u69 69),Z4051,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1447,Z2365,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R u65 Z66 65),(R u65 Z66 65)⟩,Z833,(R Z1763 u114 114),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z338 7),Z3878,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1054,Z1958,(R u120 Z2891 120)⟩,⟨⟨Z490,Z3968,Z490,Z490⟩,Z1222,(R u107 Z2250 107),Z3192⟩,⟨⟨(R Z703 u94 94),Z4072,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1553,Z2382,Z3436⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,(R u50 Z877 50),Z1844,(R u37 Z2710 37)⟩,⟨⟨Z386,Z3902,Z386,Z386⟩,(R Z1102 u30 30),(R u120 Z2049 120),(R u57 Z2926 57)⟩,⟨⟨Z555,(R Z3989 u84 84),Z555,Z555⟩,(R u121 Z1270 121),(R u37 Z2287 37),Z3257⟩,⟨⟨(R u71 Z745 71),Z4101,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u27 Z1572 27),Z2437,Z3483⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3778,(R Z191 u84 84),(R Z191 u84 84)⟩,(R u27 Z926 27),(R u37 Z1879 37),(R u50 Z2770 50)⟩,⟨⟨Z436,Z3922,Z436,Z436⟩,Z1129,(R u121 (R u107 Z2106 107) 121),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z596,Z4012,Z596,Z596⟩,(R (R Z1339 u94 94) u122 122),Z2335,Z3324⟩,⟨⟨Z776,Z4129,Z776,Z776⟩,(R (R Z1627 u28 28) u30 30),(R Z2484 u128 128),Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,Z804,Z1712,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u71 Z319 71),Z3837,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z994 u28 28),(R u37 Z1913 37),(R u120 Z2833 120)⟩,⟨⟨Z477,Z3951,Z477,Z477⟩,Z1183,(R u107 Z2197 107),(R u121 Z3144 121)⟩,⟨⟨(R Z678 u30 30),Z4055,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1472 u30 30),Z2369,Z3395⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z849 65),(R u107 Z1799 107),Z2647⟩,⟨⟨(R u7 Z342 7),Z3882,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1064,(R u37 (R u7 Z1974 7) 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u27 Z496 27),Z3973,(R u27 Z496 27),(R u27 Z496 27)⟩,(R Z1229 u84 84),(R u124 (R u107 Z2255 107) 124),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u7 Z710 7),Z4079,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1557,(R Z2407 u43 43),Z3445⟩⟩,⟨⟨⟨Z158,Z3753,Z158,Z158⟩,(R u50 Z882 50),Z1853,(R u101 Z2732 101)⟩,⟨⟨(R u1 Z395 1),Z3908,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1108,(R u120 Z2054 120),(R u121 Z2939 121)⟩,⟨⟨(R Z571 u28 28),(R Z3997 u84 84),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1288,Z2299,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u71 Z751 71),Z4105,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1588,Z2444,Z3510⟩⟩,⟨⟨⟨Z264,Z3784,Z264,Z264⟩,Z956,(R u101 Z1889 101),(R Z2777 u56 56)⟩,⟨⟨Z446,Z3930,Z446,Z446⟩,(R u7 Z1139 7),Z2121,Z3105⟩,⟨⟨Z605,Z4019,Z605,Z605⟩,(R u27 Z1358 27),Z2341,Z3331⟩,⟨⟨Z780,Z4135,Z780,Z780⟩,(R (R Z1632 u28 28) u30 30),Z2488,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z791,Z4152,Z791,Z791⟩,(R (R Z1656 u94 94) u128 128),(R u57 Z2503 57)⟩,⟨⟨Z289,Z3813,Z289,Z289⟩,Z973,(R u101 Z1896 101),(R u120 Z2794 120)⟩,⟨⟨Z454,Z3939,Z454,Z454⟩,(R u71 Z1161 71),Z2132,(R u57 Z3116 57)⟩,⟨⟨(R Z625 u5 5),Z4024,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R u27 Z1364 27) u28 28),Z2347,Z3338⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,Z810,(R u50 Z1728 50),Z2615⟩,⟨⟨(R u71 Z328 71),Z3866,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1027,(R u101 Z1936 101),(R u120 Z2841 120)⟩,⟨⟨Z482,(R Z3960 u84 84),Z482,Z482⟩,Z1196,(R (R u107 Z2221 107) u123 123),Z3161⟩,⟨⟨Z685,Z4064,Z685,Z685⟩,Z1490,Z2374,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3690,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z865,Z1830,(R u124 (R u120 Z2678 120) 124)⟩,⟨⟨(R u71 Z363 71),Z3895,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1076,Z2011,(R u57 Z2919 57)⟩,⟨⟨(R u107 Z532 107),(R Z3981 u84 84),(R u107 Z532 107),(R u107 Z532 107)⟩,(R u57 Z1245 57),Z2262,Z3226⟩,⟨⟨(R u7 Z723 7),Z4086,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1563,(R u107 Z2415 107),Z3454⟩⟩,⟨⟨⟨Z163,Z3759,Z163,Z163⟩,(R (R Z912 u84 84) u114 114),Z1868,(R u101 Z2745 101)⟩,⟨⟨(R u65 Z418 65),Z3914,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1121,(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨⟨Z584,Z4003,Z584,Z584⟩,(R (R Z1313 u30 30) u58 58),(R u101 Z2317 101),Z3280⟩,⟨⟨Z768,Z4114,Z768,Z768⟩,(R Z1604 u91 91),Z2458,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,Z797,(R u37 (R u1 Z1672 1) 37),(R Z2537 u114 114)⟩,⟨⟨(R Z296 u69 69),Z3822,(R Z296 u69 69),(R Z296 u69 69)⟩,Z980,Z1905,Z2806⟩,⟨⟨Z460,Z3944,Z460,Z460⟩,(R u71 Z1169 71),(R Z2141 u58 58),(R u57 Z3124 57)⟩,⟨⟨Z632,Z4032,Z632,Z632⟩,(R u124 Z1436 124),Z2359,Z3373⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z821 1),Z1756,Z2620⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3875,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1047 u5 5),(R u101 Z1940 101),Z2858⟩,⟨⟨Z486,Z3965,Z486,Z486⟩,Z1210,Z2236,(R (R Z3181 u30 30) u58 58)⟩,⟨⟨(R Z699 u94 94),Z4068,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1496 u94 94),Z2378,Z3432⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3710,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u50 Z873 50),Z1840,Z2700⟩,⟨⟨(R u71 Z368 71),(R Z3899 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1089,(R Z2032 u56 56),(R u57 Z2923 57)⟩,⟨⟨Z548,(R Z3986 u84 84),Z548,Z548⟩,(R u57 Z1253 57),(R u124 Z2268 124),Z3235⟩,⟨⟨(R u71 Z739 71),Z4094,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1568,(R u107 Z2427 107),Z3477⟩⟩,⟨⟨⟨Z185,Z3764,Z185,Z185⟩,Z917,(R u37 Z1874 37),(R u50 Z2758 50)⟩,⟨⟨(R u65 Z427 65),Z3919,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1126 u94 94),(R u121 Z2096 121),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z593,Z4007,Z593,Z593⟩,(R (R Z1336 u94 94) u122 122),Z2330,Z3321⟩,⟨⟨Z772,Z4122,Z772,Z772⟩,Z1615,Z2463,Z3528⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3596,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z801,(R u101 (R u65 Z1698 65) 101),(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u7 Z315 7),Z3830,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z991 u28 28),(R u37 Z1910 37),Z2824⟩,⟨⟨Z470,Z3948,Z470,Z470⟩,(R u71 Z1175 71),(R Z2166 u122 122),(R u121 Z3138 121)⟩,⟨⟨(R Z651 u69 69),Z4052,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1468 u30 30),Z2366,Z3386⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3658,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z840 65),Z1765,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z339 7),Z3879,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1056,(R u37 (R u7 Z1962 7) 37),(R u120 Z2892 120)⟩,⟨⟨Z491,Z3969,Z491,Z491⟩,(R u120 Z1223 120),(R u124 (R u107 Z2252 107) 124),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z704 u94 94),Z4074,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u27 Z1554 27),Z2385,Z3437⟩⟩,⟨⟨⟨Z155,Z3733,Z155,Z155⟩,Z878,Z1848,(R u37 Z2712 37)⟩,⟨⟨Z387,Z3903,Z387,Z387⟩,Z1103,(R u120 Z2051 120),(R u57 Z2927 57)⟩,⟨⟨(R Z567 u28 28),(R Z3990 u84 84),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1271 121),(R u37 Z2291 37),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u71 Z746 71),Z4102,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1581,Z2438,Z3486⟩⟩,⟨⟨⟨Z247,Z3780,Z247,Z247⟩,(R u27 Z928 27),(R u37 Z1880 37),(R u50 Z2771 50)⟩,⟨⟨Z440,Z3925,Z440,Z440⟩,(R u7 Z1132 7),(R u121 Z2109 121),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z597,Z4015,Z597,Z597⟩,(R (R Z1340 u94 94) u122 122),Z2336,Z3325⟩,⟨⟨Z777,Z4130,Z777,Z777⟩,(R (R Z1628 u28 28) u30 30),(R Z2485 u128 128),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,Z806,Z1723,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u71 Z320 71),Z3839,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z995 u28 28),(R u37 Z1915 37),(R u120 Z2834 120)⟩,⟨⟨Z478,Z3953,Z478,Z478⟩,Z1184,(R u107 Z2201 107),(R u121 Z3149 121)⟩,⟨⟨Z679,Z4056,Z679,Z679⟩,Z1473,Z2370,Z3397⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z854 65),Z1814,(R u50 Z2650 50)⟩,⟨⟨(R u7 Z343 7),Z3883,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1067,(R u101 (R u71 Z1988 71) 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u27 Z499 27),Z3975,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1235,(R u107 Z2256 107),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R u7 Z714 7),Z4080,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u27 Z1558 27),(R Z2408 u43 43),Z3446⟩⟩,⟨⟨⟨Z159,Z3754,Z159,Z159⟩,(R u50 Z883 50),Z1861,(R u101 Z2734 101)⟩,⟨⟨(R u1 Z398 1),Z3909,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1109,(R u120 Z2056 120),(R u121 Z2940 121)⟩,⟨⟨(R Z572 u28 28),(R Z3998 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1309 u28 28) u30 30),(R u101 Z2304 101),(R Z3263 u123 123)⟩,⟨⟨Z758,Z4107,Z758,Z758⟩,Z1589,Z2450,Z3512⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3786,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z964 u84 84) u91 91),(R u101 Z1890 101),(R u120 Z2781 120)⟩,⟨⟨Z450,Z3935,Z450,Z450⟩,(R u7 Z1145 7),Z2122,(R u57 Z3106 57)⟩,⟨⟨Z606,Z4020,Z606,Z606⟩,(R u27 Z1360 27),Z2342,Z3333⟩,⟨⟨Z785,Z4138,Z785,Z785⟩,Z1637,(R u57 (R u50 Z2490 50) 57),Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724140 ok1724140)
