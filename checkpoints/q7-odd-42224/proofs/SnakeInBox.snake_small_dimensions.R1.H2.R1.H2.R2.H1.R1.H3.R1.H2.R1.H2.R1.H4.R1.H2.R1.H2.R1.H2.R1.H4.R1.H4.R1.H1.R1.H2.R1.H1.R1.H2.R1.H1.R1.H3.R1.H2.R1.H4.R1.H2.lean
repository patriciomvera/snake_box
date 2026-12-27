import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2442308 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117659287601196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517816152213) (lf 105785658228184424664121374) (lf 139105067180253)) (node (node (lf 12013723795) (lf 15436734566) (lf 12013723795) (lf 12013723795)) (lf 97926681115943859833552900) (lf 1062977070778040484) (lf 3391773)) (node (lf 2214846487) (lf 62128917192721) (lf 132507057873069) (lf 3391829)) (node (lf 1333122667527847972) (lf 794713) (lf 974947) (lf 3359103))) (node (node (node (lf 13221568645) (lf 125356405981236) (lf 13221568645) (lf 13221568645)) (lf 34638576050203) (lf 53332690051105) (lf 140204511772910)) (node (node (lf 117108525670547) (lf 139652204838996) (lf 117108525670547) (lf 117108525670547)) (lf 1477229061658427460) (lf 9076870068535266394278) (lf 3309867)) (node (lf 6509830173) (lf 14430150867) (lf 9298240007367613317292) (lf 3318163)) (node (lf 59926672416811) (lf 16846135515) (lf 2056371) (lf 12482723847))) (node (node (node (lf 42333143932933) (lf 16644522042) (lf 42333143932933) (lf 42333143932933)) (lf 1482909) (lf 1013431976714764496) (lf 3326211)) (node (node (lf 86871553228934) (lf 16644866148) (lf 86871553228934) (lf 86871553228934)) (lf 1925339) (lf 132506789404901) (lf 3424567)) (node (lf 6778298403) (lf 121510330671253) (lf 140203773485287) (lf 3359079)) (node (lf 3288719405) (lf 53332555702301) (lf 17114783959) (lf 15435874311))) (node (node (node (lf 1187857) (lf 16107724912) (lf 1187857) (lf 1187857)) (lf 680003) (lf 15504007331) (lf 3457297)) (node (lf 10404369013426501148690) (lf 15906611405) (lf 62129722712109) (lf 3408201)) (node (lf 125906229436549) (lf 9076798002144061571270) (lf 111225898279995991999184976) (lf 3539313)) (node (lf 3959840803) (lf 139103322218653) (lf 16980599019) (lf 13892812828)))) (node (node (node (node (lf 1597573) (lf 131952938975276) (lf 1597573) (lf 1597573)) (lf 4228276263) (lf 123710025195679) (lf 2089087)) (node (node (lf 3556941843) (lf 2031823) (lf 3556941843) (lf 3556941843)) (lf 954875284410613892) (lf 1892455) (lf 3440927)) (node (lf 6375596059) (lf 132505178579089) (lf 132507057823949) (lf 3539285)) (node (lf 1400875) (lf 136904298930389) (lf 1007699) (lf 3473791))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (lf 11585104749883086422042) (lf 53332555735073) (lf 70927023841393)) (node (node (lf 117110136283269) (lf 131955757547606) (lf 117110136283269) (lf 117110136283269)) (lf 1477237858288402500) (lf 9076870067985174806694) (lf 3457325)) (node (lf 2617548835) (lf 14430134419) (lf 69826572574823) (lf 3473761)) (node (lf 11068532859376786243596) (lf 16846119067) (lf 1126035161941164210) (lf 647175))) (node (node (node (lf 918828892453707908) (lf 1695811) (lf 918828892453707908) (lf 918828892453707908)) (lf 2072733) (lf 123709823844560) (lf 3457285)) (node (node (lf 153937533648916) (lf 16644882534) (lf 153937533648916) (lf 153937533648916)) (lf 7315529805) (lf 131957033582820) (lf 3359035)) (node (lf 3020201989) (lf 990909030104334484) (lf 9372022478413690945710) (lf 3506535)) (node (lf 7583703085) (lf 68725718556701) (lf 136905708339416) (lf 2031623))) (node (node (node (lf 5436088337) (lf 16913031292) (lf 5436088337) (lf 5436088337)) (lf 1728707) (lf 13134568226422340206660) (lf 3522835)) (node (lf 981871590655615122) (lf 778319) (lf 68727060930661) (lf 3539273)) (node (lf 6912532515) (lf 9076798002144061472918) (lf 111225898279995991730552880) (lf 3539315)) (node (lf 12550824099) (lf 8265136760400524181660) (lf 17114816731) (lf 125354795368476)))) (node (node (node (node (lf 1597587) (lf 102266661453876) (lf 1597587) (lf 1597587)) (lf 1396149972701069334) (lf 140202699612375) (lf 115457138711704186634747998)) (node (node (lf 1946329093) (lf 17047347326) (lf 1946329093) (lf 1946329093)) (lf 98531217821735768159698950) (lf 65427854647335) (lf 3359011)) (node (lf 86441664369572614550798358) (lf 1728595) (lf 132507057627309) (lf 3473751)) (node (lf 10994736874783114616866) (lf 1794139) (lf 679987) (lf 3277185))) (node (node (node (lf 581639) (lf 12482895930) (lf 581639) (lf 581639)) (lf 1532077) (lf 106389051217826615441096736) (lf 1729453183866896480)) (node (node (lf 1237015) (lf 125359358771296) (lf 1237015) (lf 1237015)) (lf 1695949) (lf 7047274597) (lf 3375413)) (node (lf 12013838499) (lf 51132995510293) (lf 69826438291503) (lf 3195235)) (node (lf 7449485359) (lf 68725987057755) (lf 1040503) (lf 14227767303))) (node (node (node (lf 1187975) (lf 14362894422) (lf 1187975) (lf 1187975)) (lf 8523341883) (lf 6778806307) (lf 3547567)) (node (node (lf 17044376608787) (lf 138554572243056) (lf 17044376608787) (lf 17044376608787)) (lf 7315628109) (lf 7315742763) (lf 3277119)) (node (lf 6778298373) (lf 65426780905495) (lf 62129856946257) (lf 3285391)) (node (lf 1466419) (lf 123709890977949) (lf 8389615707) (lf 17046683655))) (node (node (node (lf 114358941221000) (lf 14228774996) (lf 114358941221000) (lf 114358941221000)) (lf 6778626117) (lf 13134568226422339960868) (lf 3473689)) (node (lf 18143888236557) (lf 1827023) (lf 68727060930605) (lf 3293515)) (node (lf 6912532515) (lf 5973401685) (lf 132507057856721) (lf 3219847)) (node (lf 1387137825643986964) (lf 69825498701915) (lf 9372081034554964132026) (lf 138548935098396)))) (node (node (node (node (lf 4630618117) (lf 13893009460) (lf 4630618117) (lf 4630618117)) (lf 1396180759831953430) (lf 9371954918371161129118) (lf 115457138711701987074490430)) (node (node (lf 5704425477) (lf 126458065109076) (lf 5704425477) (lf 5704425477)) (lf 5436399685) (lf 108203214782563847118569510) (lf 3457321)) (node (lf 122056462254230) (lf 6107619411) (lf 139104127393965) (lf 3440987)) (node (lf 1053944579064422562) (lf 8255135771) (lf 2023635) (lf 11543085063))) (node (node (node (lf 1630343) (lf 123157785346106) (lf 1630343) (lf 1630343)) (lf 12550774941) (lf 123710025212121) (lf 3252619)) (node (node (lf 253975) (lf 138553498501216) (lf 253975) (lf 253975)) (lf 1794255) (lf 7584161893) (lf 3506485)) (node (lf 8338730055520019054755) (lf 12544200349672429617172) (lf 140203907735787) (lf 3424613)) (node (lf 7449600047) (lf 53332555767885) (lf 17114800375) (lf 15033171975))) (node (node (node (lf 1433735) (lf 15302418532) (lf 1433735) (lf 1433735)) (lf 8523341855) (lf 15504023779) (lf 3244303)) (node (node (lf 50031738724379) (lf 139654889193596) (lf 50031738724379) (lf 50031738724379)) (lf 14832771277) (lf 9224444023324234498218) (lf 3211591)) (node (lf 125905692565667) (lf 103367511432038939215052822) (lf 70926084186217) (lf 3441009)) (node (lf 3557187603) (lf 139103322218709) (lf 8523833403) (lf 102265050841116))) (node (node (node (lf 1812127763) (lf 15034081376) (lf 1812127763) (lf 1812127763)) (lf 55531042086981) (lf 130307766132933) (lf 3244315)) (node (lf 10478164982626875818004) (lf 7583965261) (lf 59930162339885) (lf 3178833)) (node (lf 7046750245) (lf 729175) (lf 132507124990160) (lf 3441021)) (node (lf 1387137825643986964) (lf 69825364451415) (lf 1711438235534573676) (lf 11543273516))))) (node (node (node (node (node (lf 1106053) (lf 123156845821996) (lf 1106053) (lf 1106053)) (lf 1482901) (lf 105785658223678075989245982) (lf 16980599021)) (node (node (lf 7748434236364146507923) (lf 16107044943) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 125908377247941) (lf 1044961022799544484) (lf 3490077)) (node (lf 4228128799) (lf 101553901350691461298487312) (lf 139104127639781) (lf 3424597)) (node (lf 162734700544036) (lf 123709622509781) (lf 974931) (lf 3383707))) (node (node (node (lf 13221601413) (lf 126455917625396) (lf 13221601413) (lf 13221601413)) (lf 11584834533905444192282) (lf 53332689952801) (lf 140204511772894)) (node (node (lf 117110136283283) (lf 123159664394326) (lf 117110136283283) (lf 117110136283283)) (lf 1477237857751449668) (lf 8781695141208057757862) (lf 3326251)) (node (lf 53328528777233) (lf 14698586323) (lf 1957999) (lf 3375457)) (node (lf 11068262641749675245580) (lf 14967070931) (lf 1859795) (lf 12483354682))) (node (node (node (lf 42334217805837) (lf 138550948364346) (lf 42334217805837) (lf 42334217805837)) (lf 2072757) (lf 123709958095064) (lf 3350935)) (node (node (lf 2214780949) (lf 138553766936676) (lf 2214780949) (lf 2214780949)) (lf 1053962173398220994) (lf 136904835916005) (lf 3473719)) (node (lf 29140078338083) (lf 990910679573217476) (lf 140203773452463) (lf 3408231)) (node (lf 62125695688749) (lf 68725987057693) (lf 16577781975) (lf 15436144742))) (node (node (node (lf 2214731789) (lf 2031683) (lf 2214731789) (lf 2214731789)) (lf 811075) (lf 1876069) (lf 3490065)) (node (lf 120409073885339) (lf 1695823) (lf 68726792478821) (lf 3424585)) (node (lf 810742502000967812) (lf 8191327264458147414166) (lf 111225898279995991999184944) (lf 3359091)) (node (lf 12550840499) (lf 139103053717709) (lf 16980599003) (lf 116558702215196)))) (node (node (node (node (lf 1204359) (lf 16644407340) (lf 1204359) (lf 1204359)) (lf 4228276247) (lf 140202833862871) (lf 70927023726655)) (node (node (lf 5704425491) (lf 16912449615) (lf 5704425491) (lf 5704425491)) (lf 1026932878448541828) (lf 61029942616103) (lf 3522847)) (node (lf 4228112407) (lf 132506252353681) (lf 132507057823917) (lf 3359063)) (node (lf 32438747504683) (lf 123159866687700) (lf 1007667) (lf 3506559))) (node (node (node (lf 1105927) (lf 139650057355316) (lf 1105927) (lf 1105927)) (lf 94905178124557991190806554) (lf 70925010313249) (lf 70927023841377)) (node (node (lf 810733704834072708) (lf 16644751446) (lf 810733704834072708) (lf 810733704834072708)) (lf 647245) (lf 1908841) (lf 3522861)) (node (lf 6644097059) (lf 14698569875) (lf 62129856897071) (lf 3490145)) (node (lf 1062944631225090188) (lf 9224371956933029675162) (lf 2023543) (lf 1695751))) (node (node (node (lf 253969) (lf 14227767363) (lf 253969) (lf 253969)) (lf 16979959965) (lf 1859683) (lf 3482023)) (node (node (lf 153937533730838) (lf 138553901154406) (lf 153937533730838) (lf 153937533730838)) (lf 6241755205) (lf 136355549880550) (lf 3391803)) (node (lf 6778363941) (lf 990910679573102740) (lf 1974385) (lf 3539303)) (node (lf 62125695672337) (lf 68725718491165) (lf 2056315) (lf 2031751))) (node (node (node (lf 5436219409) (lf 17046683715) (lf 5436219409) (lf 5436219409)) (lf 1859779) (lf 13134568226422340206628) (lf 3375385)) (node (lf 981886983952621714) (lf 909391) (lf 62129722662989) (lf 3195211)) (node (lf 385063) (lf 9076798001593970114710) (lf 111225898279994892218925104) (lf 3252619)) (node (lf 12550824083) (lf 9298154428528259072156) (lf 17114816699) (lf 126454307012636)))) (node (node (node (node (lf 1597603) (lf 12080144436) (lf 1597603) (lf 1597603)) (lf 1396180759832051750) (lf 140202699612319) (lf 115457138711704186634747966)) (node (node (lf 3557007381) (lf 117661971955796) (lf 3557007381) (lf 3557007381)) (lf 963883583311200390) (lf 108203214782563847118798918) (lf 3375401)) (node (lf 10671579287) (lf 5839167571) (lf 139104127590605) (lf 3490135)) (node (lf 10994736881380318601250) (lf 6376104027) (lf 13651140118577370775602) (lf 3309953))) (node (node (node (lf 1122439) (lf 13893058618) (lf 1122439) (lf 1122439)) (lf 1532061) (lf 106390194929471084095537184) (lf 1729453183732678752)) (node (node (lf 2080563219) (lf 126458870415456) (lf 2080563219) (lf 2080563219)) (lf 1679555) (lf 7584161895) (lf 3391797)) (node (lf 15235063971) (lf 12544200349672429731908) (lf 110620845065368920025317422) (lf 3228003)) (node (lf 7449468971) (lf 68725718605909) (lf 7986798679) (lf 14228185172))) (node (node (node (lf 1302673) (lf 15033172035) (lf 1302673) (lf 1302673)) (lf 69823216705583) (lf 7181492323) (lf 3195149)) (node (node (lf 32437673631771) (lf 139654083887216) (lf 32437673631771) (lf 32437673631771)) (lf 7315496973) (lf 7449960547) (lf 3350935)) (node (lf 29140078338053) (lf 103367511432038939215151174) (lf 62129856946225) (lf 3342703)) (node (lf 434227) (lf 139103053766869) (lf 8389615675) (lf 17046757502))) (node (node (node (lf 1204243) (lf 14362001487) (lf 1204243) (lf 1204243)) (lf 6778691653) (lf 128108474425541) (lf 3490073)) (node (lf 15944730714125) (lf 1958095) (lf 62129722466349) (lf 3342667)) (node (lf 6912598055) (lf 5973401685) (lf 1085498367919587536) (lf 3375485)) (node (lf 169328347856932) (lf 69825498701911) (lf 2072701) (lf 139648446742556)))) (node (node (node (node (lf 2483200005) (lf 116560312827956) (lf 2483200005) (lf 2483200005)) (lf 11437512784544167936022) (lf 9371954918370892693662) (lf 115457101795695841518534718)) (node (node (lf 5704687637) (lf 131955623329876) (lf 5704687637) (lf 5704687637)) (lf 5973352517) (lf 131407277777095) (lf 3506473)) (node (lf 2214846493) (lf 5839151123) (lf 9298240007368016167084) (lf 3211615)) (node (lf 1417261) (lf 104576584825608357357961242) (lf 2023603) (lf 11543830572))) (node (node (node (lf 9195012228) (lf 125356808634426) (lf 9195012228) (lf 9195012228)) (lf 16980074669) (lf 123710025212113) (lf 3260675)) (node (node (lf 5838725143) (lf 139653010145376) (lf 5838725143) (lf 5838725143)) (lf 1925327) (lf 7584161893) (lf 3522869)) (node (lf 1351717) (lf 119311307530437) (lf 140203907735783) (lf 3457381)) (node (lf 91277957943850287122169894) (lf 68725987057749) (lf 16712130791) (lf 15033491552))) (node (node (node (lf 1695903) (lf 15435874371) (lf 1695903) (lf 1695903)) (lf 11732696719070832476190) (lf 15772459235) (lf 3260687)) (node (lf 10404224882845128286226) (lf 15906513101) (lf 1941613) (lf 3227975)) (node (lf 125906229436579) (lf 119311441748167) (lf 70926084186161) (lf 3457393)) (node (lf 483379) (lf 123709890928797) (lf 8255266875) (lf 10469531676))) (node (node (node (lf 82814444134824463330082835) (lf 15301640271) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 46734412128261) (lf 128108474179749) (lf 3277083)) (node (lf 10478164982626875817996) (lf 7584096337) (lf 68726792233005) (lf 3195219)) (node (lf 7046832167) (lf 6510288981) (lf 132507124957392) (lf 3473789)) (node (lf 169328347742228) (lf 52232909938719) (lf 1711438235534573660) (lf 13087637548))))) (node (node (node (node (node (lf 1204357) (lf 125355869110316) (lf 1204357) (lf 1204357)) (lf 12148056213) (lf 123710025195735) (lf 16980484317)) (node (node (lf 1220629) (lf 16107823216) (lf 1220629) (lf 1220629)) (lf 125907840311429) (lf 1062975421309026468) (lf 3522845)) (node (lf 6375612447) (lf 132506252353741) (lf 130307900350637) (lf 3473749)) (node (lf 162734700625958) (lf 136903762043093) (lf 974899) (lf 3408255))) (node (node (node (lf 11074183301) (lf 131953475846196) (lf 11074183301) (lf 11074183301)) (lf 11585104751532957909034) (lf 70925010329633) (lf 140204511707358)) (node (node (lf 117108525670533) (lf 125358687682646) (lf 117108525670533) (lf 117108525670533)) (lf 1477237858288320580) (lf 9076843046387410583718) (lf 3375405)) (node (lf 6509830161) (lf 14295916691) (lf 69826572574827) (lf 3408225)) (node (lf 11068532859376786292772) (lf 16846151899) (lf 1859763) (lf 1105987))) (node (node (node (lf 9887797121271134814221) (lf 139650460008506) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1417373) (lf 123709958095056) (lf 3416479)) (node (node (lf 153933775552532) (lf 139653278580836) (lf 153933775552532) (lf 153933775552532)) (lf 1679437) (lf 136905372803303) (lf 3506487)) (node (lf 55528357404707) (lf 990910679573217428) (lf 8855513644349823500462) (lf 3424615)) (node (lf 7583703087) (lf 68725718556749) (lf 16712130793) (lf 16107044871))) (node (node (node (lf 3288473613) (lf 2031811) (lf 3288473613) (lf 3288473613)) (lf 1614019) (lf 59930430971973) (lf 3358995)) (node (lf 120407194820755) (lf 663631) (lf 59930565189677) (lf 3457353)) (node (lf 1368103) (lf 9076798002144061571222) (lf 111225344864161882050265136) (lf 3391859)) (node (lf 12148170915) (lf 121510330736797) (lf 16980598971) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 138550008840236) (lf 1335431) (lf 1335431)) (lf 4228177943) (lf 123710025162911) (lf 69827243663423)) (node (node (lf 29139004465171) (lf 16913129596) (lf 29139004465171) (lf 29139004465171)) (lf 1630279) (lf 61029808365639) (lf 3178785)) (node (lf 6375596055) (lf 1008921229322190992) (lf 139104396091597) (lf 3408215)) (node (lf 32438613270563) (lf 136354006221012) (lf 811091) (lf 3539327))) (node (node (node (lf 188423) (lf 12482797626) (lf 188423) (lf 188423)) (lf 1126002723126591642) (lf 70925010214945) (lf 70927023743073)) (node (node (lf 954862087519248530) (lf 138552827412566) (lf 954862087519248530) (lf 954862087519248530)) (lf 876635) (lf 62129454243941) (lf 3359023)) (node (lf 87650737709102135901454371) (lf 1744981) (lf 69826572574767) (lf 3514795)) (node (lf 3288719399) (lf 1810525) (lf 8523800679) (lf 1105999))) (node (node (node (lf 385055) (lf 14228676692) (lf 385055) (lf 385055)) (lf 4228341807) (lf 6913040483) (lf 3514795)) (node (node (lf 153937533730836) (lf 139653412798566) (lf 153937533730836) (lf 153937533730836)) (lf 7315497029) (lf 1925227) (lf 3522875)) (node (lf 3557072901) (lf 1761367) (lf 62129856946281) (lf 3211631)) (node (lf 7583703057) (lf 123709890978005) (lf 8523849851) (lf 16912449543))) (node (node (node (lf 10035389090458612408332) (lf 17047249022) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 1613893) (lf 13134550210374361710628) (lf 3408153)) (node (lf 1286173) (lf 1712335) (lf 62129722662957) (lf 3244363)) (node (lf 6912598055) (lf 1777753) (lf 132507192107241) (lf 3449251)) (node (lf 837768498751226002) (lf 1826911) (lf 16846250171) (lf 131951865233436)))) (node (node (node (node (lf 873787397950718084) (lf 13087703092) (lf 873787397950718084) (lf 873787397950718084)) (lf 1396180759832051734) (lf 140202699579551) (lf 115457138711704186634616894)) (node (node (lf 5704491029) (lf 123159530176596) (lf 5704491029) (lf 5704491029)) (lf 1035941177349128326) (lf 108203214782563847118798886) (lf 3408169)) (node (lf 14966579355) (lf 6107603027) (lf 139104127590573) (lf 3539287)) (node (lf 1053937981860438178) (lf 6376087579) (lf 2056439) (lf 10469212167))) (node (node (node (lf 1237127) (lf 116560715481146) (lf 1237127) (lf 1237127)) (lf 2072763) (lf 106390194929471083827036192) (lf 3195139)) (node (node (lf 188435) (lf 131956428636256) (lf 188435) (lf 188435)) (lf 1794253) (lf 7584161895) (lf 3424565)) (node (lf 11476983971) (lf 12544200349672429731860) (lf 110621361574202983892762670) (lf 3375461)) (node (lf 4228243495) (lf 51133398294557) (lf 974951) (lf 14362001415))) (node (node (node (lf 1433745) (lf 15033983072) (lf 1433745) (lf 1433745)) (lf 69823216705567) (lf 6913024035) (lf 3162383)) (node (node (lf 32437539397651) (lf 16913465468) (lf 32437539397651) (lf 32437539397651)) (lf 100344827939109294114897932) (lf 7449960491) (lf 3547567)) (node (lf 55528894341157) (lf 103367511432038939215151126) (lf 70926084202545) (lf 3375473)) (node (lf 3959857203) (lf 121510733455517) (lf 8523833451) (lf 94568469331996))) (node (node (node (lf 1543675923) (lf 14362992726) (lf 1543675923) (lf 1543675923)) (lf 5704818693) (lf 130307497681093) (lf 3522841)) (node (lf 51129505521685) (lf 1712209) (lf 68726792429645) (lf 3457357)) (node (lf 95668720124038) (lf 6510288983) (lf 132507124990184) (lf 3391869)) (node (lf 169328347856916) (lf 53332690001951) (lf 70926889492573) (lf 98967589650476)))) (node (node (node (node (lf 4630814725) (lf 117659824472116) (lf 4630814725) (lf 4630814725)) (lf 2039989) (lf 1843297) (lf 140204578824415)) (node (node (lf 29139004465157) (lf 16644735060) (lf 29139004465157) (lf 29139004465157)) (lf 7047094341) (lf 131407277777063) (lf 3522857)) (node (lf 6509830175) (lf 6107586579) (lf 9298240007368015970476) (lf 3244383)) (node (lf 26941055131685) (lf 14967087323) (lf 2056419) (lf 12080021511))) (node (node (node (lf 24740957921293) (lf 126456320278586) (lf 24740957921293) (lf 24740957921293)) (lf 16980074653) (lf 123710025179345) (lf 3285391)) (node (node (lf 712727) (lf 126459138850916) (lf 712727) (lf 712727)) (lf 1794243) (lf 860261) (lf 3359031)) (node (lf 3020202019) (lf 121510599237829) (lf 132507192058031) (lf 3506533)) (node (lf 11745452199) (lf 53332555767837) (lf 16712130775) (lf 15301640199))) (node (node (node (lf 1695919) (lf 15436636262) (lf 1695919) (lf 1695919)) (lf 565315) (lf 15369789603) (lf 3293455)) (node (lf 10404368998033204142098) (lf 14832738501) (lf 62129722712165) (lf 3342663)) (node (lf 125906229502117) (lf 122610110881991) (lf 62129722499121) (lf 3482023)) (node (lf 417827) (lf 139103322218701) (lf 8255135803) (lf 13087506460))) (node (node (node (lf 10134659219) (lf 15302516836) (lf 10134659219) (lf 10134659219)) (lf 55530505150469) (lf 130307497435301) (lf 3326235)) (node (lf 10478164982626875768844) (lf 6510223377) (lf 132507057873125) (lf 3277139)) (node (lf 162730942447652) (lf 6510288981) (lf 132506990739664) (lf 3506557)) (node (lf 1482931) (lf 69825364418591) (lf 1711436586065690716) (lf 13892943916))))) (node (node (node (node (node (lf 1335429) (lf 126455380754476) (lf 1335429) (lf 1335429)) (lf 12148056213) (lf 140202833862875) (lf 139105000063196)) (node (node (lf 1946329107) (lf 2031695) (lf 1946329107) (lf 1946329107)) (lf 125908377182341) (lf 1062977070777794724) (lf 3359007)) (node (lf 2080595991) (lf 123709085556881) (lf 139104396091621) (lf 3490133)) (node (lf 162734700625956) (lf 136904298930391) (lf 1007715) (lf 3441023))) (node (node (node (lf 13221666949) (lf 16644472884) (lf 13221666949) (lf 13221666949)) (lf 11585104751532957909018) (lf 70925010313305) (lf 140204243271902)) (node (node (lf 117110136348821) (lf 126458199326806) (lf 117110136348821) (lf 117110136348821)) (lf 1477237858288402502) (lf 9076870068535266164902) (lf 3391789)) (node (lf 10625756950164884652048) (lf 14698602707) (lf 62129856929839) (lf 3440993)) (node (lf 11068532857727317475340) (lf 14698569883) (lf 1728691) (lf 1597575))) (node (node (node (lf 95118293082253) (lf 647235) (lf 95118293082253) (lf 95118293082253)) (lf 2072749) (lf 123709958062288) (lf 3449251)) (node (node (lf 1261056276323024916) (lf 131956831289446) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 5436448837) (lf 136905372803301) (lf 3522871)) (node (lf 3557138469) (lf 972894631594852500) (lf 9372026984762365821102) (lf 3457383)) (node (lf 3288702993) (lf 51132995575837) (lf 16712016089) (lf 16107233392))) (node (node (node (lf 3288604689) (lf 16912449603) (lf 3288604689) (lf 3288604689)) (lf 1630403) (lf 59930162274341) (lf 3490067)) (node (lf 120409073901723) (lf 647239) (lf 68726792478765) (lf 3490121)) (node (lf 319523) (lf 9076770979996205891734) (lf 111225898279995991998988336) (lf 3424627)) (node (lf 12148170899) (lf 139103053717661) (lf 17114816747) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 139649520484396) (lf 1335443) (lf 1335443)) (lf 7986274327) (lf 140202833862815) (lf 69826438225983)) (node (node (lf 46732801122323) (lf 17046683727) (lf 46732801122323) (lf 46732801122323)) (lf 6912925767) (lf 61029808365607) (lf 3293473)) (node (lf 6375858207) (lf 1080978823360118928) (lf 139104396091565) (lf 3424599)) (node (lf 58827831877675) (lf 136354476007638) (lf 811059) (lf 3211649))) (node (node (node (lf 319495) (lf 13087752250) (lf 319495) (lf 319495)) (lf 1532085) (lf 106390194929471084095537232) (lf 70926889525345)) (node (node (lf 954862087519248516) (lf 139652339056726) (lf 954862087519248516) (lf 954862087519248516)) (lf 12175328519692063703106) (lf 7047274597) (lf 3309873)) (node (lf 11208532131) (lf 46734814781461) (lf 69826438324327) (lf 3539297)) (node (lf 4228259887) (lf 53332555817045) (lf 8523800663) (lf 1695879))) (node (node (node (lf 9961593105864873607174) (lf 14362001475) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228341791) (lf 7181475939) (lf 3522821)) (node (node (lf 1269787) (lf 16644964464) (lf 1269787) (lf 1269787)) (lf 5167947789) (lf 7449976939) (lf 3211583)) (node (lf 6778429477) (lf 65427317907527) (lf 70926084202605) (lf 3260783)) (node (lf 11216124826914795126800) (lf 139103322218715) (lf 8389615723) (lf 16912539772))) (node (node (node (lf 14026940557) (lf 14227767375) (lf 14026940557) (lf 14026940557)) (lf 5704884293) (lf 13134568224772871192612) (lf 3424537)) (node (lf 18143888236565) (lf 1695943) (lf 68727060930637) (lf 3260747)) (node (lf 843815) (lf 53332287348821) (lf 132507192107217) (lf 3187075)) (node (lf 1482805) (lf 53332690034775) (lf 16846119099) (lf 16644276252)))) (node (node (node (node (lf 1089541) (lf 12080242740) (lf 1089541) (lf 1089541)) (lf 1396180759026647062) (lf 8265145767599913156766) (lf 115457138711704186097745982)) (node (node (lf 3556941829) (lf 125358553464916) (lf 3556941829) (lf 3556941829)) (lf 8486466157489704943750) (lf 108203214755541699262988326) (lf 3424553)) (node (lf 14966579351) (lf 5704933395) (lf 130307497500845) (lf 3359067)) (node (lf 1053944579064430763) (lf 6107586587) (lf 2023651) (lf 10470088732))) (node (node (node (lf 1368199) (lf 117660227125306) (lf 1368199) (lf 1368199)) (lf 12550840493) (lf 106390194929469984315408416) (lf 3227907)) (node (node (lf 5838659603) (lf 16644833376) (lf 5838659603) (lf 5838659603)) (lf 1925325) (lf 860263) (lf 3473717)) (node (lf 12013854883) (lf 12544182333624451366932) (lf 132507192090855) (lf 3391845)) (node (lf 7449468967) (lf 68725718605853) (lf 974935) (lf 14362402902))) (node (node (node (lf 1302663) (lf 15301640259) (lf 1302663) (lf 1302663)) (lf 8523341871) (lf 106993846205060452603936802) (lf 3211535)) (node (node (lf 50029725442067) (lf 17047683198) (lf 50029725442067) (lf 50029725442067)) (lf 14027432133) (lf 16040960235) (lf 3342661)) (node (lf 55528894275589) (lf 103367511405016791359471638) (lf 62129856716849) (lf 3408241)) (node (lf 3557187619) (lf 123709890928845) (lf 8523833435) (lf 98966515908636))) (node (node (node (lf 5570207763) (lf 15033172047) (lf 5570207763) (lf 5570207763)) (lf 6778560517) (lf 125909316706469) (lf 3195163)) (node (lf 51129505521677) (lf 6510223437) (lf 68726792429613) (lf 3539277)) (node (lf 3288653861) (lf 6510288983) (lf 1085498367919587536) (lf 3416479)) (node (lf 1387137825643986964) (lf 69825498701855) (lf 14020102025499227553884) (lf 102266124582956)))) (node (node (node (node (lf 9592613182896179609605) (lf 123157382692916) (lf 9592613182896179609605) (lf 9592613182896179609605)) (lf 2031796) (lf 53332690051153) (lf 1148555360443678942)) (node (node (lf 46732801187861) (lf 138552693194836) (lf 46732801187861) (lf 46732801187861)) (lf 12101532535098593296452) (lf 9076870068535266394310) (lf 3195179)) (node (lf 2214830097) (lf 102157552558725185994768402) (lf 9298226494919463764140) (lf 3277151)) (node (lf 26941055131661) (lf 14832853203) (lf 2056403) (lf 12080701492))) (node (node (node (lf 24740957888517) (lf 131953878499386) (lf 24740957888517) (lf 24740957888517)) (lf 1482925) (lf 123709890961617) (lf 3293443)) (node (node (lf 5838659603) (lf 131956697071716) (lf 5838659603) (lf 5838659603)) (lf 1925315) (lf 925801) (lf 3408183)) (node (lf 3557072931) (lf 119311307415701) (lf 140203907735727) (lf 3539301)) (node (lf 16040452263) (lf 68725987057741) (lf 17114783975) (lf 15301927012))) (node (node (node (lf 927837191354318982) (lf 16107044931) (lf 927837191354318982) (lf 927837191354318982)) (lf 581699) (lf 15772475619) (lf 3326223)) (node (lf 10404369013426366930962) (lf 15906480325) (lf 68727060930667) (lf 3375433)) (node (lf 125905692565637) (lf 119311441649815) (lf 70926084153393) (lf 3506545)) (node (lf 417811) (lf 123709890863261) (lf 17114833147) (lf 10469629980))) (node (node (node (lf 10403111059) (lf 15435874383) (lf 10403111059) (lf 10403111059)) (lf 55531042021381) (lf 1062977070778040516) (lf 3375389)) (node (lf 990878240020267148) (lf 7583965201) (lf 139104396091627) (lf 3375445)) (node (lf 1333122667527847972) (lf 729173) (lf 1007735) (lf 3539325)) (node (lf 12148170901) (lf 105784551419033653416149022) (lf 1711438235534458972) (lf 116559775957036))))))
set_option maxRecDepth 524288 in
private def p2442308 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x286e2d184a894331c9c21b4a178b16163c2fe8a158e7611aa509c45308aa239a508c3bb0669283e2c48334941b074c0f94637809e196432a876b0ede18dc3468001010e049a505c0b9016a23e2504c14f140f074c0fb47018e020a943bb86e093b309cc4ec4a0585f60aa2500c1f712db164419a469992da1a624ffc5fd13360cd24fcc66d0dc2033421682a693ef17e44f5c93b0ad5277e05e85b704292626147849692eb048421b473b92ea1cea4b7c38113d523ae1c089de8ce725bc339467589d217e2337c76d0cdd080e2ef886d11221914450820311761784475898913ea177c10188bb0c8a27e445046518ca219d232bc657009d080e2ef89f70c8a22844368891131217944228203050623141c089ff1402177c04989dc8407177c43688910c8a22844fb85e111d61794422859f06860d241b682029407237c37049ff93fe2806121882a93ff07540a781f112e324a40664203810a080c066882b0ce607544b881f493fb0b5c2be49fb851e113424949f98712235a4fac59f13e927de2ef88910bc221b432288a111d626242cf82490fe6048445d8243043e0e244fac44905ae0d0a08ac11501d5192e325869893e7087446b49f18b1a11aa34bc76d0d2d27be260848093db02544ef49eb85f610da322c5df0c8a235a376c6ed055d27a634c875d0ce1249e493870093cf1cdc34a49d9889a11a2322c21d0bbe20ac43688911312191426d850d0a2614644ec88d3118a203c4f1c6b702aa192c39d870693c31084063470784e612e423846ef877a1aca326c46d0b1a0cda322c5df0bca21144368891131220ac32688c503aa09243f9809f03ea1ae439687070c8a0eb41ee88bb0d670df44f146458bbe235c2f2884510da22444c4882b0c9a231412487f3013e07540fa86b90e5a1c1c35b864b0e761acc322866d048e1bbc4f088ba8ddf203c2ca86ef0892172418288d304e613b44e446ef8b8e1bba4f2c27312cd278e13983388c9b177c32689dd84921fca326c5df1056179442281d513ba07cc35c864d0e0e1acc322869511ae027c4f188bb048e203c37784ab098e234c0e4818693c71acc322866d13c30dec4efc12101991bbe2ca85c90dde0db41c38337062622ba4eec5df1056051c123880e93b70dfc06649d98bca177c42281d510da22444c485130a32231448b880e8ddf167413682730ddd275e04d83368ddf11fc462463d855e18f437749d582d6093410949d38e5a19ca323c6b50d6e191c32587790e7627462fe858708d5273e0ea8918939b12fc17d82a6939716d40b78212930f174c31482510b62261c2fc49c98956271e0a78470938b00b40178216938711ac2c385f8938312c40b7817e937f05bc25b818293770f4c4dd49bd813607ea385c7830e151b4632d87510da126ee1918348937314dc22f849e9247248c36449b786460d0a4dac8ff0ee526ce27e845b08fd26c62ce8620935f177c4be49ad889a11aa4d5c5cd0bf126a60ea81f9121a17e24d3c76d0ef1133e26784d308d1269618983548c33026c1bf81f50b220cda30bc6190afe185a4d1c5d9044926862c2858b0c29267e47981f2933b209c0a788c093371de4381c76d0e0526662d882510429265e2c585fa932b14a42b0499388ba12024c8c6eb055d1a0e3268682931f19143808336931b102c2e0862293170f9c190834483470fcc30a4193834606a42688192931317842f182c2930f18543c08772929f18bc1dd84368e83253c3a0498592420cda4c1c45908fd1a063bb868093030b7c16e860692ff177c303497d8a7618824bdc5cd09ee17e24bcc5d30bf50a5e2dd85bd052d25de2cb848092eb1d743bd497383ee23cc23649718c9a1ae24b7c72d0ef925b632586b68d0b194434246a98eba1aa239bc7770e6d25ae191834492d3191c393496786260cda4b2c3c90bf919de3b886768d4f1ddc35349638146257a34fc7710d3d2136426801492c31ecc438805e92bf0c9404147398eda1ce24aec82f0f4600524adc243103925662dd84c30b91255e30889558f021c8a4a9c21712a323fc349494f8f061d524a6c2510c291af635e87830cd5252e02782af0cae1dc437549498b460cec241494787b60d124a2c4c70b91250e1c4894187b20d12395c72d0e5524fe21987758eea1ddc392493d86420d9a49dc9070ead24e63c087548e8b1db43a246c78ca21b1a3c0c7830f01044e3a0849480ff044c03f80c0926f0fcc219493587da1842499c7870d831db436049318f0e1db4387492f82de125235dc6510d7524b6190836092570324494c6b3124f1ddc336492589b617e2491c7830ee5248648586b88ec71d8c2c9491f8b6a12542c78216923b0eb42fb465f8dba190e02786430cbd246e1e184329233051c0f9491782aa07ca489c4c712252456285815d0901244e28584809223053c0f9490f83aa17f40fa890d91c61de2485c64d0e0d24260ea81f4920f1ddc3ba49058b6a11340a5816f08d61254481c73512031e0c3a048ff8f061af247ec0fd01f200fc47dc0d501a623e6000804f0c6a1dc432b48f7800218e631c863691eb11ac479c6b711e31d7439d48ef864e0daa476c1d303e923ae1e983e3058523a63bb870091cf000415786370ed61bb2472c3d90c0d238e32386b491c3174c2fc48df8eee1aca46ec5e70bd20b0a15fc2bf0029236e0b9852b0929) (q (ReplayFast.packedGroup 6 0x1b2434088e90c961c9c0368855077a10dc21986b3067203e417e82fb0212097413a80d501b2216440a854908061c7447b87bd098e1f1240ac095077a0ce412e843705ca00b440a824d044521660b3813d030501b604a80cd0ce21a4433586c911fe19bc25581db0892110c17a83ed054e0aa413a88590062152432286070ae20b6c187806100da093c126865f0b6a05bc10b406d8d220a9c018806d01a6198a42cc691054e0b9c12f864b005a02e4036824d041a06140c181c7027a282a036c1db0f5e272c0364855843a207a036c691054e197c0e3803d00d921462de895a8cbf0b9c32f8290909b16ec2de88a6902b02541de843706720b9412e8a0a8ff7130c22c83c7890612041ccc2df0511088e05a809503b61904505818b044608941cc85890bb60cd41e386f28fbb16ec26285c88cab00f417e86548f77052c0c347b38b62084a3d7c1db02d6062c109857f04491e9e2df8541093d1e5e2cf83448f07214c43b87b911f11dde0e9875d03ea1dc646f86be8edf17bc1d5476d86c60d942e1803a8ed7116c2d441eb83d607a415e41d783ae076447b476985c20b7c1a4431f87e20fcc379863d063e190422887628ecf167c1a34765829e1fa23aec1d304291d6e0e982128947128c2cb84a68ea30044399474f8ba626a23a3c5b713e900563e380148e631eec398472d8f9e1cb2390c7cb0e411c663cf87188e671ecc42647178f6e1c5a389c7c30e251bf63cb86fc8df71efc37d46f78fa61bda369c79b0da50b0e3d782c284cf00e4133429785de0a5a149c2ef052500ee177803a85230b9c12f829085871e9c161401380260b0a004c0090585004600882c2802b218400a473190aa0052396c86900291c8643280148e33205400a471790a20052389c85d00291bf63ee80148df7216400a46f790da0052369c7fb00290af615e801484cf099c00a426984d20052159c2b300290996132801484d709ac00a46418da61902351c6d30d4519f6369867c855f1c84157404f8e42013a000c72100011a3e390868e8c771d4431d46f58ea21d3a22bc76b08ad1b6e3b586da8d0f1dc434346678ee2199a36ac771132118d63b886348ca71dc4329464f8ede193a088c6d5022101ee36a807a803f1b5400f469d8daa1a72355c6d50d551a2e3b6868a8dc71db437146898eee1a22365c7770d95196639686588cab1cb432a46f18e5a1c4a373c72d0dcd19963ae866480db1d74036463f8eba18fa372c75d0eb51ab63ae87468d231d7437246698f0619a20ddc783037504b63c1812c8cc31e0c330465d8f0619722c9c7690b251a2e3b385928d131d942c944578e66115a343c73108ad0e6e38c839a8cd31c5c1cd431f8dfa0c7a333c6fb063d0b5637b82d48ccb1bd416a42af8de20aba0ddc6ad037504b6348812c82231a2c08846638d120442330c687022101ee334807a8cbb199403d46598cce01ea036c66100d91956331806c809f1974027464f8caa013a324c659009d007e327801e8c7f192400f40018c7e000231dc63b00011906320800094d70dd453549f9870227e2505c02d14151bae17586ea9427098c50949ed86f627b2482c4b1120927d61b98a8a93330f5c4fa48db8b6a236a2a4c1db13310c7e130831e88af098c22b453385d614ca29ac2eb0a69100e174840287ff0ba41ff440185d21002140c25d05010a46018829086070b94181429784ce0a5a144c26505110c3e176830e861b0bb418640c1806a03022a2c2f30a8905d601b817488330bc420c428b84ca0a2a2a3c2f30a8d105e178841688370bc420d429384ce0a4a14ac2f30a9100ee1338294806700cc01d407f806a01fa549c5291523113424a4a8f941e17ea546c40b08852a2e18980bd06a9196e32d804e948b0f245224a89817a20da31ac63500012a1e13982a4950b05bc0c14a838ac215ac29281cd12951b3636a86cc8d931e0c3644a8188ba04e253fc7790bf929f62c7846a8ec71e0c3b14a7b82ca085a31cc0dd000218e433c46eb855e14cc37587710e9929e61d0839d0c4525b64b681f491bb20cc46e4a778a72188253ac14f117d29ce285848694e304dc2d44a6f87fa0fe44a5432f865e0cca536c53b0ae91a36346804e94d710bc14c83528d1b19543b7868c94d315043104a45813e29121b4c2f105da111a1b1c3630b320da2533c5cd0bf529960e281cd0da3096c368804e8cb71d4432d49b18a7626c44b44a63829e2012530c1d31395297e41c884507e620da52ec5cd0c29044e3c1811287d703b41f54a5b83ee296634c817e94af1a640fb4a5584da121a197c58d065e11b2529c31306691ad62e686b4873f0e7c1ce836094a3285c32381f28c4f074c48c46258c4e16543124a4f86260d5a526c4f709e222fa525c2fb0ad5292622c849e948f16142c18a30948b1ad40fa4a4381620d924d3c45912d123763d1805e905f17ac41788dc8d6b1ad44d385fa948302c41f68364947f07540fc4a3d86320fbc1a94a3b817a032251cc0b5019125a62df853b093d1c3e21989690e1d28de2868606946b0d9c1b48327083128ce4ef86bd019528c60fa8a2f92420cd21c7c34906960c841c74a2d8ba628ae1e185fa9453024c51046f38de60aba513c37d01362882512c14f0976061a4e0c44d096227044f3846a944716ec4664a21819a24a40fa4a1f83a6085a50ec2fd054d) (ReplayFast.packedGroup 6 0x286c30385e10bc62a54182844508920fb41c38ab4952b002454f4a1b92fa20dc2de83870b9215c422448fb839223ea070c37d03e204841de865b018e10cc07c867b016a0fc407048fb91f60dfc06448fb841a05f240ac2470fee051c0e9809b03ee1adc35c89d30d6223fc4ef8837102a211412487d90dea2b4441c4815848e1fdc418882d0b620854109816b02ce276c12487d9023e282c01f8ad480db01b43d7c243043d1a7e35b864b158d159e0048a94863b09243f7422b809e196c350867b03220374115422187e20fdc4a541f1824a03320cfc66b13d903c650d836a80db076c03680f104a2080c30384db033e1ec4425886f1142091c3ff82490b7218840a387e30a46024c0f886b10d6e1aa456b82210392226c283853b112e241444c4221849e0934321864903b606a40d28043007e08840c6818f0de623dc505831d0cb9067e12882030c0e09340ed809b15661ac435c86b70e16274c485872b0d521b9412382490d3e051c2b387af102a25f456282030c0e1ebc0cf88fa92fb0dcc51d419f8406181c26d86a915ae23fc0ed897d0b6a05bc10b819f1553063422a812c833f192c0cf85c90956060a0cfc387109e067a4bec20315a60e1c45788a912fa229a47dc4db040622d445d85070c4222c4291853b120a22ca40ac1db15a11ebe12484db04061fb43f985070b7218843f48acf0a4624122b3c70b0d92136c126824f04a2076c0e481a9034a08840c68567007a00fc40a87af0f062aa447d8ac58b7216f44574aa986e60c4c05e833501ee031a47dcaa9070e213c43987b511f11ebe18b80b50cb9159e3f985b90c4618841f685230e8e159c17d8acc8d3f203c3ea85b90c460fb43a38801131a200c2a6c37d02420ef421940f183b615341018607048e092426d80f10f62212c43788a10ffe1f8c2dc814701261a7c0f886bf0d62272c36488990f5e23ec0e4897d113523ee0ed809303e21adc35486b10d9206a40d2803d007e0634505875d0afe23ec11340f18406181c26d8249048e076c04d8ab30d621ae435b88ff0d92274c48586a913be272c4268ac5028e1ebc5658acf15a22b4c1b680f10afe16243bb875b066e059c12e819f15af071c01e81a8833f02e405a8ad7007e1e0c505838710e503c63548227044a034c06a818d01e2071c0cf8ad795ae0e1c42788730f6a192456a88f695af1e0c56ac2750c7d2b4e42682030c0e172456984490ae222a454688d295a722d43ee88b281e3136c07881a895a304845134acf8fda1fcc4be87ea81e303c44ed4aa995521722566c7e70fe61bd43f2481582420df440a80c69597076c55986b70c962b260e48147158f12fc0c34ac593be203c40087d513da200c37ac387151915360ed85b10bb2153412387ff028e1a7c35f866d0f0a277c30a889307da09243f1809311d622541c384428d3f237c0f8824901261f8a2a6c5d90b62076c04d824715661ac435c88ff0d921e044e9890b13be272c3ad86150c2621340b285230a9a1a7c400880710121f7426283870942276c401845908421acc402469f8b621d6c0b58549017202d40ed89cb13be17644d18227031e14cc37a83950e3e19ec1ff89ed01b915362ec85b103b62acc35887810c2a0ba447f875b02ce152405c80b50c2627144ef86b70d52192c35c89d30d922ae429289a3044e0e5456283ff0e361c7c33b869f0cb603740c881c7007a051c0c3854d03512b162ec85b10c2a076c113839505d2152405c80b5138a27b406e867b0cb604945134aa780122a9a561c1cd030d2b0618b8334853b053c13981f714060aa2036c247043a1fd440d82490fae0a741bf806c957f09243eb4abd80260044004871895771a743744ab98b6205ac2968213156f24cc3094ab58e8e20da559c09b03e92ac62768706955f167430f4aad8d2219c2543c4bd150d135626a800180021a840c84aab8dc61cac5524aa98956136c224844305ea15c42b588d3081622a2553c01100261b4a552c37d097e0bec4ed82a9066210da111c121077a0df411189ec9547272c4a8817e954309442d881db0a92288c1094a9f802600444ae4a9d8026004437e4a9b870227323a8c0130ea1288e0b58a2293231c7c1ff429d92b60a744c848518b72188a14ec86d012a0db4428829c952f1d1c1f68622853b0db454b838710aa04841de8095019a19ac33686710cde23fc364868111d2192c39380fd067210cc21b803d04ba0ba410e879d053a216447e8a99849a1eba54bc21d10392a5600980110e412a2e0c588f89447059c5054a1991aa090c41349f581921af42a449a984ea0ce24c8c21d0fad256e10e881090db087441448698d8a1bc41ab406d812a01b4428c0bd10a2219633580c890a302f42db81db11fe1c2c2a482170e8e19140b783ed10a216e451148518c460874415422385f619bc50c406d812a21442e484ab00da048408d811f10aa112417a8223019219ac33888ff0dca1524322860709b615c442e8403839215aa111c2f50956100c1118251041a191430384db0ae221740e4818510c315ac34b875890bb087441244038d261b7c42c82a70552097c1738275141605ac0e08184844700b40ed809511fe1b243d789cb0cbe0a9c37486e10d3a23a442c8223007e09d40a4801e844700b410e8813102e088a036c8510b9212ac04a80cd0cd619b4338866f11fe))) (q (q (ReplayFast.packedGroup 6 0x89c03c8225044e134406e867d0de50e66261839893ef13c40e489f690d316d41bf8313051e02f44348216873316ec22c84a5093e150c0ba8007025e2b641cc848292af255c2174b7d90062d3e12287e692cf1f5c12287f48e030dcc4b343ef897e122456c84db07dd097e1bf825f04c20974409870113ad2a96348870494a7079c0f28720929f0dcc52944d386fa0c04092894e87df0dfc1dd82fb16fa17dc13787730efe1de43bd877d0ca21b8c372872b154a27342b58561085e2d3c08e81c50cbe195c18985b707de1b5426987629703034c08d80f896ff0df427484bb04e62df256dc25103b62b6c49989de96fb0eec17d8b7b8bee0aa4371877896f30df45084ad383b609444e5893315a52dde127824d0c912dd619581e70b512dce22c891496e3113c5734b6f848a1f8a357c1ad0d5d06de0db81b102fd2db608080c896d7113c23449d583b6275259fc1db01722cfa293c1c50a4d2da629c85e70c3d2d9e376845111ed2c4636a8b2d1622252a5b2c73711d209fc0a8864c96c7195c09f863496c3094430946af809e073e35781ce96bf0c541994b5d8f8a217c4a54b5b823a02e40654b59848208fc3ea4b57841a089a5aac107044d2d4e1e28b5189de17da5a7c1cd00d215aa5a6c2e505d61582594c45116512c7657b8b1d12952d2e19385a89693084c5118214968f102c2224b4588ba12125a1c151030d2d060c381290309149e2938562967f093c10a4b3d81160cda3a8c8710ea12cee28386069673071c0c34b37823e033259ac885002600240088014966720942838820964b143c5924b319012141c4024b2f83aa2aca331cb2d1416195c1fb811d0cc52cb612c82570cad2cae12389bd028e1fda594c14108d52c9e0ed8b14964b145445f426b84d209ac2d44467838a06d40dc817f08ce158a591c1c50ad215ac0db846702fd2c8619a82cb066d2c6e18a80d9076a2c6c3344b1f96360ffa58ec26104ba0cda58dc31507260cd258cc103020a1852346c68d024d2c5e17582e90c212c5613082630ec52c0e2ec83f716052c4e2ec8253162314b43094b0f8a461282586c09b1617053c57d418193ce0602584c5290b5a184226ec4dd160f113c2354b05862a0ebc19a4b0384aa1852580c2490fc51d46004875095ff0fb41aa465988da1cfc39e86bb121607dc2c889d68167051c4de86b70d521ae456b81a9034a010c01f809b03aa06340c5818f0dda1bcc47b8643062e0354059865895fb12a44404afb86fe286a57cc9bd1252276a54ec0091539298e0a38a6295ef00b40644af58d5a1ada579c81d070e207a578c44d096211aa576c095077a2bb44f64aef8e6e1b82576c66d11d21aca575c8f108d52ba62898503157b206455e4ae7829611aa572c0b101912b8e26b854495c30d54385866a95570bec2b487610eb21d7c3288aaa95bf1cac3af4add86fa02541de833495b717640d14ad988b2130c2404ad38bb20382568c49f094a06fc2a34acd8c2224c41a94acb84e611b2562c3af07721bca37ac3ed05ea1112115c4590d221b942b5856909b6148c23f849f04da0a3414f41a38b5e068a070c5ad0a52184a036c06d113e210c3e788d503b621b404d80e111b216e411588b90dea22b42db8373017a2ad40fb814f11862b1410b816502de232c22c84c305261292562c0bd06e62a7e54f86c4956b02f44954a9f93a60322115c89f0136210c0ed841d0456234455a81f7153e20544564ab58276051c0a7880d1186142c2638575090215f424385390a7e117416b8199061a01bc0d54a9f86fa026c0ed81f70d621ae435b88ff13a6242c32588f1156a26fc06488cb041a2a7c0c184bd11852ad64e588cb153e286c4614a9f898a14ec2dc895908b2127c4f0c35d0c4908ae20e889f0136076c11589e1115a16dc05e821702de232c40a81f7029e230c1c58958902b02f4189837d0d621ae438589d3121620524f0c9e1028e203411182450fe12816371875893c30d343e688fb813607dc35b864b137e026c0fb86b90d6e274c373864b06fa07c425f89db0306273408e816b0cbd08ae1be809b0d7e1b0c36288df0c961a444e981f7027604fc0a6814f0456230a40ac74713c20cd2115c1f11116219c11588cb096a05bc0648185038a282a115c4c308b2120c13684bf1409038604d81db1116219c30485b10bb2094411588b906fa0384468881513be272c10988cb109a059426288fb0e121cfc3c686130a46128422c88c3029e286e25e82730c9923ee0ed86510d7607c40fb814d154120562ec86bf0d82237c3c389cf03ee184c406814f0a46230c2a6c50b053b131c2ba422b84a217642d881db0456110c1f686150f1a1b1c35d89cb03ee232c0a78959118508ae1b68387115a067e05e89f481c3236444587cd033e1afc07088df139d067e04d837d04a217642d881db13be272c10988cb109a059425f82fb053a230c22c84c309421294291828d0c262734371878681c3026c0ed82510bb22ae41be85b10d7e1b1447f86c111be1b2c47489d3033e1e1c0fb81f10c2a184c09f83f707e21494066822b08422b02036c06d108220d4123895b0fee074c04d814703ee1ac435c86b70e16274c341872b0c96205407088450c8a16e431183ed04921d1c3ec88370dea153441c40e1848e1fdc41887a11066096412b82490fb2038441c88fb107e) (ReplayFast.packedGroup 6 0x1d6a61dc3bb085d30e61d88c378ba217ea61ac5fb0bf20b441d886ec9277108c421847108da13a4226883f0fba20f2057c5f7127602ba619c5f7120e1c324f5c1c913d530c604283ad068930be32b86490c6a075c04481f494fb13a40a78a250d2a237c39b8a7d03e526b6274814f135927ae4f585fe945f026c517877f0ef21aec381896c945f026c4cb85fb156616245174c2d8a46186a615c26d069130a625a852b0ad1309e26f85cf0bf1309629685251295308e189809b142124fe49f85fa98430bec25980ae9237048448d4aa5954a0aa260fc8df03e53076259828f054d30662fb8775085d2a4e2568a9293f716bc29489fa97ab0874408809b0b721724416883106fe306460b81cd038a306c41e84c317a9306e0e985b502de26fc54f814d027e282a60cc37f013616e421188430f461a5434d88df11d2274c50480c9107602c405e84c3106e00ec1b383630622102c5bc8838982f28940c2883b02de130c41e4c158c121cfc32886bb0e6a23fc2dd87a10b9208741b688111412026c0e9883507120e1441c8837017a277c065811d14c9304e422853b02ca128c2628840982316ec2e44c0f85f610d2606c36706c2045c03e80c097df1b1436086f10f0e2fba605c147030d302622c82b70a06301e56c8be997d211fa600c5d5180130161908342980714a407086170baa0882600c5d712950a7e1f982210cbe09c414f4bff8b1a124a5fec45f0b512fee1e9834497f3175c3084bf7817a0ddc4ef859106a92fd62c6846e95f3026c57c49fd898e27f423f4bf3812623aa5f8c14f15e12fbe1aa858903452fb6146835897d716442c18b4897d300a41444be783a6026c40a8ab28daf190436b4be185f612fc2b4491183a624425edc92911d5108e12487d9048620440498422932b124c3a487450de21e1c1a98589173502be3168994815b02b400280ae8ae3026c4ad44238ae220e42118bdb107a074c255882d10622f740fa4bdf8c5a088a5eec1d3070205bc2da8a9f0d621ae435b88ff13a6192c4e581f1137e061409f814d035e282a5edc4ab105a20c426184c5107620fc504814f05f60e0435c86b713a61b9c32580c903e20aa40c182771445108e2b88839043a20440e98423107a16ec2e48bdf106e0e1441a809b0cb220ec5ed81f717ba1ae25efc423107a16ec2e4836d043a20443d1834d0b6e02f41498be11657074c54f80c902ca19b425288df08b2282441d4423843a20440e98bdf0ae220e40b78423106e2cac2de883517cb0e142e44b2b8ae220e410e881116562f764e989ed17b92cae35c8b2a953f2a7c10b4423870216d414780bd042e1b0c362869113a61bc415380cb08460d625efcbdf096e20f25f1c8e90e192f7e10e881117be2f860498bdc97bf12f441d821d10222f6c0e98571107207dc35c89d311d62f7612487d897b704ec0a38ad90a2a1fda5ebc6f10d7115c62b88835043a204404d81d316561ae435b89d3121623c412387f706fe2c340648ba3107602f441e8837152b130c5c4457190660e242b885e30bc2266454a457187122f5c2e483d9048e1fdc4ad814703a6181c48c84490d6e15c4325883f17b307245634bd7848e1fdc4ad814703a616642d585bb0b7a250c41e8837010a05bc05e81fb0ee2085a5eac83b0cb312f4139865897a7026c3bb465986fe026c32c4bd18ec61ac25e7c901175d2f3625a816f0a52085c5e0849491b7236c5054bcb8242031a5e4c93301c127a60c389e901952f1e3488728978b11642524b6381620fb43b64b2184062cea074c22d046603a2509c37d03a6026c490ca11124207d24c2c5bd070a24b2436c5c9098a00ea30cc8df11d2186237acbc711a22f1425587cf130a230c26188cb00762d8c4e986e712161bc4436837f012a222c3e680c901621bd445683870b7a0d8c1b3840b062216d40b781d3016a23644eb8335164214a413a83b5142607d457a84948deb0dfc2d98313051e253c1538353075a1bd25b1c9851186130c4658bc711a212ac362869b10da222c43387cd179207340e285b502de074c10b89bf017202d40a68b62979305bc0c24985812a12ac1bf827310da19660a786590b1e16344c281f6978f025425584c5098e232c461837f04e611344368659829e19625e2c8b9012a12ac5e388c30986131c4658bc511a12f1e57688b8978b16d40b7822311d619ac3368671120223a432581850aaa12542c68adc978705bc4e5849917831ab43614bbf868a2ef6013828a8f2f04dc0ba47678ece0b743cb4bbb812203325dcc58b0c252dc62728b70976f0c6418d88e687f70d5c1ac831b11ee1bb41fd8648976b02ec05b88f89767052c0e484ed13812ec60ee81df0c691c3e1be870f0e8d2dfe311859f06c12bbe17d837f09d22dfc139858708d22bbc15449398c2224e42b04baf8b6a05bc24a8bad8a4618825d5c46b1753053c4ad4ba7935624ec2b14ba58cde1c9a5d1c919028e2e8635b8b9f8c9626fa5c2c5b9170a17225cecb8d09ee23c43bd85f893c3269c29d89e0973716bc1f98610973317e449d8560972f13a40a78b958bf22e4e48681f2972312dc2da816f137e216410b81850292071c5054b8f965e24344bc4b8d89ee2b9a5c5c5bb094a127c0dfc1bf02e92e262de83870b912e1e19b8927924e03225c2c53b13c20e625c1c273097a11a42c6833289a3)) (q (ReplayFast.packedGroup 6 0x2c8c32b863506361bc433580c90112256a378c0bd0b6e23fc38589df06aa0fcc5324467817a0de417d86cf019619ac338866f11fe192c34886e50e4e277c1548561181e119c30783f50da11b3e09281cd019615ac12dc6e50ce1012e4ad83ef017a16dc1a6801d107a16ec3d187a1105a20c44178835106620e41bb82931656025c044825b14be0fd44d8883f097e012c35f86c30d8a237c32589d3019604942538183030a04fc0e28c2e894f05ac0b388f880970fbc05e85b718ba277c025821684b70fbc2db80bd003a20f42dd834d0f4620bc41a8293106620e41bb8b2b0112025c0428c5d0846210c3d0882d1062096c10b86bf0d861b1436088df0d22274c378872b0f0e032c1aa812506221624253883f18aa211431581a3165a18d409f81f2894f18bc17d84bf085e0aa41d68c2a84b70fbc2db80bd003a20f42dd834d0f4620bc41a8293106620e41bb8b2b012e317421188430f4220b4418816502ce129422584591076053c25e804b13be1afc36287370de211b4235835504e2138c5db404b905e20d400e883d0b760fbc1a687a3052605942528459107612f40a787a10b6e02f4419883906ee2cac044882d012e059c31a86cf094e148c225816b0846210c418804b165a1b444228c13023a20fc4f484e9182a11aa025c3770096049412d80cb0b9a18ac4aa8b9a906f2e94065483387121722417c3ef017a16dc1a6801d107a16ec3d1837301360a4c595448d822e03021f7c21d102220dc00e883d0846210c1f784ab098a171c261883f1076196427488350642053c211884312221adc32388f1075a123449d457187b6251c1a18449014a0b5c14543ef906e0fbc5c4883887df20dc00e883d0b762f941f7455583ea30c42fd43ef870208744088837003a20f42118843106a0eec1f7883f0cb220ec517862b170a21122a6c50b08fe12042be815f05ae0a221f7c381043a204462e801d107a108c42187a1105a20c431784bf05f62bbc47d883b0276116424183ef04da162455289d6892f18bc577448d84da0d0a00ec16f0b6a12243d1803b096e2f0441b85bd003a20fc24685c9043a131c408883b03a6053c4df86930d2a23fc4748737042e2c340588c5a891b087440881d302de12dc5e08837070e20e41c28835105a20c404d8bdd156500760b784b7178220dc2da842310861e844168831003a12341b68385070e20d441c862f05f6317410e881111f6026c09f814d153e125c26988db141624040e287551851125e391872f120219440f888da891b05bc25b8bc1106e12243d1803b091a1a4c37f8185030607340e2854d18ba125a2a6c5bd01620d9c1888c570ae1125e25b816f091a1a4c0c28723003a2f0441b85bd09121e8c01d85b5179a085c42286c317aa1ab441a8495064224b42ab8555181a0fb4205834510720eb41c0842e891b00740b784b7178220dc2de84890f4600ec2da88ff12021254294884517aa20d410e893d102202c450f401d892e05bc25b8bc1106e16f424487a3007616d421188430b1e161c246801d0a9a061434988ff0f02085c058893d06c620d41f68bd518bd153641887a10846210c24487a3007612dc0b78bc1106e163c2c38497091a00742a688e9089a20ec22a858d089616f42da8833039a07142b882170d821e1c49a8c59106a0c844968c0d07da045c1a380c1050602042d4882f18bf2114314861098b3163c0b785b5042e1b043c3801d08aa161c25b842310861e84416883106fe2f5454f8845188a18a459680e0926b163c0b785b509121e8c01d84b7178220dc2c68455003a20c43d084231086161c24b848d0a9a23a40e681c50ae2085c36087870b7a20b449e8363106a0fb41bf8bd5153e21146228b2d0c3515c62de882d106202c4505893d106a0dfc04c8275066d15360b785b50d7e1a543c282171396061405880b914ca0d8c3148934803b11542c7816f096e2f0441b85b50846210c416883106da0e141c3883510720bec2a686bf0d2a1b843928217139606140c182a909a606bc00e8a0a8a9b108c421858d11d215c45bc449782de12dc5e088370b7a12243d1803b0b6a1e844188c59092e12642c785870b1a1134291883b0a9a061434986950d3623fc47486e7042e272c05881b918c220fc294884518be188417f859f054e0db41b34c618b7a108c42184c7043a2e242e4881110720e1441a809b16f115362918c61107e153410e87f717462042630c1b102de12dc5e088370846210c3d088310aae073429485530aaa317c35f86c3120e1a442fb82a3054e0eb4136836d06fe301441a4c5f82de16d410b89cb01721b4262ccc5918bb074c4ad4c59896e05bc3a5869d030606143a486e70d8e2f0441b85bd09121e8c01d85b5042e272c0588c5906da0dfc62dc93d106931660d7882d10620a94153801d00d6282c62bc13f12b52f062da80bd06f20a3c62b83570b22163410b8bc1092d315e2da87150e221b1c35682170b1e125a62ac5b9098a26c2629c40b16fd31462cf8622989705bc62580e092ab19443c644338c2a25542194c4f86420e142de8985127a303408b8345073a1062626c4e30282239a625c9330431293e2da80bd051e293a624c18512a20862623c0c9188b022c04c8634940b15ac50282a89887021c47b4c419762085a61fc40b070e0d8a61ec5b1094a127c0b28523156e) (ReplayFast.packedGroup 6 0x14244fe4a6b86f62faa24bc4b9092d25063148b2290db0a5c436477d86422502290c2ef05e6128a1b7c3bb0c5617342fd877306de1c2c18985af07e61de438183330efa1cac535451b8a360adc290431f85d20c7a541cb1716211b3e5a68a8286030c043674bff8c5a300a555c4bf155523ee0e988fa959f31ac5674ba383a62e8a5fbc25d186d2fae25c8c14979b0bac61244a7805e129a5e1c26117d52ede2db8bf6884716d42114bb58b622f325d3c02d17692d762da8bc294df0ba45374b1b8c522e9a2eec5dd16350886174822096b316cc5ff41a38bb2068a4d6c4b51359278626089e0966309845db465591062d72091c1230ca927ee0e28c28895b12b44fd4a4f86e2293a4d8c5bf13612c961be8c2290db00e44364aa983c22aa24ecc4af13b127be22c89ee8cbf00c432f47a18a0e1e824b3cb5912cd2a9e5928b308f4f117c3d347fd8ffa2a9a2b3c8890acd0a5e01c8296807700e401d4c7393be1b1c2c94c718d3207ca637c62f0bfd2f2e05e8377179531b639d85fc98d305bc634415784ee055c2364c6b8b7216ec466816f0b7a22bc634c4b71781319e4ca881c98cb0b5c1874c6387120c844514c61913a0c844554c5f89660a3c5ffc70b12022ffc1ab433784e60cda62ec3ad085d0a7e25c82fb070218b42e684e90bee30643bc877b0efa0fdc37186e50e56158421b85250a5a049414f4c5b8c5a173427483bf0762309449c4c59848e1ffa603c459093e2b4415b84d7180d0a4e01c8292954b2a941994b2b82aa13b45954995896614a431689948ddf02543774989895e11344c44c5785fa0aa261bc27104ee239a618c5cd0c561842481c903092530ae18983c9012a27fa60bc7270861305613982fb154a1aca5d4c38105f618bc5d44c1382aa07e25eec7e5048a20025eac3e507aa00225d5c347068a0b741454ba982420f0c21b87750bfd2e162d1834896e70b7c2be4b67868a0d0c0518264969714fc3104b2b889a12b42354b2389d21734591421b8b5a2a4a0d1c5af017a094410d893303452c8e2fb85ad0a521dcc4808b228437076c128821a9647113425684948bb7196c33d894b01ba176c1134aef812e03324a0c38312812b862038acd8bd2188a54ec45f0a6e12a252fc6b911c6242c3bc8a8e94670f244a74a2b917622e431488b493d3173451547e18fc22a724d7c3ad1461265614785af06ea0fcc4ca85870b1a2b324d3c8890a06144c2b3495b9112143427f8566928f0e04066493b8bd217045a548f9802623e249ac011001202aa48ec147100e20040b78bc091f3004400482c303da09aa46dc14f03b202240fb45cf8b9e138c2fc484585f610ba421c44f16cd21062948494906716fc419483f876e30da419c5430c4106c60d881ad092920c62df89ae8f4702340fa47a18982260a378c4c116e518de29b845f0941149e26089a688cf00744204423939605bc2c7849488030c841c2834487f7173c27385f887df0dcc05e81d3013624ac559404d812e022431a404b823a0fd457080ca803b108c421801d107a31741f785b7017a012c25584c5098620fc41d837909d2100438a873f009a0874408814f08d616341aa8105021e28ca026c4231086007441e804b098a20fc026862909560fbc62e87a11062119c335867111fe192c1fd4467803a20f402584c3107612ac2118843098a20fc27484010e7e2ca43b08715009a18a4422846707de0de405e85b718ba1e8441688310192032c5d5858d06aa0fb429386c30c961bc40e681c50c6d1bc600e883d0096131441f84ab1065149e05e85b713be085c532816b0c4a1b4429180690ac910062118843003a20f402584c5107e013431483ef06f212ac62e87a110621b1c34e88f907f7277c5328832809b119c1f7801d107a012c1bc84c5107e02f42db8c5d0f4220b441887a305fe013432886c711f21bc2026c01d107a012c262883f0f460bfc17c84670846210c261883b09d20fbc1bc84ab017a16dc3d0882d10621c5439f87610efe1e34594804d080209dc14c83fb06ae149c5db440189d216dc2348b6b0b0e16342fb835507261b54588871b0801013639f84231086007441e804b098a20fc261883b09d212ac02683fb175211c21fdc01d107a012c261883b0956108c42184c5107e13a439f8b290efe1c543d182ff05f20bd4233883907de0de405e85b70f4220b44188277053209cc1ac83fb106a0fb42e78389123a11023d1c4231086007441e804b098a20fc261883b09d212ac1f7837918ba236c0e687a311f21cfc10e8811029e11ac2c38b9691f302f432886c70196040c4ef48db8846210c00e883d0096131441f84c3107613a4255856b0ec21a74419cc1712b51e8e23384231086007441e804b098a20fc261883b09d212ac1f78379017a16dc62e87a1105a20c43d1864b0d2223c437282a9165209dc59186570c6a08744088089105f24ac50447a38d8619c4378c2170192032c0b581670c6f18dc048868c88cf108c421801d107a012c262883f098620ec27483ef06f212ac05e85b718ba1e8441688310c5e0bec3678467023a1bc4361877b13be085c0b586570da217341f989390bee14941d883bf0da91bc641887a118ba0fbc02584ab003a20f4262883f098620ec211884309d218bc233811d017a0de417d86cf105a192c34888f10dca0aa4594856b04ee)))) (q (q (q (ReplayFast.packedGroup 6 0xe145f58959098a23144698c9f172d2f5650186e109b6241c64c405b80b62f5249ac05b126923e602d88f88013016c004401180b60042009c05b002528d602d8a3480bf016c02f4caf91ea07ca64bc5b710010da61b482909923071432f4c718b6e1f925f7c5b711592eae0558baa804f0d0c013834497b70f4c1f18566977b0d0c1a2898117792f4e2c1837f19211abe25e85810b0a07dc35c86b713a6192c47881f1019203340c38183171a040435743a5874a16a2555c6b901262aaa40cc093103223aa35ac6b503e52f261c283210b0216142008343010a09b44b94a038b0a11fc240826d02760aa450181f296b3024c5ed81f495fb17842f185669557274c4754a93870a25624cdc5810b0a053c25d84e911ea07da494c659118522464498659114921c643888be911b160427684bb15cd2226405824711a90c7652383bd0639221632888ea910308cc233487d898e2e2243cc9e708d921d646a88b9070e22b2438c659113521a62c28c71030d212645384011131206649481f68f570f9c1e983e30fc1175613989d68a430fcc5f7442189660a3c1bc80bd16b10da632086dc815f0bec25983bb0b9a18bc0574329877628ba179c0bd17a50bc6147835280b7016c44442ef89de0f2c2ff42ed894e085a171c4f10bf10b360b78a928573325c0fd42b197922982070cc290dd9016e02d8cb480bb09cc2748333133617da02dc0e11122016c02e8879070e0e2443a887118d21964440888510f9017612c82570b62074c1b688190a9621243d582ef05c60bcc02e80bd07e631a444085bb110a21f464e814f057205940b384a9009a112c335866d0e161cdc1aa84dd08d6055c23682cd1661017640c862d0b62074c1b688490f560bbc17182f110ea2614438809b11f619640a6813f10fa2214440852902de2a7c50581cd024a2aaa02dc05b0b7616f4663888080b72244070825108ce16c40e982b105de0bc41b08875017a31a444088850a4221f4255814f06f21964438805d05722bf402d800517560aee042882e8573085c4a8818280bb0bbc02e82f30b4a07a40ba84a880b7220415c805d00b60aec2d480e908c208c40ca42b181c2224417782b900ba016c17985a30b4e16642cf825108ce0ac443a8c69110212a40ba8135001e03a209ac13502e90ac6177805b05e20ca2070c2ef00b60bc417685bd01c20ca41b040e185de0bc4176898510e2026c2de82b111220db41c388790cb221f4442888106d2032406680b106d60c44070878d0d8e2982070c8190a520bec25f88490f56185c07084210baa0cd4552870504de1b946468be086d3206429482fb097e21243d5866b0ce21e0434886e50c2e03841548be10baa09bc64642ed85da21e443a8891103221241718377097e2654440888510fa074c4ef80bd0d7e1b0c36288df0c96274c50488db19722d6c63c8097094d0bb643a81d313be02f436289d306f2032404d8369071221c2158c1d305620ae415d8891103218a444682f105da18b443c8caf0fc2024c2d88cb70d7e237c504887d110a33044408cc9070e05bc438886910e93306448881905e20bb4316844710f132de66089df10e9224617882f30c4a2242524c55b030922162618a4886530d8c19480c0903332dc43e888905de0bc410e8885103222046348659199528a60908a28910b222444284c50a41332e43a898510e1332617782f1130a331e6348874996f222465b888505da0bcc2638572998b051c0fd4cc382de084257ec5950b3a0bbc179816502de2bf23d9c1db0f65330617782f105e6272c10982151102059405880f0997f30a461a4cbd9852061a65bccb7111132ee058836a98a717046294cb7910a0bb41798cb710fa131c2bd452185de01741798520996f2214177805d05e632dc44084c50a4316ec24f852108c205d265bc4db196d32e60a78182996f32d45f8873f0d762442524c2ef05e616ec5244cb5843a2062659c1df016a085a078c5c301e132c636586be933f053c4cf8bf0995f0f842224cad8136225a10cc8bd029e208a108c2190b0a0842655c6b711c623c43bc89c2994b22c4652881e993f327c65588d2818f24a40634cab8be618bc5154ca98b5e2072653c58f0b02084a520ca410c29329632c889494eb29d44124ca383a6277a650c82501c2208a64fc62b1455327625f84bd117d326e2748470993315fc2fc404d98f2032402686568f6709443d9499791be241c4cb81f4992f02740eb4c95812623ac649c92903f5324604d833496cb02645b24c8f81162b02646c1cd038a08822a8c5510a5a10dc21781250441322e16b834a9913131c243857d05ae0c32643c5c7068532161dd8b8e990715ec16d8574990300ec1b54c7f8d6e192c3dd4c7d87760ce263dc6150372184263cc125019531de13682a898eb16743114c378bce29da500c8e9140117c627e8480857f174c51f890d0bf90af613582bf057a17c2614c14d027e23da612c5bf0946127c2ce8461106605d2383c14b0f7613b44f3870697ab0d145ea8baa8f7712f43dd4c23864224b46068117175600140604c15829e074c2da816f042e2e7e5cf86c2980f16f42e44b0f8a7e15d23b7c165161d038e071876e9807168c23f4beb98d61722591c20307a6181a287c4db0a1e11ac0aa880e863f2c5418f4a838b622a0a588c5bb180d29f625d8a7c93fb) (ReplayFast.packedGroup 6 0x2f2424880850ef20a6451089f9085225e23cbc5b1009a235c19085ab0f2e16d446447979696116429d84c10b521e5c250457f809a22dc1c08a2911aa18bc25f82fb0afd2b3e1418517090d28a602682490a1e1fba501c04d0b6e22aa2bfc57f0a1e27dc3f789e1848a202a4d7c14703921a7c48c49298b0616144d78b2091df32ac0f948e588160e0c1ec844280fb01f405548758bbe16ac4728ae1134d21a632f82a4892312dc2c281f30d721adc373864b09220a923c9c04d0b62235a347c03500720d9a2eac6591009157e4618659113d143e2c28a28873322541f087e286a3042c065434f810a09b4668412798ee3012080c41111dd01361a8836d0b061614080804d01362acc35c890b069e2844093848910d10d3e026810106a2171c1a78b8917a50d3e32c8cb6824f013404d835106da161455986b913a62bdc48585830202143c2d88add024e0d3449485df048e092453188fb159d049e5f7824918e1013608083510b8e0db41a7886f0f62212c44b85b7029e244444986b90d6e2e244e9864b112a12f45ad818302d6083c0b3804c820307bc1a885c706da0d3c28785830b0a16ac08085d515d6026c5188b89075a049c61183bb192d049e2ef8cb50822280a080c3510b8e0db42d885830b0a11644f0809b156628c435c86b711c6274c485864b0ef2275c136847f0906136c09d839907760f2464c8af901920404107817d0306019c2af81270c621a3c3c9439988b20d442e3858313c20db42c28ab30d72242c4eb826d090604ec04d8a31075a0d3c28785ab07320a4c1ae834d196a21d456e8af90fe210ac119806c93c311641a885c706da0d3c28785b711262e2444a8399051a0d74664889f17aa278444d4ccb825e05d25eac2fb139a12fc3178bd4999316ac65ac5df0c452f4e32c88b0979312dc2c281f30d721adc373864b054e12462488182933714ec2504351869e32d41a885d510d319645e44351996a16c45f584ab069e143c2c18585098a21c443485b711220d4404d8ab31426266c35c88b112162f4c1d68a8c86a315fc2c2889706a22e5a434c58510d2026c559837f0cb21ae435b88c313a6192c064820f048e298c0c14869913e225c0a788690392316265ac34f0a1e07bc2c185850b56256401d8aeb18a6175404d8ab306fe1ae451889d312160eb406480b106ce167c1938a0318462de464bc5b51165308e2da88ca940725fc2818513046a23e22eac5b5113111ce1bf85d4869f143c2c08585069e171c1c2829315d611cc65b84bd029e07cc35b864b11e2060c2358165094614ec50184e9193d280e1a7838515d616ac2e382930a1e11cc65b84bd029e16140f986b70c96060c0b284a50b3a1604478846b09b61e9c6118bef192a1eac3034473870a2bac14985c706da15fc2d584590a4e127c2918473193e308c31782fb097e2e6426d8a0288e70e1457585ab0b8e0a4c22c84a517de2e2c2ef8137025e25242d4434f869e2bac2d88beb0b5611cc64b84c70076277264bc5b5118d305e01d8c0c979316d445e44738b622fac2a5834f09922bac19085b117d6143c2d5803b127a0d8408b8411181a03041a3808108e60a0c2d485e700212bae2da8cb4869f16c45f584ab0a1e07bc2c085850b56130c262834f117e29d40f98c9f13ba1ae435b83211792126c4e9864b11e232e4236820f04da0d1c04280c90702332c45a434f869e2bac28785b117d618bc60b84ab06a1305e2618cb71162314c205849b0c492bae1a785b117d6130c255850f0b560d444618cb70bbe0c844ee8bbd051a126c1d683e70c3e1fa41f68c9705f60e0454d86e30242305a1a8c5810b0a053c0f988690d6e156c575434f8b622fac261850f0afe16142d5835106420d3c5cb8cc90dc22774146849b153622c42058624869f0d4419085b117d6130c24484ab0a1e33340a7834f192d33361a883210b622fac26184890956143c0f785810b0a16ac0f986b70c9623c41a78ac70392325c5e4846d04da0d1c606849b199a332e205857107ae0f34665861e999b22e41238802992f230c45885df07b22ef21a8c5b117d6130c255857f0b0a32dc5cb814f10d207245f78247192d0d3e1c082fb0b0a333c092811d024233340f988690d7207144e986e70e562734154865f04da0d441a780c9085e0214668c3ad0695333e1c085851442024c66681f310d21ae40e681c513a61b9c39580cb139a303c1a8810d0cbd33360a78a630eca092c4614ccb8bce24d2664c57f0b0a237c663c9070aa933061bc88a6996f16dc4524133867a121c23f81330b4a116c00882c3001209aa65ac5b7114d327e2db88a898470e141c485b7114527761908c2306cd23d61d68400891b12341b0450f91ea16c4101850f1176327c4078585028e246435c86b713a6242c32588f113ba228404d8659118a0dfc5e980c9075a083c59d8183152712fc46949dd84061604472838907b2136c5f584ab15ce231459d8bd911a5143e47a85b1193e203c2c1858512321ae4485850f11422b744ee450f8b0a16c464f880f12321adc47881470406160454988c5111a234c25e850f0c0e0f9c64a87f2952716c42da85b7119a2a4c4574c9f848e23d62d885b7115e16d4466858111b2327c5c484ab0986131446288d3029e244427488f4993f16c446c85b7115e16d446685830afe161445d8a131142)) (q (ReplayFast.packedGroup 6 0x1604095821684f7026413d4ceb8ba233aa58bcb170b9a222a688c26308d931360f0818d13452fa60b9826308da31342344bd197d212025afc1d517a224220a9c15303f5050e47b81d7028607ca0b9c3b316bd05c6109821502e605c45054d0f8b1e11ba49bc377126d32ae1d68caa8a4302f41bb83f30a4108e611c880699db27a40498cec9263173433a45218a42277c4988bb69a1b131c2dd87dd0f4226e419e838f0bc62cea66ac59f0bc2178c66a4d0b8fca31a43f54971812625c40fd407f86d601fc1d54d098152028c39046f989f6139c379464f8bda1daa181c64f0df20c0a682c50908fd07a62dd84c308b2127c0978b8b0902120c4a481e91a09341e4518c691165341626b85a90e3717bc1c7466787fe199c38d4d038b7a24f23b7c5b10edd3406288857c806300c41534b638f0223fc2ec8b630a912d9e0138b6699ff10d45e382a699fb0e243ee4cfb870a16f44ee4cf987020de445145f188b617c266ec02904c933561c7834299a724443b88a60977313c42ff4b2789ea11a2416c82d0bb22c9a135c009002609aa13dc27b067126863c088ff0a5a05ac5dc45518f0223fc0848107134208522a7c54f0aa12d563158b5480970ddc02548438b62210a548c5b5152132de66e8cd48aa314942a84a41809a2902639c5b718e5312e2d68c4a809702ec0254ab984ae2ae262fc5ad196d210e1288cd284c7098c4214c098b66317a3bbc04d0eed2a462588a9093d318ac4f449898b6e26222c1c3d70b050bce2db82f2859b16b41664ae1898630223aec04d0eb91d6e026875a8b0b0f642c24a698b822b824cec5b9133923962df8a68837b16fc4724135837a04d20ecc1d903e933de5d8821499eb074c55949e586e22792679c5130ff92a5654a8cd099e329bc1aa4cef98d2207212ec25d04c611a2676c90d03f512562c6849499d70ecc2fd4ce989e214a458d4ce7889a12c4573476f91fe1e043d9876f0c25264e0ad899299cb138c2354931926226825fac27317ea17da671cbb116910cbe25e832e81c30df404d8b05191e0382670c1b50929337e34a8ac68d672cec35987a084f309e419c4a0188b612022ebc8df1401023e0ec808e85a3175c1f8861484c3098412e89d710950b2e16582d108e1333e48b890d12f52fee1918bfa996b32d43f24bbf977e30125fac7790e721c0c5fa8332811f023c6674cdd85d60ba430b4cdb89d212ec2fb873b138d336648688ec948323fc3c08a410eb92d8e5b1861499af0f4c1c74cb78a5232da66acbcd1802184a560c08f1581334e2ec87b312661852668c293037d333e18b8a30952305bc5484ccd82de1eca5dccbb90425169e2cd85a69487056c0b087208b4f07442d38a43042916161e98584931305bc4c447fb813e23b20dfc5bb09861fea097c4a5093e04bc0df47fb88b22e2c2528007025e1fea035c06700d533261398804997f05540fd4cb792021e0424a8587161132be2c58587195d32d63f589950fd932ae4cb8784995320044ca88088f47062409c42b9857207643d14c998786265a64bc44d09622e32645c3f306a901ae0358434931f1d0c139898e98f7319c412496d91be23a44b64c718a1a2af215ccc29057207ca359c2dd18450cbe139873711d20cbc3594c238f42141c144802913dd2116316884497df31ec37586109623130c5884b558b9a0f0c49f40e38646038a268cb5509a12f561ea83e515792f260268ca910552c865908622968f179c2f4801294d3179c5344b21882a017a50aca150bf12bde2d888d895d7202c28885010acd2b9628484fd0acd2b862f484110c3d2a366308346948f145c28285669453131c5f54a038012004400986fa93f30f541c749e189862f124cec5df0c4126662f4838e92531dac1c748e58a82117c2544875981a0d1a3c9c5e70ed516ae479846e8b0b0f8c2bf42998bd2083e1c78482809b0a643c985ab15c2083c02688c10b6e22ac4c685e70ace2394490458399161122107c87505321e4c4cc809b125217ac23389090d72274c026859f0b56083c46485b31156102c2c1836d00762b941b5458380760d82107c87505321e4c4cc809b125217ac23389090d6e192c35c89d30bce01342f485670b3a160c2c28a030816083c1d682d914620db4223420f8816189429d88cf151a2d1c1b682db05ae12fc24280c90276083c0c14929809a1f2c4cc809b065a16ac4c68ae10c461884455840f0b660dcc4648929106615043f7805f0ace0f7c183838d08912666026889d0b6e22ac1c1898d0bce17a42b3838f07ae3012494c5830b0a1aba43ac29910ea1e4a472c383133121d643a804d11aa23042db88ab11ca248632c889c90eb01342d888d711aa21d444e82490fde0dfc04d804d0b62235c3e48863110e24a452388cf075a0ed44bf84db0a2a08d440584670f2f072405946af879228c22bfc0110012004c398450f8012058a248cc27197d0e3e1438283058600440098264863b0f8c289897e853301342c18585116e0a6404d837d063a248446a4299809a22dc3e4888703de0e0451488d50afe0a64460899d097a1abc04987ef009a28a446a85810b0a07cc35b88f1171a278214cc04d0afe233c45b889d14060e0451488d50b62235c2c287970b3a17ac2f385e908ce159c28482830a1e121423f87ef027612ac26083e503e623241c788e311be) (ReplayFast.packedGroup 6 0x9243f58d6b028e2212545c2490fd527ae32f8a9a921b2324050837d06ee2122442c247100d13d65e686170ac502866bc80a1015a13d405088991af20c5446388230c5e0ca240cc4f113d519d609f8369153502861c088c9062a231c050862f0c5a232c63582490fd6048433a83850eeb0c8460b4675810a35e441183af114d028646480a1114e0c841c2884d182d028640c883d010a0c544638d791046028445e87751196174c48686748eeb021412487eb0e2735e44118121075d028618a88c705f6206441e80850eea1fac05280a10e2613d46bc882303aa174c0fa86b911c61b9c3bc85f905c6136c4038159097e31dc5a2477591920c544638121110a232c1e18a2d0eea25ba442c121062a231c5458c0f110a1cba545c3ed07e623341018d6c903335e44118231100e08d44658315118e021440c82330fd5206666c8a8a89c707540f943159af2208c18a814f1af620f40ea84e310321faa271c8c909c613d612488ca89c730d444c8d79104635ec41e81d5062a053c026887f0ba60eec0f986b10d72238c47f89d312161de42fe84f509c627541be809b167e07c45544d7f817a35f26bdc2330fd635e441183151a37053c64a4b218b822c8218ac8bd1af2208c026887f10b635ec3f58d7f1132092446583bb06fa026c047896d11921afc3368695098e074c4768a130d72238c2c4831503e2242c3bc83390bfa26a4136826f16b62d2468d84a702fa09140d7880709ce2c726bfcd7b0fd6232461acc350d621ae447f89d3083a35e4411887f10b600ec1c08d7d017a229c6998c4e9afb2d6c0e9804d18f2032410b80970112129a61acd791046074c48c8153848a201a0a1cc350286025c0a94d1b9af2346c4114d7b9af2208c0e98121012635e44118381144125c61c0897092bf033c4af496383ce258a6bcc21d119117462e883b10bed100e27884029343095c4d0494d8bb22532645c0bd191516062e0840b0b02188a4c6c5cb0b9a26344664c758b2e31d26bbc62d0a4135d62e086209ae711440b3818d025935060a58d409ae31ce42344923844e248c2fc4d6f8c5213a44774d6d98d6188a4e1c9070e6e052c4e1446989d212e42344d6b824225c24e8c737120e27426b4c16f0cbd2ff62df8bfc83b302240ec4927817a026c4934d67809a07542ec876295170f0c3178bb88d131a2464b49b58bb2089c4d180d301aa2a2a345ca61136a25e21cdc68b073531b669d868989ee31b20abc7370d12055c18d831916622fdc5934d6589b62f42094cd47003609442a487b31346184c03a812909a90b3e27c81a9059e11c26acc093185e09243f280bd048e08d43ea8d59003930be12487e8942b006c61748ef91de32bc2c78a149ac707340c24d6184da0a825b1c25116c52d862ec8b609abf051c0bf4d5d92160ce243cc44d04e612f443c89be86b70d6c1494d5b8c56333a6accd4b0ee215226abc093179504ce2dc8609098e04cc5144a1b88b2256419d85a886630d74149412b8c5604aa176c1db167e0bb2197c4bd16ca1cdc474832f1436022c1984d55877618ac2fd4b798c56184a4d4c09913512d5625b81848c1b18343b14903809a1134258890317e124ae49581fa90db33ec1c2886c9227282435b864b029e26fa387c4c714e5117622e891282570eec2d885cd07e60c4c29080bd0e1e1d1c12c8257024a1c5438686570d8e23a45bc809902551c6e0908b548bdb17b438d4d53839a07144a54a8f812a0df41e48a8f024219b404a837d01992a3e4748907151d354663488929a9f17b42d44a59828e074c0b78a5903e52a564ac838915291e8e0ed86cd0d8e084c11281650f45353612a8227021218525fac4f717e9352e0ea891686530df41944d498b2e25126a3c253044a06cc309499b8b7e266a6a2c3850525350e1c28c049a8304841e184f70ba617f43bf86850d562b5c47e818b0382069269fc383180934f615a82c10a3d300648088ff0a5212d40b7891e948b074c52246178c22185c0d78c00986b0fec61a4d3b897a2e324e1c4f7138534e62df812e93330d243c989990b51173e2e783fb10092ff62f38bfc9a6f1cec23840eb864a0c8c075475d821a1d720c3c14f030d0d460818350996f0be417f8cb69a6b14242be4d338c12349a698cc8112b200ea697c6091451045607f8115088527e61a389f9068928062828a00818f031c4764d2d91be34ae04988ec9a0b0e3c6824d2992f2243648689089a4f0e1451487dd007633ea099c31d0bbe18242838d13164604ca692c0911885348e170851c9a4322541c288a28533167414c4d1f87ca0f542bf41d78dda174461a414383ae050a689c5df1675050e0fa8089028534460ce8224875f344c476433187720ebc1988d109a3b2d040c2816d174d28c61d68a309467025451942d381fa0b4c2fe4279877209e20ddc18b037501fe193841100fd2d7e2e98b5e8827104c3114d1b8276051c5398806955f1f74262853b094612841ae8aae946307545184d19828e2be24c0c9810a26260a54bccf50d621c2c6358a969a2f1d642b2426b858609aa680c315066909ae008826a95532c1458e413d827a05a45544309861234024b4c4c512d104ae6228bb102561a2268ac8630f92221c2b382c51295344e05e80c699030e1c62941818962325c0a58180948f291c4054581881616542cf8c808257))) (q (q (ReplayFast.packedGroup 6 0x72420180470ec205bc34e8b5484371f2c01c8c69037e1f0a078c7cb01e20a743e38039001a000c00585450f7e086c6408cfb0e621ccc24b86590c8a1f3a10dc5450f7e1f2c00680030016086c403873284371edc10d82b50f96015c1c484170b8e15c22c1c00d0006002c0658121048a1bf22b8cc690f861f2c07885b9007200dc63a84a48a8b1f2c2a287b718d21f0c66884c30506260a2a2c21b0f9603c414e87c7056e016401c800d0006002c64083850e621ccc0df85450a8e25744ce87cf0c5e321442445478bd635d210dc7cb01e216e414e82b700b200e401a821b12b2011c2a28c690f6e0d9c2cf862084370034001800b01e2086c39883810f9608743cf8609056a016402b805100721efc32c896119f61edc20b80bd105e02143b38d6c84371f2c10e879f00b2015c02886750f6e31a41bc80bd0f8625643df865912c220bc042858281e30a743e382b7056a1f2c02c805700a200e401b80030016151c3ba821b109a1f0c2dd84a90986168c3df885b0d1e1edc1bc80f1043a1e7c32c89610ae22eaa42dc5c70f9503c600687c30eea1f4c2d8805900ae01443d287ad0056000c0058731083218b417d80f10f6e02f41f98adb0a42237412c82350f9e13a414f830118b521363e585c7107b1f2c63487b70b7a1f4c0b780390f4a1eb40068003006a002c49e83630e660fb41bf821d0f3e026c41e869316aa358c0e28c1a907b016402b805111fe317c3d9862911ba08d43e7421b853a1f1c02c82b70a8e1dd43e982b50f9600e401b84a3008e31a410d87b70f7e16f42e487cb18d21edc2de805700720034001803500160db41c3873108320bec1b585a318061204136813b05522aec542421b82de086c3a187370e961b1c3e5805900ae01443d988dd046a1f3c4d688488eeb00e401b84ab096a128c3e1429d853a0aee25587cb007200dc25b84bd0f861efc2dd8bc4853b016402b80510eea0a744b082bb1079212610e879e907b011c0b787cb00721fac5e089fd098e1edc2cb85c90706313a15dc7cb00a2016402b829d12c200e401b85bb098a12943ee85a308b20db41c2821d0f7e1edc3cf80bd0afa0b6416b82bb06910a763e58039006e0a743e185bb098a129422c88238f7e201e10e86590f3d0a763ba82b700b2122414a88070f3e026c3e58913053a1efa403c21d0f951dd6006800300161dd439880390f963154023860900a231a43db8d270e66201c3df821d0f3e074c04d8c890276295c5424807801a000c0058aed0cb21bf4120879e8fd71f2c01c8cfb18d21eda3bac6750f6e1dd43e0cc69008d1dd63e5803918a919d63e58039006a30fa322c2430f3d16661d98d0089230bfc2b443e781ea032a078c039006e00d407843d587aa0f9416143158f4a1eb46be430f824a10da171c6590f7d08e663488a8843313dc3238a171231011e02388c8822b174c17140a1879225b2023c0a1008e35e4411811511da1ae44e98219069a16f41f341158076011c6bc8823062a232c026887f10b61f041bf830f118e12fc11c81d311da233451086b10d721adc47185cd0c521e044e9864b0ef22d4c6758b190192309c05a8d53197a1bb2050c3ad022a231c24888991af2208c18a88cb008e028445988ed11c61de435c89d3071200ec10c898d0b7a277469885fb0c522332248c115118e0eb418a88cb1af2208c01d837f145e18a44668239814222cc6bc8823190208e208ac11511320c3e05088b31af2208c32c88bd10fa08e61f788a6822b011c6bc8823014222cc47686b913a6045410cc8a7198228ea08ac87d10d9011e6bc88230136226404280a11166024c3f583db07120d1419283230b320d2c24881470432201c4a282830472112408a8047061d12466bc88230136226404280a11166024c3f583db07120d1418884011092013422183ed03a602f466081f317ae0d5218ac0a1116635e44118315113208d441e84910b3221346358943017a152404282470d7e201c46f8cc489230284459831511320f641c48d791046172425583e7069a02f466082490fd6091c049891d12550f9e05088b311320e24453877510910c566bc8823014222cc01d8315119a19146408a97114d0c5605088b31af2208c1bf803b0136074c18a88a7109a0e1c4768a210d621ae447f89d3019202c41b38311121635e4411837f10fe216c4eb8275046a092441e87eb023e2a8218acd7907de208a0a9c9f106a9028618a88c702a618bc46580a109220eb46bc882310b61f041c083e7113225b433686950dc2221435c890b129e07c44a38675139a04746488ac6910b22646bc8cf510450f9e18a88c702a6028431788cb092235e44118247100e33140a98315118e18bc46580a107ce1fac6bc8aab104519d60a6837d0dce242c560867482a702841d68d791046221446581530fd6024c09089970cda251a0a9c0a1110a232c18a88c7097e0eb417d881902a512466bc88230126026c2484885951602841d68315118e35e44118713824225bc5d28bf2892322641f387ea814322144658713107a35e441180a111920c54463862f06522124486887f10b61f0424886bf0cda35fa248c5d30c5e237c48381d90922138a389c0a111920c544638885119618bc6bc88230652212448682330fd6024c3894aa9979a2e6a34cc6ed11ce30a45a0869909c522164868d791046) (ReplayFast.packedGroup 6 0x12a42de884c8da7091c40182490fce024c28d869f1162140c29e84c3067a1cca34fc15503f61adc32584bd030e060c0e48165116a0a7431b451b8126051c5d08cc4883722e412388bb117208d400e880303aa106c4588155122e1ac435b89010c9626742918a910c8a12365ec88b4883709243f38093026622d420bc14707ab072434f8cc4816f02dc06443c792de2f1c54d42c3896e05bc0e9804d11da288435886b7024a24043258c1b03622d5215ec3f30e350aee0cd851a85670c8426085a884d30874467426583e623cc238400380062c8212dc00316c507ae0018cdc832b000c5b3414380060af2074c00303d5038e001826480bf000c134405980060aca02bc0030ed90146001805e808f0b8c261848280730f6469f4037870a00d62468366805717340a140158a7e1892005c3c9013e002c0fc86b911c6242c3bc800d941e17f2005c58b0b2227fa001c00d0016000c02887cb007200ac00a80370e5a00d437b81330fd616fa01ac00d0016000c01b872d005600540288059006a1c5c3e5803918d202f44188047043a1c646ac882e806f002c0068003005600540288059006a1c5c3e581950e6203a402b8039006e096c30483f30c56106c6348adb09521e9c23382c30e361bf41ea80e284b7002c00680030056005402880350e2e1f2c01c86f7043731a42df402b80a20164001800d00160aec01a87170f96065439880e9007200dc17d821b0e5a18bc01586f718d6105c63480bd0df60a2c0de84e905860c8c2f48a790c420d2429180850ac2096c064402b801a002c00181950e62086c396862f05f6014402c82bb006a1c5c2db87a50f5a00ac2e6899507e6011c2748c19127202f46bb83b1077e1494296830104b2252a10dc00d0016000c02880350e2e0654398821b0c5a2b6c1bac23508cd086e006800b0006014401a871701d200e401b86f70492105c634828b037a0b0c4dd8243015500d63e58039006a0e146814059801a000c00581950e621f2c01c803506da0dd4681871680a30034005800300a2016402b89610f96087438c821b0cb21bea10dc00b000600343e5805100b2015c4b0821d0e32086c38b85bd032a1cc40748039005600d40df8289078e131c2e3801506c628d41b388fb0822168c09d81470586121428286d2878f0034001800b0e2e014402c805712c2026c0ca873106fa0f1c396824717461b4a1e3c00d0006002c028805900ae25840ca87310776160409d8147078e1b4a2c0c9bf0bae1a521e3c05100b2015c4b0800d0006002c0ca8731077603a43e582890b7a00e401a8487078e1c3c50084db110a168c00a82c306d60bec3178a6907da30642e686f6832b1f2c0068003001606541c3838904361c5a0cac7cb00b2015c0288039001a000c0058195002a160437d87bf0e2e33ec4b0821d0cb21c623dfc00d0006002c3e58195002a31a4403821a8b030034001800b0f9621f445e8c690e2d0656006800b00061f2c01c82bb032a22f4634871718a620f20cac00d0016000c3e580e900b2015c02880390df60a2c10e87190cb2258467d8717017a0de4417808501260d2c1ed86fc808f1efc0ca8046891312242c048c79a72011a45eca95008d22ce50d8046914f2ff402348999336011a442c48915c521fe557804690b72604023484d8912341a424c4891a1520ce4b4804683d307a402348319a1a011a3b7c76f008d208e4dc8046900f33f402346b38d66011a3eec489196904be09780468fa7334402347cf9622011a0dfc1bf008d1f1e61180468f87239402341bd837a011a3e0cc25008d1ede2448ca08f4f2a7402347a19066011a378c6f1008d1e7e61e80468f3726c4023477595a2011a399c983008d18de31b80468d1f2b84023467593de011a322c831008d170e3d080468b7f315402345bb9822011a293c527008d160e5c580468ae329b4023454595b2011a2a1c7a7008d08ae11580468a831f74023453d92b2011a29dc53d008d127624e80468a6f150c02345198a82011a265c537008d1186230804689931224264449b8936011a261c4c3008d13162df80468983170c02344a98b76011a252c4a9008d128e251804689431284023449f894a011a22fc49f008d116629d8046862b117c02342e388b2011a14ac489052900ee244803a85bf1304023429d898a011a078c489099503a607487cb01e20e241c387b70437003400580030e661f2c10e879f04360b8a078c0e901e20b6c170844881d30034001800b0e6203c416f82e10f96016402b8051053a25846a187b701d2151428c879b0f8e105c3df80bd07021f2c0e487bb043a1a4c34d879f11fe274c18a4545801a000c005873101d21f1c3e7862f05f61f2c028805900ae0a744b080f105c20b7c6a187b7017a0e0426d8039006e105c3df851b097231a43e185bb0b0619c437285610a46128c25485a3190d105e3e081958f9600e401b85bb13c103a63e5805100b2015c14e896101e20b8416f8d430f6e0034001800b0e620adc15a8039006e143428485110f9e1fac0ca87c30b76315426287d3094a18ac56d859d0b4a03a446e429d81e21f2c14e87c70a12208a14ec00d0006002c39880f109b60a743df84170f9e146411a879b12ba090c3cf89e31a95105e24b87be853b0034001800b0e620bec19680f10f9600e428985170f9e1e6c31781bf0576)) (q (ReplayFast.packedGroup 6 0x22dc3148c6b01820b8c26180470a7a0cf419d838513320a4c2c18137093d03061ea801b0be6152c515808f116e18a4635803b109a0e141908401130a24f41cf8415068e0e3c06085e701021daa0afc3d5003617cc2a58a2b011e22dc03184651162057c0ac8731064a11dc1a3838505262134247c2e30986231a23bc06302b20f5400d808f116e18a4635847b08ee17241c28293109a160a232c13b07aa22dc10e881f00c60d5e0cd84e9097632bc5be8231012620e451f86b711c623c43bc89c704da12ec1ea84e9116e087440f804d011e21dc42987b909c617f435886b90d6e0eb438589d30c9623c41a4834b138e2ca41888c6306da09dc56381c5039a2e9c065835501920414049868c8037006c3cb424f83a6053c02688db158e18d40e68b2d169101de27484bb029e23ba00dc06308ca0f542e981d5172e22c400d86b10d721adc471870b0dce192c3bc8c270bf617e41d688b700ee00ec25f83d509de013443b88530f72123c0a6813f092a0de41478b31049e0d5c2ae82ff1a391256047832d1146348419085bd181a1002247c077097e2a12127c379183901de25f84db05c6151425484c302761ccc1368ac7030615740b282a3051a127a00dc8b707aa138c09d808f0ba607545cb88b100ee12fc171813f1212006c042804d065a018c43b88530952130c2a280471402136c136838f11c20c8c3b9877911fe1b8c04987e71a3e27e4127840106da348414982a9093e0bfc0b28ba7042d01de45b804d00ee07140b6824f0d262d52127c8ff13a901de4848085049e0f54484808f0ba60754271813f00360cb42478077062212d43c181cd02de31a40c28d21198e1a52247c3d51212023c2e981d509c604fc026887710a61ee424a8a15109a0bfc1c28321091e155224ac909010a093e04783d5049e213447a868a891f073425a87730efe1dec3b1869d0dca358c2478568811f018c0478465846220e2047c8950e3e207c1ea8b2f0d6223fc0268465116a156459f89d50d72274c04d85d310ee214c3dc808f0766276c3468067097e2cbc35888ff009a2cfc35b864b0d72274c364809b03aa2b1c0a6837f01922d040c280b50c722d5a047c8950e3e207c1ea8b2f11c61de435c890b0136119445a84950ba621dc42987b9011e17f22acc8950e3e207c1ea8b2f11c61de435c890b0136119445a84950ba621dc42987b907922594047c4ef09be156c2ac837f135234040478698892b0f5444a871f103e119445a804d10ee214c3dc8b8f165e026c1e283b30d621ae435b88e311fe274c3258779184e1bb459f8d5306fe2b1c06480b518511196031819b16fa1e5c44a88b7092a0dfc2324495898e2f4a232c7a708ca225404f83d501421d0c031804d0e36142c2ba81d302de148c24a86ae8f4f225445b8063053a1e9c5e94465912a027c1ea83c900c612ac25b87a71162053c0fd800b0d7211946ae47a785c615323d2ca170df9161e382858711e211a2001cb4b0005104e2f48412825307542e9804d12f234a435a877311fe1b243c0812880c7018c3cbc81f0e3f087445b448d920e23a41e4800c80c7200c031848d0e3e22da357c09f0d5d1c7e38f84c703a601340a386270d621adc47f864b0f2e225404d83d50c4e1adc32586b91216274c0a3887710a61ee41bf8af906a21664064820d02fa071c0e086430d1a1be40054797865a26fc25482e30a7a0e1469082930edb02f453d849e8e3f074c1ea88b1122e1adc32588f1192e12a414e871b10da12f469d8293089632e40b2849e8e372f4c44a448d900622d40e989ae821b0b7c171889880c70f54401871b00c622c40e988b70be604343048ccf145607bc65188a310da3292086c8030e36018c45881d312321adc47883d5192e055432588b7021a0a74246410d99462f4c6908bea80c7074c3ad89190d6e192c35c890b13a61ac43c088b702ca051c4e584a909860b8c250806311761164246406383a6272c261875b02ca12a417184a10a46059c0b5804d042a0f5443b88530f72173430d810d0a7a0db465180b51a42026c4ed8b1f0e3a1c7c47b865b04ea018c31f472d898a1164310471b9006074c35f871991be246238bc2e30b511c3e1e485fe8dfb191c0fc457f9276229c2bf43d5916e0f5442a46fb82962ac237bc4590c3d0f561ea88b68827104c02846d3819a032408f8a0a8d3f07246af458585fe197a1eac8b907aa1a7c44a85851176080c04d8235048e23b400e88030d621adc47f86c90c9635b454c841103a62254429887717a62e4434784c310b615fa34fc8b907aa161445d8203112a2a5c4514585912a2f4c1ba88950d3e091c124860510061f9c28d82e30b091a7e34f8235003a181c28185130afe0e4412487e7048e200c59d88b509b61ee442988770f2d1a7e11a801d0b3a178c2f0857f048e144c12488030fce16160ea8147013e07e435c89d30d6223fc35b885310ee0dfc28d8b37098611fc550826d083700fc31f43d59172106c34f8585048e200c36983d50b3a178c2bf838f0a26092423f87e70a36130a1eac14704922cec3f388b501260f52369c8b1048e200c36982490a361f9a369c247100608d400e832d1a961ac435b88ff0c961eec0e488b50a82348405e85488d3f1784123824910061f9c36986070a0622c437b84a901261a7a37bc8b119a609441ba46d38da6) (ReplayFast.packedGroup 6 0x2ba410e8a42850b02b42f185e10a260024009851503de058a056c0ad0156167430184810a5602b4142859d0c061204263848504da15142f284670406106c2acc249048e1f543f68619028e15560e48cde8837027c0ea81f507531ac447f8ccc850b1794233820304a22bf42ce85e3134e121413682c5015a02ac101889d0bca119c2e5800b0f92218c0ea8249048e1fbc405809f028e07e435886b70d92089c1128c4d01b203540c7841b11cd02b62f28467040602ac2f185e10b96167c2d0859d04862ba455e8827049212142408545050a131c12388250fea07240b781db015a2d5434986c911fe152412887b30162089c1128165019e062409c808300b108163d98a89042d03b655987e28157178c2f0859d071e03b424280ab15d208744d340ed8bc2178c1c7859f01da0ea41f18349040a15540ad80a300b115560558826840b0ea41f182050bc2178c1c78203098e130c2aa8d430156090c63d43a98bc2178c0558243157908162f085e3071e167c2ce847f09060ea43008205069103b62f185e10b3e009400483e3069102ae07685e10bc60e3c0f783a90ab202aa076c2490bc2178c1c781ef075215643f740ab81da07bc2ae85e10bc60e3c2cf859d05560d2449a80ab0a261214012824702c515762f085e3071e1674090855d090a04ec4b84559898e1564261455d8bc6269a2acc5550bc2178c1c782030b3a091c2ac87ab1a8609243ee455987022fcc6b586710276051c37284851012136c6104555855600e466a452b913a131c44d82490fc6024c20b8c588a1f051c62c43a98bc617842ce847f0906144c28a83a58026143a1d1c3a307490e9e1d383a90b51070e29581c30ad115461908bbe8a4317041c38b6889eb2fec1a2840d0555002e0058817043a221a24ccb4d09e905c62da8170892b0b7c2b84219828e0862249c5d3124512262ec8d4688ef17646a644658ba62e5a224c5b1134105160a28d72888f16c46bb4445856a3412221c04d16bd11062db8520887f16c42a8443d87022872178c5b305e110ee25f8d6288730e0463c441d8b622d8220cc5b11299103e314893087330aac1cc43e9883a0fa21c5c41d07150c3620e830c881b107420c401b888e006a205c44500351026221801a880f110400d44058892006a1f0c40500350f461e8801a879f0f3c00d43cd879a006a1c1c38300350f7e21e801a87bb10fc00d4307860e006a185c30b00350f6e21d801a87b3103400d43d7881e006a1eac40900350e26203801a870f102c00d4305860a006a1a9c3d700350bae1ef801a85d30f7400d42e787b6006a172c3e100350afe21c801a85570f6400d4281870e006a01cc3890035002e443803910de002c37486bb19e9002e175803910de196443d88bd0036130c171837f01360b9c1728a9b0542220c13684830b861ccc09d888b09b60eec00582bf11021f7a01cc28110e6074c17584a905ce0b941c283210a82172429e8883095621ec0a782ab15360a8c00d826d0072350c1a3888b075a021427486fc85570bac1408873070a14f443d814f09521724255854111060c8437486e10d761cdc504808501260d1c3ef826d1316326c445428183a6211c15587a905d20b9c172804d06f202f41ac87150e22194436386910192085c15082a70136022404b8167097a1b5c14042eb86a6006c17582e705ca01341c083d486a71194443804d06da0e1c1a9887288cb11942f9888705d60b9c02681d308ee12242de8b89095605bc24c874b0e8a1a743c38b170c52220c4a2887b029e2a12244cc6910e511de17582e7111e2fac255816f09321d2c3638217016202f4244887288cb221c445846506da00ec1c0837f06f2006c43788730b7a0c84606877c88cb0bac17382e5009a0f5625b82a70dbe24040b7849886af0204494435385d20b9c17284b7054e1b7c385890106a6163417382eb092507ae6a285c8818b0a7426188d300ee2312060c1d103aa16a42f78466811f0bdc1df843680c709443b7401b811e030400d88b5116e150410e881f065a348405e80c511620db44178093169e018a0afc2510f450316060801b116a023c031850b05be1ccc0af80c5067e07ac2ca8945116d0316062815f803622d403180c10b36142c33a82df05c604bc149834d02bd03160478063003622d4060850b05be1ccc0f585ed018a20e20f5c08f00c6006c45a80c10a1619d40ac82df0e6607ac19282e30b5212a445b40c587aa018c060801b116a1bc440f808f0a1619d409d84e30d621b2447f81d50ba6056416f873303d60c9414182e3018a0a4c2bf88bb0a920944058895f044d0316031801b116a0304285867502b20b8c16f8583116d030606080c502bf22dc451801b116a023c1968d210b7a2512062c34d10990306458803b116e087440f8c15016231a4047832d1146348468140ab801e001c055401b818a03041ea801b011e22dc3148c6b007621341c283211819031606083d5003622dc2f9854b1456023c06288b10a7a0cfc1c280470526123a062c3d50036023c45b84bf043a207c0e980c1010a0134314887710a61ee4274814f14121ac435c86b711fe274c32588f119722b1c4e38b2902d6073413682771692282c41780c506da33e40818c0514ca0eb415f40c187aa22dc10e881f00c60304458814f06ad03060af83d5003617cc2a58a2b011e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20d60a68097140d20ce0488b36903f2ec467b8213016a059c31a481796b6129a403c07100a1200e0a881828fd7055447747e789861f7e17184a08fbb013450f47cb85ce1fca3dcc2ab0c0d01fe2f4839f00fd1e4e1c3861d85020d82306c52916121584203c3ed05ea101a2b9c47f05ae15ca2b8c3ad0815075e1c481d68a3f147c2b845f98896129228fc45919061f0c28f450f81aa03643d14501843a2272186c51516750a56033889c825305bc4df8b5510b205240e081c70b65019e28088a10fba074c03381290d621adc47f864b199a298441a82570f96212c38d41298a1e171c09480670fba14042fc813b028e053c3ff8897140229cc285857d0aea0b5c14a805580aa0c322fcc12900ce1f7428088a1137e187434d825113a620d45f982330fc5143e03387dd03a6013428088a10a1e251444b844d029e00ec63489bf0c3a30544498693016224041b38a9106221832287c50f00cd04a603387b90252143e2de8d5082531f744a285f880cf15043ee80670252140445081d3053a143c35886b3037e17e648888968a1f094425488ff13be224c1fdc2810b9104a628088a100ce176414e84a90fba074c1fd889f0c5604a43ff814703e6333c358889705c6018a094c62b04a217640e987b11096066c09483c307620efc28786b111c623fc36487790a921344470450f83a607cc488813b112e142c2a243fb8a820db42874067906a019c11a889e80cf1e4c44b82e300ce1404450862b0b9a1f742a0836d053a074c026854b109606fc2a6828d0ffe051c0f986b50d621ae447183b1077e1e0437387790bf20fec26d8bef0e66107c6b0479380ce1404450862b0fba074c0a78ccf19da2dbc3ff4067906a0a7425487dd0a0222842e4829d0952074c3d8884b06da1acc14081bf1126225c05e814f097a20bc0498089012e1f8c11e889f0b9a1d440b28167093e18d422581570d7e19b434a89df0196061c03386f282af013439b8ce502ad1d460e9804d12a632e2396c62b0f2518765cf8a608a1b05bc0ed89bf12a2084a280c50d0c3a17a42f387511906140422c461d8e5a14062dc850d043a206c2b688970c3a14023e5c2310ffd143e10e881b0a1e35ac580461d8702212c5d187ff0a9a112c161809316dd15b625b816f19721a5446f89108a1b16e4255829d098e00ec44b844d043a171c40d816f18d2305465c889301621a4c1b389010b3e2eba280c50d0bd2179c3a883050a0215b42bc861d0b8e006a2b6c5010a1a17a42f38751060a17242b982811aa21162280c50d0bd2179c3a885eb106a167426d85010a121ffc44b856d0b92087435981db1036267c419450d96961f2c42883890a021ffc2b6850c8f9721441eb838700a2224c185857918d21162286cb4b0336136c286885107ae0144185857b0a46116429c87510a12241444b450d8a1a34f41c4894503ae1ee61408d508a1b177c3e5850d09fe1d441c488508adb1ee444f85df0f9615b428684ff0c3e0e243a847b9898e225c14e84f70f721f7610e881a8f97177c4bf82e9079e29dc3a847b982962bc439f86bb0f72273c41a47b98bd618843dc852311260a3c48147bf8ba6243a1e8c3d10815140628885010ea11ee62e083870c451e4e1e186b48d670a04149468980da1aca2f8c5d30d11083e2f8820e8def035404380f88bcb2054503452b828e072420d44178126105a20dcac7050b2aec54d41d7898a1bda056c5c10f2502ae01c85c880db01b410e851480db02ac036881b0a5602ac14285e10bc61d4412487e30b3a11fc16b824701261ffc20b857d113501b612385e50a2a00741018285015a04ec05585e30bc216542ce85f3074a075c3fa82490fae106c23f85c905ba0b5c1b6809500da15f44fa8825017a18b4579441b8956131c26188250392106a2acc62d17c1075e05680ab0a2a080c2f2801d03aa04ec0eb82490faa027c0fc86b10d7223fc4e987d5013e23ac66683a98a7a0a043e941d7815a17842f183a5050a02ac28a82030bca00742ce89cf0d72274c0eb84c30a7a11fc3e9826d05ae0a042be8bf30ab1075e1d489ce8017002c0eb424f8016093a369c00b0da50b0e00582c28057002c015412b801604aa3d6c00b1aa5055e005815685db002c17647ab8016350230bc00b0c2d1ea600589b4865f002c19747a780162fa237cc00b0df11e8e00588e68607002c1814171801605c23cbc00b19c5038600580e084c7002c131478380162fda3bec00b15890a7e005829e8bb7002c2ed476f8016316a3b5c00b17fd129e00584a68e97002c5e144d180161342398c00b16611b4600586d08e3f002c5d3471b80162e42388c00b16ed1a36005868c8cc7002c33146fd80162d22379c00b165902ce00580b28ddb002c4a546d780162c72157c00b055d18f6005863c8dab002c36a469980161bca321c00b0c85196e005865a8caf002c32b404f8016013a324c00b144518e600586ec8c33002c324460380162a82300c00b14c916ce0058a0a8aff002c47e455d8136227228ac0ab048602b409d82030bc617842f285cb0492091c1d282c508ce227440588270fde075404f81f90d621adc3648251044e035428a400f860a1012002c005001e058a28ac00b0f92218c1138225189a034c06c818b031e3454473803d15a9106e0ed825102de2a8a142c5e10bc602b42898011050a) (ReplayFast.packedGroup 6 0x117c3ba812f09ae1512029c6050e3e1fd404d805300fa20341dd837d05e620244058659100a131c3b68c7d141e09b43cc813b0b02281c39988e309b629fa3ccc80b0e3e1fd4302805300fa203432c880506fa026c3b68c7d04da0eec19a858d0ff20b0c023476d8c0a1c7c3fa874581361c2435d88ec86370df418d46058c0a1ffa38fc21d1015181630280531002202c179880900fa203463484a9035e203c31582bd0faa183656d88808c0b202c17988090b7a0e142a089450076220a18dc92716490bce405821d00fa2034029862f0fea0c6c0e6860505e60ca43ff46058fea12fc02982fb070201f440687f90f32201453184790cda1a543708183055209dc5ad85e3894e0224324882e88f313a425f862f11be1cdc48388db1652271c26e85d10f050bce40584bf00a60bec1c0807d101a18bc23c82f30d7e1b0c483869111c227341548467051a09b42898801051e154e0f4853c85e7152c029880b0aa60bcc2de860485e700ec40582f3070a0c841b380b10b7705bc3ee455390160134254853d09860b8c1c281eb1002074c3b64479863601f4406880b09b613bc26f85530b761b7c371872708f212a426182e30a8a17560f5812e88f3202c18d804d00a60bec1c0807d101a18bc3fc8799007611e440085bd070a0c844c28c0d07da31741a244798e160e041478c09147a02ec3d6431b897e014c03e880d10160c6c41e84db09d2201423c87ff0b761ba434e8ac7030a04ec0b785448b77202c25f805305f60e044e682a9051a09b42898801051e151e26187328a2716f41c2832110e911e625f805305f601f4406862f063615a4291883d09de0e043fc8799190a0eec23384790e121cbc592854f1002151c407447980a6026c25f83810ff2194434e81f101922b1c0c2814d0c910c6e25f805305f60e0440587610eb21a743718187158e06141548805027609b40b78046835f0a740f5879a80fb202c03e874481ff0ef404a8a6a80fb1ea403e88051a36014a03ec80b0e8a09243ea807d012601b440580530ff20e045f9866b0ce223fc325869101fe12a429e82e310b606bc40484bf05f62734154828d04da04bc24141af80da2cec3e3833d0b8503fe1c081d3009a118c25b816f14c226fc54f8b55035e04ec09f814d0b66358c62b8aa714a901f60e98093009a014c40587f90f3212ac26184c702de20241c08bf3153e19ac33880b9016a23fc3258a61137e358c5aa81af0635014e40580ff00a61acc01c81bf1016014c01c87ff100a19643a2405388f2202c029880d01fe14f410e807c88f3202c029880d08f2167c03685e10bc620143fe82e904861fd432c87ff0072223c1a144799016014c40682350fee03fc30387b904860eb43ff87f50136075455986b91216253c40082810a7a175207fc80b01fe0a04179cc69100103fe40580ff0b2a16f463588010a260bcc029880d048601f603e87f485e7202c029880d01fe165463585bd1002144c11a82430fee1fd412882f30ffe11e4445451380a620343dc82350ffe1fdc121825105e61fd207fc80b00a620342da85c9095608743fa816f03a603fc402806d00762f0440085130ffe0dfc04d8a9f01620d8c1b383e1062216ec11a860714621fda2ddc50319e5144e03687b908f3144c23c40ff82de118c01d8bc1110903ae493847280a7202c10e87f500a60a0401c88010ffe21f42ea4053901616ec2e284ab043a1fd40e9804d0e3e1e6402984c310fa00ec0b7880101d61ffc04d837f153e02c405c836306ce0fb41c38311101e1abc2e6862918be2ae43358693019a358c34640eb90161c7c10e85bb09561714029887d1002130c01d860d125a24f4190880f07c230341a380350c520e3c0408ad30c9e119a029c7f50a96201453186590ffe225440080bd06f220bc04280930faa0b9c202834506963194037805301fe08cc0754895900a13a43fa832111261f540498d6f1412191c40783ad070e009c1b2489385ce30142a8888f85ae10122ddc80b0b76222e4058c69180e200238fc80b10121c7c40085bd050217244058801050216f44a2829d007622164008883900a202c10e8cfb0fea19643ff471f90161c7c402887d869a31a429e80390fa51c7e405871f0e8b08743fa471f9012202c38f865918d21ffc25480aa8e3f202c634829c8c1b0c843c942cd82de13a425d85cd0c520b344a089010e8a0eb43aa87870c1918166548c6a87a70f4c2f18323177911e628184790ffa0f4c4db407d900a202c30284db0ff2298c43e87a900fa1ae435b89d30c9623c4049888304da2214255829d1652332440482770ffe2b1c0c18d43035a0734400871f110f0de4064488584da12a42e4836d19922ad43ff8d431001220e35b88f1097a271a43ec80509b62fc439f86bb00f91ea612487d480fb0dd453184e2807b00fc01e81db0f51009e013807d06890af61bb82bc90f70fb400d44258bb201346a586b10d721e044e986130c361094065487787120f3c205487385261292437c0d901a61bb242ac26f0dd9214e22684af15951ea662687a88fbf0f0c2ff405f864a017a245c1650956148c24584c10fbd0c6e6148618817f0c6c05f8354909b05941068bed0945211e171848084171644105835480b3028c05480588c7b18f44c847eb89ee1faa41ec62f149520e60a58c9713ce26fa144c3050511)) (q (ReplayFast.packedGroup 6 0x5dc414428589d220f20bbc5b90bbe220c5d6856481af01ec41087610d3a035c41482470f76014a06bc36d00f61d843288027104a12fc17d87590dc60aa4136882104e6206c54d828d0ebe1cac34e862f0fee1f5c1c2881d06da16e42e381850a8602f40b28bd50192127c0428b8480f7009c41284bf05f60db403d87590dc62a6c154828d04da035c0a2c48f008d035e013882500f61d643718a9b0ebe1cac3ab890705f60db42dc828f103a0e1440d80d7105218bc1dd842f07da188c2e585fa81af1d84328824913da1f5a03dc027104a12fc17d836d0b7201ec40d80d70a462f842b2862f09b620a44bf85df04920eb43eb81210c460fb42188ba513d9035e0138825097e16e40a287e701ae059414682850309051640d8027104a0bec1b6816f16aa1a6c395899d0c4a20a41f681338c5e30ea03dc027104a0e1440e829300f620a4317813317c101ee1c28293103a009c41284bf05f601ec2b281338a4631a406bc2e309861ea203dc31d0c12136c4bf8b23067a2af422d85c708fd009e06b85411a5e009c410807b107231a440e886d0265035e06b8145104205dc14d8459092a29a428484fd15790a6e2dc80d7004e05dc1c2881b0776051441085c706da0a8c15f84fd05350afe136881b022716d425b85750afa148c17a8aa50552163408986de854726cc25b829b08fe121c225859d027626fc5e786928537142455e85e90822188a0bbc5b9103a05dc10dcc69035d05de1c580d6828b171c0a284590f360cc43124145804e31a441c881d070a04ce40d8aed12cd01ee06b85410b7200ec634881d0f260e1c62840279052177c03d8463004e04cc40d80390f720f4c27f8c70826720a403d8027048e014c0a580d710f2150206bc2810d66086c40e407b8bbe152c2dc88211666131c69781331a2609243118a790afa0afc16c83e8804f20a43ce8381004e206c123805302960cbc3708a87051a16fc429873d12161bbc55f40279052177c231807b004e0f8c51b407b8b7206bc1e9838519dd009e2dc8a771579006600c803910360a0440e831306da20a401383370e0a23c437d8874804f025455f40199052009c11a8811048e076c15584b910261e74029824909da07240a587d70f761a4c34a88ff0d920514353873715320b3c56b81a503522234238818f003209b428785b306860d2c1768311010a1972013c8291036091c02981c90e0d006e41084b90b62204c3ce82cd09d212a4207852d0a4a01ec06b802714ba0fb400d881d06f20ff41fc829b196e0aa450286df039a23fc3cb8656804f13a425c878d0f0a1e2436387370dca11a4238858f194e054437e81770ff9006e2e6802710360dfc204801b075a0bd45bd40278b9a16c419087d500ae009c1d683cd06a617dc55e877311fe096c2d3860508cd035e41084e9059a17342d888130f3a09b4139881b01ae207419087d50e3e0d1c1d683cd06a617dc49a877311fe1e0412d8a5d08ce0fb42d3860481af09c413684e9097216c405e80d707fa0fe453787ad05fe15ac62487610d8e059c4ef81df0f05035e2e685b114ba25541cd407b881e14b441084e9059a173425c85b11026094412c860f08ce0a6c06b866b0cda19c43858737120e192c59485f711460eb403d826d04e6206c38f8343103a0c44151407b90420b3429682590536183c2d8807b08d220742c682a386f20d5214dc4b902a209dc64d873f0e7a1a743738b431586155c15182a906f2197a06bc60f0a5a208427485cd097216c440980d704da09cc40d839b103a0c843ea871f068e1f5c1d680850bee1de43bd87390dca2ca4369829b114e15aa1cdc379017a0324042834706960c441d68c3306a9035e30782590a4a14b441084e90b9a12e42d888130f3a01ec40e8379017a032c06488a7140a0bd417f82f9080a1bcc376868d0b0e0eb45d8831901de11441cd407b8a5a208427485cd097216c4409807b0dbe1ba437086e311fe1a7439b89070eb22ca423484710bee228c2c783ad042e05dc2b582f5080901ee1a682590a4a14b441084e9059a173425c88130f3a161440d89dd0faa0a343eb82a305fe0be42ab86f30dda2ec41db85f70efe1de434e8739030a11a432484a70b1a021c06b807a8b0b12e41bf8a870b0a0aa2207c821081e09442338821097213a445848b584da1bcc17f82a291632c6c453c1c9046308c402948a3841a358c40185b2881f16c42e686130f0a241c20745878d1a349430c4407875a101a1b8c371062609cc199858700b9225611d805286130c24029489397621bca447c16f0b6a085c66181dd188e1bca445c59f0b960d0c1d685fc86f718ac2e6837b0776052c5fa488581c6120a441c4ed10eb091c02948618642202a407c093197d0d6661788c285e30a3c1788359063202ec3764437870624b21c9c393086d20361f88bf887270e4c21a41b983723382405c38304b520262ec8227189a143a0afc5d902bd054e385873702a520164308ac69003055423847ff8bb2018a3fec2ff0ad51fe625382168223047412c81108fef0f0c4ba47f586420e0c1a24111817210fc1fb81108fab0e0c44947a9898a117a3ccc58d062e2c9c3d3411382de044a38bc06d0e2d1db6177883f0572309c31c471f87063012302c3151a9d106e54d86e90d7620d434e84bf0836281c0c181cd05e70224253407d85c6) (ReplayFast.packedGroup 6 0x4cc14f8820820b0e142de866b0ce23004348853d15360a344ee40df804e20ac31682fb0702152c2d888130f3a20741498c67088e0fcc12c806b097e208406f866b0ce219bc38587810d221c9c1aa82a9181e162418c8271024a2aa206fc027105612fc17d838110261e7421c80cb02421f5c11e88290ede0a7a03eca9b051a009c415862d05f60e042a585b110261e7425f82a904da144c40e8c67088e0fcc0358259104213a414f83010edd01ae25484c300f9017602e837f08ce009c41588130f3a0b64336806b065e052c029823b10520eec056406b8f3a204c013882b00ba0b6433787270ce21a44325866d120e19ac480837f065a208416780df05fa01ac25f84b7104a06fc14682a104da1ccc2e184db1052173431583bb0bed01ae21e828d037e330c0b7891f16aa183c305806a81bf20843ce8813004e20ac02e82d90cda23a4335878108ce041440e85bd06fe0c7406f827518fa0a1206fc79d1026009c4158467020a20742de805d05b219ac3c08821063a19b4474866f06fe037c175831714220a1206fc5b1042a08443a5881f03be07740b5866315ba2c1447b867901bd0c762d8809901160bac10a82111986162c0b284a70fce0fdc61642eb8b62096437984a718810b661bf85b1087203245ad80990116129c1088893042d0b3e1bf80271056204c3ce84c3098e2094600866b0872223a02ec05d08cd03fe39b88e906fe204c3ce827316ca2bec19b814b0f3221d4414405d820a207414085bd046a20a4099882101fe0172099c5c90956009c41584c3128a05bc4128c01114e1a4c0c2405d86fe009c41588130f3a02b4099805d0cda2094065854100d2223a082c37f004e20ac2d8831302560a8c1aa8a4f07da0a14013882b065a0d3414981bf06260dfc4108273170e02543eb808b013212f425485b110261e74082829b104a1c1414e869110460aa417a840b07a20bac55e42a3804e20ac095837f0b62204c3ce87150e1a19444748235105221f406488210132022c25e829a8257009c41588130f3a04ac142c2351051017613985cd0c5213a402e85f70b1a35c43bc40ad897a0dfc13988e90e6e2d940564133897a0dfc1398aa505521b84474873716ca1e6207fc4bd06fe09cc409879d075a0f1420282f505521b84474873716ca1e6459e87a6815b1e64199407b84920fa2013c027104a182403d82a3103a0b3c1c082fb17d612ac142807f103602b4410827305521b8439b80fe815b01ec151881d059e0a1403f881b0b7218245f584ab004e209429e81330d3602b41f68b7e826705bc0c281c900a6091c414862f0446259a056c07b05462074167828500fe206c013882505f60e044e9872b13da1f5c1248133105101fe2dc807f064224f401b8cfb0a260204056838e850b01ec2dc82cf0c122fac2558027104a0bec1c082a3103a204c3ce828d00762a6c29e849b0dd21b84371882114d2194439b89070eb22d6c31085df0bce20a455e84970c5e13a414282c5103617442b081cd038a222c376826d099d03fe37d80fe859f0a8c40e83870b72188c151881d070e01ec2dc86090b3e2fac3c9803b09361892151c07b004e20942dc860906f20a8c40d8beb095602f4634853d10420b3c27482d907c60b9c202840905ea0e2418e890707a6179c44582d715790f8e63480bd06f20f8c06480850f860f4c2f4876715790f4e3d087c30c460f4c1eb838900a20c1c55e43e389d231a42db80bd06f219ac336867111fe1c2c39b89070d220f8c154826d1116188c1e983ed07b60d54188834287c71f5c27488130f3a0bd417f82f907a6172c2f5888b102209b459f89d516d617f41db86ec87a71f0c3118389080a0d4c55e42d985b220821cdc121106e1fda18ec66d0dc2032415487c3010a09b45ea834a85b318bc17d84e91752259c20189c30ead0b3e03d82a30b7231a429e88210b6e02f440d8379004e209441480190bbe0f4c12486210fae14640908abd01960f8c3358bbd0e16188c1888afe854701ec1bc8027104a0c4c05e8c690a7a20841398b87012a1f5c15182cd849220a2151c3790f3a125c15f86bf020901ee03d8281103a00e440d836d004e20943ce887d1042006415f86bf05450afe139831311d21cdc4f2833302e611a404c808b078a098a151c07b05022074634807b0502207401c881b0d660db40138825037e2084082c273097216dc05e831310261e745c3809901160a6c37f87090e0a1c2c328869111e20d5406582a908d2041417f858f0ff10a6e139831306660eb41e287a70e6a1cf438586e706aa0aa41f682f50815035e2f5862080f7035c03d8027104a07244b3417782de16d447f8901125e247c22a85b281af009c41280d7104201ec0e48053048e20a431784bf05f60db409087f707861cbc39383c70ca21b8c14682a904da0514147881d070a27b440d40d780f6009c41282fb06da12e40e4805301ae148c12287d702ee091c41441778c5e13a43fb8adf0ac103fe07f896681af009c412807b01ae07240298177070a206c24b80ff1052092c3eb41778526171c3e040d780f6035c40d8385103a05dc3a4898882ef20741478027104a1b9c54d40d7804e209424b8829048e0724029407b804e209417d836d097e01ec41081770eb2035c3718c1d055220741398385103505de03d8821004e209425f82fb050a))) (q (q (ReplayFast.packedGroup 6 0xcba095c2730b6212f435f86e10f6627545438c571ad1044e00c8825017603fc01b88210a82006c40e828115da22043eb405d804e20ac00c8825017603fc01b88210a82006c40e828115da1f5c1b688130f3a22042a489f50d7e1b0c04c808b065e1a440a08369150d006e01b882101fe09cc013882b0032209405d84bd0a820db43ce80bd06262e1c04c808b012a006c3a383f900ba01f4089405d8032209405d8541004e20ac07f832d069a0e2c01b8821017a0db41398313170e022c04c85b1097a204c3ce846700ba08d435f882911d20a6a089c313017a17640ed82510a9231cc35f826311d21cdc16583328037009c41580bd003603fe013882b0032209405d85b10a820db401b88210f3a206c01c8385103a0fcc05e80ff017e032c09087d7049220a4315860c817f052c25e866b0cda19c438587370c9602fc1aa88590b1a0c645b8878308d903fe00c8825004e20ac05d829d0a820e1440e80bd00720fcc2d8836d00a603fc065866b11fe1c2c3c08549176e119c105823b042e20a44268523186103fe00c88250176150401c812112cd02ee01b8019104a02ec40d886d19dd02ee01b882101fe052c05d40ff806e21e441040bb806e20840a0815112ce025401b882106fe02ec01d80271056204c2e385c518d2207407f80c90da602c4298836715220c444c740ff806e208425780ff0cd902ee05d8cef01bf16f41fd40bb8032209401b882118d22074436881b15da21e403ec14b12cd00de03e8037004e20ac00c8825098e204c05d881d070a206c06f811302ee119c095844b030a01740d8869b13a604ca0d8c4b7137e04a409d8a7300a5061600c8825098e26cc013882b02de12dc03e836d006e16c4409879d0d861b1432586910d5a274c4df8b55125e2d6c09d81b10a4614bc539857b1906014c17a8abd038e0aa41c8885482ef05bc2d885d903b60944666850d0d7e1b0c09d86cb0c9629cc5aa8d1100a5044e013882b0032209406f84b700fa02ec40e838510360db401b85b1098e09b408985d904a2333436186c50d821a444e98787055227b417a87d70af609242918b791051044e13680df00fa02ec40e838510360db401b8019104a131c233812b08ea08d441483bb022504ae06f84b700fa02ec40e83851036009c4158019104a00dc2638463102615344fe805317a2136c59988290b9a18ac1dd85f70ee61dfc47f869d0252017206fc07d017620741c2881b0b7a009c4158019104a00dc26382e30d1220a406f846702561dfc328813393da08cc3eb412b804e20ac00c882500fa02ec40e83850d1220a42e6881b1aaa00da06fc62b0bb2037c031877281bf0eec2fd40bb804e20ac00c882500fa00dc1a68c6905260e2c41881e9105220443158ada80fb006441289450a8216f467740378032209403e89450b7a00da03ec281006f21f440e401b8e2a0a8c36385491021006603e8037003214f43598039037d0066013882b00fa12fc409879d1042006431484e900360db41408039103a2f2440d837104e60afc1d683c507661c3437087570f0a0aa417a82ff08160fb44d280bb093100de03e802710561e7401b8821003218a400d836d050200e440e881b095a0afc3a140378076009c415807d01be206c01c8c6902de20742de84370a260c8449e83ed07b20f8401b8c0d071e020427a864f10522044314884281bf33bc09583ed004e20ac06f88290c5200ec03e828106c602c4600816f15a61a4c5aa88a708cd04ae06f8829004e20ac31485cd06fe12cc29485ad10261e74584878d0f0a1e24363869d11d2241c3568b5302de24bc211843b08aa114c12b82590de61bb4622859881bf01f406f828119dd037e013882b0a5216b406f83ed046a2044082c5d904a23334499861a81bf01f4013882b18d220741bf803b08120d8c17280b10fae300404a886480fb009c415812b0bb201f440d83810c5a0bec2a588130f3a12fc06f83bb092e208408e828d0f9e16b4294895702ee0aa41378275020a1c943ab84d3184227ec09941058c5a0eec17d83810b5a14a44ab83f107ee23a44838c8f0bee137c3d687a302d204120bbc3bb0bb218b436f86e10dc61e04483872716262d4c2fb84d3026504761dd83810c5a2a6c1e386e10dc6047448387270eb22d4c2fb884509be153c1f887ad0ab1037e06f82cd0fad04ae233828508ce01f440d8027105604ac40e85bd097e0e0431682fb10261e741dd8497104205dc082816f098608ac36187290e0a017426989a90c9105de03e881b0776119c013882b025612fc1c0862d10261e740e681c5030a017405c86190db6299c3b987790dc61c0c54d89a9052214a40bb41858776173431686bf0d8a241c3958b530bee2114099c4df044104161dd85cd097e0e0431681850d2a1a6c34b89070e561d645a985f70a9e156206fc07d1036009c5ef882a80fb01f440e8027105618b405e8adb01be119a03ec3850642041403e8811004e20ac2ec834d0c5a152c2d8854904a2096c360866b0dbe1e1c21c87b716062c4c4f5410586420e142de802710560e0431682fb10261e740588365127a0fb4146803b0b9214f425588210b6202e454d8cff0dbe1b8c090812504b61c9c3eb8467108a08f43b7882880fb0e142de802710560e04409879d020a032c0648121010a1f5c200898b075a20a403e86df1802) (ReplayFast.packedGroup 6 0x1f140a389190166288435b81c1038e046c07b86a90caa063c0d341e7974614f20d0c4f711a209243f684f711a208d423381d509f2139442f87c51a961ac435b825111fe1b2432587b3006e202400f81a11685077e087875c839f22b464b88a4835302f43f241938a0a145c59a41898a0e1ee2027c04f039d05e6483876c82bb14242b9411989b613c4242811382ba014a083c50b00a5039e2ca859b0b2e12a415988aa819f02643be8b0504f61b5a022c5c3061a335c344401f803e0114066c21d00310116067801f008a026c08c4045803e05bc022853d06da059425487e70a46044c08380cf02f2281c35886b90f02274c48580cd01922d6c0f88261041a02d425380e70233019c0a840e784ea01344eb83390b1210ac30940458226033c0bc816f02d6281c35c89d30dce242c0228857112e25f41be80e6808b05e450386b711e21ae448589d3019e007c0b5802f097604241be8b05019a032413c826116b607c409080b50dae195c253844f0ca609fc237863f09ca0112089c0cf003e05e40b783a90232044c5034119995a026c25d810882271ae44e9816f003e033c1d484ab097a225c4be80df11490426033889a820f033c00f811902f205bc450809b140e041c1d484bd1189041e35c890b0dce274c0678119114221ac0b7816b06fa2054073cb5b03e20334064865f0c9226a413a84290541033e0b7801f095204642558165043a006405580cf097a23140f582e3093d033e00f816f095212ac5f2801f02de12a40bc84ab02ca0a4c251849f0a460b8c2e4836d01ce041c25e80cf02260d62067c3f3017a16c43158c3108821e3412c80ce820f12f442b40e7897a2292067c65103bd020e0f5806a803f007c03dc4bd118101ce2e681db04a215246588226807b173427b85fc80530ba42b3401f8282082403d816f05c604640bd81790956059c0b58165005e041c00f802900a6245410f402988ce235c2e684ab033600f40148083113a08bc41381d303e6238c3bc896500e5020e17183cd0646020c1438483004a0d22041c3cd0bde0ad407482b3052608cc25180490a7615bc20583d50066201a014c5ef05c608bc41381d303e61adc35481a503121ccc423802901d215f41858289056608b414980e7094614ec028407384661fba01ec46711ae17341c884630b62218c25584db0df2139c27d86a30c72115c117882703a607cc35886b70ec61aa40c985ef056a0b8c399884717a200a407482b3115608cc398803f0fdd007e08c88d70412173403d839102de0b8c431817b02f212ac0b3802f03b6094403987730efe23fc36486bb0d56152427180b1104e24540298227019e01e401e81a909b61be439988470c8209b4521801f03ce0cac042808280e7046446b8107041201ec0b784ab02ca01cc47f85490b9a082a039c11911ae041c10485cd00f60ad40b782e302f605e42558165005e19ac35286b109c6209c48a80530416152435f86c10d961e1c039803d0352136c4c9884714860cac5e883cd032901ce08c88d7041217340ed825102de0b8c255891500a6089c4d1818f0a9601ec1c885b102f605e40b3816b005e01cc01e81a880e70db42e688630956136c37c84fb108e19f43758a430c3601cc08480dd0c8220cc321403d84a2218c01e821484170ad417180b1017a22ac260832707c212841b2838317a2136c2b785710bf9041e2a5811911ae082403d839102de0b8c431817b02f212ac0b5802f04162454029822f08ce041c10ac2410fdd041e12881db0c5617342d883c3042a1be427384fb0dd6184c3c6878b0d8e1b340918549044e041c321421584a217fc3b9877f0d921aac01e81a88417218c41381d30e5a1fbc0f983911102238c3bc86b10d9223fc0e9862b0b9a09444bc88e10a920efc268420980f60b0415a816f05c612ac46a8141061a141c5ed8bd082d32b6c233407b895605bc0b2816902de05e408c88d70416227403d83bb0c56173417185b109560dbc2fd88ab0ee61304245878100c6184c2338209045e1ad4413407b841612ac0b788d500da12fc467830d10b601ea105c16f041612fc10a422b89e22e5210ac4ab119e2b9410a8567060a15f210ac2e3056e2f42105c4ab02de05940b4c4bf119e05865728733071e18dc26584c10526128a0acc16114a5054625f889a82670564029411982de12ac262816502660b8c2508537093e118c0bc815102d214f40f5821d06da1acc00c87d306620d7c0e2801d0ba6138c35886b913a6074c0268b150d9223fc0bc816f02ce05ac0178d6b167e077c10680b5044e033c08c805100c2195c33b80dd055a0e5c343876283bf032463c809705e5077625f87ec838b17ac428416982de12ac262816505c6128428c849f021a06142ef885b02d206c600980090022099a0c2c4bf11a105a626282e30bd2127c29e816906ba21420b4c4c503d61f4a0a8c16f02ca04cc0868141897e233a099c4bd02de059446084c5193a16fc43f82928257131422c849f05c622fa089cd570126324a05fc8c30c122bdc1c0886d115a0fcc25e88670f9a087400c80bd105e02fc3a88097011231e440b40ff839233a205dc3f5020610d203ec019104d01761df8b50806f076c12889a2803711540b4884080331e74013882b0032209401b8821017615041b680ff003620741408aed00ba02e4089812b00fa)) (q (ReplayFast.packedGroup 6 0x195a067c04d019e1fcc3ca87db01da026c1be82510d621ae43bb88ff0d92274c48580b5017227543d981f1160a176c32483b904f5033e02682490372273c35888ff138a273c35886c911fe2a6447187790d72242c4e9804d01360df459f81f104c2190c09588d90c0600dc0c780ce82572c141dd86f900190436315832881c7152c08480670242087400c81d3144d035e2de83851289028644a801c80cf0434033821d0032035c263806f01be038c0b980030a960424108809b0896165c4a2836d046206e423388490886028418986bf199a22ba086c067043a006406b84c700de041c05589770276074c5d081f28203094423340d781ae0a042de8067043a00642a5810d0212026c026810103a60dfc2a0803b02de2a7c0588367062221d42af86af03721fa2080c21d0032152c086810081af000c033821d0032152c0868109009a026c448813306260dcc14981d318d202f454f829d095203240b28651093e21d422580d70b9a164a086c12b10da09bc033821d003204ac0dc88490126244a080c6590211019e0808067021a087400c8147009a000c0e9816f137e1a4c34a88ff11be1cdc0a281cf115e08d41024145843a00640e9803b19f60a5404d81f6820331a4033c21d00320434001854b025604242a082810266087400c812b021a0a4c448854b0256042410e8019021a051c4de86b111fe12a414e80670626035c11a84671ace112c24f81650f65035e06b88c280cf040410e8019021a152c0958109053a037c03383ef114904ce46280d7115d04ae01c8540821b131c0378101843a03ae5d1801881c7131c0368507167606242be82e907ba35245e8406f895202ac1d4406789ee09cc04d815500ce11cc2c8858d0b56304a033c15509ee1c2438286bb11e2343c609405b828e325200acbe30e8d0046099823a8013024c64c4003804e01340338003098e005425b80090a12320c2be852305ae11fc243844b0276074c4978af503e500260338003098e07bc080853900b616742f48b4701d6002400880e3020e11fa02dc1010a72019c00184c703de16e402d826b0012004400985a501c611fc2418245020d016e29f853900ce000c00a84c70b72104c086857d061601bc3118411174606e4118884908ce2aac271813b0476016a086c067000600545d181068203019c00184c703de16e42ba84fd020e1884075c59d0bd22d1c0048011048a221200ac609145216e42df8459021a06bc198861f002a2d1c0ba406780ce0a4c2b685be81af0de418980ea80cf34cc32c80668007000c013c21d004d000e00188c30c8a21d40a3814503a6295c4df40038b7230dc00180d700ce066450181af02de074c656804d007631a41bf88a5153e02c41b1836702560e1a06bc6090a82349c13740038b72000c1c28100800716e461b80670332280c0d7803b035632b41b68ba30b8e08240d7816f03a601342dc854b161e15f4028830501ae000c20a859f19762a7a0d7c459053a320a0d5c0670b7230dc2e3819914060c246418ba308b10666566838908220c6c45241458b7218246568d270203086c45240d7837204045f380d70212048442481ae8203229468d8bdc81af2f9c1bb8109075e06bc049884880b706640d540538c5e016c134882510e218bc31588d300b609a441281d3009a04241dd8c6b06360df404d88a901ae00ec0b78581153e04ec0a380b10202014c2e3831b11520d9c095c3111425014e029885f0902112c16140d78c5e18ac469805b04d22094084831b1152026c1be81d3077614f40df828d06ba071423387bf144e25b426d842d0dc235842a3405b8c5e18ac4698c6b01ae016c1498239193e21742e387c104fe118c0a282e302560cf419f833b0b0604dc4cc427f915202f41bb885f117e20bc0de8093003a08cc3f641bd829e20bc271809701121ac435c88ff13a631e4176405b8c5e035c31588d3043a2fac42e88a9017a074c2558c9f06ee217c11c8293098622fc53a8751105e059404280970112024c0de87ed00b60c4402584a718f2307c33640d78c5e18ac63588d310be0e1410e8beb10ba12ac03f8381051a00ec24d84c301ae22fc53a846709c61ae435b89d30dce192c50e82a7054a32e421682770c92032a03fc38500fd09e645685cd115d09be63488a4813309fc04c864c84cf18bc547425b82420f0c4b78ba5128d092e0908937174a2f2a123c28d0dbe27320a1c0a90146050a0b9cc69115902b6139837f0d2a1a6c4748737015a2d944e9817316522dac1e2808b0f45064e63488ae80a7064c029419b8336147a122c19b074900160cd8004847f1bc4029423d8336348a11dc45d00a508de0cd85ce845b28040294215959e014a108c54d00a501260cd8048841b066c28e420b8496014a0b1c19b02c5065e0cd8196835706ac02942098a22014a0ddc23700a506e61228052836f08fc029416d920206dc0e0816d037206ea0a4c16f137e04a45aa88590292330c0e381c111ee0d4430c41e798f2129c17582108117022c51c40f78d6223fc3ee40b3919e03dc05988d081ef027c1e48a33115216f41bf833501420c4433689ed01920a04058853d00760d9a059c093048e014c05987090d763312059c24700a602cc0908d188167233c123805300da024c0f3828111521c044a7826f075a181c26d837503aa0ed41bf809310be) (ReplayFast.packedGroup 6 0x4743ee86bf120e309c0a28c290015051627783bf18dd047646b8c6b13e620ac0b2849f05c6053c46240e381ee228403588d7070a064a035c0f7114200440a288d718d627cc41585c901c6236408e80c5118a01ac01d832106ce26146068345022e0e7420640e381c6235a0a2c8d70006234c4f9882b0c5e236412480270267105c43a411d91ae000c46989f31056014c03b401181ee228408e801102de27cc41588d7007231ac634803b115e0c841b38c0d01621fd43ee82e70d7e34b4013401193e620ac46b80390006234c435853d118a13a40a789110c8e29f435c86b7075a07344e9864b11e232e464d826d04ee00446028649110e22ba08ec8d711b2038e124887501c6009a080c1b9004d03de07b8027023a040412488d8823b27cc4158cf50d6e23c432586b9121603dc013809b065a047458588c4823b235c00188d313e620ac1d4816f0d3e06e207bc9f31056026c19688d70006234c07b88c5023a0f240808cf50d721adc47183a91216192c3bc816f06fe2d5452f855b0019047646b88d901c621d2080c8d7000627cc4158053065103de4f9882b013603dc35c86b711e2242c4f98b0d105503de4f98a09105503b6173802681c7000c46989f3082e20aa06bc3c9013e1e9203fc8df02f101ae00188af052631a40354027804e1fba037c08b0291012e29486290b9a01340e9816f180216ec5da8c4b0d261d543b986c108a6096421d8be100ba1e1c6468616804f087401380d70fc6000c3f6807f0fd212ec03787db0f2a00643b280e300961d440d480b902660a3420d404b81da236c41a838102ce190436e804b0ce22d6c20d84a7052202f421c404b81da20d446d81670c821b741c082fb009a12ec325869111e228944e682a909ba07341488271094e1cc402540ed87020bec25d86b90d6e274c373864b16b60aa465c8a2504ee07342f140e380061fb43f484bb01c600e43f884e912221adc32588f1197228944e381cd02020d4c1e687c30fc1035e03f87e9043a196400c407f804e01bc29e807f0fc60ea410e801901da0a3400187ed0662035c0e287f1023a0072076c1bf00ff130c17185b903d6160c0978543093e011c14c81371165009e037802700de03dc00e85b900fe212401d8851130a167c2ef87e30f2604743f8407f80061fb4424803b01da0e1c03f87e3023a072443a87f0823b000c0298c8481db074c0b7884916aa00ec34a807f11be03b207bc0030fda12d411888a714b101be00187ed0fe6087400c804d03a601bc294816f109200ec099811d050203dc04d837f153e02c41b183ed020a1f645d1823081ef0a042de80030fda1f8c19080f7181a0d1400e839915a618a43f841338fd233ec32c87e2823b000c3f6806f0fe618b456987d9109231a401d821d00321e5407b87e311f6051c11840f78b7a0e141908513125a24f401a8c0d068a17b41ce8356819f04fc2d9406f843a006406787e30fe6000c3f687db0f2a19643f484c300d60a3406b87f10b9a047403740d7898601bc2958874819f1fcc10e80190006077406787e90eca035c3f880e38fd2000c3f68235003a21d40e48c7f139d035e0e980030fda1f6c3ca85cd0c5213a406b803901c61afc34a8ac7030607340b380f7075a04044e3873f0d7620d412741018fb609b413b871f069619243f2808506f220ba07bc4e90c52173466d85f704ee1dfc35d824e81c7237c39b890703ee271c1a785f681af074c31485cd157213a417d838108f20a7c336875707620efc5ad86ce819f12a400184c3010502fe3a08c2080ab01542bb40b7829613dc4e840a1810e02da033c3051a69004604280930f960d2a001c0670006087400c804d019e004443680a10fa221ac45788c506ee02f448884bd0d621ae43a881bd11fe274c0b58ca316b631e436840a1814206e42a58067043a0064067801110da074c0268147017e17343158d5b03e6215c45286b50d62238c05e83f3077e0ec447f87810ef216ec11b8bee817f02840678249002202fc0334011819e035c14984c7043a00640e9800301c631ac45780bd18d20b8c2c1849f002205940a380f703e5038e0508233019e035c071821d0032131c14980030142092413c8067115a18ac08084b702de0e040e9804d08ce08140bb825110861b0c136868b083e1a44154410189520b8c2a981010f3d038e06780d70526028412484c7043a0064026806707e6038c0b984a905c6154c2c1849f08be04bc23381370a461764128815f0f1a186a071c0cf01ae0a4c033862b15b6007463485528143033c03380030142035c14980e30fe621243f288310a7a1fc40f4862b02d1038e06780a101ae087400c80670006038c09988af17e6016c3368875120e27a40b940e38142033c06b8293098e087400c806705c6160c02d8010814302840714133817a355c35e85ba8143033c436821d0032019c0018133118a229404982bd06ee016c0cf80a1118504ce10e80191a36019a095c093017a20ba071c0cf10da087400c80670006074c3f987950fd21d943f281a906ee2124149829d095212f43a8816502ce128c24f85230896038c3f88875046a119c128842481c70fcc02685cd02ae1e1461840cf8006038c09587f3019e152c033821d0032042411a810d0fe104ae11980cf88ce000c033821d0032152c08480e303a6033a06ec0dd0cee)))) (q (q (q (ReplayFast.packedGroup 6 0x217a010c0f901fa00fc287400784da01540198007015200840118287118201ec01e80490af6102c038853b099601441ea8566807b230401488d5075a0f342b384cb0aea136c575814b033611c4005873b0079012617a802911aa06543fa836d11560a4c12080bd0f36009c00582a90dbe1ba437088ff0ca2241c2a480cb0192119c07a803d037500ce02a802911aa0a2c0198d09067e0d044c98ae5013210142b7807307c204aa019c055051600a446a803301ca290a019c23f05c61204107803301320f3412087f5009201cc29d856f081601c41ea805081cb0b8c23e80e480ab0c145b940258282009425584b705c6226422c852702a20a4c534856715ca083c02a852082a30adc2224149805a00bc3ee4145858e0b24238412d870e002a086c0931989037624480dd044d041e0a58451031a0784594812d02f60692012c07b004a12ac0838003096e1f3c14980df019a0094083800302a2002c0868025020e000c0a884bf000602cc468413583de087a083c01f0016051403e8135004e08cc0dc810708cd04d60a2807d004a007c44e81410f92218c25b800b095604d43fd84670d621adc4718235046223fc325877911aa051c3ee875b13d21734085825712ca136c27384fb029205f40e385750dda132c1c88566829312ac0334145896e0b8c012889d0282002c2558243048208bc46a802708ce17341e481430efe27a42fe80671ac9050e00f86c70f6503de5298a4301ed04d63d987710ff5041e3d98771139d03de54087208167000c12480270e8a02ca043c80f00f9020e1e1862b07e60ddc05e824b0882246c048808704b21c8c39788ff0ca2079a012c025096e0504254807b0956020a074c1470455009601280f6808b2204013402580f612ac00184b7004a1ccc143884705c6056c521805f1a120114072c0e9079a0d143fa857d07be0a4c18585750a76014407283ab0b2a04ba074c733028a0e3a022c00b00f601143158003096e12ac012884702b63424399828700be294c52182e301d208bc233801f020e068c07341078b520e9c09783a112c60a4c1af834481d3000c423873305060e3c0b084cb00ab015466540c5826a1362039c003052622ac251816500e5009603d84b7008a0094073801f020e01cc03e8147141a1ac447f80bd0fb901ce0058379017a08bc23387b3033e01cc36289d301960904077802680c708bc233402580f6000c5728323020e136c25b82e3001601142e684ab02920a4c01285a9074617bc1d08467018a03a4095862b0482018c01387730fbd03a608385cd00fa051c074862b02570e0c20440e983aa2e4c09540c588ce136c2f9800b027611f41a4871f010a050c0ab402580f612dc1718045001612ac0e885a102d203a42418131004a2dd45214025864601f40b1802506920eb406283cc81d3074403d800b050e294c074807d0b62119c00f82510c4e1dc410941698276051c241807d050e294a0a4c2e3025e05220abc62b0e9e01f20a4c2e308be15bc29d8523093e000c572800b064605d42d881370b520e8c2f783a108ce057c3c6841d0c56102a03dcc9d000601ea022c045096e061402284ab05c605244238503097e233c25481eb0ee905261718045095612fc46784a90ba901162558003096e23542838045028b132c2ba414382b608040a1412b924a19d2093c085012603b43fa406b844a089c0c880d900d503de001821e813317a40eb4029800600a41e7830d04860264460892100f9038e29d8574813302640148249004e0f3c1218003061a230403e88ab01770de40954099800600a41e7830d056a0e0c2a84029800600a425b807b005212ac001830d0a2a216c15587c6805309240138029013213fc2f087b900060dfc44e409986ea00a427f85e1048601f40ea87b90006227404f860710ea0eb405d8099118102ee0ea809f009a000c3e48863099a051c0fc86b10d721adc341890b0c962e042ee8339066a09b42c685c3167205b442a409982aa02ea014c0030ace000c174830d1182090c03e823508ce075443a81550492009c16287c910c600a4005809303f21ac435c86b70d92274c48588f1023a038c44e837f0132177440486d504a6095459b865681c708d42338249004e090c1748875058a038c1b6800e81c701f404981d501c6047c51040e380060c34460807d02aa075404981f90d6e23c408e86b90dce1ac43c0870b0d920134014800b0bb21f2443185f30a96038c1298255060603dc4558383024d047622784e508d503de2ec80e304a6196c3218a6f05e21e443a985330c661842071c225044e062c4374029800600a4071838912b5038e07180f70815038e0148003079e256a014c0e3000600a4182897f079e159a014c0030bbe1ee407188770052000c2058405070e0e3207bc6250ade25fa071c5390c4a14e427f857909fe0f6c4bf40c7981620a2062c62b0d69029e0538026817709cc0fc89730d721634485833680d70abc3504011932a22b2005c00b11ae000c549400b91ae03dc450801100d60db41c288af0526038c00588d9017a27cc4158249004e048404980c6801702f446b800311a627cc415886b0fa2014c05d81d9001502ee05e82fb03a61ac435c88e311fe274c39587790fba277c21c8c27187205140da80bb0dd9002e46b800300a627cc41580c511a6074c43587d103e6) (ReplayFast.packedGroup 6 0x6f40318269039205bc0c08171843a2352031c1bd0042004c006800311aa325c39a873f0d3a05c40d3806282e323fc258814b0a9600f401185b502de2ce465988030352119c09e88f703b61c440b841bd84860086009800d00fa12c401081cd03aa06f40e741d591aa0f0c10c41cd896207345d981cf8006234402987ea839b235427b899f03aa0112010c07d0026003410181a5004206f6595873f0d760432010c07d09621134011803d021a048404986b10d721adc34188f116e22b9c26d84f9046a181c23383ad027a00820d9c05311c1069e1e185f081e7069c0798228832705f423085a8831f06240f040a5834a0156467841700f9004e009820300aa02940cc405580260154052cc6b0f5d015605280130486087c0098243003208d400681a508ce352c35c89d30126080c0ca80330322027c28d808b031223e402882e9060e01540de8890814b21d4009409f82ee0822045c17d02f2063c0ca40138026029404588d5013e00343e4886300ae064c22685b51766325c0b784b10e6a1cfc47f869d042e200c2c58bb1173a1e3c3184193801622ac0be800d029601ec14980b703061eec0b281c9119e0614252859d032902de34a869b016e274c0a9409f813e035e0db807c80af02c405e80571155002e1c180d706a60f342b38179031e002a0a9c0bd037a0de41f3409f826a022e63580a5013e087403e800d0026000c05584c90176022c456409f814a027c00940d7825a102204fc21d00fa024c0068c6b015612ac0a781fb0d6e23c404f84f7082e035a04fc00d18d602ac10e807d013e000c26480bb011622a206bc023029e23bc0e6846b0c620edc1e5844f0daa1e3a052c013001a029446a889d01ae064c27b815300c5064e052889d036e035a0a9c5d3113a0f242fe87790e061ce444e80e986fe2e0a06bc00d0cb201f2052c21d00fa157c052807d0026035c20b810881af000c00680d710e1029603e8013014a157a06bc14f097613a406b40c582da0662052c07d00060034438809f92221ac447f81490d6e23c40a7804d097613a4528825d09ba0b2c11883b708ce2cfc3d68a7c8027068c03e8013043d02660e48a7c802702640808003057600340e980ed0072102409683ed18d602ac255800302aa013400988d1115a13b40e480bd158e0de434981530d29004e0768039081200cc096819118d602ac255840509ee073c4cf826d06960d0c14980a50b46167c02f80c500260c1c0288189032902660d18101001a01f40e9809f11aa227427b800d00f6026204fc07d0006074c080800d02aa245c35b864b17b221c204cc273039d01fe0be8179036500364608003117e08ac461823b001a0f0c11b82250e262082006c8c100f60894006822b11861734410823b10ae1ef400188bf0c52291403f88970cda1b8401c80931a561ac447181bd0ef2229453382ef184e20fc2de832119f60eb436a8a41051a22d46a1400d918202640068896813331ac00180ab044a208411d8d2b0d72274c04984c9037a2294045c1f7025a126c0c9400d844a208411d822b11861fec47187790d6e192c35c890b13a6027c1e480e9000622fc42b807b06fe06d404c808b166e00342538a4881d3000c45f8c6b044a20840e9823b0456230c42b87bd00fe1d5c1208627149a072407488e30b961de40ca870f0a46225c2b184ab0155090611588c3000622fc1128821047634ac4718779184e20fc42b82ef0daa1d3434c87bd00fe1d5c35f8c6b009a01ec11f889701561324118883b13aa2cfc29a87ad0922190a11fc3c906fe28ba11dc1011182089441086270d6e192c0a3800317b222fa11bc22b1186014c4604233882e0692115c2251042069443a88c10006105c45f4225843a230210dc6ed0f4602d463c421385f62012108c17d030a07a40fc41dd85ee0772105c24d0e22310c2bf4209825a0662102c8cf09722302062c17d031e05e406284a48403117c00582928143194436380a105d907e60c28194801704b40bb800a83ef04b40bb843683e7119c04a89f483d723a4483800c8283000c46a88ab0b9a05020f4c17d0b3a05ec0bc81b108bd079e0bd81790acd07860be819483b3118453841d783b2075a091c1c70245077627c83c1008609c433241d9834a21d402d802883af090c03e405786420e0c096805683a30b7c2ba41cf829e09920e6c14f14a107161e6896a837b0de451d41bb875a02da0cdc7bb13861a5208bc367022e066a070c09b11d203842eb41b980a60ca20dac37f16da276a0d9c315031e002c252812d052506be635812d0c3906ae064845e804f082c01340a5814a009a0d4c233004d069612480268347090401341a187ca009a0cdc6090819002e30f800a8333188c00541958c42002a0c9c625001506461eb800a831f1464005418d8822002a0c4c5370015061622c800a82fb1314005417b8bd2002a0bcc5e7001505de2e0800a82db17ac005406f86fe01ba0b4c5b11015058e2d8886082bf16c40af4129896e04a207fc4b501fd04162d6810482af16d4286414186e630aa095c1d508c903e627681a0803716b400d405d8c5e017207ac5b5125d039612c843e81930a5c0f5409986fe26a2039c00315c9014e001805280b301643b4407185c621ca02ac039080901260d984d4807f0f2c169403d8f92000c3e240338712002a011c8630006)) (q (ReplayFast.packedGroup 6 0x28c54f816500fe01c401280f6802f00040058293115605f4171801f000208bc0db817d05c607f400b808b0082167c1918195031e0e3c0cb8483093a04e2020c00105c6064c0bd81e7071e1da42424017800216dc1bc8057045e119c0be82e301160104188859f00be06640c7801707da06441aa80510e2a01840504041800216a40bd81e7071e016424240258312065a00fca4302b204bc19285a908f6079c1a98348800f00040d1802505c60cb42e681b7045e119c020801f18c222ac1c180431a12081c0ff800702be18a43b0877f0f1a100c5dc84070831010e1c187f5038a0eb40218629177205a43b9404380020b8c467804305be056c107404180021f24012808301ce000431583c3024209442d885cd0f920b8c1c0843307e201043ff82df119e01162788ba880830f0c090866b0cfe1a4c39187730081001e0008d0902b60b8c46782df041e120c19180068087233c00082df02c201cc071817480832eec37b8859011e17fc27387a2807f000417182df02a20842000c04100fa010c044800080271bb410d81671ac5003e3cf87ff0702091a006c6f302d61d6a000c00f000200fc0068c59113d0036000803f113a04240098629043a006403b800c8087003c0804041801e06da01fc00d001e196406b4001801e000406b401f84a2076c1bc80bd033e277c35f86c50d96274c11380ef019500060078101001a01ec000801f0126053c0fd86b70c96061c0c181ad11c61de447886b90d061ac436488ff007a008c02680130b9a003c0e9891302ce01042338251167e010c027811f00ca00fc07e806b0bea2c1a00fc00d0002007c0094001801e2224066800f1112000c02280010201011643a88d08003024c03d800d009a004c50481d30d621adc35d88ff0d9223c40a4804108ce20b40004041801e08c2000c00d029e137400985d9009a003c12885490f6600dc4ea80b502ce000403584eb04fa0b2c0a2804105a9010e3c088ff0bb2013419682510f66058c20e8ca300860594149852301ce17e2021c6c90f021d8c23b82270c2a035406c866680430e7c08b8360801f003c00980430c52003425d80210fd60332021c021043a003c006807d0086105c04c8044808708cc00740218026003c006854b040a008431481c90335008646a824311aa0694007854b00a9007e3148076801f003c1348020801f000c021807b004600f4031800f1156003427b80130b9a052c03783790b5e02dc05e805b0f762ce400f858d089e0704678406f879609c469b85fc80b734ec636873f0ca2054a00fc7150e1a19440a989d0801f008400f800300b62274037807b001a052c02180630046004c2e684f707060c84260800f075a0f341a981bb0bfa159c35f877f0ef21aac39c8ad708e209b413b83471a120794302860308cd003e1c1800f0aa101be02188390019018e0d1802080b7003400f8043065a0dfc02d8273007a008c00184f7029601ec23880ad0f76216439a873f0e7a2ce40e0870b0ca21b9c1548a8705ea018c1a68747071a21ea031c2910cbe1b6462281b480b700f401184f7095e276439a873f11fe194434e806e803f00841348043003e016c1e1800d002617340a5862b12f61de439c877f0ca21dec3b9812109ee00f42d8807b142e0474238838111d6077413b80cb127e01d418f405b87860034009862b12f61de439c870309ee03a200fc013008618ac00684f7000600f4011802100b6021c4d5889d014e00340a5801309ee1dcc3bc870b0e72007c0f1807b171a11c4225858d04da01e404888ab18c2039c1598605069217bc03140918b62322a03cc89d06da0ddc546401f8ee618ac3bf81110d3a1e0436488ff0b62173423381db04a2124c3d9854905a201e400f8b3901b9021e006814b002618ac2e684f7192e24144e087350e7e1ce4298852f038e04443bc86430bee17441df869880b7004c006837b008704ac010c0130042173400684f700fa010c0aa803d0046021c35886b711c623fc32586a911e21de456b85fd076e0f2c03d8b2916e220043dd878303821bb408d825903be02e406886608043010c006807d0026031c01080910006042407c810d0d6e23c467384a900b602ac15589c9017609b46a188a8812302440634021818e01f419680210123075c4674043801a01f40aa80230026010c27b86270d621adc47f864b11e201ec59c89c704ee180c0224043834a031a010c00310e1004e01081b700fa010c00980899a360032021c1010043008402180130c5e00340e484bb09da052c10940638342159a021c06302e2090c031402180c609a4006816d09ee00f4011814b004205f400981850112119c2e9807b03020f0c09085fd142e1dcc3bf87790d921a1435587390dee2b5c0838ae70f56163404880f311ee062c30c80d3044e03ec08780430cd2098a0c0c1a300c505b6031812b818e075c13440c791aa000c468408982da0652031c07d00c6016c0094063801a01f40aa802102fa004c0d28063018e119c0b681950a46022427684bb03922b1c17d86971a2d031e0068013004201f40d2806301120264029812a813312ec0e48d4b0d6e192c0634089801a01ec0e7406382fa2354031846702da07e404c88ce80c71f2427b8d4b11c61de447085d30bfa109c21583bf07621adc47886b913a6251c69d8aef0112098a010c00d0042) (ReplayFast.packedGroup 6 0x18b4008889f0446000410f8019013621d40e988670f9a0e044ca862d009a2b4c0b788fb153e053409f80b9016a18d431d867b01b623b451386b111c604942248662802300041c0821f003212cc17d862d0a5201342e6803f0022004c12f83bb015e255c26f8017005a00bc0e98a9e802f00041c08529191a03843ab85588027000401f80110b9a0e04259862d10961ec402581d3157202d400d866b0d261ac40f889bf106a033a008c0010b9a0e0425982fb0c5a14a404d884b0f62012c0e98ab90172004c22984df017e03d2006c009043e0064084837d0136021404480c707760044000821f0032021406385cd0006026c42f87c5009a074c0b78581153e053409f80b50c6a16cc3798531156e0032008c1f1174a0092004c21f0032005c0008009043e000c01d8021047218b400c8995109e1ed41c0802911be241c01581a500210026000821f000600ec01082390c5a006401382fb0702002443a8010804f000410f8003007600840138238803700040b7852903a6240400d845301e900fe00085cd00ba13bc3bd86e51841006e000862d18be013400d8c8d029a296a013c001004e00440008381132a1ed442784b305f6087c00c85cd0c5a14a40e98b9909be13bc0b782b11572012c12c801311da288435881250442317a009c0b50c5a013404b80c3003619ac34987230726004a00dc0010c5a14a44808781003620343d140218b7a0c841c28021181a0d1201ac0010b9a074c66682510d7e237c36588ed0572138c01b8227013a023438e813f0092034c06c810516ba0a3c1ff4033800218a42948d2b0066108435840338002173469586b111c623fc3c087791612077c41f8c2705de18f2018c1c9028e084a004c0090e4a1fda014c001096618b437087250eae1e1400085ad0a52203417d8c21006215a40e184f309c2072c3b586ed0442040c607402585fa0c3a00fc67317e5005e0e98b58801713c45cc40078002031c0e9816f028e072425a817f0e321a52002c0ff0003001c000801700da12a402c8065043a172403b887500c600641b6803f00d60a341ad81b1001601d4060801f01260ef40fa86b912160ce41368047000a04c411a81ec803f069400bc001043a001c000801700b201ac02d828d01be007c01280c715362ab44f6402580020164003805b002a037a00fc0170002000c003889f1136014c1e18121078d005e00b821d0001005e000800700ee000400c800700d60a34080800b002a14ac063401583720062005c0010006001c295889a8003002c12180150002002c00f8017004900560d2800b8002007c10f88d5002e233c003889d00ca017c04a803306fe00541f582e105ba01e4005813b010607242468cde802b001c44e837f0002007c00a80950792005c46780650052102c0f382db05ae01e400581eb02761554041401587da04b44558015146500ce000801f02fa05ec01981988053007c0be8198803f007c1218001003e00a4045402580aa21d200fc21f000e227446a8065004a007c01a8629008a020c03f805f00160f241368042808b2354314846704a2076c2788045130e0e54249401f804a087c1c8801f036e011625f88d50c52119c12881db0b9a218c3e484f1039204544fb849316361dcc17c82ff01ca14943c08a82803f0ad4003889d06fe009423388d50b9a218c0008065119e018402284db00be0f2404a8141091a07cc2fe84c107c20c9c35f866d0dc202c43bf836b13b6050c146801e80bf068c10f4043897e02541bf83390dfe1c2438284490ca21a440da897d166e21a201ac001000e0194467806100e6019c0224025845e087a00fc37f003e0a9c0348602802f018400b401f84ea0a9200bc01700ca061403781e8802f05f40328185040100060008243002e001c03e800103ae233c44e87c90aba051c2f288fa802f21d4000c007113a23541dd821f002e06dc00088cf0c5e12fc17d8818800305f40004017843e001c44e88d5077618ac0d18a670efe19444f6400f86ce020401a4007801e01b400384a900b201942e480c9025e160c24f804303b1003e00384a900b2019400785c9019204bc22f8583093e005c012804309ae04dc020817b0325003e003805909520194007805f003e135c0d5401f80b212a40018065041a08f400f8d43008e0a4c097405f80be001a007c00700b212a405580890462003a044c0530c5a031a007c4670bb2087400c805f00b212a405580650112031c128800e8113136c02c84a9015602241188466811312a402c806503661ffc3b9405f80b212a403285d500bd0006000817b03f1001e00388d5011207bc0eb808b814a21d2044ca19000f218c2f98006800306140398000800f04d40668006810f05e4020400183a20002042c0b30001019e033800080e701cc00040838226000203fca47000101ee10a800080f3046400040778752000203ac717000101c643e800080db01b4000406f82ba0002035c1bf00010196171800080c7216c000406185be000202fc5450001016e3e9800080b3130c0004047808e000202bc929000101461168000809f193c000404597a20002021c949000101061c78000807f1a3c00040258906000200fc2830001005e240800080171214000400791aa000403e81a3000e05f401f88cf036e08bc23381db008a015c00588ab06f216dc00b80850152))) (q (q (ReplayFast.packedGroup 4 0x2e2cf809e800f0004003800b0012087c00c8003047204cc0b940078016087c003800d001200645f984170cda21d446f87fb113d003610f801902120214063400b8002003410f80190012014c0018239001608c400e801f1459003610f80190012001c049800d00a6096a006c0150211002e00084f1096600c2004c101000203ac10f40078002087c0028c6b00760e144c283210a260634007808700ad0016004821f0032002c00380050466087c00c8ac9028e1a5446f800102e6281c04d8127113d001600580050011002e000821f000e04040058875001a227c37a80df02e500360048629043e00640058101000e08fc42580328017000410f80070072040443a80090a52006401d800b02e616f44c283210a260f841f6800f00820414027801c8017000404980390a5218a40058071109e00ca005c5cd009a16f44c2832107da30343088cab08010026000821f00322e8c00380090002087c00c80030212026c1bf8875018e013401d82390b7a0a040e9816f153e02c41b383110d5e0402004c001043e00640038875018e000c25b885f0f8a00ec01c82390b7a2614190851307c2003c6068345008203b402780350039001e004800d043e006420b8001043e006431682fb0966002c0d280068017000429485cd00150026006800910ea) (ReplayFast.packedGroup 3 0x8741c080f100210026000800702420e042da803d00460f0c0018009001e08bc23381db13aa272c38d86930d2a1a6c09e868113a6048c5dd820a8023000463488ab064200140bb8863000600ec3fb839b0e5e02c434e836b02520634041805100f6159a007c0010d861b1432589d30252032a006c24302e2000a002c009000a08bc0014009836e000a003c1a300050016000816f08ce333412886bf0d86055c365864b006e06745aa40038002087c00c8009000e00140018239096631a4000804d109e1ed4695816f0d621adc47f864b14c216ec65989bf16aa358c0858c290e221802003c001043e001c002803b035e)) (q (ReplayFast.packedGroup 1 0x31a445581f7025a05dc28080c5012a0dfc23381db153e02c4005836a8013000c0068003001e140400382670011003e000800905f618bc2a580070006) (ReplayFast.packedGroup 0 0x3043a00040038005001216d4001803b02de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2442308 : (runProg 6 (evenMask 217) (s2442308,get4 s2442308 0) p2442308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h32 h36 h58 h60 h92 h94 h96 h100 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u84 := (R u20 Z970 20)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u95 := (R u96 (R u94 (R u92 Z1633 92) 94) 96)
  have u88 := (R u96 (R u94 (R u92 Z1643 92) 94) 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442308 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4009,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1322,Z2406,Z3192⟩,⟨⟨(R u65 Z427 65),Z4123,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1737,(R Z2589 u122 122),Z3452⟩,⟨(R u7 Z710 7),Z2031,Z2783,Z3708⟩,⟨(R u20 (R Z993 u4 4) 20),(R u36 (R u12 Z2241 12) 36),(R u57 Z2920 57),Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1461,Z2439,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z473,Z4139,Z473,Z473⟩,(R u36 (R Z1840 u4 4) 36),Z2642,Z3524⟩,⟨(R u12 Z771 12),(R u121 Z2093 121),Z2805,Z3756⟩,⟨Z1080,(R u101 Z2310 101),(R u121 Z2941 121),Z3907⟩⟩,⟨⟨⟨Z265,(R Z4062 u60 60),Z265,Z265⟩,(R u96 (R u94 Z1538 94) 96),(R Z2482 u128 128),Z3327⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4155 u60 60),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R u101 Z1901 101),Z2674,Z3575⟩,⟨(R u20 Z868 20),Z2161,Z2843,Z3784⟩,⟨(R u20 Z1183 20),Z2344,(R u121 Z3037 121),Z3929⟩⟩,⟨⟨⟨Z334,Z4096,Z334,Z334⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2529 121),Z3395⟩,⟨(R Z625 u5 5),(R u101 Z1939 101),Z2757,Z3653⟩,⟨Z910,Z2217,Z2880,Z3832⟩,⟨(R u57 Z1253 57),Z2371,(R u121 Z3136 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4013,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z1352 27),Z2412,Z3211⟩,⟨⟨(R u12 Z443 12),(R Z4127 u60 60),(R u12 Z443 12),(R u12 Z443 12)⟩,(R Z1760 u100 100),Z2594,Z3463⟩,⟨(R u7 Z720 7),Z2053,Z2791,Z3715⟩,⟨Z1023,Z2261,(R u57 Z2924 57),Z3884⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4032,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1472 u30 30),Z2450,Z3266⟩,⟨⟨Z486,Z4143,Z486,Z486⟩,(R u36 (R Z1844 u4 4) 36),Z2646,Z3531⟩,⟨(R u1 Z814 1),(R u121 Z2106 121),Z2811,Z3761⟩,⟨(R Z1102 u30 30),(R u101 Z2322 101),(R (R u121 Z2945 121) u122 122),Z3917⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4082,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 (R u94 Z1542 94) 96),(R (R Z2487 u80 80) u128 128),Z3334⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),(R Z4159 u60 60),(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,(R u37 Z1908 37),(R (R Z2696 u84 84) u100 100),Z3589⟩,⟨(R u20 Z876 20),(R Z2168 u122 122),Z2858,Z3791⟩,⟨(R u20 Z1195 20),Z2348,(R (R Z3099 u122 122) u128 128),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4100,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2562 u58 58),Z3410⟩,⟨(R Z647 u69 69),(R u37 (R u7 Z1973 7) 37),Z2764,Z3660⟩,⟨(R u20 Z921 20),Z2221,Z2884,Z3841⟩,⟨(R u121 Z1279 121),Z2377,(R u121 Z3143 121),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4018,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u27 Z1362 27) u28 28),Z2420,Z3232⟩,⟨⟨(R u12 Z451 12),Z4131,(R u12 Z451 12),(R u12 Z451 12)⟩,Z1791,Z2614,Z3477⟩,⟨Z728,Z2064,Z2795,Z3721⟩,⟨(R Z1046 u5 5),Z2276,(R u57 Z2928 57),Z3890⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4054,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u96 (R u94 Z1528 94) 96),Z2457,(R (R Z3289 u32 32) u60 60)⟩,⟨⟨Z493,Z4147,Z493,Z493⟩,(R u101 Z1889 101),(R u20 Z2651 20),Z3563⟩,⟨(R u65 Z845 65),Z2135,Z2824,Z3767⟩,⟨(R u7 Z1139 7),Z2332,(R u57 (R u27 Z3012 27) 57),Z3921⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4088,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u27 Z1566 27),(R u57 Z2497 57),Z3339⟩,⟨⟨Z600,Z4163,Z600,Z600⟩,(R u37 Z1913 37),(R u37 Z2710 37),Z3610⟩,⟨(R u20 Z880 20),Z2190,Z2862,Z3823⟩,⟨Z1235,Z2359,(R u57 Z3111 57),Z3937⟩⟩,⟨⟨⟨(R (R Z386 u80 80) u88 88),Z4115,(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,(R u36 Z1724 36),(R Z2567 u58 58),Z3436⟩,⟨Z654,(R u101 (R u71 Z1999 71) 101),Z2768,Z3668⟩,⟨(R u27 Z932 27),(R u36 Z2225 36),Z2897,Z3868⟩,⟨(R (R Z1309 u28 28) u30 30),Z2385,Z3155,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4024,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R u27 Z1366 27) u28 28),Z2432,Z3236⟩,⟨⟨(R u12 Z455 12),Z4135,(R u12 Z455 12),(R u12 Z455 12)⟩,(R u36 Z1819 36),Z2619,Z3512⟩,⟨(R (R Z754 u80 80) u95 95),(R u57 Z2076 57),Z2799,Z3737⟩,⟨(R Z1075 u69 69),(R u37 Z2296 37),(R u121 Z2937 121),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4058,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u94 Z1534 94),Z2462,Z3322⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z4151,(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,(R u101 Z1895 101),(R u36 Z2659 36),Z3569⟩,⟨Z859,(R Z2143 u58 58),Z2834,Z3778⟩,⟨(R u7 Z1149 7),Z2340,(R u121 Z3026 121),Z3925⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4092,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u27 Z1572 27),(R u121 Z2516 121),Z3385⟩,⟨⟨Z609,Z4167,Z609,Z609⟩,(R u101 Z1933 101),Z2748,Z3644⟩,⟨Z897,Z2195,Z2870,Z3828⟩,⟨(R u57 Z1245 57),Z2367,(R u57 Z3118 57),Z3964⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4119,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1729,Z2579,Z3445⟩,⟨(R Z675 u30 30),(R u36 Z2023 36),Z2772,Z3689⟩,⟨(R u20 Z974 20),(R u36 (R u12 Z2232 12) 36),(R (R Z2909 u88 88) u128 128),Z3876⟩,⟨(R (R Z1313 u30 30) u58 58),Z2394,(R (R Z3180 u30 30) u58 58),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u94 (R u92 Z1326 92) 94),Z2408,(R u94 Z3193 94)⟩,⟨⟨Z436,Z4124,Z436,Z436⟩,Z1755,(R Z2591 u122 122),Z3456⟩,⟨(R u7 Z713 7),Z2035,Z2784,Z3710⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z2250,(R u57 Z2921 57),Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4029,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1468 u30 30),Z2444,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z476,Z4140,Z476,Z476⟩,(R u36 (R Z1841 u4 4) 36),Z2643,Z3525⟩,⟨Z773,(R u121 Z2096 121),Z2806,Z3758⟩,⟨(R Z1097 u30 30),(R u101 Z2313 101),(R u121 Z2942 121),Z3908⟩⟩,⟨⟨⟨Z267,Z4063,Z267,Z267⟩,(R u96 (R u94 Z1539 94) 96),(R (R Z2484 u80 80) u128 128),Z3328⟩,⟨⟨(R u12 Z547 12),Z4156,(R u12 Z547 12),(R u12 Z547 12)⟩,(R u101 (R Z1904 u69 69) 101),Z2675,Z3577⟩,⟨Z869,(R Z2164 u122 122),Z2850,Z3786⟩,⟨Z1186,Z2345,(R u121 Z3039 121),Z3930⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4097 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2541,Z3397⟩,⟨Z635,Z1958,Z2758,Z3654⟩,⟨(R Z911 u84 84),Z2218,Z2881,Z3833⟩,⟨(R u121 Z1268 121),Z2372,(R u121 Z3137 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4014 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z1353 27),Z2414,Z3220⟩,⟨⟨(R u12 Z444 12),Z4128,(R u12 Z444 12),(R u12 Z444 12)⟩,(R Z1761 u100 100),Z2601,Z3467⟩,⟨(R u7 Z722 7),Z2057,Z2792,Z3716⟩,⟨Z1025,(R (R Z2271 u76 76) u100 100),(R u57 Z2925 57),Z3885⟩⟩,⟨⟨⟨Z88,Z4033,Z88,Z88⟩,Z1473,Z2451,Z3267⟩,⟨⟨(R Z487 u76 76),(R Z4144 u60 60),(R Z487 u76 76),(R Z487 u76 76)⟩,(R u37 Z1873 37),Z2647,Z3534⟩,⟨(R u1 Z827 1),(R u121 Z2109 121),Z2813,Z3762⟩,⟨(R Z1125 u88 88),Z2325,Z2999,Z3918⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4085,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u94 Z1546 94),Z2488,Z3335⟩,⟨⟨(R (R u12 (R Z571 u4 4) 12) u28 28),Z4160,(R (R u12 (R Z571 u4 4) 12) u28 28),(R (R u12 (R Z571 u4 4) 12) u28 28)⟩,(R u37 Z1910 37),(R (R Z2698 u84 84) u100 100),Z3591⟩,⟨(R u20 Z877 20),(R Z2169 u122 122),Z2859,Z3792⟩,⟨Z1198,Z2349,Z3105,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4101,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2563 u58 58),Z3432⟩,⟨(R Z651 u69 69),(R u37 (R u7 Z1974 7) 37),Z2765,Z3663⟩,⟨(R u27 (R u20 Z922 20) 27),Z2222,Z2885,Z3854⟩,⟨(R u121 Z1280 121),Z2380,(R u121 Z3144 121),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4020,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R u27 Z1363 27) u28 28),Z2424,Z3233⟩,⟨⟨(R u12 Z452 12),Z4132,(R u12 Z452 12),(R u12 Z452 12)⟩,(R Z1813 u100 100),Z2615,Z3508⟩,⟨(R u71 Z742 71),(R u57 Z2067 57),Z2796,Z3722⟩,⟨(R Z1049 u5 5),(R u37 Z2278 37),(R (R u57 Z2929 57) u58 58),Z3891⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4055,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u96 (R u94 Z1529 94) 96),Z2458,(R (R Z3290 u32 32) u60 60)⟩,⟨⟨(R u12 Z494 12),Z4148,(R u12 Z494 12),(R u12 Z494 12)⟩,(R u101 Z1890 101),(R u36 Z2653 36),Z3564⟩,⟨(R u65 Z847 65),(R Z2138 u58 58),Z2829,Z3769⟩,⟨(R u7 Z1145 7),Z2335,(R u57 Z3013 57),Z3922⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4089,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1568,(R u57 Z2499 57),Z3373⟩,⟨⟨Z602,Z4164,Z602,Z602⟩,(R u37 Z1915 37),(R u37 Z2712 37),Z3613⟩,⟨Z881,Z2191,Z2863,Z3825⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2361,(R u57 Z3112 57),Z3938⟩⟩,⟨⟨⟨Z387,Z4116,Z387,Z387⟩,(R u36 Z1726 36),Z2570,Z3437⟩,⟨Z657,(R u101 (R u71 Z2000 71) 101),Z2769,Z3670⟩,⟨(R u27 Z935 27),(R u12 Z2227 12),(R Z2906 u128 128),Z3873⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2388,Z3158,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4025,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z1367 27),Z2433,Z3237⟩,⟨⟨(R u12 Z456 12),Z4136,(R u12 Z456 12),(R u12 Z456 12)⟩,(R u36 Z1829 36),Z2626,Z3514⟩,⟨(R u12 Z759 12),(R u57 Z2080 57),Z2801,Z3752⟩,⟨Z1076,Z2299,(R u121 Z2938 121),Z3902⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4059,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R u94 Z1535 94),Z2463,Z3323⟩,⟨⟨(R u12 Z500 12),Z4152,(R u12 Z500 12),(R u12 Z500 12)⟩,(R u101 Z1896 101),(R u20 Z2660 20),Z3570⟩,⟨Z864,Z2145,Z2837,Z3780⟩,⟨Z1151,Z2341,(R u121 Z3027 121),Z3926⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4093,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1577 u32 32),(R u121 Z2519 121),Z3386⟩,⟨(R Z620 u5 5),(R u101 Z1934 101),Z2753,Z3645⟩,⟨Z899,Z2198,Z2874,Z3829⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2368,(R u57 Z3123 57),Z3966⟩⟩,⟨⟨⟨Z410,Z4120,Z410,Z410⟩,Z1730,Z2583,Z3446⟩,⟨(R Z676 u30 30),(R u36 Z2028 36),Z2773,Z3699⟩,⟨(R u20 Z977 20),(R u36 Z2234 36),(R (R Z2910 u88 88) u128 128),Z3877⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2395,(R (R Z3181 u30 30) u58 58),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4011,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1328 92),Z2409,(R u94 Z3204 94)⟩,⟨⟨Z440,Z4125,Z440,Z440⟩,Z1757,(R Z2592 u122 122),Z3458⟩,⟨(R u7 Z714 7),Z2051,Z2786,Z3712⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),Z2252,(R u57 Z2922 57),Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4030,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1469 u30 30),Z2445,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z484,Z4141,Z484,Z484⟩,(R u36 (R Z1842 u4 4) 36),Z2644,Z3527⟩,⟨(R u12 Z776 12),(R u121 Z2100 121),Z2808,Z3759⟩,⟨(R Z1098 u30 30),(R u101 Z2316 101),(R u121 Z2943 121),Z3913⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4064,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u96 (R u94 Z1540 94) 96),(R (R Z2485 u80 80) u128 128),Z3331⟩,⟨⟨(R (R u12 (R Z567 u4 4) 12) u28 28),Z4157,(R (R u12 (R Z567 u4 4) 12) u28 28),(R (R u12 (R Z567 u4 4) 12) u28 28)⟩,Z1905,Z2678,Z3578⟩,⟨Z871,(R Z2166 u122 122),Z2855,Z3787⟩,⟨(R u20 Z1189 20),Z2346,(R u92 Z3087 92),Z3931⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4098 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2553,Z3401⟩,⟨Z638,(R u37 (R u7 Z1962 7) 37),Z2760,Z3656⟩,⟨Z917,Z2219,Z2882,Z3835⟩,⟨(R u121 Z1270 121),Z2373,(R u121 Z3138 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4015,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z1358 27),Z2415,Z3226⟩,⟨⟨Z446,Z4129,Z446,Z446⟩,Z1765,Z2606,Z3469⟩,⟨(R u7 Z723 7),(R Z2059 u100 100),Z2793,Z3718⟩,⟨Z1028,(R (R Z2273 u76 76) u100 100),(R u57 Z2926 57),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4051,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1499 u95 95),Z2455,Z3272⟩,⟨⟨(R Z489 u76 76),Z4145,(R Z489 u76 76),(R Z489 u76 76)⟩,(R u37 Z1885 37),Z2648,Z3536⟩,⟨Z833,Z2117,Z2815,Z3763⟩,⟨(R u7 Z1135 7),Z2329,(R u57 Z3010 57),Z3919⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4086,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u27 Z1564 27),(R u57 Z2490 57),Z3337⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),Z4161,(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,(R u37 Z1911 37),Z2700,Z3596⟩,⟨(R u20 Z878 20),Z2170,Z2860,Z3820⟩,⟨(R u20 Z1201 20),Z2356,(R u57 Z3106 57),Z3935⟩⟩,⟨⟨⟨(R Z360 u4 4),Z4102,(R Z360 u4 4),(R Z360 u4 4)⟩,Z1712,(R Z2565 u58 58),Z3433⟩,⟨Z652,(R u101 (R u71 Z1988 71) 101),Z2766,Z3665⟩,⟨(R u20 Z924 20),Z2223,Z2886,Z3861⟩,⟨(R Z1282 u91 91),Z2382,(R u121 Z3149 121),Z3976⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4021,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R u27 Z1364 27) u28 28),Z2427,Z3234⟩,⟨⟨(R u12 Z453 12),Z4133,(R u12 Z453 12),(R u12 Z453 12)⟩,(R Z1814 u100 100),Z2616,Z3509⟩,⟨(R u71 Z746 71),(R u57 Z2070 57),Z2797,Z3724⟩,⟨(R Z1072 u69 69),(R u37 Z2291 37),(R u121 Z2935 121),Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4056,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u96 (R u94 Z1530 94) 96),Z2460,Z3319⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z4149,(R u27 (R u12 Z496 12) 27),(R u27 (R u12 Z496 12) 27)⟩,(R u101 Z1891 101),(R u20 Z2654 20),Z3566⟩,⟨(R u65 Z849 65),(R Z2140 u58 58),Z2832,Z3775⟩,⟨(R u7 Z1146 7),Z2336,(R u57 (R u27 Z3014 27) 57),Z3923⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4090,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1569,(R u57 Z2503 57),Z3382⟩,⟨⟨Z605,(R Z4165 u60 60),Z605,Z605⟩,Z1931,(R u37 Z2716 37),Z3620⟩,⟨Z882,Z2193,Z2868,Z3826⟩,⟨(R u57 Z1242 57),Z2362,(R u57 Z3116 57),Z3961⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4117,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u36 Z1727 36),Z2573,Z3439⟩,⟨Z665,Z2011,Z2770,Z3675⟩,⟨(R (R Z964 u84 84) u91 91),(R u36 Z2228 36),(R (R Z2907 u88 88) u128 128),Z3874⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2389,Z3172,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 (R u92 Z1433 92) 96),Z2435,Z3251⟩,⟨⟨Z457,(R Z4137 u60 60),Z457,Z457⟩,(R u36 Z1830 36),Z2627,Z3515⟩,⟨(R u12 Z765 12),(R u57 Z2083 57),Z2803,Z3753⟩,⟨Z1077,(R u101 Z2304 101),(R u121 Z2939 121),Z3903⟩⟩,⟨⟨⟨Z261,Z4060,Z261,Z261⟩,(R u94 Z1536 94),Z2466,Z3324⟩,⟨⟨(R u27 (R u12 Z503 12) 27),Z4153,(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,(R u101 Z1898 101),(R u36 (R u20 Z2663 20) 36),Z3572⟩,⟨(R u20 Z865 20),Z2154,Z2839,Z3782⟩,⟨(R u71 Z1167 71),Z2342,(R u121 Z3028 121),Z3927⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4094,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2523 121),Z3388⟩,⟨(R Z621 u5 5),(R u101 Z1936 101),Z2754,Z3651⟩,⟨Z908,Z2201,Z2875,Z3830⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2369,(R u57 Z3124 57),Z3967⟩⟩,⟨⟨⟨(R u65 Z415 65),Z4121,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1731,Z2586,Z3449⟩,⟨(R Z678 u30 30),(R u36 Z2029 36),Z2780,Z3703⟩,⟨(R (R u20 (R Z991 u4 4) 20) u28 28),(R u12 Z2236 12),(R (R Z2911 u88 88) u128 128),Z3878⟩,⟨(R u94 (R u92 Z1315 92) 94),Z2401,(R (R Z3183 u30 30) u58 58),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u94 Z1331 94),Z2411,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u12 Z441 12),(R Z4126 u60 60),(R u12 Z441 12),(R u12 Z441 12)⟩,Z1758,(R Z2593 u122 122),Z3460⟩,⟨(R u7 Z716 7),Z2052,Z2790,Z3713⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),Z2255,(R u57 Z2923 57),Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4031 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1470 u30 30),Z2447,(R (R Z3262 u95 95) u128 128)⟩,⟨⟨Z485,Z4142,Z485,Z485⟩,(R u36 (R Z1843 u4 4) 36),Z2645,Z3528⟩,⟨(R Z782 u32 32),(R u121 Z2102 121),Z2810,Z3760⟩,⟨(R Z1101 u30 30),(R u101 Z2320 101),(R u121 Z2944 121),Z3914⟩⟩,⟨⟨⟨Z287,Z4081,Z287,Z287⟩,(R u96 (R u94 Z1541 94) 96),(R (R Z2486 u80 80) u128 128),Z3333⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4158,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,(R u37 Z1906 37),Z2684,Z3579⟩,⟨(R u20 Z875 20),(R Z2167 u122 122),Z2856,Z3789⟩,⟨(R u20 Z1194 20),Z2347,(R u92 Z3098 92),Z3932⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4099,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u101 (R u65 Z1698 65) 101),Z2560,Z3408⟩,⟨Z641,(R u37 (R u7 Z1971 7) 37),Z2762,Z3658⟩,⟨(R u27 (R u20 Z919 20) 27),Z2220,Z2883,Z3837⟩,⟨(R u121 Z1271 121),Z2374,(R u121 Z3142 121),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z1361 27),Z2418,Z3231⟩,⟨⟨Z450,Z4130,Z450,Z450⟩,(R u36 Z1773 36),Z2607,Z3473⟩,⟨(R u7 Z725 7),(R Z2060 u100 100),Z2794,Z3719⟩,⟨Z1032,(R (R Z2274 u76 76) u100 100),(R u57 Z2927 57),Z3888⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u96 (R u94 Z1527 94) 96),Z2456,Z3278⟩,⟨⟨(R Z492 u76 76),Z4146,(R Z492 u76 76),(R Z492 u76 76)⟩,(R u37 (R Z1888 u5 5) 37),(R u36 Z2650 36),Z3550⟩,⟨(R u65 Z840 65),Z2126,Z2817,Z3764⟩,⟨(R u7 Z1137 7),Z2330,(R u57 Z3011 57),Z3920⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4087,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u27 Z1565 27),(R u57 Z2493 57),Z3338⟩,⟨⟨Z599,(R Z4162 u60 60),Z599,Z599⟩,(R u37 Z1912 37),(R u37 Z2703 37),Z3608⟩,⟨(R u20 Z879 20),Z2187,Z2861,Z3822⟩,⟨(R Z1206 u32 32),Z2358,(R u57 Z3110 57),Z3936⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4114,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u36 Z1723 36),(R Z2566 u58 58),Z3434⟩,⟨Z653,(R u101 (R u71 Z1997 71) 101),Z2767,Z3666⟩,⟨(R u27 (R u20 Z926 20) 27),Z2224,Z2888,Z3866⟩,⟨Z1288,Z2383,(R u121 Z3150 121),(R Z3977 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4023,Z35,Z35⟩,(R (R u27 Z1365 27) u28 28),Z2430,Z3235⟩,⟨⟨(R u12 Z454 12),Z4134,(R u12 Z454 12),(R u12 Z454 12)⟩,Z1817,Z2618,Z3510⟩,⟨(R u71 Z749 71),(R u57 Z2074 57),Z2798,Z3733⟩,⟨(R Z1073 u69 69),(R u37 Z2294 37),(R u121 Z2936 121),Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4057,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u94 Z1531 94),Z2461,Z3321⟩,⟨⟨(R u12 Z497 12),(R Z4150 u60 60),(R u12 Z497 12),(R u12 Z497 12)⟩,(R u101 Z1892 101),(R u36 (R u20 Z2657 20) 36),Z3568⟩,⟨(R u65 Z851 65),(R Z2141 u58 58),Z2833,Z3776⟩,⟨(R u7 Z1148 7),Z2339,(R u57 (R u27 Z3015 27) 57),Z3924⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4091,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u27 Z1571 27),Z2511,Z3384⟩,⟨⟨Z606,(R Z4166 u60 60),Z606,Z606⟩,(R u101 Z1932 101),(R u101 Z2729 101),Z3641⟩,⟨Z884,Z2194,Z2869,Z3827⟩,⟨(R u57 Z1244 57),Z2366,(R u57 Z3117 57),Z3962⟩⟩,⟨⟨⟨(R u1 Z396 1),Z4118,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u36 Z1728 36),Z2577,Z3443⟩,⟨Z667,(R u36 Z2022 36),Z2771,Z3679⟩,⟨(R u20 Z971 20),(R u12 Z2230 12),(R Z2908 u88 88),Z3875⟩,⟨(R (R Z1312 u28 28) u58 58),Z2392,(R Z3179 u58 58),Z4001⟩⟩⟩,⟨⟨⟨⟨(R Z61 u4 4),Z4027,(R Z61 u4 4),(R Z61 u4 4)⟩,(R u92 (R (R (R Z1444 u76 76) u84 84) u91 91) 92),Z2437,(R Z3258 u128 128)⟩,⟨⟨Z459,Z4138,Z459,Z459⟩,(R u36 Z1839 36),Z2641,Z3519⟩,⟨(R u12 Z769 12),Z2086,Z2804,Z3754⟩,⟨Z1079,(R u101 Z2307 101),(R u121 Z2940 121),Z3904⟩⟩,⟨⟨⟨Z264,Z4061,Z264,Z264⟩,(R u96 (R u94 Z1537 94) 96),Z2472,Z3325⟩,⟨⟨(R u27 Z509 27),Z4154,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u101 Z1899 101),(R u36 (R u20 Z2666 20) 36),Z3574⟩,⟨(R u20 Z866 20),Z2158,Z2841,Z3783⟩,⟨(R u71 Z1174 71),Z2343,(R u121 Z3036 121),Z3928⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4095,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2525 121),Z3390⟩,⟨(R Z624 u5 5),(R u101 Z1937 101),Z2755,Z3652⟩,⟨Z909,Z2205,Z2877,Z3831⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2370,(R u121 Z3132 121),Z3969⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4122,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1732,(R Z2588 u122 122),Z3451⟩,⟨(R Z700 u80 80),(R u36 Z2030 36),Z2781,Z3707⟩,⟨(R (R u20 Z992 20) u28 28),(R u36 (R u12 Z2238 12) 36),(R u57 Z2919 57),Z3879⟩,⟨(R u94 Z1320 94),Z2404,(R (R Z3184 u30 30) u58 58),Z4008⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2442308 ok2442308)
