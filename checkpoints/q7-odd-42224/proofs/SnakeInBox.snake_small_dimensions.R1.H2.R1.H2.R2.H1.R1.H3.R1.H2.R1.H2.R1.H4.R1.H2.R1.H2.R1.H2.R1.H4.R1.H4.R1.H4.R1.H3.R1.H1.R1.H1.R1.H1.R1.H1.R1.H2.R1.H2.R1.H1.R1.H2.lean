import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2480280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 57349) (lf 57349)) (lf 11879637129) (lf 15101206733) (lf 59930162339885)) (node (node (lf 647199) (lf 14362001415) (lf 647199) (lf 647199)) (lf 35737416605713) (lf 6376104027) (lf 9445818464107209818288)) (node (node (lf 119307817394327) (lf 13087703092) (lf 119307817394327) (lf 119307817394327)) (lf 103916399599773) (lf 105784551419033653416149022) (lf 1148555359906676926)) (node (node (lf 53328528777241) (lf 14228774996) (lf 53328528777241) (lf 53328528777241)) (lf 14027382981) (lf 1062977070778040484) (lf 3326257))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (lf 102816082665643) (lf 14698586323) (lf 9298240007368016167084)) (node (node (lf 5436088337) (lf 10201071640) (lf 5436088337) (lf 5436088337)) (lf 3959840787) (lf 53332555817045) (lf 8523849851)) (node (node (lf 102814874558611) (lf 13893025846) (lf 102814874558611) (lf 102814874558611)) (lf 69823350956063) (lf 12986944728738600452128) (lf 3285391)) (node (node (lf 1008894837821472912) (lf 123159530176596) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 647245) (lf 1071984270166999238) (lf 3375425))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (lf 130303739125901) (lf 121510599237829) (lf 140203907735783)) (node (node (lf 10403111059) (lf 102265050841116) (lf 10403111059) (lf 10403111059)) (lf 105015642742935) (lf 105181121517887267174711324) (lf 16846119099)) (node (node (lf 121508719730843) (lf 125356808634426) (lf 121508719730843) (lf 121508719730843)) (lf 1144019320927797406) (lf 9445746397716005191888) (lf 3293455)) (node (node (lf 55528357404677) (lf 139653010145376) (lf 55528357404677) (lf 55528357404677)) (lf 5436448837) (lf 16175145189) (lf 3195211))) (node (node (node (lf 24740957921293) (lf 10200743943) (lf 24740957921293) (lf 24740957921293)) (lf 7449468967) (lf 999917878962176198) (lf 13577312605488510992464)) (node (node (lf 47832446984211) (lf 102266124582956) (lf 47832446984211) (lf 47832446984211)) (lf 1405158271735988248) (lf 139103053652125) (lf 1139548160517701820)) (node (node (lf 6375858207) (lf 17046683712) (lf 6375858207) (lf 6375858207)) (lf 11953868503918561476612) (lf 15504007331) (lf 3522845)) (node (lf 56628540137507) (lf 14832738445) (lf 15772442795) (lf 3424599)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408231) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881714614408) (lf 16175079633) (lf 132507057873069)) (node (node (lf 1433745) (lf 15301640199) (lf 1433745) (lf 1433745)) (lf 11216124826914795126800) (lf 104576584825608357357961242) (lf 1007699)) (node (node (lf 118757524684936) (lf 117659824472116) (lf 118757524684936) (lf 118757524684936)) (lf 139100905971885) (lf 140202833862871) (lf 141304224686305)) (node (node (lf 53330676293657) (lf 15034081376) (lf 53330676293657) (lf 53330676293657)) (lf 15638143175) (lf 1062977070777794724) (lf 3522869))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (lf 837765199746654370) (lf 14698569875) (lf 9298240007367613317292)) (node (node (lf 14026940557) (lf 13892780056) (lf 14026940557) (lf 14026940557)) (lf 1387137825643986964) (lf 51133398294557) (lf 8523833451)) (node (node (lf 837756402579759250) (lf 125356540198966) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216672815) (lf 1585320401323032608) (lf 3416479)) (node (node (lf 6644129827) (lf 138552693194836) (lf 6644129827) (lf 6644129827)) (lf 876635) (lf 1071983720075411622) (lf 3522881))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 130303739076749) (lf 120960574963908) (lf 131407411994799)) (node (node (lf 46730922074131) (lf 10469629980) (lf 46730922074131) (lf 46730922074131)) (lf 12282282134) (lf 139103053766869) (lf 208915598884956)) (node (node (lf 990879889489084556) (lf 139650460008506) (lf 990879889489084556) (lf 990879889489084556)) (lf 565315) (lf 9445746397715736690848) (lf 3277077)) (node (node (lf 15369281699) (lf 139653278580836) (lf 15369281699) (lf 15369281699)) (lf 6241755205) (lf 1925227) (lf 3178833))) (node (node (node (lf 86321394720901) (lf 11543830572) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 123709622509781) (lf 132507192107241)) (node (node (lf 100615582834835) (lf 13892943916) (lf 100615582834835) (lf 100615582834835)) (lf 11585104751532957909018) (lf 9298167940976811278492) (lf 1720444884832075870)) (node (node (lf 14966595743) (lf 14228676692) (lf 14966595743) (lf 14966595743)) (lf 13758931077) (lf 57731139264581) (lf 3391779)) (node (lf 11745419427) (lf 778319) (lf 68727060930667) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 8855446076609906966672) (lf 132507057823949)) (node (node (lf 1695919) (lf 16107233392) (lf 1695919) (lf 1695919)) (lf 11879686289) (lf 14832853147) (lf 679987)) (node (node (lf 32437673631771) (lf 131953475846196) (lf 32437673631771) (lf 32437673631771)) (lf 1135011022429913260) (lf 140202699579551) (lf 141304157569248)) (node (node (lf 123705863954589) (lf 15436734566) (lf 123705863954589) (lf 123705863954589)) (lf 15638143173) (lf 61029942616103) (lf 3473719))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 46734814781461) (lf 69826572574823)) (node (node (lf 11879587985) (lf 125354526933016) (lf 11879587985) (lf 11879587985)) (lf 12617949348) (lf 53332555767837) (lf 17114833147)) (node (node (lf 51129237069845) (lf 139650191573046) (lf 51129237069845) (lf 51129237069845)) (lf 105015911309471) (lf 123710025212065) (lf 3522821)) (node (node (lf 11476983971) (lf 126458199326806) (lf 11476983971) (lf 11476983971)) (lf 1794253) (lf 7584161895) (lf 3227973))) (node (node (node (lf 10268778629) (lf 3539325) (lf 10268778629) (lf 10268778629)) (lf 8707709976289488486540) (lf 1540282755446358086) (lf 9372026984762365821102)) (node (node (lf 46732801155093) (lf 123155772080156) (lf 46732801155093) (lf 46732801155093)) (lf 450613) (lf 139103322218709) (lf 139105067180253)) (node (node (lf 990895282853224588) (lf 1695808) (lf 990895282853224588) (lf 990895282853224588)) (lf 1614019) (lf 7181475939) (lf 3293463)) (node (node (lf 15369347237) (lf 138554572243056) (lf 15369347237) (lf 15369347237)) (lf 100344827939109294114897932) (lf 109412288176133265261609002) (lf 3375445))) (node (node (node (lf 95118293049477) (lf 12214919222) (lf 95118293049477) (lf 95118293049477)) (lf 12819226795) (lf 123709622509721) (lf 141303419363561)) (node (node (lf 118209782161559) (lf 125355869110316) (lf 118209782161559) (lf 118209782161559)) (lf 855787295844155546) (lf 53332690034775) (lf 141304358887615)) (node (node (lf 12819095703) (lf 15301640259) (lf 12819095703) (lf 12819095703)) (lf 125908377247941) (lf 13134568226422340206628) (lf 3244331)) (node (lf 15503581351) (lf 1827023) (lf 68726792478765) (lf 3375457)))) (node (node (node (node (lf 1597603) (lf 3211631) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 5704933395) (lf 132507057627309)) (node (node (lf 2214731785) (lf 94568200896536) (lf 2214731785) (lf 2214731785)) (lf 1080961229026328720) (lf 14698569883) (lf 1859795)) (node (node (lf 10404368998033204142098) (lf 12214337590) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738356244535) (lf 9371950412022486253726) (lf 3219847)) (node (node (lf 123705863938193) (lf 16913129596) (lf 123705863938193) (lf 123705863938193)) (lf 1044949476048404616) (lf 13208364209916567142438) (lf 3506491))) (node (node (node (lf 882795696314450053) (lf 3449251) (lf 882795696314450053) (lf 882795696314450053)) (lf 11068532857727317475340) (lf 1531270608053633044) (lf 110620845065368920025317422)) (node (node (lf 1204243) (lf 139648178307096) (lf 1204243) (lf 1204243)) (lf 3691405335) (lf 68725718556749) (lf 17114816747)) (node (node (lf 10478164982626875817996) (lf 13893058618) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 140200551833775) (lf 141302345474257) (lf 3162383)) (node (node (lf 1351717) (lf 125359358771296) (lf 1351717) (lf 1351717)) (lf 1794243) (lf 15638257893) (lf 3260743))) (node (node (node (lf 10268844169) (lf 3441023) (lf 10268844169) (lf 10268844169)) (lf 3288719399) (lf 119311441649815) (lf 62129856946257)) (node (node (lf 83417800140907063963435012) (lf 138548935098396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4362510361) (lf 139103322218653) (lf 139104127525053)) (node (node (lf 6375612447) (lf 15301640256) (lf 6375612447) (lf 6375612447)) (lf 1613893) (lf 15504023779) (lf 3391773)) (node (lf 125906229502117) (lf 14832738501) (lf 15906726059) (lf 3490133))) (node (node (node (lf 918828892453707908) (lf 1597575) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 14564368537) (lf 132507057660081)) (node (node (lf 7895918115861830975622) (lf 100067638165556) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1126004372998013082) (lf 53332690001951) (lf 1153061709118554334)) (node (node (lf 1318945) (lf 16107724912) (lf 1318945) (lf 1318945)) (lf 12027664488512300269574) (lf 130307497681093) (lf 3522861)) (node (lf 8486322024707295297670) (lf 53331750395921) (lf 68727060930637) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (lf 11879620745) (lf 16174948557) (lf 68726792233005)) (node (node (lf 647215) (lf 14362402902) (lf 647215) (lf 647215)) (lf 62126769446957) (lf 6241869851) (lf 9445818464106941382832)) (node (node (lf 119307280507017) (lf 12080242740) (lf 119307280507017) (lf 119307280507017)) (lf 139100906021037) (lf 123710025195735) (lf 141304359002353)) (node (node (lf 35736342732817) (lf 14362001487) (lf 35736342732817) (lf 35736342732817)) (lf 14564253893) (lf 8707908163813707907236) (lf 3424565))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (lf 102815948431523) (lf 14295916691) (lf 8855504637150434525356)) (node (node (lf 5436219409) (lf 10201096216) (lf 5436219409) (lf 5436219409)) (lf 1482805) (lf 68725987057755) (lf 8389615723)) (node (node (lf 120407060603027) (lf 116560447045686) (lf 120407060603027) (lf 120407060603027)) (lf 69823216705591) (lf 1585320401457348640) (lf 3318163)) (node (node (lf 2617548835) (lf 125358553464916) (lf 2617548835) (lf 2617548835)) (lf 745549) (lf 1071984270166999206) (lf 3408193))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (lf 103915728511117) (lf 990910679573217476) (lf 132507192058031)) (node (node (lf 14161207443) (lf 10469507100) (lf 14161207443) (lf 14161207443)) (lf 104465886920854) (lf 123709890978005) (lf 2072701)) (node (node (lf 121508719763613) (lf 126456320278586) (lf 121508719763613) (lf 121508719763613)) (lf 4362592305) (lf 8302034753247350751392) (lf 3326223)) (node (node (lf 55528894275589) (lf 126459138850916) (lf 55528894275589) (lf 55528894275589)) (lf 6241787981) (lf 16175145189) (lf 3244363))) (node (node (node (lf 24740957888517) (lf 10201653272) (lf 24740957888517) (lf 24740957888517)) (lf 7449600047) (lf 999917878962176150) (lf 13577312605488510992432)) (node (node (lf 84022336846697872777953286) (lf 11543248940) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1531963) (lf 9298167940976811344076) (lf 1153060608667254972)) (node (node (lf 10805829787) (lf 1597519) (lf 10805829787) (lf 10805829787)) (lf 11953940561512599404548) (lf 15772442787) (lf 3178785)) (node (lf 56628540203047) (lf 15906480269) (lf 9224444023324234498218) (lf 3473751)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (lf 127554490237064) (lf 15101206673) (lf 139104127639781)) (node (node (lf 1302663) (lf 15301927012) (lf 1302663) (lf 1302663)) (lf 11879702701) (lf 14967087323) (lf 1007667)) (node (node (lf 972865490711134344) (lf 123157382692916) (lf 972865490711134344) (lf 972865490711134344)) (lf 139100905971869) (lf 123710025162911) (lf 141304291885296)) (node (node (lf 53330676293649) (lf 15301640271) (lf 53330676293649) (lf 53330676293649)) (lf 14564253833) (lf 1892455) (lf 3359031))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 1053937981860438178) (lf 8043744303020015894674) (lf 1957999)) (node (node (lf 10805715081) (lf 116558433779736) (lf 10805715081) (lf 10805715081)) (lf 12617949348) (lf 68725718605853) (lf 8523833403)) (node (node (lf 981871590655615122) (lf 126456051843126) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216672799) (lf 123710025212121) (lf 3449251)) (node (node (lf 87650737709102135901454371) (lf 139652204838996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12175328519692063703106) (lf 1908841) (lf 3547567))) (node (node (node (lf 13745036271621) (lf 3441021) (lf 13745036271621) (lf 13745036271621)) (lf 6936768500368374268044) (lf 120960776315076) (lf 140203773485231)) (node (node (lf 46731190509587) (lf 13892812828) (lf 46731190509587) (lf 46731190509587)) (lf 104465886920854) (lf 121510733455517) (lf 1711436586065690716)) (node (node (lf 990895282853224602) (lf 548928) (lf 990895282853224602) (lf 990895282853224602)) (lf 581699) (lf 9445746396616225063072) (lf 3211543)) (node (node (lf 125906229436579) (lf 131956831289446) (lf 125906229436579) (lf 125906229436579)) (lf 7315497029) (lf 7449976939) (lf 3211601))) (node (node (node (lf 95117487743109) (lf 12080021511) (lf 95117487743109) (lf 95117487743109)) (lf 12819243183) (lf 14564384981) (lf 141303419363565)) (node (node (lf 118207768879251) (lf 116559775957036) (lf 118207768879251) (lf 118207768879251)) (lf 11585104751532957843482) (lf 9298154428528259072156) (lf 1720444884832075838)) (node (node (lf 10671579287) (lf 14362001475) (lf 10671579287) (lf 10671579287)) (lf 15369674949) (lf 57731139018789) (lf 3309863)) (node (lf 12282290339) (lf 909391) (lf 62129722712109) (lf 3244381)))) (node (node (node (node (lf 1335431) (lf 3359083) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 1728595) (lf 132507057823917)) (node (node (lf 927837191354318982) (lf 16912539772) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686381) (lf 14967070931) (lf 1666398938913718322)) (node (node (lf 32437539397651) (lf 138550545711156) (lf 32437539397651) (lf 32437539397651)) (lf 1135011022429913244) (lf 9371954918371161194702) (lf 3162371)) (node (node (lf 123705863954585) (lf 16107044943) (lf 123705863954585) (lf 123705863954585)) (lf 14564237449) (lf 13208364209916567371846) (lf 3309881))) (node (node (node (lf 11074117765) (lf 3375481) (lf 11074117765) (lf 11074117765)) (lf 59926403915789) (lf 51132995510293) (lf 62129856897071)) (node (node (lf 14027071633) (lf 126454038577176) (lf 14027071633) (lf 14027071633)) (lf 12617949348) (lf 68725987057741) (lf 16980599019)) (node (node (lf 18143888187405) (lf 12482773050) (lf 18143888187405) (lf 18143888187405)) (lf 140200551866551) (lf 141302345490649) (lf 3547567)) (node (node (lf 15235080355) (lf 131955757547606) (lf 15235080355) (lf 15235080355)) (lf 1925325) (lf 7584161893) (lf 3342661))) (node (node (node (lf 10268778629) (lf 3359103) (lf 10268778629) (lf 10268778629)) (lf 8707709974640019669132) (lf 1540282755446358038) (lf 9372022478413690945710)) (node (node (lf 46731190509573) (lf 125354795368476) (lf 46731190509573) (lf 46731190509573)) (lf 4362526745) (lf 123709890928797) (lf 139105067180221)) (node (node (lf 1302559) (lf 14227767360) (lf 1302559) (lf 1302559)) (lf 1630403) (lf 6778806307) (lf 3408153)) (node (node (lf 12148056197) (lf 139654083887216) (lf 12148056197) (lf 12148056197)) (lf 14027432133) (lf 16040960235) (lf 3391829))) (node (node (node (lf 112711552966797) (lf 12483354682) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 14564384921) (lf 141303419363505)) (node (node (lf 100615985488019) (lf 126455380754476) (lf 100615985488019) (lf 100615985488019)) (lf 1126004373065261226) (lf 69825498701915) (lf 141304358756543)) (node (node (lf 14966579351) (lf 15302418532) (lf 14966579351) (lf 14966579351)) (lf 125908377182341) (lf 13134550210374361710628) (lf 3326251)) (node (lf 15503646887) (lf 1958095) (lf 68727060930661) (lf 3408225)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (lf 32438747488291) (lf 6107619411) (lf 139104127590605)) (node (node (lf 3288473609) (lf 98966247473176) (lf 3288473609) (lf 3288473609)) (lf 3959857203) (lf 16846119067) (lf 16779067602)) (node (node (lf 10404369013426501148690) (lf 12214362166) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823350956091) (lf 1843297) (lf 3227907)) (node (node (lf 123705863905425) (lf 17046683727) (lf 123705863905425) (lf 123705863905425)) (lf 1044953874094915720) (lf 13208364209366475784230) (lf 3522875))) (node (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (lf 11068532859376786243596) (lf 12544200348022960848916) (lf 110621361578709332567638062)) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (lf 4228309031) (lf 51132995575837) (lf 17114816731)) (node (node (lf 10478164982626875768844) (lf 116560715481146) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 140200551833759) (lf 123709890896033) (lf 3211535)) (node (node (lf 55528357404707) (lf 126458870415456) (lf 55528357404707) (lf 55528357404707)) (lf 1925315) (lf 16175145191) (lf 3293511))) (node (node (node (lf 1187977) (lf 3473791) (lf 1187977) (lf 1187977)) (lf 7449485359) (lf 122609976631447) (lf 62129856946225)) (node (node (lf 1237015) (lf 139648446742556) (lf 1237015) (lf 1237015)) (lf 532533) (lf 139103053717709) (lf 1153060609606910172)) (node (node (lf 6375596059) (lf 15435874368) (lf 6375596059) (lf 6375596059)) (lf 55531042086981) (lf 15772459235) (lf 3440925)) (node (lf 8412526040113556504708) (lf 15906480325) (lf 16040943843) (lf 3539285))) (node (node (node (lf 253969) (lf 1105999) (lf 253969) (lf 253969)) (lf 1450033) (lf 15101272217) (lf 9445818464107210014928)) (node (node (lf 7896026205551422750854) (lf 102266661453876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399665325) (lf 69825498701855) (lf 1153061709118554302)) (node (node (lf 35736342749213) (lf 16913031292) (lf 35736342749213) (lf 35736342749213)) (lf 12027736546106338197510) (lf 125909316706469) (lf 3440943)) (node (lf 11879637157) (lf 62128917192721) (lf 68727060930605) (lf 3375461))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 286725) (lf 286725)) (lf 96768164659336) (lf 14027432081) (lf 132507057873125)) (node (node (lf 9961593105864873607174) (lf 15033171975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695672337) (lf 6376087579) (lf 9445818463007429755056)) (node (node (lf 87971199107208) (lf 13893009460) (lf 87971199107208) (lf 87971199107208)) (lf 139100906021021) (lf 140202833862875) (lf 141304359002337)) (node (node (lf 53328528777233) (lf 14362992726) (lf 53328528777233) (lf 53328528777233)) (lf 13356277897) (lf 1044961022799544484) (lf 3473717))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (lf 129205167038635) (lf 14698602707) (lf 9298240007368015970476)) (node (node (lf 10805715085) (lf 13087473688) (lf 10805715085) (lf 10805715085)) (lf 3557187605) (lf 53332555816989) (lf 8389615707)) (node (node (lf 120409073885339) (lf 117659958689846) (lf 120409073885339) (lf 120409073885339)) (lf 69823216705583) (lf 12986944728738600452128) (lf 3326211)) (node (node (lf 2885984291) (lf 126458065109076) (lf 2885984291) (lf 2885984291)) (lf 745551) (lf 1044962122311188646) (lf 3440961))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (lf 130304812916909) (lf 120960776315090) (lf 140203907735727)) (node (node (lf 115459056910483) (lf 10469531676) (lf 115459056910483) (lf 115459056910483)) (lf 12752183462) (lf 139103322218715) (lf 1711436586065690716)) (node (node (lf 121508719730829) (lf 131953878499386) (lf 121508719730829) (lf 121508719730829)) (lf 4362592289) (lf 9445746397716005191840) (lf 3391763)) (node (node (lf 11611185315) (lf 131956697071716) (lf 11611185315) (lf 11611185315)) (lf 7315529805) (lf 1908965) (lf 3342667))) (node (node (node (lf 42334217805837) (lf 10469212167) (lf 42334217805837) (lf 42334217805837)) (lf 91277957943850287122169894) (lf 972895731106496662) (lf 13577312605488242360368)) (node (node (lf 84023517438318590189256710) (lf 13087637548) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638576050203) (lf 8265136760400524181660) (lf 2089087)) (node (node (lf 10805829783) (lf 1695939) (lf 10805829783) (lf 10805829783)) (lf 14295867589) (lf 8634112179769926238370) (lf 3211553)) (node (lf 10846928735012479320070) (lf 663631) (lf 1941613) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 127555161342088) (lf 16174948497) (lf 139104127639725)) (node (node (lf 1433759) (lf 15435874311) (lf 1433759) (lf 1433759)) (lf 132503030849709) (lf 14832853203) (lf 811091)) (node (node (lf 118757994471560) (lf 125356405981236) (lf 118757994471560) (lf 118757994471560)) (lf 139100905906333) (lf 140202833862815) (lf 141304291885280)) (node (node (lf 87045020344130017658339344) (lf 15302516836) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 14564335813) (lf 61029942616163) (lf 3408183))) (node (node (node (lf 78582687194285503361908741) (lf 3391859) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1053944579064430763) (lf 1744981) (lf 62129856929895)) (node (node (lf 11879456905) (lf 117657945423896) (lf 11879456905) (lf 11879456905)) (lf 1540277) (lf 53332555767885) (lf 8255266875)) (node (node (lf 981886983952629915) (lf 131953610063926) (lf 981886983952629915) (lf 981886983952629915)) (lf 96111964126363120197550110) (lf 123710025212113) (lf 3482023)) (node (node (lf 11208532131) (lf 123159664394326) (lf 11208532131) (lf 11208532131)) (lf 1695949) (lf 62129454243941) (lf 3178821))) (node (node (node (lf 84122371432581) (lf 3473789) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488486564) (lf 1761367) (lf 140203773452463)) (node (node (lf 46732801122323) (lf 116558702215196) (lf 46732801122323) (lf 46732801122323)) (lf 4362526773) (lf 139103053766813) (lf 208915598770268)) (node (node (lf 8117414157133615939724) (lf 1597504) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 680003) (lf 1859683) (lf 3227927)) (node (node (lf 12148121765) (lf 138553901154406) (lf 12148121765) (lf 12148121765)) (lf 5167947789) (lf 7315742763) (lf 3244369))) (node (node (node (lf 95118293082253) (lf 12080701492) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 119311441764505) (lf 132507192107217)) (node (node (lf 100615985504407) (lf 117659287601196) (lf 100615985504407) (lf 100615985504407)) (lf 11585104749883086422042) (lf 9298167940976408625308) (lf 1720444884831944766)) (node (node (lf 12819095707) (lf 14362894422) (lf 12819095707) (lf 12819095707)) (lf 14295801989) (lf 59930162274341) (lf 3326247)) (node (lf 15503515811) (lf 1712335) (lf 68726792478821) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (lf 32438613270563) (lf 5839167571) (lf 139104396091597)) (node (node (lf 1187857) (lf 17046757502) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 16846151899) (lf 2056419)) (node (node (lf 50031738724379) (lf 139650057355316) (lf 50031738724379) (lf 50031738724379)) (lf 1135011022429847708) (lf 8265145767599913156766) (lf 3187075)) (node (node (lf 88521223381137) (lf 16107823216) (lf 88521223381137) (lf 88521223381137)) (lf 1044953874766020804) (lf 13208364209916567371814) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3408249) (lf 13221601413) (lf 13221601413)) (lf 11068262641749675245580) (lf 1531274456545771588) (lf 69826572574767)) (node (node (lf 14027202705) (lf 131951596797976) (lf 14027202705) (lf 14027202705)) (lf 1499191) (lf 53332555702301) (lf 16980599003)) (node (node (lf 10477894764999764770828) (lf 13087752250) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 140200551866543) (lf 141302345490593) (lf 3383707)) (node (node (lf 15235113123) (lf 138552827412566) (lf 15235113123) (lf 15235113123)) (lf 1794255) (lf 132506789404901) (lf 3211591))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (lf 8707709976289488437388) (lf 1540278906820018198) (lf 1974385)) (node (node (lf 46732801187861) (lf 126454307012636) (lf 46732801187861) (lf 46732801187861)) (lf 532535) (lf 139103322218701) (lf 141304224653501)) (node (node (lf 2214846487) (lf 14362001472) (lf 2214846487) (lf 2214846487)) (lf 1728707) (lf 7181492323) (lf 3195163)) (node (node (lf 15369412773) (lf 139654889193596) (lf 15369412773) (lf 15369412773)) (lf 14832771277) (lf 15906726115) (lf 3424597))) (node (node (node (lf 918820095555379332) (lf 524295) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226791) (lf 15101272277) (lf 141303419347177)) (node (node (lf 118209782145171) (lf 131952938975276) (lf 118209782145171) (lf 118209782145171)) (lf 1126004373065261210) (lf 53332690034719) (lf 140204578824383)) (node (node (lf 14966841503) (lf 15435874371) (lf 14966841503) (lf 14966841503)) (lf 8412670172895966150788) (lf 13134568224772871192612) (lf 3440941)) (node (lf 127005875298467) (lf 1712209) (lf 62129722662989) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 10994736874783114616866) (lf 5839151123) (lf 139104127590573)) (node (node (lf 5435957257) (lf 100065759117336) (lf 5435957257) (lf 5435957257)) (lf 3959873587) (lf 9224371956933029675162) (lf 3080296)) (node (node (lf 87421711769747) (lf 13087719478) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956087) (lf 53332689952801) (lf 3252619)) (node (node (lf 725166411895472272) (lf 17047347326) (lf 725166411895472272) (lf 725166411895472272)) (lf 1044953874766020744) (lf 131407143526567) (lf 3277119))) (node (node (node (lf 319495) (lf 3506553) (lf 319495) (lf 319495)) (lf 103915728511147) (lf 1531274456545656852) (lf 132507192090855)) (node (node (lf 1812127763) (lf 98966515908636) (lf 1812127763) (lf 1812127763)) (lf 4228309015) (lf 68725718556701) (lf 17114816699)) (node (node (lf 103914654638235) (lf 117660227125306) (lf 103914654638235) (lf 103914654638235)) (lf 860289795624386718) (lf 141302345474209) (lf 3244303)) (node (node (lf 55528894275619) (lf 131956428636256) (lf 55528894275619) (lf 55528894275619)) (lf 1925339) (lf 16175145191) (lf 3342663))) (node (node (node (lf 1253513) (lf 3506559) (lf 1253513) (lf 1253513)) (lf 7449468971) (lf 118211661586583) (lf 62129856913489)) (node (node (lf 47830433718291) (lf 98967589650476) (lf 47830433718291) (lf 47830433718291)) (lf 434201) (lf 121510330736797) (lf 1153060609606910140)) (node (node (lf 4228112407) (lf 16107044928) (lf 4228112407) (lf 4228112407)) (lf 46734412128261) (lf 15369789603) (lf 3473693)) (node (lf 1368103) (lf 13758931085) (lf 16846282987) (lf 3359063))) (node (node (node (lf 385041) (lf 1695879) (lf 385041) (lf 385041)) (lf 35737416622125) (lf 1008925627905638552) (lf 9445818464107210014896)) (node (node (lf 1253401) (lf 12080119860) (lf 1253401) (lf 1253401)) (lf 103916399665309) (lf 69825364451415) (lf 1153061709118423230)) (node (node (lf 53328528793629) (lf 17047249022) (lf 53328528793629) (lf 53328528793629)) (lf 15503909063) (lf 130307497435301) (lf 3178801)) (node (lf 11208532105) (lf 12396644407632502292496) (lf 68726792429645) (lf 3391845))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (lf 127555161342116) (lf 132506252353741) (lf 139104396091627)) (node (node (lf 1302673) (lf 15033491552) (lf 1302673) (lf 1302673)) (lf 11215908654132681342992) (lf 6107586587) (lf 1007715)) (node (node (lf 118757994471574) (lf 116560312827956) (lf 118757994471574) (lf 118757994471574)) (lf 103915996946589) (lf 123710025195679) (lf 141304358904033)) (node (node (lf 53330676293661) (lf 15033172047) (lf 53330676293661) (lf 53330676293661)) (lf 14564335815) (lf 1062975421309026468) (lf 3506485))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (lf 129204361715875) (lf 14430134419) (lf 9298226494919463764140)) (node (node (lf 11879456909) (lf 10201194520) (lf 11879456909) (lf 11879456909)) (lf 3557072917) (lf 68725718605909) (lf 8389615675)) (node (node (lf 102815008776339) (lf 123157516910646) (lf 102815008776339) (lf 102815008776339)) (lf 69823216705567) (lf 1585320401457250336) (lf 3350935)) (node (node (lf 3422904355) (lf 131955623329876) (lf 3422904355) (lf 3422904355)) (lf 876623) (lf 1071984270166769830) (lf 3506497))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (lf 103915460010125) (lf 118761551708356) (lf 140203773485287)) (node (node (lf 15944596496403) (lf 13087506460) (lf 15944596496403) (lf 15944596496403)) (lf 12752183446) (lf 123709890977949) (lf 208915598884972)) (node (node (lf 846764701413228684) (lf 138550948364346) (lf 846764701413228684) (lf 846764701413228684)) (lf 1441187619047604256) (lf 9445746397716005126304) (lf 3522835)) (node (node (lf 12148056227) (lf 138553766936676) (lf 12148056227) (lf 12148056227)) (lf 5436448781) (lf 1974505) (lf 3457357))) (node (node (node (lf 9887797121270329483268) (lf 10470088732) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702699) (lf 999917878962077846) (lf 13577312604388730732592)) (node (node (lf 87421443301523) (lf 11543371820) (lf 87421443301523) (lf 87421443301523)) (lf 11585104751532957909034) (lf 9298167940976811344028) (lf 69826438225983)) (node (node (lf 12819112095) (lf 14227767363) (lf 12819112095) (lf 12819112095)) (lf 15369609413) (lf 1876069) (lf 3359011)) (node (lf 10847144907794593103878) (lf 647239) (lf 62129722712165) (lf 3539287)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (lf 127555161325704) (lf 132506252353681) (lf 139104396091621)) (node (node (lf 1695903) (lf 15436144742) (lf 1695903) (lf 1695903)) (lf 16174686383) (lf 16846135515) (lf 811059)) (node (node (lf 1269787) (lf 126455917625396) (lf 1269787) (lf 1269787)) (lf 851282596235411612) (lf 140202699612375) (lf 141304291786976)) (node (node (lf 88521357631641) (lf 15435874383) (lf 88521357631641) (lf 88521357631641)) (lf 14027366537) (lf 61029942616135) (lf 3424567))) (node (node (node (lf 11074084997) (lf 3424627) (lf 11074084997) (lf 11074084997)) (lf 1053944579064422562) (lf 51132995624981) (lf 69826572574827)) (node (node (lf 14026940553) (lf 123155503644696) (lf 14026940553) (lf 14026940553)) (lf 1482916) (lf 68725987057749) (lf 8255135803)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 105015911309487) (lf 141302345490653) (lf 3514795)) (node (node (lf 15235063971) (lf 125358687682646) (lf 15235063971) (lf 15235063971)) (lf 1679555) (lf 7047274597) (lf 3195205))) (node (node (node (lf 9731907717) (lf 3506557) (lf 9731907717) (lf 9731907717)) (lf 8707655931444491223180) (lf 52232641372183) (lf 8855513644349823500462)) (node (node (lf 46731190542357) (lf 117658213859356) (lf 46731190542357) (lf 46731190542357)) (lf 3691421721) (lf 123709890928845) (lf 141304224768189)) (node (node (lf 990895282651873420) (lf 647232) (lf 990895282651873420) (lf 990895282651873420)) (lf 811075) (lf 6913040483) (lf 3277079)) (node (node (lf 11611185285) (lf 139653412798566) (lf 11611185285) (lf 11611185285)) (lf 7315628109) (lf 7449960491) (lf 3342673))) (node (node (node (lf 112711552868493) (lf 12214255623) (lf 112711552868493) (lf 112711552868493)) (lf 11745452199) (lf 15101272279) (lf 132507192107185)) (node (node (lf 118208171548823) (lf 123156845821996) (lf 118208171548823) (lf 118208171548823)) (lf 105016045559963) (lf 1826911) (lf 1720444884026638398)) (node (node (lf 14966579355) (lf 15033983072) (lf 14966579355) (lf 14966579355)) (lf 15369543813) (lf 13134568226422340206660) (lf 3195179)) (node (lf 12282355879) (lf 1695943) (lf 59930565189677) (lf 3342687)))) (node (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (lf 58826892337187) (lf 6107603027) (lf 139104396091565)) (node (node (lf 5435957261) (lf 85772107743256) (lf 5435957261) (lf 5435957261)) (lf 16174686353) (lf 14967070875) (lf 2056403)) (node (node (lf 10404224882845128286226) (lf 102266795671606) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1564735) (lf 9371954918371161129118) (lf 3195139)) (node (node (lf 123705863938201) (lf 16912449615) (lf 123705863938201) (lf 123705863938201)) (lf 972891882010476680) (lf 13208337187768711561254) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (lf 11068532859376786292772) (lf 1531274456545771540) (lf 69826438324327)) (node (node (lf 7674638256168252833928) (lf 138548666662936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228309043) (lf 68725987057693) (lf 16980598971)) (node (node (lf 10478164982626875818004) (lf 12482895930) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 140200551866527) (lf 123709890961617) (lf 3326221)) (node (node (lf 1017906985415508131) (lf 139652339056726) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 1925327) (lf 15638257893) (lf 3227975))) (node (node (node (lf 10268844169) (lf 3408255) (lf 10268844169) (lf 10268844169)) (lf 3288719403) (lf 1540282755446259734) (lf 62129856946281)) (node (node (lf 46732801122309) (lf 131951865233436) (lf 46732801122309) (lf 46732801122309)) (lf 450585) (lf 123709890863261) (lf 141304224522429)) (node (node (lf 4228128799) (lf 15033172032) (lf 4228128799) (lf 4228128799)) (lf 1859779) (lf 6913024035) (lf 3326235)) (node (lf 15369281669) (lf 15906513101) (lf 16846266603) (lf 3473749))) (node (node (node (lf 918828891648401540) (lf 1105984) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 123709622493337) (lf 141303419347121)) (node (node (lf 118209782210711) (lf 139649520484396) (lf 118209782210711) (lf 118209782210711)) (lf 1126003273486385306) (lf 69825498701911) (lf 140203773386943)) (node (node (lf 8191210140627843104918) (lf 15436636262) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1630279) (lf 13134568226422339960868) (lf 3457325)) (node (lf 127005875364007) (lf 62128917192781) (lf 62129722662957) (lf 3490145)))) (node (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (lf 10994736881380318601250) (lf 14430150867) (lf 139104127393965)) (node (node (lf 3288604689) (lf 102264782405656) (lf 3288604689) (lf 3288604689)) (lf 3959840803) (lf 1810525) (lf 2056315)) (node (node (lf 102815008792731) (lf 12214460470) (lf 102815008792731) (lf 102815008792731)) (lf 69823350956079) (lf 1585320401457348688) (lf 3260675)) (node (node (lf 1008894837821505680) (lf 117661971955796) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1044953874766004360) (lf 131407143297191) (lf 3350935))) (node (node (node (lf 581639) (lf 3539321) (lf 581639) (lf 581639)) (lf 95119232770189) (lf 119311307530437) (lf 140203907735787)) (node (node (lf 82814444134824463330082835) (lf 100066027552796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11437260579116744491030) (lf 68725718491165) (lf 16846250171)) (node (node (lf 103914386186381) (lf 123157785346106) (lf 103914386186381) (lf 103914386186381)) (lf 1144019321196232862) (lf 141302345441441) (lf 3260687)) (node (node (lf 55528894341157) (lf 138553498501216) (lf 55528894341157) (lf 55528894341157)) (lf 1053962173398220994) (lf 1908967) (lf 3162443))) (node (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 122609976533143) (lf 62129856716849)) (node (node (lf 47830836371475) (lf 100067101294636) (lf 47830836371475) (lf 47830836371475)) (lf 532505) (lf 139103053717661) (lf 1153060609606779068)) (node (node (lf 6375596055) (lf 16912449600) (lf 6375596055) (lf 6375596055)) (lf 55531042021381) (lf 15772475619) (lf 3490077)) (node (lf 56628003266595) (lf 15906611405) (lf 16040943787) (lf 3408215))) (node (node (node (lf 647185) (lf 14228185172) (lf 647185) (lf 647185)) (lf 62125695688749) (lf 1794139) (lf 8892402629997261095088)) (node (node (lf 10330320810210796666888) (lf 12080144436) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139100906021045) (lf 69825364418591) (lf 1153061708313116862)) (node (node (lf 53330676293663) (lf 14227767375) (lf 53330676293663) (lf 53330676293663)) (lf 8486466157489704943750) (lf 1062977070778040516) (lf 3309873)) (node (lf 15637733541) (lf 12396716465226540220432) (lf 68726792429613) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p2480280 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c0e06d8049012a026404d8afd020a065c539818f1342255c4c4888708760b5404987d3124e1ca40f787a305862c0618b834695fb012404c809d01b60014025807b14e6233421d87d30e521fcc57e8aff85aa230a57ec0db00060004071874b0e321d5408c8525154a234254cc4af1531045e025811715b3226c16d88a08a4b12142418524822f2b6447e80db0092045c5424afb88f2254a08bc00300f60014000804b05a2038c3a587190eaa045c14d802300421dbc21d4ad9800a036c04e8099009601ec024800300020b5416d80e3117a1d2c38c8755023212142418a2f121614943f987290fa62b6421dc005009601ec01080250006000454880e50e961c643aa8119090e120c21d4ae994a22112568c20d035a083a559c1ef01252aa6147820c94e30a4c0e8820e945f11ec0cb810a8edf28bc154475f8392082a002c04b0046009456880050b5616fc2e288b3156622c2002c04b15a22ba444d800510c6229408780db15851d7616a889c843f183c2c0407d8526185c342400580962b4445580050042009404c809d15522a54457846f115a105421c87d50e561dd43ad87d10e6a214c574889b0136025403d8023003e0124001800100fa102457c8899047608d43af813b0bca0f3c24f84bd0cf629c445b862b0e321b6c3a5869f0d62038c45c831d0dd501f616a8af511390016568804b004a008404c809d155222ac54a88af15d2226c097809b012a01f403d8023003e0124002800300020b54071889d0e961c643aa876f15ea102457c88990ebe2bec24f813b0eba1d6410f872902361e8c172c2e5068d2bee2a0854b02d206723afc7070e1222e445b84bd0d4204ec3af86c895f3073457bc293041d2bd606d88b515ea0b0c105820d04d6073414c4af59152218c06d81f303de22cc04985b115de22e43188af38cca20964128af18e5620dc34e4aef86760b1a576c3db07b21b6a575c1f304152ba616d8aa895cf11ec23989a1152226b2572c6b10db52b8e0e682ae95872b0c1574ae18d7a0be256fc37d08c92b7641d8a0515792b6e35085ff0d8d2b465548049004a008404a8099013a036c5684ad994e6241a568cad102112b5e0f5801a95a311ec539812f020a067c0b382c715a12b5616a88f895a32b44569c2d512452b4654a8acf85aa249a566c4bd15971a9c3644ac98faa20e43ad4aa980962aa44504ac785a222723bbc23b0eee1b1a562c82910992b0e53b89e695832af44ac4abf85a22462553ca85152a2a9a55ec54f0b5e15ca396c72d10012aee00d8ab986a20d4c1cd4ab7849609341f180748e5f1cbc41e4ab5900220a43eb475f8ebe1fe44274ab38a9e15cc558c7fd155f1ca441a869c9553012400f80250042026406d8aa8955b09ac555c16701251e160f582c88e5b0aa4396878495532a1453f8aa792ae2a9623d81088e671ccc3b04777909a20a43bb4a7f94fe2a0a4f9c9f30ff92a8e4118aa190921ff20edc20f041a06b40ed4a9f838e0aaa54ec7fd0e52208c3334a89951210f254dc72915331fcc294475188421112391c7230ea12a5e1ce839b07a60dd254aca8309622a22549c72b0fe92a4620a84388ebb08d409d877710521d72547c5ab0b7e15cc2a788b2951b11e40854a8b8e96210c3aa4a898a52296652c87d2950f238c149895c950b29cc4a94a7f896229fa541c4b108792a06500883494ff1f54395875b027529c603e80050ede087c538496992d2006a53ec1d50b1129ee204839c94f321fc4c0809294ef108c062493588f20e6a3ffc8390ffd21ce49a8873003529d653983a9134529ce23c8108875317140ea820a843f0ea408a821e94e31f043aa807f00f6001c001811b14df08641d54a6d94a21fc2535c5630d3529a60b7812a94cf0c8c3764a658c6618b439dc08507561cec42187c094c70b14164817101f1298634c843f0b09297e26f86de94bb1ac436e47f78ff21fda52dc523108e296642487f294af285c411482194a22082405c8391015295607482c694a712c40c3852294a321544294a4f90722162526c839106d292e211869a949315642dc85a2948f1654522c8071065290e27b85229483137c370478f90721e3a51fc1f3058a16942d3855f04f2194251ec4531477216451cc8390fc128de210869a946b1ccc3c44a33883e1182518c6930d9220ac42a8844945f286c3c34a2d88461112515c4bd0d9128a60cd8092944f20ac3494a25882a12f421b4727810a1c9c3a14a23896e148a510c06d016d287e1498206943b1e0c4254a1b8e5e1f6250cc7a3142f21244234a1583aa0aba509c4290d3528462ca87fb100f2154403478b90aa1e2a507c5c3052e083c0578684941b06bc2b24a0b906e20e43d24a09827604dc03181130222281e00480850e2e210c39d471d80121c7438d4a05905220023d4c7330f51280e199830e940321243e949ff898a13541df49fd810e022419e49fb80120eac38d88310f851e0e395878293f30024393872493ef1a9c36349f5908e27ce424883493e30a4c33e49ef810a0a243bec73910821df24f6c1cd055527ae35c86bb077d27a60cc81910125279e0e381d3003527962de81f304190eee1dd801a93c70fdc25a852893c31294278852293bf0dac22149dd93b6270c2d889c493b716cc2d789ca93b324a42d9892c93af21c4169c2d510ed0b3616682d31135) (q (ReplayFast.packedGroup 6 0x7cc18b83330676168c10689330622024c3df829b0d4e0ba4053810f028d2e2e2d8869c8fa720dc41a88391092212c3e98b898d921a2421a4aaf882a11523fecaaf0ff92e1e1b785c50b112e161d783b909c52e0e3668b81955e211a312c3df0c4a0ef427144ed83e219342d144e789da0ec427346038c061b225bfc5df04552df60e2822304952dee14b805b04192de619d833901260a5c0ca8057020a0b041064b7785ba083c02e88a096eb1a843764b7380da06540a8471390821c4c00447b190621ec25b8c5b30d392dbe0f985a30de20b123d7c05d04191d96292851f0a4605541fd8363031a1ebc4218764952719042d047e195261f825b6c46508ce109428b4a9b9536211a5b5c80710892da625b86c896cf0b7c45c4b658f8a0eaa158c2fb05612d8e26f844496c311141c9844896bf107c235844496bb132424e4aab85920b1c13a8aaa96b705a424585310a2d2d660f782c4968f2d1c5a84b57900215c25aac05d07352d4e2aa855713f52d462578436969f0df453f85a10abe0efa5a6c689086d2d2e18382aa9693105421b8b478fb21fe442786c8968b1b2c04c84369687295c3334b4183d6298a3bec2870efa021259fc8010add2b160c0852890032b144004b3d810a1f2442087389647099c11649e78d62258459182d505be24c445c89e7055d2cee0f982c493db0c244f64b398d3a27cc3ba4a81950210da4f3c6b1112a25f403d86b70d6a1a5c4f380e9058e03140b6812c966f06e41574b358f860eaa599c83516192cc620a8434965f0c5c1624b238d622c8c48a4b2d8d2a2cae2e28580965303d41644b2781e20b1a592c47302150d9e1b3857e85db043c10882ec96471ac458f4b2181d2006a58fc2db12c12c760f582c4963701cc12a4b1984de06c411749ff8d2a156c4ff86da9453064c5144b1781e20b2258ac55906fa16dc2d24b138b72081a585c6a109ee12bc582c6ed15d21b223fec7fd108e2c0e2b886870d8d2a562648a9495eb21543ee479d8e7e206c3ce4ae78b6617cc552c69d13ea1b1a54ec1690162024a54ac42108912a3e31f8a858c0e19ea53fc503084a118253cc421088529d6147809280a7014c1b6839a94df19040f985a2945f0d645484a1d8b8e1a123dfc0b104da024a38ac7150f7e0eaa468c0f115bd1e8e31884f70ddd1dd62a785708eb70fec33347598b7e0dfa395c6a10d8d1ca614d82a9143a1b1a301c8391095149620a84528903153c2ca42418d560b9a09ac68b0dd90276322828f0d05026e0cb89568133212c025c8390fa9009602180e901da006c04981eb038a0a2c1024023847617c430183aa80430084049811f06620bd2010c221048100161108b048003012c00080051141007e2ae8580800b012c00080250046026c04e8525116e00142d585c70b8a22d445885f3153a2a3a002c04b0002012400f80210046025404c809b013a001429288b7090204d444b82db11360b5444e8af515f2226415682fd055e227c0ea86a7116217fc3bb47218f820eaa38cc2db055a226a292c0010096008400f80050132120409a889705b601ec44d44818eb21ca43d1804b0002026404d80db068e0b5418b82c71139090619782f2846b09040a640078662024a000c0db013a02640108025003e01243908001000e04140cb8a8512ae149403d895e800f2a14552895714fe230a000c72101b6027404d8099012a00840128049000228bc539800710fe221c292807b1125001e0848105031e28bc539800714f22b4c0f782c8800f063c0038093131214944cc807b86160ab2003c473000e149416a82ad061626d44978a9114ea1f4c18b87290f460d1a003cae70fa61ca43d182d5068e249c18b8a7480032c0c239847b0092036c3908a73000a027404d8099009601fc03d80230042009400f8007000600043ad88cd11a2233c2928a9111b21f4c3ea82d50e521cac15680e30fe61dd417f83090e96149c29488c111761c6424084ad046a1f04537475b826a1d643ad87290e561e8c3ea8b0b152a2b9a585c34705aa0c5c16389228e6b0b5445f47218e6a1c8447e887716152c4614d82a8961b16ac34e4b0b8092009401080231606025406d8b0b161a0412587c335066e024a586c18f12a2024c1728abe961711cc23c895312aa24cc548829b0edd2c264ac85b312b92c1e1918960960b047c0494721804a008404c809b01b60b6c581847908e6241c4848a910e421f4a581c04915fb036c0844ac384460bda553c41f08892a6619882c68e6b001406d809b0132008400f87351186012400f80250042026404d809d01b6001439a8aa6951313dc3764a7583de0b0a39ac7350f730b6c45e473585b61cd23aac28b01251cd609a87590e430b5439488f90f460d1c243c317058d10ee19982c685cb07bc19782c2822f1a6422240058096121c04c80db021e045c002889710c6229404d8023003e2b0c455843b0fa61f54394872b0f461dd415682fd060e227c44c88a105ca08d2292c4af1511121e06d81170092026404e8afd1606121c16a8a8508760ab43e9830b0e522a644af44879606036c024811715fa04242398a73004a008c04a8099013a0014082818f009601fc03d800700060004071874b0e9e1c6439087550f72046424384850a4a1fc43f987350e521f743e987fd087629e44cf892308a207bc1bd8abd14e9) (ReplayFast.packedGroup 6 0xce14887ee803b2afc019801d10ee1b0c2168ac709ce0b74450853903361fba2e7c1cf040914e655f8033003a21dc361842d158e2de43f7401d803a09ac18b803310ee1b0c2168ac7157e008c54382910dee024c4b0833102e21a844a4884510aa214c189c6eb0c62256c125c1f30591007601988c301aa1b0c2168ac709ce127c151853912660c4c16e88a1003a21dc0bc8a2904e22b2c42887ab0ec21e2409d8b1100be06e4125401d8a7224cc353829b0d8600cc1518313062e230c06a8877129621d42168ac7157e008c24f8b790dee2584565884510a221543d5879510a61e2417382e90dd62c4410881a50b9e097408981b9043a2adc3b8801d0e392cce4ac884703a22124599820e96f31b0c216803309ce2c8602b847b021914e618b803310ee1b0c2168ac709ce2afc24f8333065e0cc44b080930d421b24422884710aa212442988350dd60b744508a290c5621dc4a680570a722574318895b03e6081416481c5039e2c8229cc40f161a02dc29c8249041d00ce01982dd1142065c589c47b09d929c65c58b988a7319f429c867e94431afc11282f289c72e0436242c38086011416140338d8610b45108abf093e21dc01984e312661a9c5658847109220d416e88a11716256c0f98a7105160a4404980ed059129c60f98ae712b2074458944e390ee1b0c2168a21157e0b7445080070522138a019cabf0046127c4ae8b7912662b2c42382dd1092228441a8a870d3a16ac02e89e514e200ca5cccb3b12b52e161be895a96f321dc361842d14422afc01182dd11422a1c27180078fde0cbc00344e3860201b40ca8b9707aa138c248814693eb27d436547638b861a1227fc4ff09fa1cea0c6c085031a1ce4420876296df184c0e8858896b7191c37d4b4f93ea1b224a4c49f159610c44a44ad786fa119a563c3ad076a13aa3cec79d01091cfe40d873e94ab13dc5ba4005800a0942510c3ad076a138a3eac93f129213dc49e4765881a28821f0c3e10ec91ece0e7820e86eb0d441ba47258b7619043414625825e13aa2c6c05b016d10c635086c8879b1afc1df43a38d1a10c42b942a581d6118a13fc8371072212c366403392b216bc4ad4023957e00cc24f89610d421b244238849106a1a7424f803305ba09fc4b086a10d92212c41c87d5054a22842e388510f561de4422885510a620ac56384370d2610d406b80cd054e008c2b4895880471a84349854d004618944ad40238ace1a8434988a1129e252c4a688750b1a0c5c2ab80090e4a1e7c3d987c506c60e8c1e6802304f62952563c05d12a2104c20a895508e603c42318b5b0215163637686eb09de16343498413082a255423980f108c52ace20a8436854b1a44152843693d70fcc1f785a68fdf0b1c16280ed15651f7607481048ecb1a0c34283df0ba60efa13fc27f12b918960f98b3b0b46160e18b85018c561baa13fc49f0bf61b3442588390faa21443d58779108e212441a87f3108a215442987dd00660b74118842d0d8609fc2738b850c4a14043f784150d3a10dc21a8b7105a216ac06b82a706b2160c4f58931117201743b249eb8d4213dc374865d0a3d1d961a4812f03e6083413d823b079a1d9427b89608b0722bc443809b1372249c02e85590b062e6408247ef893e0b74361842d04fe14043f785bf12aa11cc1be8ad709c6208e246848b08c11fbe2fd86cd108e212441a82d1115a22745b881f3162a22c23a1c05d021514062fd86cd108e212441a850084ff127c2fd86cd108e212441a827f0a032e2c4ad427f85ba00cc13f805d10ee254423d85bf157e07cc106810d167609ac514427f8a36127c2fd86cd108e2124411884510aa214c45c8861114e1a844f588ad04fe2b1c459427f8c6216c437486eb0cc2198c0b080a304fe02143a1879f0fde1f3c28083a307f92b1e23788a9114a16fc1be8a7f15ae2d3c1df85db0b4a07cc5634ad787b20f541ca49eb8bf61b344238849106a1a84422885510a61f7420a869d16e20b442d585b111622274459855903e6168c2d2862b06ee1bac22a83170bbb036c16544ed80ba04321f0c35106a60e52019cb7905ba2afc5b78033114101e637f86fd07e6177416281f30c9d00ce43b89510462127c27680330a62066c5ce4033929a254443b8ad7021a14dc2958b9d052e2e5c1f089eb0dfa1be431f83bf098e01e40198105058208125cec6f70dfe19145c9809295af015c02886f7058e0b140748ad68def0ce419d809289db21dc4a8823112ba17ec3668847109220d434e85ab0b6616c44ac895b0ab207cc59d805d08f613b42d1820d14521bdc14c840b0a912dbe24f870712ba17ec3668847109220d434e85ab0b6616c44ac895b0ab22dba5cdcaf510652e5e02b80b6971f170c5c6c6050ab616025bcc2dd085a1b0c2738b85171a2e3c4508abf10ee25445cb8b78973307240eb8b2096f3170c43b895116f2295643b805d16ee2b440eb8a5500352e5e14b828f01262e5619d8b9381da0b1a5c8c3f307da1a0a5c7cb8d093e0b7445089590bfe1b3416888471232212441a869d10ee25442d585af12b607cc02e820d16f60a3c049833b05892e36361842d09ce0b7424f88a112ba17ec3668847109220d45c68b7112b12e362fd86cd108e212441a884510aa1e5443b895104621b0c151869d0b5616c44ad855900ba13b416889191676))) (q (ReplayFast.packedGroup 6 0x6a3f2c8870fc91f6644987d88f8f218c3e347c590e21f123e1c8770f851f0643687c08f7f21fc4b447bb91061efa3dbc88f0f751ebe43387b68f57222c3d7479f912a1eaa3cec8690f3d1cbe35a872e8ca70fbc32943bf90fa0efa3cdc87b0f350d4e023835286ff0fbc1bf437b90fa1e721a5c3e706950de61f3837886970d2c1bd437986960de21dfc879077d006600c83be801f003c1df4017802e0efa00dc97900351f964b7801a8fb325ec00d47c7914a006a3e2c91d00351f0e4a6801a8f83240400d47bf92da006a3ddc97700351ede463801a8f5f25cc00d47ab92fa006a3cfc8e500351e764b2801a8f37258c00d43b98772006a1a9c35300350d561aa801a875f0ebc00d435186a2006a1abc35700351e063cf87808edb1e7c3b647578f3e1d5a39bc79f0e6d02163f680848f2f1fb43dd4009903600223a6c8310e991e5641887b68e43210c390423f908608fa398c8410e6102fe3d580be805b1eac01647798f561de2349c8390d251d1e42487468e7b212439e473990921ce23c4c8490f2d1dee3fc87e48e8320a43a043d190520f423b4c829104d1d9e414880c8e8b21543a2448990aa12220d5c85503551a4e41786928e8f20b434945d1902a17423a2c8130ba11d0640b85d089131fa424443d18f8e0f42132c77b04c906ae3b381aa8e7b1da40d540bf8e8e02fa39cc745017d02163a080848e631ce4042471f8e7a0212016c7310059002638f800887c32e441f0477587d61f023b9c34f16a51d6655c8a968eab0d5c4ff473f8b8e2dea397c42116b9014e23c80528e371c0c54747178b5e1dd2329c3530eb10ea602e83a883cb00f40f240e38076038a0f3c03d03cd18ee1f5863a87ff0f941ff436386920d8a31cc3eb0c710d861a4836086f700fc1bd4379807e0de21fec3e507f9039601d80e4848f0ccc123465187e61efa327c3f1153910461f6841081f3010c07c40fb808603ea2e6c3f30c9d07e602281f88a2f0fc428b442b86aa10aa2b2c3f30ca114661ab8a0c8a2b0d5c2b2451387e21462241c3f10a2910be1f8851286ff0d4c1bf43cd87e6194a1d5c27316fd0cb6318848086272d34364421d843a1a72176c37d0b4109561be8b54849b1cfc04242478d7a1c02121c79d065908fe38b8008843b18c441b8a4f0dd50846277870083531eac3cd403390aa1e52002c005157e21dc4a880330162026c16e87ef1141026e0588aac8067026c0028abf10ee254416e80331141035e14887548137001455f887712a208c418b826b01ae230c25e82dd1142026c49986a71596211442a8a870522214c37b809312c203b418941a58aba06da06bc00504d621dc4a8801d0522024c0b681490486052a04dc00504d62afc43b895106622ada002c00509cd00963478570800f03d41634005800a24cc55f8025000e21dc4a8809b032a063c2578093159607bc4238849106a1a742d587ae804b00144998025000f230c25e80d5159621443d58789162206e40038b80804b001449986a705362afc4a7894b10ea0094108869d106620dc41f885510721eac3ca882b10961e2436486c70972069425381a901ae0334217869316a62e620d4c5e5000a24cc353829b157e007458881b9043a01b40d4421d90ee25443f741a982920bb412741a58d4e20dc41c884b0d9212e4363883310aa20ac3ca829b129e252c43a831705d20b9c24185cd075606943e180d7019a10bc41886930e3606a4004421190ee253400381cf038a006c074847b020d069618b86a7053621dc4a8894f129608c44198837107e215441c87ab0f2a214c425878905ce1b1c58882110bca17340dc81a5049e0eac03687c50dee1e7c4b087730dd6097410e4025800a24cc55f8957095e2b2c4238849106a08fc4a8894d14e21a744ae85ab16ee01743b281cf004a041211fc957095e2b2c4238849106a211442a87950d4e0a6c00e831705d2043c0a58149048e1a74003c5ab16ed001655f887712a20014003819b14520cbc3f7400792a221dc00388c3097a253411f87ef058e0b1405280ab01d207ac00d81cf0072083c1ac85ab0fa61a7211fc95702f21b0c18b81670666067c4b0870d01661a843648845108e215442488530fe620d437585290d3a18ac32e85ab0d062572003c195000d001655f800512ba08fc46184bd01aa093416382c501e207cc4aa895b082a2a045c5424d92ba21dc4a88333065e0cc44b080930d42015c3648ae7166508fe55f887712a200741808b73000d001655f887712a2253400e80051186035411f8957049a0b1416387ef03d603a4207801b00d62e5a126c87712a20cbc1988b21012508fe43b8951129a08fc16282c70fde07ac07880e900ae255400d8415039e2d4410787d90e5e2c3211fc87712a20c5c199832f066225840498b0b00ae25540788b24800b00141978331079a024a11ac855144d001611a8301049a0f340028073047e0952002c301000a05321e6c30116e5095617882f3024a0f3211ac3010c3218241df8125046a0bc2126c30104aa01b41264ac78d7e0bca126c30104aa093458d80710442088c112809300360efc08f80e7085203123b2c0590ec92ade14880928f830eac31c87c110862062011ca5110650076011801d11c5180e41b86a10c05252607b82c68ee3123c24586fc8ec32d6403c453980ae0432273c2dd1141) (q (ReplayFast.packedGroup 6 0x30be191888294af17cc52b4aa3954615c2616c2fd055930ae03d88be868b0d1452d4c2987b60dd2613c62b0b4d304e6098856984b255414188ec974f105427b8ba70c62077451e4c2392a60a0c4754c2192b60a0c4794bf79436212c5fb4ba78c62303c5d3880b01b6216416383170f45307e20a80cf097a17fc5a24c158d4213dc60a4c1d8a9e16b42b842bb857621e260dc4f715ea294429282bd1511197e32f8594981b30341678918981b0b646064c1987e60fc437c4c178ba60f3260ac4b70302296a609ca1715b52e9e27b8631181e203c405877b10b22e9c2294c11853a0c8c15f4b6b8be618c45b58c0f8a9e16b42ca42cf91fa0b3c4504c0d859a23e2605c05b041d05ae0b580f88713168c1c485a8981311e422548398d4218c43958a57108a0d0c41c4025804a0aa2018c03106e9301e10380ad041530160c386a1180712dc52d4b698d422da2600c55903ae07241a985a49063232c4184bff8b7e0df42d34bfd8d6e1b044c04bfb84e209d40db4bf983960aaa5fbcb4d0d8910e621c868d0add129625284f30a452fd616d8932918b15444624b5781da0b2a3d6c0e914e517e65ab8ada895712ac2fc47138e261eb41b04bf381da042a5f8c10d02ca04225f7c1f3041a0434084816514e9096612d82590b292fb602e820e97d706f438e4be989c218543704be78c7a157c1764be58c7a157c2d14be3979e1b1a5f0c6410df205d437d4bdf87ea1a0a5eec5c70d052f6e02d839895372a6c36645f18d4617c43634bd98dda29b42914bd790ae2a842b7482190f218c44104bd595ea2aba5e9c6311289128e25185f98d4a1b22259c4b30bf21b321e7c6c90d8e0f3c2518b348fc31f8428f4bd181b60b225e7c6870add2d0e5a186cc979b17ec3664bcb81660e5a2f4c5e90d461b1a31ac6350c5e1cea5a3c415095e2d1a52dca5b0d912f26018803704152f1e0c08a22978b285c3664bc383ba16625b5cb6b0e5502ee05d80e28fc31f84228432d8b5a0cb25e0c68709c52efe40086cc977b0e5c5ddc3590add2c060bc8b0097731b7c33a86e08d53197c42386a90dd52db62338b6d02ea252252cca590a4528f616282c9062e036c51e86ee976f10542284bb5883e110a5d9c55f0d352ec62648444908f0fec42345758d1a15d25d7c6850cf609b41e64bad8bee198a5d5c6b509921b7a5d4c4f70a3d2e9e3448b78974b105421b845114021f7a55ac56f156a10d2439c1d3038e21ca5d1c1d30775087e2e1821e974311e42234a19922e1a9c49746938d26212a115c2830bf60d1c50c86c6836309bc0d8822a94eb0a5c53a42b1839a0ac25cfc359072d2e760ee8b2e973310241cf40df81be14925cbc36b0b0a2dfe34c844696f7192c37d4a578e56295c3314b7989ee1ba2480caf514a2114448086e895bf15bc346843494cb03d42138ade87ef199c33183fb07ee29920acc11502b1057e425804b086905560aa815f0a452dde14f85530e8d2dce15084190e8d2d7631f86b90df1231659a85530e39219643288c50e752d662dd8b538ac207d42d14b5191ae0c1c47a4b3d84f6198a599c3e507d2147a1a6c34d069210d2444c98b12e2222439d4b258c5a164a527c6890d5a1abc5278b6492f325b44bc85f50e410986331866704c22cf41fe49819332006400780170fb11fe64c087f89643183c36d4b1b8d661ad4421485595c22152586c8430c2a2572585c6170c3e2b1a570c60f0c362b1e4ca8019001e005c00d4855938a263430a8019001e215255cc9110c1e24323f4c7e911c52ade0c28528955b12842914a9d8616230a54bc4f50a452a3e3828703137919961f283eb0cc92a2e1e183c1087922ee184830b11752a063d8836290270d541ab869a8e2b2d9438a89f90f5a0a7c409836294e30f941f48526949f10dc1e48438944f0f042944a0d930e1c244c94a0792c21c0c4ae4159882e1284279848882af055c0ac86ec93ff0fac1f486e892fb0d341a7823492cb1aac27d896492f71aac19286350dd525e64b6857706b61c824bbc31b0dd925ce18d887e92df18c4374496d8bce15442b84969882e128421b4965864e1bb2410c8210cc5258e359860b0dc11fe600787f8929b18ac37d491d86161b7a421c951108520c6007883092030ddc31585a091cb0c7c190871e918f0ffc38a87c8914b1aac18d8a889093241442448958ba61732449c9210032003c00b87c491232a8c331488b819e12c421b488781861a6a441c6ab151121fe355887890fb2a24492487b8dd228ec22848798c621baa434c71f0f2a0d2a433c1af0d3520de007883690c713cc27d873a8a3b147433341ab842a155c0d5411991d223d430a800f0231215600b87aa90a7106421b48498032005c00787c09087006400b800f0f851fa636f86b50dc6187c3068951108600643f4484787ee1cea421c6df0dc61acc35a861f001d046600b80190f3902f605e811915160392420c37d0b421a64230483994a21baa41bc019002e21ca418c019002e1eba3fcc0190ff120be1098a06905b191c2d0482b8d2e1112406c0e9101a04141728057012520a61118ac70031209e2ad869a90370ccc570481787ba112240ac5510469204e2a98234901b108c073812701891fe600b87be8fdb0d44224422592a208940078951044608943f4c0170f85008618080208e531a9c394401b9122) (ReplayFast.packedGroup 6 0x8321dbc4950d350ed61b5844a875b148c1e1852685c726a446c84dd09962602123c4df0992136c418408f848e023c1f740918a2a1a6a047c951190624140488c870f2a26641238655076e0eb44f6808f12722ff417f86e105560754311408f848e25443ca899913da23a4141883f0f5220cc52882e3011e0ed44ce86b118321c144c4818700f6232a048c7951332320c4828951106629444c6899505aa2484047899d18321b5c156408f927225441238091011e1b944b9833f167626424cac939048e25444198a510f2a2664048808f0d62279c19f897313220b5459d8920931b1e5438a8998876b1e544cc83b5068d26161ac83988e8318bc3a043b5862e0c6c1da899c87f70fec55b48a9882a035421b48918d4e2b9a1f7cb8b0d3a26442d983ef1319180e301869c8b4317cc2d98c7c87e71a8457343ef87de0fcc2ac85b90b411e564a88795190d20de57888588f2b22443ca8a1513191e5641b8ae7048d1b0659b85708ceb0c1c15643f18bf61b1a1f6c4f70a490ed61f883f30d621c021bdc41308a5026621a80990d890c4657a80db08ad0bc60ea821e848f091c45482df12a1091e1f983ed05e2265433a867f048e11ec4a882d505b624844828311021203a415781d30f290c4610182ae848f0ed41f983ed05e2265433a867b0cfe1b041f883f316fa1c34123837b05260c421bdc2af03a6071c0fd837b0f4303a41644795838e0dea1dac3f307da0bc44ca86750cf619fc381870912a22b0c4c4827b133a25441da8091011e0edc1d682d505b60b7c490890511520bfc1858939067e20c418d8187068e1e8452888a5164e261238ac2ff0559062e0c587268cef11241c884448ceb171c4ca42f1932a19dc1da8b0b0e2a1e54309898d0bca0bc433a82931722081a41bc3b5076e0fc41d683f30d4e1a8441b824713392e460e68bfa85e30bc44c885af17211e564ca8677076a2c2c38a82930bca0fb41f987950d0616ac5c8caa50d3e1a8460c899c8f2b265433b8613076a2c2c38a8675190624143ca88351722248416b8af900ba22a25c8c98d03e631fc4c84795942e179415889f7127119de4a88891132a2e4433b89990daa0ab233bc6750cee0edc1d686c30c4e07544a88bed0f292e464a88995190222442e38b9103f60aba643c2d5124132061db83ad1902189c4a88c8703aa2242643cc83055e2412640c99519021b04048808f190e1ac43818c18967316bc59c4c87867e0b12642cab10ae132066408b7c99070b6c4a84c8185fe2fee448895096fb2544561c2db055a24124f5c2ff0555224616d89048f2b0b7c45446c192420b544a842f18b7a27aa129c5af154905366068c670125035e4488c1c80431b041808013044600841788b7d0136071406b8253023e0532178c3010446008456182f08d830c043608223004200645618794905300744a9414d87be053235fc6bf0d7a1592039c26d0ac90086360830100e600844144ac3823e035e00980d716f921f64f98716868327cc60e424989fa1bb2010c22300261b04180807300da006458785630f2a1afc0b6802106822fec13c82490bc5214e43e8926814b1b741ef86de80ef052c0a780a500ed1b0618081250d822b0a068c0d1086d03260648852912318c44484c7f8b5e1a7263ec4af09c531ee37682630dd120360e987c48f2b1afc17b42a5884e0a92138cc0d058a06dc138833e8e2b186430489808d530f943544261807a0982332c011101918a625786a10d9221145288b7915ea105427b84511096012c21a884f0fee2a24131852502ba0fac01d85230a3e028438f879506960f0439887c90c620ffa310c621076618a21a4c3490e290986332826087ef19941fb4bef8b7a2fba31ac3eb0c69211e1f2884689ff0fa427f486387d2218a2c4c1d70b111c4e1a4871290cb23244324aab988a2aaa468c47311a130062dc8c009683004c5a041598d5e05620d5c29f0355173e14885ce987b171461e4c398b8a30e208ccb0b02312f9e2dd8be6961718345854ae18c162b82416c55f105920de49c883697fb1afc5fe4653808e194a1bfc04706fd2c9623d8b9893f3105c20c89f90f7a2d941bc8b2498f32fc407d4c77852619fa63ac4b70d9931ce043805701f6042a61ac2dd18e516262e2836f187a30d42c445cf80b6173a5ddc5e5177531ce16f88fc98e317142bf4c6f949a2e2a636c317110531ae2fd89c698d3202c42c887e94c731145314c6783de0cbc1624c65837e318e2fb8c1c98c315840f685a298bf0bfc54f4b41802a2d023a2c2190e89317621380f505920b1c06281ef02da0cfa62dc6a10dd531660e982ae981b0b240b882c4859b30341664c578d421ba262ac685182e1a0a5eac0db17a9314e35e83330df5314614e854f03c208540dd85970e7a20222e8c62d04321742627c415097a033c5a24c4d88561a6a625c77b10051cb62fb81bf0e5a3072624c423055e311e0e381d306a92a6e25b818715352e265008a1717112efe223844506b2127c5df856e988b010c02282c89887081c6038298988307bc19c82c4987f176c34d4c3d80aa0dbc1cc472b8c5628f2167c5fb0e5505ae060816a859b227416682ce987703cc5774c3980aa30de0eb820e986b0f5c2084c3387b61a12618c4af09ee1a8442587f510b21b1428f865916f11e7e0e381d30f3d295e31885ad14ad)))) (q (q (ReplayFast.packedGroup 6 0x5760e381d30f85038e2438ba312b6040c239895508f2254c20a805d09ee0a8c15a80fd020a05e44a388c30962148c3f887f3197e2bd45008525086e057406582e101c61c8c3c9494780ba3292243c1031746121c06d80f101d211e44a3897714da13dc2928af514721fc4419885914a61a7446a8ca70b5e18a438a8c9e95f716bc5c0494780f625dc4a38a6d855e26d60e381d30f7d251e27b8525147221644528629185a251a4bbc2af1287071c0e987ba8fab1fdc41e448782062e8c239847900ba121c4d289b109ee1f544a18ca5114a29b446a47d5934a1c54655448780ba11e45d1847306fe121c27b899f136a1f5418d8bd3194a233c0c384b112ee0c6c3558833107e20f452887a90fee25cc37583470a5226cc315827b07ea083c33f839903a6075461449b588f2267c61688cf09621c544da86a10d92212c52689778d3a16bc50a89ae890f017423c8afb0d3a16bc5d28ca5090e331c4bb8a15134525de4bb8a6d94da294a663ca1511a525de4528a151281121e243893d12ee1fc2652cc9d02092e966168ba50e2a32944d48c05119932963148c9f942a271a5d2c99f119e121c4d784b10fe6075450b82ab05fe10c44da4afb906620f452887f715f62e942438ca7114a294c49d4ba580f6330c0828ca5031e2dd418b8aaa95f720f43fb8835142e30b4243871515f626a45b488cc95f720f43fb8a530c522362243c99f14a6233a081cc9f020613dc23989548207327c5d1895b090e036c07880e901da040c57d895510ee149457a88330d3a2e2c2d585af12ba2564482806918721f0a243cc9f11fa2e8c4ad8cc7118611cc57d89550962035420a8ba5086e1f445008a51106a1a742c784870ddd331e64f8ba312b611cc4aa805d197620cc52884870ec932ee34e8b8b0b56257465d81ef155132ee43b8cba8ecb017443b88830dde1e8c5ba89330c5625744af82e50b8e331454c890501261d940ed840d0c1e19fa662c0511975327e64f847919811fb61aa87ec9987015c0ca810499830b6c483497794a225da65ec629122532ee0828c87831e321a64fcc9f01da03a402180db00ba11cc5d18cbd197620cc57a83ed194532ee34e8b8b0b5616bc16d890d122201a44828c390f81327e5d18c9e97a716ac34e883314a2171c5e984f70faa25cc4d94aab85862aac1654bd38b56171c34e883314a21bb437786ab17a5327e239805d193e328c65e8105058e0c5c27b8415197e05e465d8522997f1fc43fa8af514a2293422886ef0b1e1a7264fcc9f020932f616d890e997712c43dc49778d5625da655c6291399320635b8c80807700ec01f845699470b6c4844bfb99461b7a137c32f059609bc179404180822fea280c6ab0a012e8e6558c4503e60b241628c0d01e203a40818c27197216a413c8565055e071c5d14cb98ac231641ab4cb784f216a2601c18718052f7e13d8bde915312c44544cb192aa13dc0f98af514a232b43448bd108a532ae658895712c223f40f9847312aa32dc499829b0d5632b442b885d10b21dec526869d0b5611e44a9841519561d1c1bb854d0b4932de658895712c211cc4aa84f703e60b246228c0d011e036c0748103184e257423c85bf12a6301c2928c0115ea25644198b70996332c465ac2db121532ce2e787c099630b6c48a847908e624240f9890700ba16fc6578aeb041a20cc34e81f30592311460680e9120a300448885b3121932be27b8af517a21492656c1f3165e2a223b5c7970ed532ae27b8bb690d30f9c4344ca9807600fc5578880994f233c45288c0994b26d445289469947185c3874a3b89ee220c51d8524994307cc1648c0d0206309a039c5a50b4e157c0394c9f820232720a3c121028d32760ca88ca9937132c26e8848993307cc2b081c704e1325e3598bb2805f00bc01b8398991703c42368ad780ba0422532cc2712b907de23981f691a3136c288c00f0032322a1f7c6b90d7600620fbc0f106fa234453285b7162a2b5c4168425008a07dc0fa851106aa024c1f7800e992b10343924b5b8d722d6a649c051021905260f982ca814f029c0a449f18b7a27c2648c6bb0a1e1be2647c1750679323607581089917005c3e34c89820e04340778bfa990f06540494c83801e005c00c87aa99030c0c36e4c27920a279260cc4df08950a5614a8765832a1d9230ec67b016a19f22c3c61d0b0d2ff635d83708ebf311437b87ee80d307ac3af403983ae01a401c4bef8112067a026c04d0219016602c8bee97f701640494bef832a04325c8c4830e012df6028810896db0ddc6134b0f82be10c22d4c5a90ca6168a586c6470abe16a2413c6b9104d27a6222838308910b8e26d89e8848f10b412382e295871ae431f8700955707bc0494a758d760dc42c2438587160e145bf4a3f884e1a6a514c017003527a600b800f00321f921b8c37306e20efc4cec01700320d421f0c40d07c1266632085bb0cf526562dd8a9293231af434d498d92ba181c586498982d60bd24a8c6410b45053626d8842811f023c0a64021811e008249cc08f16d924860478bee920b023c53a400f811e003a00bc08f002d199604786648033023c00c409b811e026a37bc08f0ded23a60478b0e8fdf023c3f748cb811e2aaa3aac08f0ea920c60478a288f2b023c51f4093811e024a202c08f13d10fbe0278369080a0e7a1e1c0af016a) (q (ReplayFast.packedGroup 6 0x1d2c3a78721049a0fe455b496f8dd618ac43b81dd00ba2ffc4ad887912ba171c106894597e22412042c52904b60212442c7c5110a24e616a8952910b1f943e2881f11fa0ab454e82ff096224cc23983230d56255402e84f714762f6406d81790209207e16a87c48fcb0b443e2446783ae119a3e9c0db15ad1f1601c891912461f143e987e511f120364f688de8fcb1c543b28c2b030e12c448b86ab17b213dc49284ef054a1d2415747d380721aa23e2c03912321aa447c8c2b030e12c438a8765122e1aac5ec84f70eff11cc4924749838e2032354c2db1231119e0e487c482570bcc09582f6868b211c31c8775103e0fe4393412b82da04aa171c0ef08cd0a2635083450d422c12042c0a3010a1aa43bf828883171d6401b839a82ff13241714131826210d206cc17f03150026004874901b11e8e0dc8572813f027c3f24765863a0c6c48b40e3963e245201cc05d00721d9448a80e313aa1f4a3b2c039163d040e1fa8b9e8073038c01c81030e5701744ea80428207040c4ab887701c6254c3b2898703e632c44aa8c0d106613dc20a872b12b201745b88a648ecb017407180390206256c4ab895310ee261c1bf895509ee1d945d18939174e2572081c05d0072038c4ea8043020607cc6228c0d184e16fc3ca8aeb038e074c1a9404382120abc62c8043038e311c1a88446808b27541cd8759075201a41b7804506a1040e071803913aa31144c3837f17461d9408189b9137a26ec2c485b10c621a74419883b100e29443b48c0f12e6077449f8205011e09ec14886630bee23ba081c37f13aa040c27b87a3139226944e5888516e11e8e27b8939128a269c5c587a3106525165d389dd0d3a20cc52888a50c52251438a89d09273268c4e289dd082a18c45c58a3d106607744038a510b2a1a1c4b747659746171c3b2875903a6083a442c83d149a1fdc6188a5311aa01ec4e64765920a0a5c07688cb17e5040e4ea89768073040c071888500721d9449c8cb110661a7402e8b7c8ecb257c35080e312b61d944618b69096e2114425884f14a229343fb898706fe255427b86290d3a25bc28f89530b5e25741fa89a112b11d964ad86a110ee038c4c3837f12aa13dc3b280e901da01743148953174a2f0c4ee895d135b1a74011896e807322140718039127226b45848b6301b607cc65184f7193e20cc34e82db0b56244c3508cad10ba1dec229845708260ddc2d284450abe326a01cc885173a00e44d6cca309ee0b6c45e8c05122500e64428b9d01c63114584805d16c603b4074837f021a06540498c6700722f0c4ee869d1066294416d89ac96c732740834b0999460b6c65e8906910b038c442887716c624e465888330d3a01745844b7d90ee2c2608489d501da30046138b0896c723f4071895b173a0dfc4aa8b63118613dc43b8ba312b216bc34e8833106a2bd45288a011152254c56b80db01d203b42298bc30d1225bc4ae4b6389ee2d8a3b2c4f700ba32ec0858833032a063c5288aab062e1d925b1c05d10ee2e8c084895901b616bc34e883315ea1494229895308262d8a3eac7d50d3922165be8c191109327e27b8af514a2114c3448cac980307cc2dc8c0115d530660718c4512720b6c45e818703e60b2460682c501d2306402880570f82024c2b08cb6983307cc1628317059203a46068c27122216fc575820d180209ec4868a0b868e282c5b84b7d81c62214622893903e62df426f81170b523034162827900b2024a5bec1f305b624244838caf09ee1054419872b121a2dc4488805d184e063c5f9472b83e61cac524493983e603c449c8b290f0a2df41a94bc380ba171c482805317852fee02e8ba586d617141cd49c9938617141cd806906de1eda442c0e3139201744428ba506fe0b6c4878909117a16bc27b81870d3a20cc41e87f70a4e0fd43d1839d17df171c4884bd38b8e27025e1cad115752e964e480e301e224e41bb82c903ba0b6c487854f0b5e165c522ca450d39221602e89c90ace31140718987174a3064442805917e204341b6809318ce1fbc18b809b03b60b6c5e9890e974b01744ea82db121e242448385af09ee1a744198af5195e14940f581ef01b633143e049c9988a038c5ce837f13922e8e02e85c500d20e741cd836f157603a408580b311952e760718986807301744ea85c500d22aec4c3837f17e200e24eac0e90211272616d890c8f4718c44038a51181e2e743d149c1881a0e7249cc0f112710536264814c910b0c3426f888510562fea4d6c8fb114a24224d0c36b0b820e524c3c0f1128f042408380ab1195221626f830d10561b823f2c0a30a4d1c8e1fa85288797201c5e140e381c61c8c48a83cb01d21f4e3cf82ae8797017408280e313822e8c4e784730e46245423c89ab00ba329446d84b106fe232c16380b101660f2c38a89d50fca0e64107835903aa1f4c63f89c88fcb16ac2e385c50d3a274c4e488350be62f123c9cb810d911c8e0718b1e890f0714102828b0522024a1e5c16717de0cfa124c1ef0409038e0718ba312ae121c23989ad08f2268420a8885130e26ec15781b9039a07542c488ef137202e42d7869d106620d45288aa1142e1c5c55e8adb079617bc1af89bf055a0bfc49f86ab063609241a44589838e074c3f2448781c6040e65a895680730dbc01c8589120a30e2071c103090e038c07482e1855e) (ReplayFast.packedGroup 6 0x14060f98c0d058a1c242de8715067e02242048820894f07cc16480db0caa16fc3ca837706fa22b45b88b9b155d0d0e19088b705b6226c0428343116a1c2425388b103aa183c3aa821e894f021419088b705b6226c1a188b50e12017c2d7854f0b8e10243bb846f188a154c0ee81eb03de129c1ce8b9906ee0d642cb880910162a8442c8abd0ade06e42f289650a0219ea3bbc08506420d0c45a88b70812171c2d787090b160dfc34e8833106a201c55087770e7e208662282c5181a241404982790d051dde2e3854f03ba1654315867b0d06179410089850add0d0e16d889b116e27b444c805f0b620d0c45881d512ca20dc43f4343850617dc41080d70d5625ba190c2db1136017c3508321116607cc62282c9181a036c1a188b50b7a24142a98207115a07540e688b111322b6c4228af514a22abc5b686ea868707cc16480db0d421b9432a85bf0f2a0ddc1be88ad155e2bd451c883310b22dc437588b10c562922190c2db1136017c19083431169129e237805500b6129c3e34553981a2ca44828853040d129e049850b09e50d0e04285c708120d0c50a88b086871a842d7869d106620d45288a170dd61b1c56d862b0bca31dc44c43218d42017c10ec5b104390b0e25386c880bf0c7402f82fb00be0c5c0a382c5062e0b0c04281ef063f20c458942fb85b623e20d3c2db11f5051e16d889a80bf0c7402f81470eca1c54497414780be0c6c04282af028e0ab418b82c30636069c43980e9059607f40f78a64834f0b0c17f81c703a62a0c3ec4147913e1c5445b405f85f60d0c18e80850d42274451e876510de247c48d82af037207543a4892901722b6c2ff88510eee1de402f8237034e22fc17e8197028d069e3508321063e12f4031806500c2239438e8553042e069c39d8417146128f64e88317147a0212400cadb0bfe200438b4a8381d20b2c17281fd14cb20c40824a5b83a61eba51ec47b05861fbc02b819b0219274635082fb063a0c6c18b889f113a0ab417e8897097a1b2442587ff055e06e40ea88b10bfe1c5c59d88b285f70c7418d82ad13a228f43b282fb11bd28f618b82c701d228ee4d082ae93a3227c17d8898934307340e381d30f39021604286e5007222be16f88ae803f072c00f496f8372259649c89eb05be227a49cc2df116d0216372808490ef184c34244f3884e03d4231408590ee207c01c8927010a0c5c18e82df116e227431488ad05130b1c07a822b90a60aba042c2df010a1c3401c88b70d4212bc16a862908622274456884510a2212c4278a510f5229343fb86eb0d3a18ac2d5822b030e225c15682fd055e214c2138b2901ea03140f782c7023a0cfa115c22b068e14a45ef88b4810b0b7c01c88b7113212bc14484f309f6073404281871696225a042c4af0d42218445188a708622114428884f14a21ea43fb86eb010a0d1a391c7230d01249e16f889a8f2313843c8401b83a6071c00d4885981a2414102487785be00e440f889b115e0b5444e8715055a0abc44f830b10a61aac18d8897030e12c45ec84f718ba22b2429c1c703a61f1a40fc0390fcb0b6c27347c584be165230fc61f10851e4630d86e08eff0d6c21e40e58c3e1b8201cc0e5007224c428bc2d512c10d7649382d512ad0396072895700722b3a072c0e506ba21dc3c88c490a2e257c3bf895508f2111424f84f70d421f1452d451781ca1e441ae8877189200e448c871512660c8c23c8517088a255424f84f70d562f643e2c17909d91e4601c835d0f1f24643c4c2d111f91dd62108bb086bb039401c835d0eea1dfc16a8871125e249462484f708f2111424f82888eff11b420f8447088a13b41ec82ad028613a41bdc48b0efd0d76072803906ba1dd416a837a8a2f107c22284c909da145c3bfc2a500870174021451782d2145a1bdc71518561d9448b81870d561dfc492885309ee21745ec805d14e61dec24f80db06f611123bfc05d14e603ac021477580720fe616d8ad486bb11e4072c03901ca093649c892281cb0fe4072803906ba24644af84af0c520b44218895511fa2114425878b149a1a742d5847300ba09340ee877f0f121dd41074789991a05723bfc2fd1266042406d8c1086bb0b6c2c8835d05aa01742578431109629343148871124a23e434e82890b5613bc1528749041e082c134874f0eeb04345f880b1033d1d3e02c8bf101251d0e16a89248b230b5449745758ffe012c2ba843487f300e41fc83d105aa0fe648c82db055a23e21e8c2d1055a23f21aec2d5125e18a43bf4345850617dc41040e581ca207c4a940e5910a1f1401c881f0fca23f41568a9d05fe12c449986ab0646039427b8a3b17b2036c0bc874281cb0ab417f8933053a0c8c18488e3153a255407288330d3a017412681dd068a2bf415f43458b561aac25888751296253c3c687910f1e1e2442c82e904822594375811504260864315835d12b216cc2d78775068a01941ad860107a10d760ea820f04d20d744ad855905d90d762c5887903f225742ae821e849b01742d583a9041625640c585af170903964aa829d06461aac43a894b129e03f43c5803314a20564174824112ca1bac0898213042a086412687f30fea2804526869d07f23044072874b047e1c84069835d15050fe631581dd0b222ffc4ad424d822625944aa83230d5612c443a894b129e03f44b78c1101ca))) (q (q (ReplayFast.packedGroup 6 0x1fb453b80f301ea068405880ab07220d9410682c103e6024424a89b11586005a4d8c6bb0939125638880788123120c24a83bd012126865a78b8a931f06b416249758b8227024b7c19b007125962f989a28c230dc430849458392081a495c69514e923d658e879c879f2cd435283ce91cb0a0c18f8c6b0cc523160e18bea82332c2c08c860711e922362498512910b033c5124879873e194c1cb4873881a2872436c2af059207fc1cc4869813602ac106485586b216ac1cc477f895a1dfa41ccae110aa181c4e2483782ce0cf2406c63f0b091dc619982c48bbf1c1424140a58df61b7c3b880a50dba174c2c242738bbe09cc2e64585877e1612405c417086d161600b85848fb312c409b416f82de125c24147a387d21dda3cac6b90d76003c1f78a288eef0f9c5db89828b1b24142c6474f892e29a22a9cb3b0b9912e62ef81b0868b06e415542c389720d6c5c440ef8d4a0b0a042c9ff0d42265a02fc29f042a0902023c01f1156017c04280ef13461b9416a82db1246241c4f68c5911d60ab417f893b0d56154c4d280470b5e0d122a9c24b193203a43df42458b8e0912023c047134d03be4d1874f008f0b5416d8923120e11ec2e3805d13aa154c4da804701dd1d3e4d486a115ce269a02fc31b00be007c49d87151981017e02f80858dca00e404288aa86870a644d1424580ba2be202fc31d062e017c45589a3124626a459d89a5068609144d347438d6e0bfc37044398b5a10e209ac6ab022213ec09a82e88bf306fc2fc46118c2215fa2fcc5ff0bf11b4e02e85c715ed19d62e3890515a1196e01b835081df11ec02e855315d603bc1bf424588f601745938b3b0489179e5288c7a8bc30d0c48845d183a61f6201fc03f007a165a0dac5e1036a14522c2c00f0032204a280c71511f113ae20a89f8890f17ac24342558b7e095206bc5ad01ad12ee6228884869f0d3c462408f988a023a243c6ad0ba1004e009848684ab11cc12a44a9807e21a2253c05b17a505fe268817e88bb015c102443990f2153c5eb43f98c2e3202190c5d50a290ace4c1841507ce0fac1f4887a85330b7c00f418395da0dd2098c6830d0a181c1e6411d8b8e241408181ef040d03ce079811d0189040e2e389051816024a022c1eb040d007e02f8045003e1d741fc82d513ae021408182690262075414c4131820609a42de89d7010a10b423d805d0812154c592837d06b21d0c20a8131117e060c2c887090532074c61489450d090a6602e847b0b7a251410741838d421402098c1970219040e4eb808508f6017408183a903e220c408641038caa10b448d891f10de021449489d90206164438a8c2b122e1aac14c874316e204c4419883f0bce17d452887a90dd61bb44bd865b09fe060c1a3429980ba16fc23d837d04aa0e743ac818b08162f2410782b303e20c2414c41318d5610545b88833106a00cc5288a0115421bac37681310c5e13f41ad835f06920a8408982e8820719544ec8b81020504c62b784390d1e1a3409882e882071a841678a2b11be19d445f401f808a017c08181a7003e0fe20d3c2d51255007e4eb8085003e09a40d381d508f60174077824586fe154a0d3c01f04d2275c04286e5085a069c122859084d30b54496424580ba11ec2e384090aa61c24592837f01de074c614837507662eba077c5c700ba11ec077820a834f021400f82d5034d03be1078269120a20c4077810a834f017449689290b8e153c2d78af9164a237c1ac8adb0bfe2cfa00fc9d7010a10b432a847b00ba069c1d481d50b8a083c134883103f21d3c085801517f2157400f858507b6091414c8c7308160e7422e845f0d36150c369848f09d5069e0d3859105aa18c432a892913b21c5448b887f10b61da418f880c834f1a8443c8857142e0d0c51582cf094d040e3ae8045810a0c8402282db10da040c0d341498292026c085431f85062eb20d3c0450642017c042847b00ba069c078810b0336232a0d3c05d010a11ec16d890f10da0dfc2a98911043a1aac0d38c67063d040e02e81f30b7e0834162826b0eed011619080850dca10b40228795020607cc62282c5059230340748cb90b5209e419f809300ae309c25d4103810a1e54446898f12ea0dfc4d8847b00ba27542a989c913b6272c34e8835107628045508a170ed21e8c4e6807b13da23544798c21095217dc08186668f471a8451582cf11aa23cc4d08b4a8eef11ec41886bf820e043407680408977159435f83bd189912a620a8a91086a034c06584bb09520abc46287a28a0312f40af8a2a808b0c8402f8085085a162c28087770f2a31641bf847b00ba17140224777810a162c3ca837f0eee1aac4058c5908f601744ea855313ba1a7441a8aa1106e0abc0dc89a118c6006a41bc7ab18be2502410c5e50e2d202e23d805d13aa316415787d9838e1f623cac471130d1dde2c5808506fe11ec02e89d50aa6277434e883314a221e400d82ae8eab12ec1ad84348b73060c14083468a030c8402f8501142a1a842c580850eaa28ac23d805d13aa1ddc2dc85528eef271400d8adb16a20aca3aac58b1096293434e85ab13ba102423d805d073a16e64c3837e8aa7171c53d45018d4208721a1c5ad0685129e469867511e10d0e2f988388643021437282db11360c8445b89ed068622cc0f982c50a0222d425388b103aa16e452482791885) (ReplayFast.packedGroup 6 0x26c66138090934b2d6c0484999933202424d0cb0d012126564ca809084ab0954048424b849602422d4c5a9012126765ff809087130e2404849918b162eba176c2ed012124864908090931f2f9c048498197ca02424b6caeb0121256e5f0809092032404048494596b20242495cb53012120b641680908e4b1c94048490f962a02420f8c1f10121167e2cf809083db07b404841f583ea02421bec37d0121190e32180908c9b193404846478c8e024231ec63d0121192632480908ac3158404841f383e602422dfc5bf012116de2db80908b7716ec04845cd8b1617320fcc58b03f1169e2d380908b47168c04845a58b4a0242438c58b13b9190632080908b3b167404845198b16146228ac58b0a29157e2af80908ab31564048437f8b160dfa1e6c58b07991dae4f280908b6b16d404841e786961dac0f342d385a621c2479c60f14f921c6622887091c30a643df48d58d4e0fc2468c279079909fe2f9827f16e123162578aca905f1c7c417873a916712dc5c1458783a2161a447c47917f520be462896c81230244417890e911b103404485c70d06305c439488580a230da433c1eb128911b620f846d0889069e5c487f28123256c04881a690631c0c57242f18ab60bc23f6ca2d00851ede3558a66864f12c456240978096025a0dac5ff17c502464ad82df116606d404889bb111e31043af883100ae1f7419341b5939e256c0da8299134906d604889bb036a22cc23b872a836b0b7c4ad409192b6146c04886e500722342048c95b139e22340da89e711a202443af8c5900ae0c9c15780e913aa28541648105030607fc0598866864f221415740918a360abc447875f1916312450a81c7010e1a6c04887ed0a2906d64ad88d1036a235419382ae836b27344ad84b70ebe015c15781b903aa07340e381d3036a270c47987b7134a17fc07489d50d9a2a6c164884b07ea07fc2ba835910cf219c1cc41b5802207540e681c703a61edc1568423062a10ec4c880c1036a206a468c2df116522364ad82ad111a2734184807b0e0623544e58c21055e061c16f88b3110a075407489c3058e0c5c505488d92b60b7c459875f010e3104156851b0d861c44122888d110a0c9c074843b062922364478102864f21dc4424135864e04d2442cc59038e1eda22ec1eb08ba1d7a43bc0e919861d7a433c47306fd20be16d895a86e7258c1b98a95001d179e35084310bce2112413c4dd06ca3022406cbc10ae11f6602e85bf04151d06212846114fe143c01c43dd8d5608643a04035806a0f741ba47cd85361aac11a4465884e03ac23247cb896e2f323cac6ab05d209040888113105d1d5e6098a548ea7295442b8a1716d11cde141834715e21e92364c6b9187e1bea30fc36d06ca26722fdc6b916f506b60d685a8878f045c0db40ef81de238a1dfc2d712310d8e1df8019001e005c1a883550885056e25e86c5109e033c50d843c82371a9c11a40ef8c1a187a056c0ad0112103462a40978fea290a033caf50af5012617e88c2804f1a8c2f686c48007060425e80cf129e252c18987f30a52288c01387db00961ccc42587d902762b3407786cd0d92056c04b83c70d462d9439087370eae1f2c08d800300ce17ec1ff4027819e12f421e8181169a1b2442887330276009c18987f30a52025c1ac888512aa2a2c1fa88350ea61a7416b85ab12320124125895b134216bc1ff836301ff1ec43e6404981b603fc024839f08b20e62189ca01142e0c4a33bc6bd05e609cc37d45bd881a1a0a2c6c169111915ee27b8456803f007c4554495864e0ba40ad86ec88831324468443f858a1cfc37b43ef85ba23f21c9c4e711f9097619282e704ba1baa1c6c3b1077a188a123c6b70dbd072e6368954828b0ec41de862681af17dc06b4141896e1e4a009c1eb002504fe2e18876827b16f453740f392b2257c47189330bfe27da053c5ff1605022e63c810880230044622808b18921122045cc45055e004405381cb0af6196c211808a814f0abc156830b188a00441b281410cb6310409e8c4901e6111433b809308d611e41c98475071a029c0f981fb012202dc09f8a7713620b0400b8ac30929029e164820d02d6029a0a0c365188a0abc00a898f035a051419d86f70592107c21f805901f1022e224882717fa1a6a008c011188a3122008c4dd0996127c0978011104e1614123869f0f2616ac0ea892a8023132c26e814106a631641f78015002e1ae415780110882022a1f7c35307de163453585848b1b1edc2d787aa87df1ae41f7800f190616bc3db43538b56068400b8585001e0064641869506a616cc54987948283127c15682fd060e04bc0a081a110ce091a0a0c58d055e022e22382ad0282137426584d309be051401b8c4501160d4400b8a7718821ae407a80930d360dfc04884a71019163626f849f0996137415682fd060e110443389810d721a6c2b182af0ba20046156814109a603cc53b801101ea02442c648678f261a9c34e88e1128220d42ff8bc4901b1c443f6c5db0df1163626584d30fd905161f7886680230cec00886f70846112426e84cb002e1ae434d85db09a6137c2238011027a11ac24186f90e22103415681450b191fb638086fd09be13744068710880b059407c408b811603cc1a841a18d722eca09ec2ad18823114157830b027a050c64384051892074c0e384450892)) (q (ReplayFast.packedGroup 6 0x1bbc299894f053223244bf46ef8b32266c4a786ef146223ba377c1a11216240c1f483eb05fe23bc49b84d106361bbc42b8aa10e2211d436d85e5076a112c4c58359101f153c2d7856e8b3314142868705130620e42cc477b87d20f9c49f45998e0a1ac41f483e70b3220244078aa10ef62edc228897f08261a3423a84d113be1b6c2218bbb131520e60d085ab0b6216bc4c9883911d2299620486848b3306844858903074e0e941d08083010201fc1f583e7115e16642a781dd1112253c16f83a9114d06860d08a619216240a0d0c5bf129e0684416897f1492232616f88a705aa1cac48f482d8532253a3f0c07b119118862b081ed0b4906864cd882d0d62068434d854d0ab218844c547d3873a0e6c1e9800e8c431f4c4bf899b0d62253c1d383a50742020c040807f07d20f9c1f282ad055e0c2418581b911ce219453089930e06190431086150df2288c2878505130612c43f04a618b6629842fb8aa2905b253c16f882d114d29862d983eb063e27b4473482d85aa0abc48f824b01d224823e9c99b129e29244ab8775105a1f4c4c1482d86fa107c4168a608fa71f4c15647ed85aa247a3e9c94f14920e9c1d283a10106020403f83e907ce0f9418588650fda061c29387f115ea1f4c22b47ed929e292426887ec92af255c4534a6185a6111a524c479137928f62628a2294631c44515c4d10dbd26fe2d68ab084bb1aac12e44958d561252308c3b10c2105fe23a817e88cb11cc232471188ea26fa386c5c316dd146e28d870c88fb146c23e419f8a36067a274c51b09d1139628d84e48e1f146c38745498a361c42208c51b0821120e28d8482885f146c21740398a9200e22a1c5430071151e2a380388a8b151401c45418a8200e22a5c54b0071066e0cd80388323064401c4193832600e2281c5030071131e2638038898b131401c453d8a7a00e2261c4c3007111a623480388a7f14fc01c447188e200e2237c46f007111ee23d80388a7714ec01c45378a6e00e2207c40f0071102e20580388813102401c45318a6200e2296c52d0071142e28580388a6b14d401c450d8a1a00e2283c5070071141628280388a13142401c452f8a5e00e2203c4070071133e267803889af135c01c44d589aa00e2200c40100711c1e383803889a7134c01c4197832e00e20ccc1990071136626c80388a5714ac01c45338a6600e223bc4770071134626880388e131c2401c47058e0a00e223ac475007128a631e8a84903f1c0c384881e9447006400b800f0f3526fe34b86b302fd16961be85a4937b0b7c453413d827a247a4dcc4af1665255e16f894e8fc310543f0493f95ea201c228868d115d157623c855c92570fa41f3869d17361142485c2db129d06260c48a7091df0a644bf48af87ce0fac2c948219846269a1c3c3870702111a33bc2910516024a01cc03912ae0b6c571890a815f21cc41089c0815302a4057824f16320822339c3330ced19c6074843a8b13015c3af43fd8b8e2fb21f8cb19049d00e601c88ae86bb1aec34d40ff87820d8407f83fc84a72b9c0d8c687190905be3538aa482370a7408d403986ba00e4495890b03620b2416286f701d205bc4df88ef00ae162425d8c07137a16ac5c083f0836305bc495890b137e23bc0f98a15137217fc129416f9256242c4df86c30d3e1a9c01c893f066610ec3b88b2701d203b40d8881b02de1bf438087110ce219cc32280930b12015c10741b1836212e41de8b90943b12f45c145f98b5e153c2fc495180ba259231dc2630c750f561ec83d5073d15761b5888f06fe107c22343578aba0d5a2dac5b50ab22542505c36b172e2984224446586fa11924ffc6410df126fe1ae892b1216282c0ea89b9115e27fc2c489bf061223bc4ab80e9049616bc01c86b10ebe0b24163805703f607fc18b810502f202cc39b89bd151e1c6c34285190c2a1a6c2148016941724ac157890a93ff24ac156890a93f316ec2d348af915e255a0bfc17f088927c6359855f0c7a178a22fc45f02151e5602f879492570b6c4ab46218df61be433e861d02ea234413586f70679160e0f987d883eb07d4495812b8b060b12010c01504460084095461f84621882169c2d30c3d10fe169843e8cb70b4c32d486985a621a20a4c2d3029119d6169867482070b4c081411d85a604724ebc2d313ad27961698c48939f0b4c4e749dd85a62e8a4d8c2d31911259616989b092430b4c623490585a62482474c2d312090d46169835086af0b4c1ab48e185a62aea1ddc2d307750d56169835481370b4c04d46f785a61bda468c2d311d11fbe16987ee8ca30b4c328464f85a6193a049c2d3012513ee4b289a682af13ec0ab8522902711ac23043b985a6204a1d7c2d305be1f1c3728039075e0ee41dd88d111c1091e17f824691a3146c23b817f06c522362e3840d17b51e1e2dd81f30b491e0e25e80d5111a0aa43c3878317ed223634586911689162e2c588d086a7162c44640ad8b1602b2139c58b04e502461a98090835b06b404846778b1619da3ecc7d9012104f609e809083430684048495192a2024244ac58b112905260a480908263162c0984841908202424edcc6101210c862c5832093af32e404849d196760242039c0730121273e6508090939b300404849cb992e02424e4cc99012107de0fb80909387292404849c1992a02424ddc9f10121) (ReplayFast.packedGroup 6 0x5a2ccc2df123114ce277841f0a6516061b087b1074115fe2368a2d011513ae1ac8bce879f1c741b8407f80fe0f3a24dc07f0f29126603f882e88cf01fc463446180fe27ea228c07f13dd0d3e03f834e81b301fc06c424380fe090a0c6c07f03190fae03f84ea87d301fc3be43e780fe293a1f2c07f0e750d2603f8348879701fc4bc43b780fe1c821d7c07f16c90e9e03f8726874b01fc39843a180fe2cd21b8c07f0e3d0dbe03f877286cf01fc50443118a16151a159c4070a9506861598311034107de0f989c2834306840fb89e70d6a1acc34f8695002e0064424865b0afe16dc2e181ff158e08741688317058a119a188c1a10d2a17141b342b383aa07da0d0c6b50d66186c00b800f0032279c0d087f905321f0a0fbc2af0342279c0fb8299198107de35a86b31086186c59641ed93ce1ad435981a6834317140d041a79086005c00c800f075d068635986b506e21a542bf86b30d6a0dc434b86d10891062620583968123124c1db40858932126c34d408391320b7c47140818d4e050203fc07f0102020c1d083a5074e0214485890301220dbc2d78a15111102464a7808507ce0fa4048897f0312260c5db83a700fe020c1d083a501021f8c3b3877b11120dfc16f88a705aa247c23d89dc8313062448f82d5129d0626237898712ad02160f6898b03120214188809112fe06844cb83e907d6100c20489b90fe22bd452887a318ae263c2cd899a810b02444bf81a1132e069c2dd81f7142e0f2c4cd86a1010a0acc42e835d0fee26e21e5c3110342265c392899911d217944ad869f0d8d069e1ac81a70b760f2a0d3c1a1132e02444bf84af034e26e21e5c35903da0c4404883cb006211441f2868308c211ec4ab446186220684048897f07d20f9c1ce837d130610545db87df1472280442c8435010a127c4cd85410a96141404d89a514450f96048897f0342265c32085d307c91146188809112fe06844cb867b133218f41f2c99b14461a841598503084a0df4237846087970c44048897f0342265c1ec83db0cf61a14320864313361a84159846f0a960e1e327854086df06844cb809112fe1f544dc435d86fa11bc1ca41f78b7602444bf81a1132e1f7c3f987a313720df42378409072907b64ab81ed123e0b4450a890283db06840f6898307ce0fa4048897f176e28e442c8085133607cc2da899303ee253a0f6c90f08ca07b412a836f0f350c461ae8311132606844a7870b0fda07de048897f05be229c1d3807f01060e841d280810fc222241f481f70eee2bd416d883312062e2c0f983a883ef0e9c03f808307420e9404087e111120fac1f380f103ee16c45c5883307960b221aec1a1132e02444bf89b90fe22bd452887a3010a266c4a7854905be0b6c16a88a71206247c59380f108e6310419d86f308c613cc4908102862302444bf8707105a266a09ec55903aa16dc2c04091812220e44c5813d13060d741b68387100e1dec2b0855f0f360b4c1888956870f1664048869907d20f943f883870a3d0c462cc83e907ce11e4516849f09222ccc53b83110fe10d7604886991026111a09ec0910d3211ac22380911072262c3f08993027a16bc522877a827b11ac09e8116812320e44c5809103131f844c9413d86fa263c41182d2812304f441c898b0342265c2cc83e907d606242d585af06ca0e0c1c38b330fe2294462b899b06ba02421c3c49f102611121c1c36d084610841aa82d30c7a276a0c4c13d1072262c0d089970b320fa41f583e50d3a20cc41e880714a21fdc3bd8c570a3e266c24f86410b762654176838313061114209892a827b062409e8992831320e43f0898a827b04f4453886508f206244cd88391316166459987f1100e1dec2dd899512160174481839f13ca0e1a09ec83913161f844c9813d0b5e11423f0c5b3104a1f8209ec18913360b5c09e41898342265c2cc83e907d6315c42e87f7115e229c0c4894e915f16644328b328ef716bc3bd4865893e302241cca1514c1204e524894e88a316641f483e707ca1a74419883d15ea1fdc28f849f0892104c20f845113051f860d0899707d60f942f985b30cc116662cc8a608f0b1a0c10085a68ef7153c457459988ea16622cdc6411922288a2ccc8c9129d14ce1be8812884f151405985408343253c21385330342264c506859909a2166c477899b0a122d722ccc427129e14cc3bd85090b32266a0bfc17f0e22181c36d477b884e068450689930ef610242a0477b929e109c29984711379166e21384d5147906860d0894f084e14cc485890307d60f9432a85b10b36266c35887050a121bf437c8279112a1b7418488e705062bca2cdc94f0b33109c299829912fe11a42688aa6884f253c29981a11216240c1d383a50742020c040807f07d20fac1f382d505be247c4538c8b01e201ec58b878518b225fc43281dd0f360a64529842713ce1fc434d88070a9a166a299c1a11216240c1d383a50742020c040807f0b3225fc29985ab0b6216bc4c9888906d623ca299c533129e260c0d0890b12061dec3f88a71030e1f822ccc94f07ce0fa44c18533176e2bd43f8890b1206294c3f04533930614cc4a781a107d20f9c2cc897f05be1054453845115ea20cc5c5899308121a74506847b0a8200e4262819310711bbe33686f88b33166423b89bc8b33242c46489028a67242c48185991336))))) (q (q (q (ReplayFast.packedGroup 6 0x128605a83798cb612844aa40b5816a0de42e389b289430abc651437990fa26bc05a86530b56217c4aa885d11da30942fb887700ba1d7c444809503ba03665c5854f12d622044198835107a20ec4038aa10fee1da460785970ade199c316863306f219641e087b50f7a11e423d83b7074e03644cf84a1152d22263d0895505b625dc484487790ba255405a865310be07cc4d087a1188227443b8822d0dea275c65146f58b521bd416d890918b2250c0db83b88f77217c3d085890ebe30342e780130f75217642e8ae3121113d60cd82bc879721dc42f40b590be1d7c44489b310fa26bc4aa80b503e61f643d0839b9286328a05ac09500ba25ac440837f0a9e16b41cd839908f211ec1fa80b507862e2c4cf820f03ba20cc41a883d0372201c55087f70b2a165c31983790f6a1ef41e583a701b213d4293488990be1d7c21f888d06fe07ca2bec57d0da121f64aa8a151945219661c80b51879217e4aa89b701fa21744848a150e9e011a42ec2db12a90a2e5f9896484930a2c124485983d6071c10547b380a21eca424c1ef012506960f581c9034a219c13388e9052603b41658331171a08b241cc909127a233c4d788ed01aa1cb2416cb8b0bee21f2396c29b0e59208e55087f1906a2dc23f0c9bf18c91f2634e8687148d195e02e847b0215008e34e8023110518e624584828c5f171450545cb8336064c049458f80ba322c447851f86fe1c82276c42306a9115e118830e88371be437e86f711a209e441b43d18336102c01c43c588460db41aa43a58812151a1a5c4750812152a195c3b1080e151c0ba8512863b11dc2688a2c857b11ec27642b7881219ea062c2d1007700ec31780c506460c740c6406780ce20ca0c6c0490559053e44f8c2d112d00ee16b80c5057a0adc1e8832906560c744af84f70d4212dc01d87f10fe61fd457a8a51142e293422b8c570d8a1a742e586570b1e0d2c0a78638807712dc35084f70142147c3f08af514a225f401d845308ae315c1d2841b09521f240c6858f07fe1a741e289f48fc321142184049809224ca317c0c5063a23f21e8c0c5063a0c8c1e8882f0f1102860508522831b18bc31a8847075a147c25a818c818b1f8422680c506fe0b5c16882d510721a84355882d0d3a20cc5288823104920be17f8932905b16bc41685af12b2075441789eb12bd20be417889e90731f8422680c505ae0b545448859149a1a741bf88a10b5e2564417c88f12a520b6483889b111e24323f0c82505aa1f82412c2d11049031616880c5104b0b5447e40c585aa03143f0c41509ee21d44a582ad0c52257c54e830905fe12c447189330d560a746178c1b17b2217c3e88185035210dc069849a818b0b5416880c511f9039e02e84790219031641282d705aa254c45082af039a0754156842305aa1b944ac88e30eae257c17f89330d560a74617885f10b206a452682e90d3a2dc408785ab12ba031402e847901ce1f82412c2d505c1208e6178a5512be1c5449940a18142147a1fcc81f07f120861ad8460903b10240cb847b0a95206e40f870e902f167c33f47e18f461f82409c4750889145e4b0851716cd1fb62ff86cc8cb30fd432c8bbc8fc70c5c3f7479f8b8e10241cf451780ba145c49882af0f3e03a4082896f11951f8608687d592de024a3d1c1f115511e6e0f98c0d12c91dde30085ef0eed105e2dd81f313010e8e5008aa1086a10f420b841901a60e8c3bbc1bb08c11d865008aa115bd1d3e23c872a8e77134436d4721849603a44e6468191d21a02339c0ed020917ee660809d942a02721a9c19901250306266891c813b030404e895305be0b544558047124626ac139cb9512a1093614b835283b306e408e409d8eee030404e840d049a07643af89aa83b303f439d409d81fa027439d89aa813b02744a98b9515a502764d185af0a9e03042e3805d11d20274341820d041e024c31581dd03722844057409d8b8e027207fc26b0bf503061268953018203fc49d81d90e4e26aa0ecc3330ce62742060c0ff1276268c0ec82ff05fa26a44a9882101820ccc34a89aa8183269c4e88a571356314c21d876104e6206c060874e81ff09344d380ff055a268c2d981d911d61e6c3908b8111a91c8618b89a713520c2c4a98821119a061c1a387a5149a2e2c390479b8b66076447589d10d3a20cc41a883b14a2285c3b488d51352254c4b9831f1356279c4a640ff8f36076447589531042269c4d182d505be248c455804713a226ac07f875e8f37269c4d181d911d6254c410872713560b5449186f70e4203fe5c5854f012a16cc2fb883510762a843b487170ade199c0e080fe8e430b5439089228f2f044c08a84608f230b7c455477791560b7c4a941d98f2207644a947738c86190419f44fb839a07cc2dd8a1e83b307643b989a683b31ddc32a84fb03b20aba3cac30914b91dde3bb879193da26a23bec5710ef7153434d4777942a0ac449d86a70eee1b1c4258a4d13462dc44d3477792a61dce16f824511551cee02389528e63008c374472785be011a392c1a116411c860f9895305be0b6c4558907059203a44da87d88e3f171c33e470b88120e72379c5c714c91bc628486fc8da31a14378867e8d3323a4341469585be0b6c023864f942a241a2dbc4c509aa069a2dac4210986277a0a7c797103901de03b8817029d166e0d089630f22) (q (ReplayFast.packedGroup 6 0x6ce00a81b314c50b0622283c50895020e2df86208083238c02088eb01060b7c44c40838e9e2372020c8dd11c6020c14c88f7172a0b9c19c86f700820cbc16081eb18b21e7415789d5142a04140dc847311e202cc0f981ff06fe16bc1cc869d06b22b72033c47b00cd0cbe04187a114750b9e04182c701d2316447a427182ea18e2135c4c914f1082e20a84f7120107ee0318061053a126a096c42300221ac438a869b0a320ef42ed812d14ee0b0407a86c90bbe1c020edc8a901aa1dba06cc5c711d2040c04980d903b505b6037844d02230dfc06fc5c700f10366206802e809b11e41b68bcb009902d628284c50a8d01ce45d88d880d70ddc5e88aae80cf0b0413a80930082036201ac4f901bd003603380b5001a01ac01a810a80d7019c23d403580ae021c0098677033603a43e0806b081602da006c067016a066c02b808700e60034037844d022224444a888e9081e0dfc05b80351119044646e806f089a019c039890d016a04442d985f7089a2dc441a883b15421da42b7831f0a9a153c31581f30b5102d603980fd001a011c05a411180ae0d6423d840b10f1035e3b683ae801b0174033847700e62434037844d02122fc408680e9032e066c04981ef001a1f04009875f122a035c088891309a220ac225811706b21fbc633827104f20c3c0dc85a917722af44df89108223171c2f085be801b019c23b8bf1021a066c04981ef021203a4039890d00de113400681110372196c0e78b7f08962374633849f09a2133c26188fb1226003c35385ff0d96212c3ff87170c9216a2088c06708ee2fc4086819b012607bc102809b0fdd01ce0b685c500de01cc0288721089a0dfc0eb820b03de04444328092822301cc02880670326041205ac75f122901ce03982990b1e241a03cc05d08f61c2a039c067122a01cc0f587c101d21d7c0cd865680e724543d087c10b8a01ca033c0790b1e019a039c1c9180e1d7a033c06f016a03b406d890d022224540fd809300ae09ac17381f312ca0834488807316e20ddc033426b80de044448a84f7016a036c2d5869d10662bd452884530d122de4376831704d507ee0378111122a13dc48680b501da036c0fd85ab0d3a20cc57a8a5108a6229434488fb16f20cbc135c9d10c622fba0fdc05d01af07bc105820d037209ec474867704d6244446e80d713a104463af81fb121a02d4076805705ce07cc4a8896d022224440dc88dd16e216cc2fb883510762a843b48571063e153431585a285cf01bc03c80b501d211341bf805708f2014c1ce87c103d60f0a0fdc90d00de01e405a80e9089a16ac329869d106a2a842df875f01ce11e402e80b101660e5c1ac836d157a1f040dc845c822303b407480570b9e004c3e04079920e02d407480fd02da011c0888079058207ec1738cb280f3044404480fd016a241c037816d008e245448680db01d22c743e0836712222dc42d9883310762bd440387690a4a13bc03c85490d621c04315831f11ba173c0ee8c0f03e50d9e0888089016a01bc076844d12a20dfc01bc88d006e040a0fdc8dd122a02d4037816d121a036c18b81fa85cf044402b80fd016a241c037816d008e245448680db01da2c74009831711ba07ee0fd843f122107ee5b885b30bee0a0c419883b0e6e2bd43b4851d0a49044605a816d01da0444049416d81da03a4037844d00ba1714390806906fe1f040eb88651092082a088c0fd008e310448a40b5858e0b240f9831710d623fc037816d08761bdc47d8095016a061c1ba8907082a12c41bc868f0d0e155c2aa836f086a1f443ed804b00661ea439987f503f60b9c1a389e10a520444089825706e2211c228871d01a60d9a1b7c8ff10d61a1c2ab85550722244c2a7890d0a9a0d642c388dd0962061c1b783c10a5231c43fa8c6f15710dbe2aa818706de1e9c3cc834703f609f408a811107c90dbe258841514361fdc21b89e101a6032c1b74391896210540c388c507222d1c601884f0052032c27887f7144e11821bcc2c902da1bdc05a8375120e12c40c381f303de07741bc439182be23121bcc06f120e105437b8057067611341bf831706f20e4441f8835107a1ea450087f7068e10d4294835907ea22341cc89110b56197a1c8c69d171616ac2d78911121a2234081840d11d215f21bcc809100e2804419843517160d64446891086eb05b437b805714e507ee347868705d105b616481ef045a05b416481eb03de1f040fd805106621f54082416d94ee05b4049833f12de19920fdc33f02ce0174546406f80de11cc0fd422d920e0a6448a41fb930e01ba078c06f01e211c408588cb0cad042e02b80d98336042a05accc3117901be42f895500de00540f58589016a0e6c25d40b590fa26bc06c80b500de07ac2d7854f0f7623b41ac89b30bee15bc55088351715036603781eb0f76217c3b88c41163a00544aa85610b52191c11686f480df02d442f806f0f42162432d820b040a0e44086809b058901be05a837903e601bc11880b510fa217c074867107961d7c577805706ea0ec409680d914ee267c08e89b3055e20e206cc0b510fa217c3af805706ea0f4c1ed809501d20b1c0f9837f03ba01bc4d7895503fe07ec36889b30b5a0a0c2fb80d880df02d443e885f12aa23b425086710f421d7c02b829106ea01bc0e68ca286eb002c3d6837480df0ecc1ed806f07e1) (ReplayFast.packedGroup 6 0xbe01780b5003e22e44f380b90df61bc437e850d05d622741638c4113a203e42e680c30d9102e60958ad911420b5444e802f116a007c45c86f7116202e415785b30372214c06182c90816016c0ff82ce8173051c020802f116a22c42fb85b3003e22e456c82ed11420c5c16a889d0dee025414182ff113e0c2c44b89e710c2228c15781b910a61df405c88050f521de41a38237047605ec109821500c60f3a176c2ad15b1051e05a801f13ce22e456c8795061218340a386de816b1c1405a40ff8a061512017c02f016b22e400fc01f114100be38485c7005e051c303863f0e3619f430e852d01fe024c37f833b063500be17686150c0e1444282838511421c242a080b50d6227fc59085c705aa227437e86f7067611d423780ab06fe0e64614802f02390e1630a86070a22141435887090ddd0c6e175889c85db1c2457242eb85aa2282167c1f315622af41ac839904f70e7c237837e845707cc2df8c06843b0b9c1024147898a135428841178b760bb2087c71905b6226c08b88b7003e1b941858897021e10ec458413d8c0e18540d34117803e1f9416a889b113a2b8c020813d142a227c458831b07821d5c0f988ad165208aa00fc01f00821f94571889a803f045c45b801f113e04f635087e505aa226c44e8a1511622b9c1e088b503e6023e39f808e803f045c45b801f078222c4095c7e5142a226a00fc75d022e22dc18d812b116a16ec350801f03e604f44588adb108a2944375862b0f36168c1c285a6827b16ec0f989810ab218441c8851082570c6c35082cf043a2b9c42282d511622944095889c822f045c388801e822f051c00f84d1022e22c413588b504f61d0c44f86ab0636087409e427b84f6007c26881171162182c30d83e3034d09ee23a801e84d71c245904117803e134408b88b50e121cec3038615034e096e2108812822f045c2fb85b30d3a20d4550801f0fca226c4f28b370ef9045e02081170612051a08bc01f00820fdc30684d101ca069c21085b30d3a20d455084750ef613441fb80e50bca18340d3856f06b209aa087c8b9003e1f9416a889b113a0bfc087869d0b5616bc2d981f313a222d44c08c0d0ee611042d389e513d1043e3f2889b05fe227c18d86ab0612010416a889d030e007c43088a3106620fc41e803314a21ea43fb88830dda1bac1a385b9115a13bc315825b04f60a0c45a85c7022e181c36a86150d06069c1fa872f0a52043c25a82eb0432218a08bc41f0c56114433e867f0d9e0fd434d8529096a218c31b811703e6092c22c85a688a3127c36b8722887728540a3440f8c2601021fbc4d10dc10ed620483b487e30b7c44d83eb85aa003600688f887d31cc434e43e38842277a1edc2df11610f4e16f88ac8797296445443c593c60f920e8c1d1008107e656881f887871554243412b83ee07cc09543c195f62b6a1dac5cb0071090614e832304810e062688bb50a121c1451983810a810e2625786c484db320402040ad92322554062896080f317040d0870908f6102436d86850cf6131426a826d1086172c31f8a29007202b404980790a160dfa056c5c1010e02b4289845f12e90d7620485bb06b90db62a7835b07d50d4e57388d283db07b439d42638bde18041db414f829e226a12fc2630f89079612f81e486831aac174805f0f2d01660c8835280231b5c008895900b223f41da84790fc9016636b81d50c5d004636786d70022010402c88fd105e0bfc1a085f70b66279422483590d3a20d4550877b0add0dae411877c8683257450387090e060d0448c8b3706d60db42d789e516c21e6a1b6c34112321aac1e0838906b20db42b987c30a9a292a1e0c3c116be25521e0caa1106a1fec5288a890d3a0c5c2d789d086d70d0448c8b3706d60f0c34e89f307810f0e2d789c8878325541a089190d56159c34e883314a22de4315894515820d641c4c9e508910dae20f869b035e0aba1a0c0c512aa11b4187c2d71141016602c87e4804b28d4550802480b3207c4ae85b3008217dc151830f037e0b4448c80591036280c34e834113a10166168891918ce172c07340118082254c0088059061623f43f28077832e0af202cc05909be0dcc36d807712b20dac305861b152a210a03bc4df061623f402c83730db601dc5b8869d0fca0b444ae85af08f20174482891880ef179418588fd09be20d455087e5181211e41ac87510246263202cc30b11fa206c55f830b11fa1f9423c80590ebd00464a984df00220dcc52f40118022254c15688fd103e01dc4ae895300222c6c52080410c4617542e982d112b229042f285b30d3a137c41a8aa1024631941ac8c0908960ebc0f98388850b0a143ad41238b66048a1d7c59911390dce34b86b30d6a0b4c224407786d60dca008c953104e0d9445083af00ee00441df4077904e22841d9871100ee0fba008c3ef09be0044224870f0d2e2fa21d7c36509be297c34b844886e7137c1b98963152a11242cd801906a9048e0df857680ef297c3848a4109be0ebc311884306e6108403b8123153e1f0a1d7c3db07c6112c29f815087371954543871e872311d42da43798b620fda1bac62b16790d9e40f8724808301041b388de8147198c051866086df1024341436785aa238a197c47b0a71028e05183e88083238c16d804085cf077424081f283671a6c26887050e7606cc19085790891))) (q (q (ReplayFast.packedGroup 6 0x6ca27dc6f7097e147427d84c509aa0b5444944fb8d621c2427d451f85aa24a228ec6b10e1212fc27184fb8836151a271c4c509aa210a135c4bf0d621c2413584fb09c512fe384863f0d6212fc37c45138bf6254a25fc6070c7e20c430387090a1a14b434044ab91fa20a44af443585a21aa217dc82505170bec48c412b86b217fc40740a7942e12ac2f88aa10bfe1fb405386c7097e070434385810add00c61ca839d025600c2004c2a1053e00220edc04b149a10d442a869c815b0954492401d8ace038c216872712ba00742b3842d0e4e06fc43a82d112320bb422680ad115213dc0ed83190fa21a2c14d817d030a29442898a88815b017423d80df06fe241200ec56701c610b4393828b0a3e00744ae854f0b761a34343854d01c614fc4aa80ad09ee14740f983770b4618ac43d401d8ace038c21687270516147c4ae801d037e0b4429c453f88e601742e3898f06fa020c3a087d28a73159c216872712322574176805d089a14e41bf879a8a7301742e3842d0ace14e42d789cf0316160a29cc41500e6159c21687270d3a20cc41a8af50f9a2a841f689330ae6036c35b830506b209bc54c888d0125147e0398567085a1c9c4ae801d09b2207228ec54d0a9e1e1a00ec567085a1c9c4af82d10a220bb4314801c8a2317fc0df8782851706fc2b380e3085a1c9c00d881f051601cc288895e8517006c40f856701c610b4393851b12be065c2fc82d1123211ec02e828a8a2f1fa426a84c5163603bc36e44d3832e01ca260c49f089503fe26280fe887711cc041432f88f601745f9832e81c7145c07143c989a601ca078c0f1089a11ec02e851f13b90ea62e586be870303544b443618b8e16f21a9c46909e505be2ff85af02dd01ce46182db00e622f2139c3c906c216043d887eb0be21302039c073119a0b7c16a88970e9e22fa0ffc469070106de2b8856f038206ec389407383fe01cc46088c305320b5446d8351117d01ce0db8073112e0b7c461407380e623643538539117a09cc0ff81f307520d4a041c5bf00ba020c23288e084e7230c16f889703fe235c14c88db04e61cd2039c073036f2bfc45f407380e607fc1a8851d118501ce36181ff0a7e14e445e8a9d00e60b7c14c889711b60b5445f81f300de1e842268c5913ae1ebc2d481c708ba06dc323843a8aaf1ab440a45558d0e1abc41085728a7f230c15687b889e313c455641ff91860b540ff439185261bca0ffc8bf11860b7c44b8539117a0a6446d806f089a1d7c1bf80570a7e06e40ea81c711a6296c2d7854f01d21e8408281ff072114fe29c82af117914e616d88c28a3b0a6446d432f865e024a289cc7b048514462ff8782849f01bc49241f983f20832117c22f049d143e0438873111a00dc61443db80320f6a1cbc35908f6017415e853b072d13ee30d84d515c9138e2628842899316bc2d984b90035106620c80cb086d025e04b8ab286db0d7c1b643db802e003c16f87c6871b0f6c4ac40418f660102118c2310719036611880d8802308c400842498492010225dc6d300810396072804087f30fe402044b989f60102010c021008112d633b8040815302a402044a1937601020a2c2310289004e0098040827f04fc02040f3846203ca243cae300811206386804088bf08c425c4245848a010214ac2950081116e2e7804088b327b402044518462310a112c225008100160028040875708c41d544419442010221dc231164501f603e804080db01b4020423d847a0102146c28d00810fde306804087c708c431343cf8462188a038c0710081088e1118040861b0c340204229846208a2127c24f008109461288040862b08c418a43cb8c1201021d3c61900810e1630b804086070c0c02041cf839e01020e2c1c500810a46148804085270a4c02041cd839a0102180c30100810c1e183804086a30ccc4e842698d42138a00dc95d003609a41a882db0e9e244200dc385138a257416d8911134e0b7c14c88b513a60b54496806f0ebe113402b82af0372006c07487a1049604140ff837f10e2153c1c8c0b3156226142b9438592ba0b6c50a891086d331043af85cb065d0d4616f88b4865b257416d891085630ac4020422798d20cb20f4c56303d2089c0db42218442010218cc4b109ee0f2a029c46506fa01742df808300a62382184c351088d0bb6037891885d718c42d883e8859f257c358898d0e750a2618c8b06828f10243b1401d803a2074461412d813a241a095c3690305034616f80d1086e033c54e88bc81f3134420f817e8173130c42140b5874e1f3a057c10f114102961848040800f001c45040918b6213dc35589ac800f1f9444d810f1172001c37b833b014a22d438188e9012206e40ea88b1138202bc2d78ab0814b00bc00383170fca226c4f68041055a285418588b1112e16cc0c3873681230cec08e40078fca226c14487e51136274408788b9000e1c0c45a85b1058e0b1462086b1171620cc57a880701221c0431585cd112a0b9c2ed88b103aa2caa048c8ad01b613bc0b9852501f222ac1578a150259001e4e882c718821ac401786fb014a1bf41858173016a18fc0038483055e285428c8090800f1ac437d802f18822744052830b058e1bf40b980b50c7e024c58e850f000e116c28888530d3618545078514816b1ac437e86fb0b9a22541d983bd0d921b6c272841f0905) (ReplayFast.packedGroup 6 0x54e0678181027504b616d83f08057054c0154117860201ca053c2fd00e500ae0158ad280cf11944eb8116805704b400d869501c600ac0f9843e805704b400d89a300ce1a5407189670b5e1a7441a8197005605fc4d4402b942e2a842ff81b516061fb425180a7005609ca0cbc12d00361a5407187070bf504b634a80e305b6241c09681970caa152416a892305be22ac62085cb0ebe015c3ee8a6c832f0b6c483819700f701ec039419785aa1e4403389a30b661a5407181970e0a17ea0cbc9230d2a038c358818705b61cdc4838317058e2c7462c80e90771019e4d182df1156065c0ce801b0d2a038c0338ad303361efc0e784ba833b0b7c455869501c6195416a892305b6241c09684590a920da20cdc1c503d6117460684b480cf2b4c0cd869501c61e8461d80e90a260b1c033854908b233020cdc5af0d2a038c16a89230ce21d7c49d85130e061c1c4d486a702820a54039419785be065c4554041852616ec02041978d2a038c56981f30ebe1e84043805708b6004c3df417f8e0617ea0b1c05b0311054e16d864e82a31c1c07141478d261b1a03fc50901c500a62578a17171217a4259807f00522a0209ec90d071a25644e2883500ba2e2c16a85bf125221642c181f303a61e843d54131934612dc4e28313106a09ac071838d12b2268c5c582d5125201bc5a383510d4e2502029c47900a504a621084770986111207fc15100e5034632182750b4d02d605a83fe818317bc3a2409d81d21eaa042c4cd00e501962658072808f150420083630ff1007e49c895e803b1c2403284c50e4a066c071813d0e4e00741c28084803b066c071870900ca1314392813d04d6011c47e89530caa007416e801e810b011c3848065098a1c941d881ed09f5011e3848065098a1c9435a83bd018203440238503084a127403c8085013a058c23780fe813b091c094801501ea1454125407981fa1472023c0d101fa147403286b5098a034407e809d09de1c241d28131033603040238078813b04f43848065098a1c940cd80e30e4e1ad406880c101fa011c16b8919013a0e9403c8131880a05ac214849c80f310242e3824b0262093403c409d8336019438484c50e4a038c09e826b0a0e091c023809d0b5616bc4e8877306dd02760cd80650d6a1c24262872501c61b6c2f2813d04d6027439389550926141c02383bd028e1f7c29280db049610242e3824d0d06162c5554147954207643be413d80ca131412d40f983e6298a068c02f00ca1ad438484c50182091c0688503084a11c4152849d0a8a058c09440d18e12011c06f837f0b76102406f805d0d06167c106407d842a086423040478e12019426286b5008e1b6c33c85470a0e23a2023c70900ca131435a86df0162026c0cd80e30e12019426287250d6a011c060807d003e06740b1816502d21cbc39382d7058e246203ec28f0b95011e04d819b01c61c2403284c50e4a195403e80fd0b96065c146826708ae034423b826b008e23f400e895281a31c2403284c50d6a0be424b85410cf21b6a03ec2cd11d2026c0b282c680f302340ce40658336038c09e87090836066c07180650e1203440d3840700f216ec34240798336038c03c80d1034e16dc03e87090e4e051c017828f08f603e20a3c7090dc60c2c20380650b761a140a988e90622051a0a9c0fd00ca02c40ce816504960efa0a3c19b00ca1c240a9832b028d054e04d814793a20efa07cc407070e0aca03ec7090a2601e40cd80e30e4e23f438480d1034e101c13580650caa16ec167807c81a31c2403286b30dba16ec03c819b0e120194289863d13e2195433e8267047a109c17f89db045101e6032819b01c61c2439281b30b6d01960cd80e30e120194392860f09a216dc0688079045a2e3c0a38203051e0b64017847b0b96043203cc60f11fa01e43f240d180ca1c240cd80e30e4a0bc42db406583361c24204806509a20d2c23a817f0a8203e42c6406587661c24204819b01c61954393898d097e066c0718709013a1c9c43a894b04d6153c2d784590b921acc36d86dd093e20bc54e84d5053e255423780cf0e121b7436d84d9093e10240cd80e30de6171c474867b02a618ac285803100720ddc0bc8593102220240d48733140204ec068880b00ca0184031869106820c941f2429f819e1aac43a894b0a9e105455987d10fae08d450282a1053e0d24244811506850d2620a86ab06b60d7c1a481fe89ab00bc088870908f61bcc14788e90a160ed2244c8751296153c2d78ac10ade07043bb43b383361c2432a84d50766181c0f6848909aa181c384839089f71c241c8819b0e121954213851289ab10240cd80e30e12069c30a84bf8b8e2642244c4271982254a213c0e304d61c9c16788fc88371c4439d43498f2e0d0e27e848885df172c23889b0859f00743f2426b868625620d9c709036507fe1ad835f069106ce20485bb1451066e0d9819b09aa20c20d9c6150337066c25f86b10e12161428284c50a8a109c20d419b897e19540cd8505036618544c6847b07b506ce0cd852b1061066e3588709033614dc37c866d1061066e35887090dfa1ac438489ff097e1b0c32a84fb05de138c2a3819b013609ac4a982cf03fe06ca28ec2d7075d09ae21686b10e1227fc135846f01120dfc28742ef85be11ec01741ff94560bbc39741b38d6227f428981ff0842)) (q (ReplayFast.packedGroup 6 0x1fbc07480ed06d2040c27a89c5027a00a4098409d8a3e0e3462c809d073a0e341358291052a024c02b80b30b961f741b482ae816707f41ce802b071a316413582950522024c05987a500ae0c5c037844d090e061c1a38283138a09343cd837f035902ce02b806f082a1134526869d0b5621643d580e90fba092c2e580b306fe12c40ed409d858e2c7404e43b18d360bbc1398514873b0b541c6874f125103de07b811c86df096c16341fd871a0b540fe892886d3074c0e387aa83fb0abc62c81c70f5603a43d0894703fa040608087dc858b0a541624355814e08b412d836905e60c6e22f82c485eb08b414c811e821308b414f8108823f045c08f82f4861301b4049430383661f92171c471059e0b8a080c101032a232a155c0830c3d09b613985e2844327f417841a784ce0bba084c22105e503ae16e88b68047008c09640e586060392011c72705560b5416f82ad015e0bfc18589e508f2039c02e874f088a04245f88765122e134436b86d90086067c0758141124a276401140e58d6e03941368bab07ee069a165c47500ba0c7404542ab83ee1c9a022c1c70089080e05382ac8403080c22541f7927211e43958192821f017407381b50b95006603f82fc801f130c23b800f0032005c1aa830881730c541554083821e19bc00e83df0ba602e40ea808307fa044205cc10f0ba60f7c00e80b883ab07541f181cc821f020c08741938b22257a0b9c12d157d043e2e38111021e0af2088c0790635043e0c9853d0a761a6205cc3b1025a02e2083c04f1141020e1ef801d021e020c20b8111052619bc0fb83e2810705cc00e8107003e043c1ef85e50402103c30283b5091e124424684c3067201dc1d882ab062a0dbc16586a1010622846278955023a11bc07b436f8c0a103c2e1866f10ce081c1d581ef05f20c3c12d420182e60074083801f021e0f7c2f2849f071a16bc1b783b507c6123c14982010cd219ac10381ef061e0bc4148811c86df16bc00e801f0bca175c2e982008597054417e4201840209a417e420184d205420b9c10707be14bc245852d0a560ed420b85d306de1a0c474817502e6142c165837f04020e721b7c01d020e007c2d585e5093e2e0a088c5bb03e6081a087c1b9020e0f7c00e811109860ed4302841707960dbc1dd82df021d0eee4af880112b10ed61ed884286df05442eb85d305de0bf4148852d068504460dc810707be179400e83b1039a07541f1838d1672105a083c3df003a11ec08883b1076a07340e381d303aa0f8c0a283bb0c4a03a42698106822311ec08883df003a130c395812d12be23f442183a90c0a105c1e5836f05290ed60b685828767174c17e411180de113408889d0876304b4255410b82162aaa1cbc6430b3e1cfc04943878b660c7a1c1ca51165e21fa1b7c5f912b10bde4ac869d106a285c55085f313ca1b3424f8ae709d6112215bc47306fd088e2dd82b6824b08b412d82ee8043045c1118021024a0bda1b4c22d04b6038a1a4c0791141048609087c286670ccc1a4419989de0bc205bc19900b6102c03680b686c70acc17e4361838a0d460e787c280ab01543e1434b882a12a422a4349810a210a183c295012509ee18382ac82ff171c204809311d20d2402d817f04f50d2647485c702fe22321a1c8e917b904be0978456862b04bc18a419f825e067a1a0c12f09c9052e09784e880eb04bc03a4073829601ca183c30700e50c361868072832306440394199833201ca19fc4d900e50cee26b80728673131c039418f831e01ca036c06d00e5050e0a1807280e301c40394195832a01ca19bc4df00e50c16182807286170c2c039433589ba01ca199c4e100e504960928072823f047c0394121824201ca195c6e50e1d0c96372851a86271b9419f43118dca10ba187c6e507990c06372856481c71c0407142fd8df2038a178c6fd01c50bbe37d80e285b31bfc07142cf8a1a038a15dc64701c50ace32580e2853f0cd40714299866e038a14ac33901c50a4619d80e2851b193407142898c8a038a139c63f01c5099e32080e284b70ccc071424d8e06038a123c6bb01c508f635c80e2845b1af407141af8cba19620d6c2970a1d02a614880a8810f06bc0d64037810e00da008c42d002108662dd878480070b7c00141538962054a060c6ad0181013e23d83b4809b013c02641238bee048a108c4231025080e2df838283db17ac1ee41b3825a06ca0ecc29706c106962e181a483af11ec1e841b58b761e8a09fc293027d050614b8872825713b422240bd83ae2e1a041c299005501de0158952807724644a9807700760c3a03bc07300ee0c1a01dc6a1054612f42188845109629443ff805d0076255423980830b4205044ae85ab0b5e1e8c232815d17e2040a041c473017a257409585bf04aa020c5e481f105dd04ae35082bb16d502f6239805d01be09143cf812b06f900ee02e86a10076105423d8b0f15ce0d643cf895c80ef0b5c45082a300e6012405e803b00ed02f656d884514a21edc01986e505121a8414e82e9090a13bc24a82d711421e2c4aa80bd08e60a94608815d03ba0f043ec419d833a257a0d9c8fd05a20bb207dc88701f506a62a7849f072e2ad20cec01d0035016602c8072833718ac10880e2832f141407140f781ee142c23140e589b6039209dc70501c504de09b813b00c61e5a0bfc4071865) (ReplayFast.packedGroup 6 0xac0418018816f10240fe86f2808f01dc16f80c902a2006c02383690be62dc441a8a1713ee227c05f825b074e08b408f8025096a02da023c0ab03260e9c02340c980ee0b7c041836907a602fc064801b052604b40e684c90d3a20cc08e88070b8e1024606868301f318ac17340c985be16cc5b885f3106620d457a8807142e27dc44f822d04b60494178862b09de0b9c2ee8524817f0b7c3ae408380ee020c055c1070137172c19740838326011c09683a7048a006a023c27b0259009608b82f50212024a00cc02b0106006409d815112be006c2d985ff15ce06c40dc81bf055e23f200cc0c9004a020c04d842d0156279c00e84d10e7608c405f807f08d2011c00c40bf89a222841f78c59168208443e140ab813603ec06480830156113403f8353017e316415687c3062a096c58e40ab81f603240128083015623f4156816b062902ae01284e6813703ec06480251142020c01580770306257c4f3801d01f201fc00c82f104f20a4404982dd11fa058c36d85d3112a0f3c0f983d71652151c0ae80ab013608120b1c0c90056020c01280fb00ee060c4af801d003616cc45089e701f201fc17882dd11fa006413c8291012618ac067849f09c6176c34d8a3f08260574237805b081610dc01c87d10136201c10e40f98056020c01280c901f601dc0c1895f003a006c2d985f713ce228406783ef12aa041c0b186db046203e417882fd0522225404985bf03e6102c434854681f3041c5a0802b09de0b3c049805b081603e41bf83210d3610ac00580c3185221b207cc24b01f208ac06d80c303721494625877c82c7255400e801b0b66279c24f84e315661f4457a880702c60bf431585db05ce1a6c16480c314c5058e24f8107082a16cc2fb84ef059e14ac2928bb70126036c1bb824b0a9e2ad41ac81628307144447e83a712ba060c03f810b08de0474279815c830722844aa8c1f0d4e24cc0b5c2f902d60dba07dc02501f6279c09d833f06160e4a07dc02511420324041802b12be03ec0a8801b030601fc23784f305ba23f40ae83550216041c499809302de08aa0c1c95f00562dc441a8a1711aa03cc1c9825b045a01240bfc98906dd042e148894881f7009445082dd11fa042c4ae80c90b8e102407d816511d20d0c08e86f304e60a24133817f03a905960c882cf0749042e4af802511420324041802b0caa0b7447e810b00fe11bc279835502ba24cc0b785bf03e6274414a84508217257c0158b4116e220d450b88d501e60124116825b024a0eac17940c9804a0d22023c5d3008d009e1618a17154228042ff80c90ec2203401386c506be06ec352846081f7020c19c833b0556210c139867a804b009423b8165004a11dc041805d01f6113408580e70a7a15fa085c10b00ba11dc55f88fd0596039c156857f062a172c0078531053e0acc16c413d8b66006a085c4d301cd03ee012847712aa01fc15282e1017f0c0c47e4025827a257c4f3813b08f6017405f806f089a009447e89d518b205743e181830b0607ac58e837f181a0622012c077017e01bc20a802b027a257c00e801b0b66020c2fb813b13ce06fc1dd80d5004a03ec1ce82f10e5a096c5fa40fb80de11ec27782cf08a6036c32b810b052a172a012c7e7004a1f7a05fc47b005604f44af801d003616cc04185f70276279c03b894b10ea246416888fd07760ab417f882f014a255420a80fb06fe06a436d8231017e03bc2a084010766210a05fc54f082a0a742d985f70fce1f7c51c8a0115421d1c1e187550ade1c5c357835f037611843cb80cb01c202fa07dc47b027a257c09d89e701f60bf414682bb0b96138c2a240fb80ee04f44af813b13ce246416888fd055a0bfc05289550056007400d85b3010617dc16780ef01f61f7c2a68aa10d8103ee07d81d7051a172c04980570209075e17785a904ea0cf209ec077010600ac09e8151003616cc2ff8a1d077504f6015808300ee075c23d805d0776144447e89d5074e05744ae813d0239075e3618077010600ac48c82d111fa0eec0eb83a712ba07be20480df06fe04f41cb834283af0eec03f81d7016601fc116801905320bc20cbc07f00ba11ec2df843b06fa21041078c9305c61942077c41500ba11ec2778afd08a5029603f801905e209e441b833d02e2195a041c08312be04ec05288fd02e61f944f380ef05e2075c148830681df020c4af813b014a23f43f289e7032e03bc36d85310579020e24388fd0fca23f4041847702e605961d4810783de0b12041c02b00ee0f4408381cd07b625740a883dd022210241c8811d01060b3c14882c702ca151a1eec3db12ba2a1c015807707a2041c0e683fc87b700ac03b83d1074f16cc18d4107897a23f418180d51566280441a8b7112ba2a1c0a884090b8e0e4434183cb074e0a24421819705ba041a1e8c27b00ee0f3600288fc877b099c25043bb89a60af21dac62b0249003e267800e873b0bf417881d7051a0e36148809283130a540c48092863712f41c642f9845a049412d831b05f10e362f98b82814b029428b413d811a04f21b4c02f116d0c2e18586de86130bd4084830901fd0a6613c826b8532024a0fec0830a8104f6167804e80572564015812c8263096c220409d83c206aa015c959090e07f404e802b01670c54156402b8a3e0e741c6809d138e09ac01581fd054625c4633825b06de)))) (q (q (ReplayFast.packedGroup 6 0xdfc04282ef051202fc33980d8810b0064148829501b101fe0d3829112c901960f58c0d0ce9009e004807b0259002600c802b004e006c0328009003e04b4151803905be05bc0a7403982221e6c4e881070071016e03b83af095e2e0c08385af0f36274401cc05b07190026032812d001207dc00480270036019409682d5125e01bc226805d0b8e1e6c157837f03a617440808758801300ac0068019004e006c032812d007217fc25787ed108a212c57a8a4d05aa31fc526804b095e099c0048067049e1a742b58b308013099c025834d0ffe0a8c07e8575101a0d7c2b4805d00ce1e6c1278ca9082a2acc1018917143200240a34065804e006c00c802b12be019445087e511fa0b5c48c82ad020e01240b7879b03e6016c606809280cb0034013801b00560064032807f007300e403b407f92be17fc2578b830b5e099c02e80670f36255448c84150d9a2114425804b166215a408d818c80cb257c01580190bfe009c00d88fd037e013403b82d112320bb422687fd0b5e099c0f989450f421f642d484790cb62dfa026c8fd001a00ac00c85ff095e05cc5c185af008f01744b281f305222d5a013c02b009a009c49c82db124e080c16f8891113d009e026802b0b66003400c895f1142011c47e82f7129621d401585b300ee12bc01387f0809b003400c802b009a0b6c1f5803905b60fac2d985f700ca1a7441a8aa105aa24bc15781b90ba230740f987a080cb01dc2d985f700c90136015895f008e23f415688910091011e2d985f7037e094a01cc2ad005f279407384790286111200cc02f00fe0062017c019001a00ac017845911fa1f9400d845911fa0e145038a8713ce03bc48c82ed089a011c026803900ed01361de85af11521f44403805d0b8e0e6c07c820c808f0e144f3830d0dc60ccc0428046805f00bc04f8018805f00bc03b80191142032422680cd06fe03bc48c847900ba2fc43d681070126004c02687c281df11643c440cd9142116447e82d101722462064c8a1003211640d9402f803200bc04fc2dd006b116447e402f801a00ac2d9894b10ea00644f388a10d3a20cc41f8835107a293457a8807146a280455087f708b223f4168891905da1054454805d0172153c01789330536155c3a386af020e033401a81bd01921c5c56082a90bea10cc051809e819b0d7c0e18abc8193097c31981df0436096413240a382aa13e4292409f87ca211c04a8529012605e43394035882a16cc34e88350a9e0a6c3a386af1066155c41d8769107a1fdc5508a01107e28d44038af5019206e415382490efe2a441f384610ada1e0401a837904b20a1c0518095013e18ac04984ef0522038a064c29b055203342aa40bf832a063c04940b983e61e841b0858281030d6c3b040198032121c0964065895e2e0a00cc00d0056257c00c8065003602e404085af09720efa040c2b11266020413d406592be00ac006801900ca16cc17b800d005602e61f7801880cb003403b800305ba09ec47e4019890e228405c807712be23f405f801b150e006425b81730606032422687930d4e24cc12d89d10fde0dfc23c84a6803302fc543801b11fa228405c807712be006449986a702e6032403b88a10f2611e402e85c707fa1eb4260802595a2196a00cca870036045c00c833500ca210c11283cb04a201b40124019822e006205fc95f0caa152405f84b704fd02fe2f985b30caa23f40b9869d106a285c4fb8933022e0494633825b0262154a05cc95f0172006c12280be819316bc02e876a817f0f344af40b9895e09fa05bcc8f05f9029613381a704e20bf2027c30d0dba1b7c0428118808f09cc17782fd0522120a021c95d0c0e263428c8a3680731b6c0a6827305de0bf41488638805f0c34098833300330c240ca8024801f04f4015400d803200e4007800d05be00ba006c2db063a11dc16a80430019003e00c82df00720064015800f116e011c44e804f0bfe029444d89e508ea02ac1568315045a096c34d89d10a9a16bc5df40ab87921112052c2db0031013e16d84871135011e16a8018801f0064096803908ee279402e8445021a003c2e5853d0a6208f41b1403980320b7c02389e7027600bc16d8039089a01bc0274039808e007400d802b0b66029400c82830bee01dc16f802f02760b541278b71106620fc41d8af50f521da4333831f07ea18ac077847b00722c0416c40a78016022a052c047003201fe22c812c809f0b5428080a4808f006403b82df0056011c02787e506d2226c053807f08de044427981070216214c049811d0456016c00d80b905be0da41aa816f113d029e00c804f005601dc02382df06d21f942ff889b0222041c053801b02a2102405585af06fe2e0c0d6849f097a059404940ab83e6099c6068342814f2b9c1d3869f0d4e227c12d80a702fd013e0238077015611340378193015611c403f80bf0036054405b828f009d02fe00c80ab025a11c403f82a5089a01bc02e83bb05aa1d240cb80b9817e08b405c40bf897a00ac2a785ff050616b45e68b43108a2144425884d100e1ea43ff87690ade23941ad862b035e038c1bb83170b2e0d1c2dc817b04c102ae05f80ab032502fe01580bf003605440f740bf874e0eea041c15f0fd9011e00c802b008e020c08880bf003604b40e6810b020e040a05fc083003201dc015812d04f60b7c1d383688107) (q (ReplayFast.packedGroup 6 0x3403b8337167217941b986da801b002400e881f005616bc2a781bf16721a742f28833106a20f455087f715820d642e3805d00fe0fd416882ed082a2ea43e6849f12660c143714009802e002400c800d0056007c2d9803f12be2e043e5403f807e22844f380270b7e16cc2fb865505ba23f4088824b03e6041c22881b902ba030c1b5403f93ce009c2d985f700ba00c403b847900a62dc401c88fd01ce1d3c15687150eea2fc4008819f0906088201cc835154211e402e85bf0b6617dc0df82d10ae224642a681f301ce2fc42d18651041900c602e887509621a74419883f106a20f457a877914022a843b087f708320d641ad835f04aa25544548ab311fa2cdc25880a30ae2016c4f0834e804f1f8404188fc803f006c00f8039002e00340158009003216bc01f8017003e228416e88fd0036279c126802700ee00c44f282af0086041c0778141071900c600b801f0691009e00d824d002e002400f88a1001a0b7447e89e70302171c21684b1019e0d24083802712aa11f41bf8ab30062129c02583f501261fd429082910331009e083824d13ce171c00b810b11d20474049804502ba05041908a3e803f006c2e3802b002e252c0048019001a017400f802704ce019c02381b512aa246402680b512be01dc2ff84b70d9a10545c1884510a2212c4278af50ef2012c3fb80a315662cc43aa83590ad215ac08d8933045a016c294852309e20fd4277839901c60ddc0668aaf01260ae404a81470d46119a02dc179030a04cc082823b0472036c12b834a809b279c1268715034e033419e4027802e002400c800d005616bc013803f92be17fc4594027802e007c02e801b001200344f3824d010a009c032806e804f00240068017003e006c126808500ee12c4156882f0056252c43a8019123200fc0138955009a18042f7805b03760704119856d0f2e2cc4564813880b7006c126801f13ce00ac00680190012005c43a894b055a20bc0428077123200fc0138955009a179436d85ef0c02105414e84b10a9e01742e3805b0fa21f6c3eb82350e6628143578ac107420d7c04e871d019604da02dc5ef0c020a7425885af0a9e10645598b3101a60d6403f83f508060d0423f826308c2206410a81e118a21cf43c688090fe61654290863b089e0afa026c41509622cdc2a785af156a0d7c1ad829d0e2e1fec4018557046a286c35784190099009e12689e700ba171c045802711d2067c04481f8807f005c156882f123201dc004800d049a279c01585af00ba171c4a588750032016c34e84b1106a00fc500841881170174239810c810b017400d80e708f21dd45f8898d01910196032844d18b2041c1bf83b9035a03a446587dc809b0274230403f830a05f4258842d106a20cc2f286010bde1b6c1d183590ada0d7c03f8403068211fc1f2846103c606aa00fc05d0036005c00c802b11fa06fc00f895f0bfe0b44026891900ee11e459c8904803f006c0048019001a279c126801f04ce14fc0d381d905fa02940ba8093053e04bc36f401f803609344f3801711fa017400c830302e611341bf808505de0a245c980d8802f0034015812d0012006400f86550bee0b7c00b809f0a9222dc63a82d5109a22743b482ad070e0ed418a4017803e1954096800900320034015805d002e152401f85bf016601dc073874f08f2014c5f8857f07aa022c31c819f029602c41238a13041a167417e40b381f608b4059403f8b6617dc2a7803f00ee11e40fb89e5177d005e02e812d003e002400c800d0056279c05b85bf01f601dc3a7847900a627943ba857f07aa022c4e5801681f7061c25885b30e6e1a7418b883d10761fdc3b4852303360e1a05bc02b010717dc02dc2af03722ce201fc54f0b6617dc0c384b117161cdc59c8833106a20f40dd81c1100e28043fb803f04be0d3420c83fb0a461c740b08370803f0034015812d0012006400d80b70106016c2ff801e80b700e402d80770b5e22cc0fb405b885a007c16a805a810700ac0068019001204b405b801b0b8e061c02e80b500ee020c30085ff0bde040c3cd8192816b01742e380e70e9e11e45f8857f07aa23a40cf814b041a022420684a7028a07e440b408380ba03f405b801b0b8e061c25880fb04ce019c3cd82d5032621bc48d824f18ea2a6c20a884510a2212c42783f50106076c57a877900961fdc1ad835f06ee289427880a3155e02d45c18419017615ac3a58237047e085c1db40b584fa0a0405a40b78036061c04f824d0b8e017405b807701ce11e44f28775088a2fc447483e1033d02de02e824d13ce171c25880b70bca18042f786db0206099c03380a4820712c42a785af0d3a20cc41a883d100e28043fb803f069a14a41d183f506b201fa05bc05d049a279c2e380b711d203ec13381a702ea0bf207dc5af0d3a20d441e87610fee0d6429483f500fd02de02e824d13ce171c10683fd03722ce413381f301f6069c0da80b681f708b413381a7036a076413540ef93ce071c1d840cd82e2059c08240c98282067a03fc39f056e0e62013c16902ce0bc2004c009004e01fc03d88fc80ff01fc01384e6813f0b7c003875c80ff002403d802b0032009c47e81bf00fe257400785f70d3a20d441d805d15421da463285710b7e1534168891903e608341ba85a280ff009c47e82d112320bb42268009049a279c00c805d00fe) (ReplayFast.packedGroup 6 0x91447e401780020012003c0090e4e001c008c001001f00d44af400785a200040048727150e006c3f28003801200ac000895f12320bb41c2881f00ba171c27b839b0ed6083431585af03ba1f241f44001800200ac00183f30011000600f80190012008c001865512be000448c800700ee31644f2847509a20ab409584430022071c0f5836508360f3c2ec83c6800f0064004802312be000c32a802b16e220cc41a8af51542001c4e8824b0b7e07cc0b8800f12aa01ac38a85a704f20c4a007c5bf0b4a26742af82790601001e40380190012008c4af80030caa003c01585f70c6230741738345070620ba000c2b502220ad4004802312be007c23d805d000201dc268857e80030024011895f00320ab44178323053a1aac02e801f08f60eec15a88751296000c32a800f005610b400385bf004e255405384150eb21a741bb8833107e20d40198af514a2005c2ab8a0116ee0ba412e81fb176e03843aa81150f2e13fc0ff81c101a60004016402798b210ea00fc0090046257c01780190012008c0018655001e00ac2fb894b10ea246401380af0d3a20cc41e883b006629443fb8769050a0ab454e882f030204d400f897b094a0f12013c5f70e9e0ab403b8a9d004e00c2017c009018a0ad400c802300061954007802b12be255408885f7055a2a740138053006201da00cc009004623f400c82d1005e0a2c0048023000600ac4af807709a211d43f28c8b02520ea427a844b058211141ac82d308261fbc09181e918ce09e43fd8933010e153c3e6402f80320b440048023051600bc3f285bf03e610b40018655001e0bb42c1847b00ba062c106869d06ee05245ea8832805f00ac0df882d0005007e0018009005615440f640198012008c47e802b000617dc00481bf1672008c32a800f0b7e0b4448c81f3003201dc34e80390fc9006600180090caa003c01585f70d3a06c44198835154215c42a6820b0b4a2552003c02b000600241918227007a001a00bc78b00662bd4608824100be115410981e6800f00ac00185ad0a9e0a7400486ab0bee21fc113843910ae216c0f087470ece0db2001c01b002e007c003801900061b0c03c81f3055a023c18a40038032000c017807708ea0f2410080aa805f005c004801f0d4200ac2ff800305be00640178c4f02b625541ac835c805f006400485c7005e00ec4e881f30f363034047838b006d00ee03c801e805f000c00f8019007600bc021403b85be0cec19c8843082e01e2017c0070006005c0158009003e10b416f8019005e171c02c853503e2190c42089f912aa0ab456d803b108a2bd403540438006005c3618009003e0b7c00c84090a8613bc03c89d103e60c5c0478b7515d203ca017c019003e000c16f8409005e010c2a5854705ae24644e881f30f3605d4047838b0ee60862021c019003e0b7c00b86c300060aac19d8339044618f4421402f881201640c886430685007e00480af0032002400b86a1005617fc00183bb021e11ec06f805d00ee1c9c1be879f097a25541ac8415013100660218017801a000e00d8007002e000c00c800900ee00bc00f80ae805f00ac0048b69109e1fdc16f8c1507822f1c2998954803f1b0c05a40198032001c00180090046005c03b895f003e24644f282ad05fe20bc008802f13a207cc20b8c0d029a1dcc4f489f8805f002401585af0d3a20f43fb8835154220cc528854f0d5621d403b81810b8e00bc4aa84f716f2149c1d6862b07ea19ec2f281b7018e0a8408980dd083a1ce2017c9e508d60abc22381b906b22b0200fc2d7003300240118007000601dc00b895f015e0ab40088084800700242168727002e00ac00f895f000618a41e080af0032255200fc007055a00242168727002e171c01781810962033c04b895501fa001c17f882f003e0df4088824b13a205c401bc0d10625007e0c0802b001210b4393894b10ea12c42a785af0d3a20cc41f8835107a00cc0ac87331402007c3fb815311160c9c291806300c21a4424d84670dce0302017c007001202bc1568009085a1c9c00b8007105e002421687270b8e0174017801912aa03143cd8918805f0024355842d0e4e00ac4a588750962153c2d7869d106620d441e803302b22a8400f8b730fee12241ac835f00fe01f41fa824117520bb200cc05d087611cc045837d036a2fc401b819e802f006400b800700ee00bc1568006805f010c00486a100562b6c4228a510b7600bc05782df0222012462c81f5049627443e180f50395010e01583c10011006600480170d4200ac2ff800718fa0e242d585af108a29441568009085a1c9c350802b007618a4125879b12aa07d407a8054802f001c004802300f6257a003c03f0fca001c00b801a800f001c006c00900460672003c03f0012003401581bf000e17fc2fc82dd05a204b443a83030d422da442787f7096e2114528815715ea1d4c27b85e7014212a41b882430af61d3405d8728800f003416e801b00320b3400380ea803300ac0df81b300860064226869d06fe20d42e3805d14022a844548abd00ee0d6449a404585ba02ba021c02b0b5e0062006c00d007f04b447e401f895a18040404017801200ac2fc801705f50036006801b001200ac16e85f9015e005c0b9400d8fca003400d80198012008c1688919002f01744b280ed0495003600d8009004600ac0df895f103e))) (q (q (ReplayFast.packedGroup 5 0x22010c017008a002200fc3f90656039200bc8fd00230004243400f800e01dc00280010012003c361830d066e008c3f4832b103e00d2007c00f05b6003c00b8009001a1a8400882b5000a00ac000801f167206e43f282ed09ee0bac25d895c803f004400080b90fca003a00bc00f05b6003401585f3001e0a8c19685e500121a8400283250022000400b85af0fca06cc27b83e90c560e6a00bc001052607cc2dd87e50082081c3d081c50f85004e0028a430011004621a800f800209ec01f400d8012008c4af4007800a10b400680070012003421687270002003c4af84591869003e007800d001210b43938010801f002401580050b661a740078835140210b439388a900260ad417680ae802700ac2d9800f000a002434e883314a212c441e87f7106a280406a8b4d02ae10f41ac84370d1a1dfc454838107f60d3420c8aa1100e10b439388750c6a1264375825f065202b444e400f801e0ad4004802b000a16cc34e883315ea00342168727000202bc4af82ed07da036c02e80131266024405c4013861a1adc13780bf0209003e0068009085a1c9c0008435001d003600486a1085a001401585a1002d00160068077001200343938001004a23f400280250012003439388fd002600ac000819d12be0cfc18687e502e60c0c269801f089a10545b8893310661aac52887cd0a9a153c0f985a901fe18ac03687e30dd5007e18686b70042007a012c013000209ea009c025001a01dc00487270002004c00d819d0d420914013c4bd11fa06cc06a8b488027003403b802b00121c9c00085b300260a8c18d800e80270024012800d00ee00ac393800111fa05cc06a8b71107e28d402e809b011a092400981b9039e2c443e1893301d20b92012c009001a1c9c1c9800d00121c9c000802508b2257a012c00d00ee00243938001005612f40e68111074e132400d8a870d3a09a420485c71066179433f8207100e03e2006c001001a0094243803e804b017423a800105460b6c0b987ad07522fc4124801306a10036004800d00560fcc00480010046257c3f28034803f03fc03980710241003600d8001001a007c122812d000209143c7401f801a11dc000801b0526171c02e84bb0f5a00943cf400d8222002405782df0036003400f82b50b8e11d420480010526252c4aa802709720e4a013c0090d4200ac2a785af06fe1a741ca8833106a0d644038a5115422af42b785e50bda17f433f862b18b6165437481a309fa035c0f2401f88ea000420f8019039a03da00cc7e5007d005e003800900361c9c00b80af05ba23f400080090e4e005c05784af0d4200ac16b891909921e4a00bc001002e) (ReplayFast.packedGroup 4 0x18a41b78107058e24cc14886a70126009c02b81950209000600d8033025a001c01780010f86004c0114033825a0bec00d80350032002401c87c300a200cc14788e90b9619ca01ac0310032257c17d801b001201bc01c86290f8600cc474829705221fba018c077005200c400cc02d0031003632a8009001a0094149802b0cfa00d41c78208806b00d40144045800a2d5201ac277061d00a601680290032017401a4029805a0bea004c009003500061ab80008007000c0144043971e0002020c0f1000100fe0e88000807b2194000403b86ce000201cc1a5000100de0d08000806b1c840004033910a0002018c55d000100be05e8000805b2854000402b827e0002012c4810001008e10f800080432774000401f80d2000200bcc3d0001004e0e480008023186c000400f8ab60002006c40f000100262e18000800f183c00040058b8a0002001c567000300040028009001e008c16f8187096e02bc5b4884f0fee004c037812d00121c9c0078005004612dc0c38b69109e1fdc00982d5124a107c16f80af08f21b0c2368ba107b20dec0a54001800e01dc0108005001200ac0008017056a004447e80250b5e0034361801f12660bb4048895d150e000a006c0050012003c00684b70c0500960108017000202e200bc435002d007e0028001003e)) (q (ReplayFast.packedGroup 3 0xc02082fa8007257c014803111fa00042578b8b106a28044a5830300062aca000c0190016004c01b801b000e04b447e881f0dba00ec000801500120bec074800f001a0dbc097400f803200c417d806f089a0004074800b002600dc00d8007003a04b447e881f0dba00ec02e8141001e04bc18c82e502f2024c093833102ee122c188400f8032050c082400d806e001c36e83050666003c139826d0cfa0a3c114400b8026006c09688fd103e000400a800b07f200dc02780070012009401f82930056010c576867d015200341448075045d004e09680290032006c009816d05f5004e018801912be000417d80e900de) (ReplayFast.packedGroup 2 0x16812d006223f400080030606001406a8029003200c4226837f171620d423d8a01145e0112002c3bb0031000e0148031000623f40008655171620d4500830305f61134454837f0032001402e8021003e001c0178017007a00442084007803204043e140038032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480280 : (runProg 6 (evenMask 217) (s2480280,get4 s2480280 0) p2480280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h60 h64 h74 h84 h89 h92 h96 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u84 Z1002 84),(R u100 Z2048 100),Z2772⟩,⟨⟨(R u7 Z315 7),Z3923,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1196,(R u37 Z2278 37),Z2909⟩,⟨⟨Z579,Z4021,Z579,Z579⟩,Z1534,Z2404,(R Z3263 u123 123)⟩,⟨⟨Z771,Z4115,Z771,Z771⟩,(R u100 Z1845 100),(R Z2589 u122 122),Z3551⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1051,(R u121 Z2096 121),Z2801⟩,⟨⟨(R u7 Z343 7),(R Z3945 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1254 57),Z2330,(R u57 Z3106 57)⟩,⟨⟨Z631,Z4040,Z631,Z631⟩,Z1563,(R Z2457 u44 44),Z3324⟩,⟨⟨(R Z809 u96 96),Z4133,(R Z809 u96 96),(R Z809 u96 96)⟩,(R u37 Z1873 37),(R Z2641 u123 123),Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1112,Z2154,Z2837⟩,⟨⟨(R u65 Z424 65),Z3964,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1384,Z2354,(R u121 Z3150 121)⟩,⟨⟨Z688,Z4059,Z688,Z688⟩,(R Z1604 u96 96),Z2482,Z3388⟩,⟨⟨Z883,Z4152,Z883,Z883⟩,(R u37 Z1906 37),(R u100 Z2685 100),Z3663⟩⟩,⟨⟨⟨Z261,Z3895,Z261,Z261⟩,(R u7 Z1148 7),(R Z2217 u123 123),(R Z2880 u64 64)⟩,⟨⟨Z509,Z4001,Z509,Z509⟩,(R u28 (R Z1415 u20 20) 28),Z2375,(R Z3209 u122 122)⟩,⟨⟨(R u7 Z725 7),(R Z4078 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1734 u36 36),(R u121 Z2529 121),Z3458⟩,⟨Z932,(R u101 Z1940 101),(R u101 Z2745 101),Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z1019 84),(R u100 Z2054 100),Z2783⟩,⟨⟨(R u71 Z321 71),Z3927,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1205 u20 20),Z2299,(R u57 Z2924 57)⟩,⟨⟨(R (R Z596 u74 74) u92 92),Z4026,(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,Z1544,Z2414,Z3304⟩,⟨⟨Z777,Z4119,Z777,Z777⟩,(R u100 Z1852 100),(R Z2593 u122 122),Z3570⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1070 u69 69),(R u121 Z2109 121),Z2805⟩,⟨⟨(R u71 Z364 71),Z3950,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1313 u30 30) u58 58),Z2336,(R u57 Z3116 57)⟩,⟨⟨(R Z646 u69 69),Z4044,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1571,(R (R Z2461 u44 44) u64 64),Z3331⟩,⟨⟨(R u1 Z830 1),Z4138,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u37 Z1885 37),(R Z2646 u123 123),Z3619⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,Z1121,(R (R Z2168 u74 74) u122 122),Z2845⟩,⟨⟨Z444,Z3969,Z444,Z444⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2361,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z700 u74 74),Z4064,(R Z700 u74 74),(R Z700 u74 74)⟩,(R u37 (R u1 Z1666 1) 37),Z2486,Z3417⟩,⟨⟨(R u84 Z894 84),Z4157,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u37 Z1910 37),Z2700,Z3689⟩⟩,⟨⟨⟨Z284,Z3902,Z284,Z284⟩,(R u71 Z1161 71),Z2250,Z2886⟩,⟨⟨Z522,Z4007,Z522,Z522⟩,(R Z1470 u30 30),Z2379,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z740 71),Z4086,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u100 Z1751 100),Z2544,Z3479⟩,⟨(R u84 Z944 84),(R u37 (R u7 Z1973 7) 37),Z2755,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2061,Z2791⟩,⟨⟨(R u71 Z332 71),Z3932,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1220 84),(R u101 Z2311 101),(R u57 Z2928 57)⟩,⟨⟨Z602,Z4030,Z602,Z602⟩,(R Z1548 u96 96),Z2427,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨Z788,Z4123,Z788,Z788⟩,(R u100 Z1858 100),Z2601,Z3577⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,Z2126,Z2811⟩,⟨⟨(R u71 Z368 71),Z3954,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1339 u74 74) u89 89) u122 122),Z2342,(R u121 Z3132 121)⟩,⟨⟨Z659,Z4049,Z659,Z659⟩,Z1591,Z2465,Z3338⟩,⟨⟨(R u65 Z849 65),Z4142,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 Z1891 101),(R u60 Z2652 60),Z3635⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3879,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1126,(R (R Z2191 u44 44) u59 59),Z2856⟩,⟨⟨Z456,Z3973,Z456,Z456⟩,(R u60 (R u28 Z1398 28) 60),Z2367,Z3192⟩,⟨⟨(R Z704 u74 74),(R Z4069 u96 96),(R Z704 u74 74),(R Z704 u74 74)⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2493 57),Z3428⟩,⟨⟨(R u84 Z903 84),Z4163,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1931,Z2722,Z3707⟩⟩,⟨⟨⟨Z290,Z3906,Z290,Z290⟩,(R u71 Z1169 71),Z2256,Z2890⟩,⟨⟨Z529,Z4011,Z529,Z529⟩,(R Z1494 u89 89),Z2383,Z3246⟩,⟨⟨(R u71 Z748 71),Z4091,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1755,(R Z2563 u58 58),Z3521⟩,⟨(R u84 Z950 84),(R u101 (R u71 Z1999 71) 101),Z2762,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3820,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,(R u57 Z2074 57),Z2795⟩,⟨⟨(R u7 Z339 7),Z3941,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1232 u96 96),(R u101 Z2320 101),(R u121 Z2942 121)⟩,⟨⟨(R Z621 u5 5),(R Z4035 u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1554,Z2434,Z3320⟩,⟨⟨Z799,Z4129,Z799,Z799⟩,(R u100 Z1867 100),(R Z2619 u59 59),Z3595⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3861,(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z1101 u30 30),(R (R Z2141 u44 44) u58 58),Z2829⟩,⟨⟨Z387,Z3959,Z387,Z387⟩,(R u28 Z1344 28),Z2346,(R u121 Z3142 121)⟩,⟨⟨(R Z676 u30 30),Z4055,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1597,Z2475,Z3382⟩,⟨⟨Z864,Z4147,Z864,Z864⟩,(R u101 Z1898 101),(R u84 Z2677 84),Z3647⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3883,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u7 Z1135 7),Z2205,Z2862⟩,⟨⟨Z461,Z3978,Z461,Z461⟩,(R u28 Z1406 28),Z2371,Z3204⟩,⟨⟨(R u7 Z714 7),(R Z4073 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1712,(R u121 Z2516 121),Z3452⟩,⟨Z908,(R u101 Z1936 101),(R u101 Z2736 101),Z3713⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3914,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1175 71),(R u100 Z2264 100),Z2901⟩,⟨⟨Z541,Z4017,Z541,Z541⟩,(R Z1499 u89 89),Z2389,(R Z3258 u123 123)⟩,⟨⟨Z758,Z4096,Z758,Z758⟩,(R Z1787 u36 36),Z2573,Z3534⟩,⟨Z969,Z2026,Z2767,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z1008 84),(R u100 Z2049 100),Z2773⟩,⟨⟨(R u7 Z316 7),Z3924,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1197,(R u37 Z2285 37),Z2910⟩,⟨⟨Z581,Z4023,Z581,Z581⟩,Z1535,Z2409,Z3292⟩,⟨⟨Z772,Z4116,Z772,Z772⟩,(R u100 Z1846 100),Z2590,Z3566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1054,(R u121 Z2100 121),Z2802⟩,⟨⟨(R u7 Z344 7),Z3946,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1288,Z2332,(R u57 Z3110 57)⟩,⟨⟨Z632,Z4041,Z632,Z632⟩,Z1566,(R (R Z2458 u44 44) u64 64),Z3326⟩,⟨⟨(R u1 Z814 1),Z4134,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 Z1875 37),(R Z2642 u123 123),Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1116,(R Z2164 u122 122),Z2839⟩,⟨⟨(R u65 Z428 65),(R Z3965 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1388 u89 89) u92 92),Z2356,Z3158⟩,⟨⟨Z694,Z4060,Z694,Z694⟩,(R u28 Z1611 28),Z2483,Z3390⟩,⟨⟨Z884,Z4153,Z884,Z884⟩,(R u37 Z1907 37),(R u84 Z2686 84),Z3665⟩⟩,⟨⟨⟨Z264,Z3896,Z264,Z264⟩,(R u7 Z1149 7),(R Z2219 u123 123),(R Z2881 u64 64)⟩,⟨⟨Z514,(R Z4002 u96 96),Z514,Z514⟩,Z1447,Z2376,(R Z3210 u122 122)⟩,⟨⟨(R u71 Z733 71),Z4083,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1735 u36 36),(R u121 Z2532 121),Z3469⟩,⟨Z935,(R u101 Z1941 101),Z2748,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u84 Z1020 84) u92 92),(R u100 Z2055 100),Z2784⟩,⟨⟨(R u71 Z327 71),Z3928,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1209 84),(R u101 Z2304 101),(R u57 Z2925 57)⟩,⟨⟨(R Z597 u92 92),Z4027,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1545,Z2415,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z778,Z4120,Z778,Z778⟩,(R u100 Z1853 100),Z2594,Z3572⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1072 u69 69),Z2112,Z2806⟩,⟨⟨(R u71 Z365 71),Z3951,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2339,(R u57 Z3118 57)⟩,⟨⟨(R Z647 u69 69),Z4045,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1572,Z2462,Z3333⟩,⟨⟨Z833,Z4139,Z833,Z833⟩,(R u37 (R Z1888 u5 5) 37),Z2647,Z3620⟩⟩,⟨⟨⟨Z152,Z3876,Z152,Z152⟩,Z1123,(R (R Z2169 u74 74) u122 122),Z2847⟩,⟨⟨Z447,Z3970,Z447,Z447⟩,(R (R Z1392 u92 92) u123 123),Z2362,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z701 u74 74),(R Z4065 u96 96),(R Z701 u74 74),(R Z701 u74 74)⟩,(R u37 (R u1 Z1672 1) 37),Z2487,Z3424⟩,⟨⟨Z899,Z4158,Z899,Z899⟩,(R u37 Z1911 37),(R u37 Z2703 37),Z3690⟩⟩,⟨⟨⟨Z285,Z3903,Z285,Z285⟩,(R u71 Z1163 71),(R u100 Z2251 100),Z2887⟩,⟨⟨Z523,Z4008,Z523,Z523⟩,(R Z1471 u30 30),Z2380,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z742 71),Z4087,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z1752 100),Z2557,Z3505⟩,⟨(R u84 Z945 84),(R u37 (R u7 Z1974 7) 37),Z2757,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3801,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,Z2064,Z2792⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3936,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1221 84),(R u101 Z2313 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z605,Z4032,Z605,Z605⟩,(R Z1549 u96 96),Z2429,Z3317⟩,⟨⟨Z791,Z4124,Z791,Z791⟩,(R u100 Z1859 100),(R Z2615 u59 59),Z3586⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1095,Z2135,Z2813⟩,⟨⟨(R u71 Z369 71),Z3955,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2343,(R u121 Z3136 121)⟩,⟨⟨Z663,(R Z4050 u96 96),Z663,Z663⟩,Z1592,Z2467,Z3339⟩,⟨⟨(R u65 Z853 65),Z4143,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u101 Z1892 101),(R u60 Z2658 60),Z3641⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3880,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1127,(R (R Z2193 u44 44) u59 59),Z2858⟩,⟨⟨Z458,Z3974,Z458,Z458⟩,(R u28 Z1400 28),Z2368,Z3193⟩,⟨⟨Z705,(R Z4070 u96 96),Z705,Z705⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2497 57),Z3433⟩,⟨⟨(R u84 Z904 84),Z4164,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u101 Z1932 101),(R u101 Z2729 101),Z3708⟩⟩,⟨⟨⟨Z293,Z3908,Z293,Z293⟩,(R u71 Z1171 71),(R u100 Z2258 100),Z2894⟩,⟨⟨Z531,Z4012,Z531,Z531⟩,(R Z1495 u89 89),Z2385,Z3247⟩,⟨⟨(R u71 Z749 71),Z4092,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1758,(R Z2565 u58 58),Z3525⟩,⟨(R u84 Z952 84),(R u101 (R u71 Z2000 71) 101),Z2764,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1034,(R u57 Z2076 57),Z2796⟩,⟨⟨(R u7 Z340 7),Z3942,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1242 57),(R u101 Z2322 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R Z625 u5 5),Z4036,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1557,Z2435,Z3321⟩,⟨⟨Z802,Z4130,Z802,Z802⟩,(R u100 Z1868 100),(R Z2620 u59 59),Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1102 u30 30),(R Z2142 u58 58),Z2830⟩,⟨⟨(R u1 Z389 1),Z3961,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u28 Z1346 28),Z2347,(R u121 Z3143 121)⟩,⟨⟨(R Z678 u30 30),Z4056,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1598,Z2476,Z3384⟩,⟨⟨Z871,Z4148,Z871,Z871⟩,(R u101 Z1899 101),(R u100 Z2679 100),Z3649⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3884,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u7 Z1139 7),Z2209,Z2863⟩,⟨⟨Z493,Z3979,Z493,Z493⟩,(R u60 (R u28 Z1407 28) 60),Z2372,(R Z3205 u122 122)⟩,⟨⟨(R u7 Z720 7),(R Z4074 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1729,(R u121 Z2519 121),Z3454⟩,⟨Z915,(R u101 Z1937 101),(R u101 Z2738 101),Z3715⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3919,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1182,(R u100 Z2267 100),Z2906⟩,⟨⟨Z545,Z4018,Z545,Z545⟩,Z1531,Z2392,(R Z3259 u123 123)⟩,⟨⟨Z761,Z4100,Z761,Z761⟩,(R Z1788 u36 36),Z2577,Z3539⟩,⟨(R u84 Z997 84),Z2031,Z2768,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R u84 Z1017 84) u92 92),(R u100 Z2050 100),Z2780⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3925,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1198,(R u37 Z2291 37),Z2911⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z4024,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,Z1536,Z2411,Z3293⟩,⟨⟨Z773,Z4117,Z773,Z773⟩,(R u100 Z1848 100),(R Z2591 u122 122),Z3568⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1058,(R u121 Z2102 121),Z2803⟩,⟨⟨(R u71 Z362 71),Z3947,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u28 Z1291 28),Z2333,(R u57 Z3111 57)⟩,⟨⟨Z635,Z4042,Z635,Z635⟩,Z1568,(R Z2459 u64 64),Z3327⟩,⟨⟨(R u1 Z817 1),Z4135,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 Z1879 37),(R Z2644 u123 123),Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1117,(R (R Z2166 u74 74) u122 122),Z2841⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z3966,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2358,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z698,Z4061,Z698,Z698⟩,(R u28 Z1612 28),Z2484,Z3403⟩,⟨⟨(R u84 Z891 84),Z4154,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u37 Z1908 37),(R u100 (R u84 Z2689 84) 100),Z3670⟩⟩,⟨⟨⟨Z267,Z3897,Z267,Z267⟩,Z1151,(R Z2220 u123 123),(R Z2884 u64 64)⟩,⟨⟨Z515,Z4004,Z515,Z515⟩,Z1461,Z2377,Z3211⟩,⟨⟨(R u71 Z736 71),Z4084,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z1749 100),Z2537,Z3470⟩,⟨(R Z938 u20 20),(R u37 (R u7 Z1962 7) 37),Z2753,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u84 Z1021 84) u92 92),(R u100 Z2056 100),Z2788⟩,⟨⟨(R u71 Z330 71),Z3929,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1212,(R u101 Z2307 101),(R u57 Z2926 57)⟩,⟨⟨(R (R Z598 u74 74) u92 92),Z4028,(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,Z1546,Z2418,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z779,Z4121,Z779,Z779⟩,(R u100 Z1855 100),Z2595,Z3574⟩⟩,⟨⟨⟨Z61,Z3835,Z61,Z61⟩,(R Z1073 u69 69),Z2117,Z2807⟩,⟨⟨(R u71 Z366 71),Z3952,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R (R Z1337 u74 74) u89 89) u92 92) u122 122),Z2340,(R u57 Z3123 57)⟩,⟨⟨(R Z649 u69 69),Z4046,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1574,Z2463,Z3335⟩,⟨⟨(R u65 Z840 65),Z4140,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 Z1889 101),Z2648,Z3632⟩⟩,⟨⟨⟨Z178,Z3877,Z178,Z178⟩,Z1124,Z2170,Z2850⟩,⟨⟨Z450,Z3971,Z450,Z450⟩,(R u28 Z1395 28),Z2365,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z702,(R Z4066 u96 96),Z702,Z702⟩,(R u37 (R u1 Z1677 1) 37),Z2488,Z3425⟩,⟨⟨(R u84 Z901 84),Z4160,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u37 Z1912 37),(R u37 Z2710 37),Z3691⟩⟩,⟨⟨⟨Z287,Z3904,Z287,Z287⟩,(R u71 Z1165 71),Z2253,Z2888⟩,⟨⟨Z525,Z4009,Z525,Z525⟩,(R Z1472 u30 30),Z2381,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u71 Z745 71),Z4088,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u100 Z1753 100),Z2560,Z3506⟩,⟨(R u84 Z947 84),(R u101 (R u71 Z1988 71) 101),Z2758,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1028,(R u57 Z2067 57),Z2793⟩,⟨⟨Z334,Z3938,Z334,Z334⟩,Z1224,(R u101 Z2316 101),(R u121 Z2939 121)⟩,⟨⟨Z609,Z4033,Z609,Z609⟩,(R Z1550 u96 96),Z2430,Z3318⟩,⟨⟨Z795,Z4125,Z795,Z795⟩,(R u100 Z1865 100),(R Z2616 u59 59),Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1097 u30 30),(R (R Z2138 u44 44) u58 58),Z2815⟩,⟨⟨(R u71 Z370 71),Z3956,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1341,Z2344,(R u121 Z3137 121)⟩,⟨⟨(R Z673 u30 30),Z4052,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1594,Z2471,Z3341⟩,⟨⟨(R u65 Z856 65),Z4145,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u101 Z1895 101),Z2674,Z3644⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3881,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,Z1128,(R (R Z2194 u44 44) u59 59),Z2859⟩,⟨⟨Z459,Z3975,Z459,Z459⟩,(R u60 (R u28 Z1401 28) 60),Z2369,Z3199⟩,⟨⟨(R u7 Z710 7),(R Z4071 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2499 57),Z3443⟩,⟨⟨(R u84 Z905 84),Z4167,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u101 Z1933 101),(R u101 Z2732 101),Z3710⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3909 u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1172 71),(R u100 Z2260 100),Z2896⟩,⟨⟨Z535,Z4013,Z535,Z535⟩,(R Z1496 u89 89),Z2386,Z3252⟩,⟨⟨(R u71 Z751 71),Z4093,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1763,(R Z2566 u58 58),Z3530⟩,⟨Z958,Z2011,Z2765,Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,(R Z1046 u5 5),(R u57 Z2080 57),Z2797⟩,⟨⟨(R u7 Z341 7),Z3943,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1248 57),Z2325,(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z626,Z4037,Z626,Z626⟩,Z1560,Z2444,Z3322⟩,⟨⟨(R Z805 u96 96),Z4131,(R Z805 u96 96),(R Z805 u96 96)⟩,(R u100 Z1869 100),Z2633,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1104,(R (R Z2143 u44 44) u58 58),Z2833⟩,⟨⟨(R u1 Z398 1),Z3962,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1347 28),Z2348,(R u121 Z3144 121)⟩,⟨⟨Z681,Z4057,Z681,Z681⟩,(R Z1600 u96 96),Z2477,Z3385⟩,⟨⟨Z873,Z4149,Z873,Z873⟩,(R u101 Z1901 101),(R u84 Z2680 84),Z3651⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3885,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u7 Z1145 7),Z2211,Z2865⟩,⟨⟨Z497,Z3999,Z497,Z497⟩,(R u60 (R u28 Z1410 28) 60),Z2373,(R Z3206 u122 122)⟩,⟨⟨(R u7 Z722 7),(R Z4075 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1730,(R u121 Z2523 121),Z3455⟩,⟨Z917,(R u101 Z1938 101),(R u101 Z2740 101),Z3716⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3920,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1184,(R Z2272 u124 124),Z2907⟩,⟨⟨Z546,(R Z4019 u96 96),Z546,Z546⟩,Z1532,Z2394,(R Z3260 u123 123)⟩,⟨⟨Z762,Z4102,Z762,Z762⟩,(R u100 Z1799 100),Z2586,Z3545⟩,⟨(R u84 Z999 84),(R Z2033 u36 36),Z2770,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R u84 Z1018 84) u92 92),Z2051,Z2781⟩,⟨⟨(R u71 Z320 71),Z3926,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1203 u20 20),(R u37 Z2294 37),(R u57 Z2923 57)⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z4025,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,Z1543,Z2412,Z3298⟩,⟨⟨Z774,Z4118,Z774,Z774⟩,(R u100 Z1849 100),(R Z2592 u122 122),Z3569⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1062,(R u121 Z2106 121),Z2804⟩,⟨⟨(R u71 Z363 71),Z3949,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u28 Z1302 28),Z2335,(R u57 Z3112 57)⟩,⟨⟨Z637,Z4043,Z637,Z637⟩,Z1569,(R (R Z2460 u44 44) u64 64),Z3328⟩,⟨⟨(R u1 Z828 1),Z4136,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u37 Z1880 37),(R Z2645 u123 123),Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1119,(R (R Z2167 u74 74) u122 122),Z2843⟩,⟨⟨Z441,Z3967,Z441,Z441⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2359,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z699 u74 74),Z4063,(R Z699 u74 74),(R Z699 u74 74)⟩,(R (R Z1630 u30 30) u64 64),Z2485,Z3410⟩,⟨⟨(R u84 Z892 84),Z4156,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u37 Z1909 37),(R u100 (R u84 Z2692 84) 100),Z3675⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3898,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1158 71),(R Z2221 u123 123),(R Z2885 u64 64)⟩,⟨⟨Z520,Z4006,Z520,Z520⟩,(R Z1469 u30 30),Z2378,Z3231⟩,⟨⟨(R u71 Z739 71),Z4085,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u100 Z1750 100),Z2541,Z3477⟩,⟨(R Z940 u20 20),(R u37 (R u7 Z1971 7) 37),Z2754,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u84 Z1022 84) u92 92),Z2057,Z2790⟩,⟨⟨(R u71 Z331 71),Z3930,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1215 84),(R u101 Z2310 101),(R u57 Z2927 57)⟩,⟨⟨Z599,Z4029,Z599,Z599⟩,(R Z1547 u96 96),Z2420,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨Z785,Z4122,Z785,Z785⟩,(R u100 Z1857 100),Z2600,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1075 u69 69),Z2124,Z2808⟩,⟨⟨(R u71 Z367 71),Z3953,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R (R Z1338 u74 74) u89 89) u92 92) u122 122),Z2341,(R u57 Z3124 57)⟩,⟨⟨Z652,Z4048,Z652,Z652⟩,Z1590,Z2464,Z3337⟩,⟨⟨(R u65 Z847 65),Z4141,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 Z1890 101),(R u60 Z2649 60),Z3633⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3878,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1125,Z2188,Z2855⟩,⟨⟨Z453,Z3972,Z453,Z453⟩,(R u28 Z1397 28),Z2366,Z3188⟩,⟨⟨(R Z703 u74 74),(R Z4068 u96 96),(R Z703 u74 74),(R Z703 u74 74)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2490 57),Z3427⟩,⟨⟨(R u84 Z902 84),Z4161,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u37 Z1913 37),(R u37 Z2716 37),Z3696⟩⟩,⟨⟨⟨Z289,Z3905,Z289,Z289⟩,(R u71 Z1167 71),(R u100 Z2254 100),Z2889⟩,⟨⟨Z526,Z4010,Z526,Z526⟩,Z1476,Z2382,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z746 71),Z4090,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u100 Z1754 100),(R Z2562 u58 58),Z3519⟩,⟨(R u84 Z948 84),(R u101 (R u71 Z1997 71) 101),Z2760,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1030,(R u57 Z2070 57),Z2794⟩,⟨⟨(R u7 Z338 7),Z3939,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u84 Z1227 84),(R u101 Z2317 101),(R u121 Z2940 121)⟩,⟨⟨(R Z620 u5 5),Z4034,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1553,Z2432,Z3319⟩,⟨⟨Z797,Z4128,Z797,Z797⟩,(R u100 Z1866 100),(R Z2618 u59 59),Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1098 u30 30),(R (R Z2140 u44 44) u58 58),Z2817⟩,⟨⟨Z386,Z3958,Z386,Z386⟩,(R u28 Z1342 28),Z2345,(R u121 Z3138 121)⟩,⟨⟨(R Z675 u30 30),Z4054,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1595,Z2472,Z3380⟩,⟨⟨(R Z859 u89 89),Z4146,(R Z859 u89 89),(R Z859 u89 89)⟩,(R u101 Z1896 101),(R u100 Z2676 100),Z3645⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3882,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u7 Z1132 7),(R (R Z2195 u44 44) u59 59),Z2860⟩,⟨⟨Z460,Z3976,Z460,Z460⟩,(R u60 (R u28 Z1404 28) 60),Z2370,Z3200⟩,⟨⟨(R u7 Z713 7),(R Z4072 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2503 57),Z3449⟩,⟨(R u84 Z906 84),(R u101 Z1934 101),(R u101 Z2734 101),Z3712⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3910 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1174 71),Z2262,Z2900⟩,⟨⟨Z538,Z4016,Z538,Z538⟩,(R Z1498 u89 89),Z2388,Z3257⟩,⟨⟨Z754,Z4094,Z754,Z754⟩,Z1765,(R Z2567 u58 58),Z3531⟩,⟨Z961,Z2025,Z2766,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1049 u5 5),(R u121 Z2093 121),Z2799⟩,⟨⟨(R u7 Z342 7),Z3944,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1253 57),Z2329,Z3105⟩,⟨⟨Z628,Z4039,Z628,Z628⟩,Z1562,(R (R Z2456 u44 44) u64 64),Z3323⟩,⟨⟨(R Z808 u96 96),Z4132,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u100 Z1870 100),Z2639,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1108,Z2145,Z2834⟩,⟨⟨Z410,Z3963,Z410,Z410⟩,(R Z1367 u59 59),Z2349,(R u121 Z3149 121)⟩,⟨⟨Z686,Z4058,Z686,Z686⟩,(R Z1603 u96 96),Z2480,Z3386⟩,⟨⟨Z882,Z4151,Z882,Z882⟩,(R u101 (R Z1904 u69 69) 101),(R u100 (R u84 Z2683 84) 100),Z3661⟩⟩,⟨⟨⟨Z247,Z3886,Z247,Z247⟩,(R u7 Z1146 7),Z2214,Z2869⟩,⟨⟨Z506,Z4000,Z506,Z506⟩,(R u60 (R u28 Z1413 28) 60),Z2374,(R Z3207 u122 122)⟩,⟨⟨(R u7 Z723 7),(R Z4077 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1732,(R u121 Z2525 121),Z3456⟩,⟨Z930,(R u101 Z1939 101),(R u101 Z2742 101),Z3718⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3922,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1186,Z2276,Z2908⟩,⟨⟨(R Z568 u44 44),Z4020,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1533,Z2401,(R Z3262 u123 123)⟩,⟨⟨Z768,Z4114,Z768,Z768⟩,Z1817,(R Z2588 u122 122),Z3550⟩,⟨(R u84 Z1000 84),(R Z2034 u36 36),Z2771,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480280 ok2480280)
