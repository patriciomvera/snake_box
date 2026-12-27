import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2446276 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 565315) (lf 136905708339416) (lf 9518817198302440767492)) (node (lf 14295408787) (lf 119311307415701) (lf 3375433) (lf 14295408787)) (node (lf 1008894837821472912) (lf 12987084341976450695248) (lf 92369177608216) (lf 1008894837821472912)) (node (lf 16040468655) (lf 893035) (lf 1867855) (lf 16040468655))) (node (node (lf 13221666949) (lf 180325276237892) (lf 1148555360443678942) (lf 13221666949)) (node (lf 118209782145171) (lf 9076798001593970114710) (lf 3359079) (lf 118209782145171)) (node (lf 1368103) (lf 1013430876934635680) (lf 13087604776) (lf 1368103)) (node (lf 11879653521) (lf 140203907735787) (lf 123159664394326) (lf 11879653521))) (node (node (lf 92919001325701) (lf 15906480325) (lf 3178761) (lf 92919001325701)) (node (lf 119307280507017) (lf 14832853147) (lf 3219847) (lf 119307280507017)) (node (lf 8486285992611741450374) (lf 1892455) (lf 117659958689846) (lf 8486285992611741450374)) (node (lf 1396149973103861782) (lf 132507192074417) (lf 16644882534) (lf 1396149973103861782))) (node (node (lf 1187857) (lf 7584096337) (lf 3424553) (lf 1187857)) (node (lf 6375612447) (lf 53332690034775) (lf 11275395112) (lf 6375612447)) (node (lf 1044928033423917192) (lf 136904835915945) (lf 1736899) (lf 1044928033423917192)) (node (lf 69823216705591) (lf 1859763) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 1597573) (lf 1859779) (lf 139654822969562) (lf 1597573)) (node (lf 14295408773) (lf 972894631594852500) (lf 3244363) (lf 14295408773)) (node (lf 11476983971) (lf 123710025212121) (lf 10201194520) (lf 11476983971)) (node (lf 16040452263) (lf 132507057873125) (lf 16107823216) (lf 16040452263))) (node (node (lf 319495) (lf 1695949) (lf 1148553160883421374) (lf 319495)) (node (lf 7896026205551489900678) (lf 136904298930391) (lf 3441003) (lf 7896026205551489900678)) (node (lf 56628540153895) (lf 15772475619) (lf 117659019165736) (lf 56628540153895)) (node (lf 1080961229026295952) (lf 140203907735727) (lf 16644751446) (lf 1080961229026295952))) (node (node (lf 756688309476966532) (lf 663631) (lf 3244303) (lf 756688309476966532)) (node (lf 972861642219094152) (lf 14698569883) (lf 3441021) (lf 972861642219094152)) (node (lf 10920724719606218145828) (lf 1612349146650951718) (lf 131953610063926) (lf 10920724719606218145828)) (node (lf 105015642742935) (lf 1085498367919587504) (lf 17047683198) (lf 105015642742935))) (node (node (lf 14026940553) (lf 132506252353741) (lf 3522863) (lf 14026940553)) (node (lf 12819095703) (lf 69825364451415) (lf 1695879) (lf 12819095703)) (node (lf 3959808043) (lf 136905372803241) (lf 1867971) (lf 3959808043)) (node (lf 12819292335) (lf 16712130791) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 1597587) (lf 125908377247941) (lf 1720445434923434046) (lf 1597587)) (node (lf 30238650343447) (lf 188022797295638) (lf 3490135) (lf 30238650343447)) (node (lf 2751766533) (lf 123710025113761) (lf 123155503644696) (lf 2751766533)) (node (lf 3288719401) (lf 1957999) (lf 17047347326) (lf 3288719401))) (node (node (lf 1630343) (lf 1925327) (lf 8657969249) (lf 1630343)) (node (lf 10330428900450345598996) (lf 136903762026649) (lf 3408241) (lf 10330428900450345598996)) (node (lf 127004935774371) (lf 125909316706469) (lf 131952670539816) (lf 127004935774371)) (node (lf 12282388643) (lf 9372026984762365821102) (lf 131956428636256) (lf 12282388643))) (node (node (lf 9961593105864873607174) (lf 1712335) (lf 3424537) (lf 9961593105864873607174)) (node (lf 3959644179) (lf 6510321755) (lf 3359103) (lf 3959644179)) (node (lf 10920724719606218129416) (lf 9076843046387410583718) (lf 1736762) (lf 10920724719606218129416)) (node (lf 1107986125593821334) (lf 2056439) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 10134659219) (lf 14430150867) (lf 3473719) (lf 10134659219)) (node (lf 6509830169) (lf 140202833862871) (lf 1867783) (lf 6509830169)) (node (lf 15704899755) (lf 16040960235) (lf 2031811) (lf 15704899755)) (node (lf 17114325151) (lf 17114783959) (lf 17114325151) (lf 17114325151)))) (node (node (node (lf 10000343173) (lf 1630279) (lf 140204578693311) (lf 10000343173)) (node (lf 118207768879251) (lf 8191327264458147414166) (lf 3440993) (lf 118207768879251)) (node (lf 11342749829) (lf 1013431976714764496) (lf 16644243480) (lf 11342749829)) (node (lf 7583703057) (lf 69826438324327) (lf 15436775526) (lf 7583703057))) (node (node (lf 2751668233) (lf 1053962173398220994) (lf 3416479) (lf 2751668233)) (node (lf 88520954929301) (lf 1117015867454570648) (lf 3539313) (lf 88520954929301)) (node (lf 127005338427555) (lf 1062977070778040484) (lf 13087719478) (lf 127005338427555)) (node (lf 1351829) (lf 13577380161132323242032) (lf 16107995248) (lf 1351829))) (node (node (lf 1302663) (lf 1712209) (lf 3391773) (lf 1302663)) (node (lf 2214813717) (lf 123709890978005) (lf 3473791) (lf 2214813717)) (node (lf 128104984289447) (lf 136904835916005) (lf 15435874362) (lf 128104984289447)) (node (lf 172627486793754) (lf 2056419) (lf 172627486793754) (lf 172627486793754))) (node (node (lf 1677893651) (lf 14698569875) (lf 3391803) (lf 1677893651)) (node (lf 15100813471) (lf 8265145767599913156766) (lf 2031623) (lf 15100813471)) (node (lf 7449468971) (lf 16846250155) (lf 1736911) (lf 7449468971)) (node (lf 1564849) (lf 16577650871) (lf 1564849) (lf 1564849))))) (node (node (node (node (lf 1106053) (lf 1614019) (lf 16712007896) (lf 1106053)) (node (lf 10268876933) (lf 121510330671253) (lf 3424585) (lf 10268876933)) (node (lf 1335331) (lf 12987084341976450695200) (lf 100065759117336) (lf 1335331)) (node (lf 11745452199) (lf 7584194637) (lf 1867983) (lf 11745452199))) (node (node (lf 13221798021) (lf 180324605132808) (lf 1148555360443678910) (lf 13221798021)) (node (lf 118209782210711) (lf 123709622509781) (lf 3424615) (lf 118209782210711)) (node (lf 30239321546787) (lf 15504023779) (lf 11274936360) (lf 30239321546787)) (node (lf 16174686377) (lf 132507192090799) (lf 15302574166) (lf 16174686377))) (node (node (lf 92919001391241) (lf 13758931085) (lf 3227913) (lf 92919001391241)) (node (lf 88520954912905) (lf 14967070931) (lf 3375485) (lf 88520954912905)) (node (lf 8486322021408760414342) (lf 196819964190790) (lf 123157516910646) (lf 8486322021408760414342)) (node (lf 1396146674501730326) (lf 132507057856689) (lf 139653412798566) (lf 1396146674501730326))) (node (node (lf 82209907429036952849055752) (lf 6510223377) (lf 3457321) (lf 82209907429036952849055752)) (node (lf 10805829783) (lf 69825498701915) (lf 12214919222) (lf 10805829783)) (node (lf 1044931881915957384) (lf 136905372803301) (lf 14362894422) (lf 1044931881915957384)) (node (lf 69823216705583) (lf 1728691) (lf 69823216705583) (lf 69823216705583)))) (node (node (node (lf 1204359) (lf 1613893) (lf 208915800096860) (lf 1204359)) (node (lf 954846693886673028) (lf 990909030104334484) (lf 3457357) (lf 954846693886673028)) (node (lf 8338730055520019054755) (lf 123710025212065) (lf 13892780056) (lf 8338730055520019054755)) (node (lf 16040583343) (lf 132507057823949) (lf 2031695) (lf 16040583343))) (node (node (lf 1122439) (lf 1679555) (lf 8658083953) (lf 1122439)) (node (lf 7896026205551422750854) (lf 136903762043033) (lf 3539307) (lf 7896026205551422750854)) (node (lf 56628540203047) (lf 15504007331) (lf 123156577386536) (lf 56628540203047)) (node (lf 1499315) (lf 140203773485287) (lf 139652339056726) (lf 1499315))) (node (node (lf 139277) (lf 647239) (lf 3490065) (lf 139277)) (node (lf 972865490711134344) (lf 16846119067) (lf 3473789) (lf 972865490711134344)) (node (lf 10920688686960707141640) (lf 9076870068535266394310) (lf 16644489270) (lf 10920688686960707141640)) (node (lf 855784546461073558) (lf 1085498367919390896) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 14027071633) (lf 123709085556881) (lf 3359031) (lf 14027071633)) (node (lf 14966579351) (lf 69825364418591) (lf 1736839) (lf 14966579351)) (node (lf 3959775267) (lf 1117024664621465828) (lf 16107044931) (lf 3959775267)) (node (lf 12819292319) (lf 16712130775) (lf 12819292319) (lf 12819292319)))) (node (node (node (lf 1597603) (lf 125908377182341) (lf 1720445434923302974) (lf 1597603)) (node (lf 47832447000599) (lf 188022327394326) (lf 3539287) (lf 47832447000599)) (node (lf 11342749859) (lf 123709890961569) (lf 15302066200) (lf 11342749859)) (node (lf 7583703087) (lf 62129856929895) (lf 14363033686) (lf 7583703087))) (node (node (lf 22541666164741) (lf 1794243) (lf 3195139) (lf 22541666164741)) (node (lf 10330428896601853558792) (lf 136904298930329) (lf 3441009) (lf 10330428896601853558792)) (node (lf 100617059377319) (lf 128108474179749) (lf 16644374568) (lf 100617059377319)) (node (lf 12282388627) (lf 9372022478413690945710) (lf 16644833376) (lf 12282388627))) (node (node (lf 1187975) (lf 1695943) (lf 3490073) (lf 1187975)) (node (lf 6107389979) (lf 6510321741) (lf 3383707) (lf 6107389979)) (node (lf 97318121824421) (lf 9076870068535266164902) (lf 14362001466) (lf 97318121824421)) (node (lf 1107989974220062870) (lf 2023651) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 12013723795) (lf 14698586323) (lf 3506487) (lf 12013723795)) (node (lf 6509830161) (lf 123710025162911) (lf 1867911) (lf 6509830161)) (node (lf 15704875170) (lf 15906726059) (lf 17046683715) (lf 15704875170)) (node (lf 140200551833775) (lf 17114783927) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 11074084997) (lf 6912925767) (lf 140204310388927) (lf 11074084997)) (node (lf 100615985504407) (lf 9076798002144061571222) (lf 3490145) (lf 100615985504407)) (node (lf 15369314469) (lf 1013431976714764448) (lf 139648178307096) (lf 15369314469)) (node (lf 11879702697) (lf 69826438291503) (lf 16107864176) (lf 11879702697))) (node (node (lf 79790579942186610048679940) (lf 100344827939109294114897932) (lf 3449251) (lf 79790579942186610048679940)) (node (lf 119307280507029) (lf 1117015867454554264) (lf 3252619) (lf 119307280507029)) (node (lf 127005875298467) (lf 1044961022799544484) (lf 12214460470) (lf 127005875298467)) (node (lf 11946721428) (lf 13577380161132323012656) (lf 2031844) (lf 11946721428))) (node (node (lf 1433735) (lf 6510223437) (lf 3359011) (lf 1433735)) (node (lf 1279072873855795220) (lf 123709890928845) (lf 3506559) (lf 1279072873855795220)) (node (lf 128104984289445) (lf 128108608659625) (lf 16107044922) (lf 128104984289445)) (node (lf 1564735) (lf 2056403) (lf 1564735) (lf 1564735))) (node (node (lf 1677893637) (lf 119311307530437) (lf 3522875) (lf 1677893637)) (node (lf 10805780625) (lf 9371954918371161129118) (lf 2031751) (lf 10805780625)) (node (lf 91277957943850287122169894) (lf 9224444023324234498218) (lf 14362001487) (lf 91277957943850287122169894)) (node (lf 1564833) (lf 136905708339416) (lf 1564833) (lf 1564833))))) (node (node (node (node (lf 1204357) (lf 1630403) (lf 17114816747) (lf 1204357)) (node (lf 117108257235077) (lf 990910679573217476) (lf 3490121) (lf 117108257235077)) (node (lf 1306066984232058915) (lf 12987084341976450596896) (lf 10201022488) (lf 1306066984232058915)) (node (lf 16040452267) (lf 925805) (lf 15436734566) (lf 16040452267))) (node (node (lf 73735) (lf 180325276237832) (lf 1148555360443547838) (lf 73735)) (node (lf 6715326495144419672198) (lf 136903762043093) (lf 3457383) (lf 6715326495144419672198)) (node (lf 56627600613411) (lf 15772459235) (lf 13892911144) (lf 56627600613411)) (node (lf 132503030800529) (lf 140203907735783) (lf 126458199326806) (lf 132503030800529))) (node (node (lf 684626317392527492) (lf 15906611405) (lf 3162383) (lf 684626317392527492)) (node (lf 720660063086346376) (lf 16846151899) (lf 3391869) (lf 720660063086346376)) (node (lf 8486322024707295297670) (lf 196819964190758) (lf 15302311990) (lf 8486322024707295297670)) (node (lf 11437260579666835849238) (lf 132507057660081) (lf 16644964464) (lf 11437260579666835849238))) (node (node (lf 10805715081) (lf 7583965201) (lf 3506473) (lf 10805715081)) (node (lf 14966595743) (lf 69825498701911) (lf 1105978) (lf 14966595743)) (node (lf 1044931881915941000) (lf 132506789388457) (lf 15033983072) (lf 1044931881915941000)) (node (lf 69823216672815) (lf 1126035161941164210) (lf 69823216672815) (lf 69823216672815)))) (node (node (node (lf 1335431) (lf 5167947781) (lf 2089087) (lf 1335431)) (node (lf 1237015) (lf 1761367) (lf 3359063) (lf 1237015)) (node (lf 1351717) (lf 123710025179345) (lf 14228324376) (lf 1351717)) (node (lf 8781505959783715651750) (lf 131957302051020) (lf 2031823) (lf 8781505959783715651750))) (node (node (lf 1237127) (lf 1794253) (lf 8658083937) (lf 1237127)) (node (lf 1253401) (lf 136904298930389) (lf 3211631) (lf 1253401)) (node (lf 96218610196643) (lf 15772442787) (lf 15302197288) (lf 96218610196643)) (node (lf 1466531) (lf 140203773452463) (lf 15302656096) (lf 1466531))) (node (node (lf 106501) (lf 778319) (lf 3375385) (lf 106501)) (node (lf 972865490711117960) (lf 9224371956933029675162) (lf 3506557) (lf 972865490711117960)) (node (lf 10920724715757726105608) (lf 9076870068535266394278) (lf 139650191573046) (lf 10920724715757726105608)) (node (lf 1107989974220161190) (lf 1085498367650955440) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 14027202705) (lf 132506252353681) (lf 3408183) (lf 14027202705)) (node (lf 1318945) (lf 123710025195735) (lf 14362402902) (lf 1318945)) (node (lf 7181131819) (lf 1080992019110461608) (lf 16107724912) (lf 7181131819)) (node (lf 17114325175) (lf 16712130743) (lf 17114325175) (lf 17114325175)))) (node (node (node (lf 873787397950718084) (lf 954875284410613892) (lf 1720444884026638398) (lf 873787397950718084)) (node (lf 87421443301523) (lf 1540282755446259734) (lf 3375457) (lf 87421443301523)) (node (lf 125905424130211) (lf 123709890896033) (lf 126454038577176) (lf 125905424130211)) (node (lf 3288670225) (lf 69826572574823) (lf 15034122336) (lf 3288670225))) (node (node (lf 22541666230281) (lf 1925315) (lf 3227907) (lf 22541666230281)) (node (lf 10330428900450345598984) (lf 1117015867454570708) (lf 3457393) (lf 10330428900450345598984)) (node (lf 127005875314855) (lf 130307497435301) (lf 139649252048936) (lf 127005875314855)) (node (lf 1466533) (lf 1974385) (lf 139653010145376) (lf 1466533))) (node (node (lf 1302673) (lf 1827023) (lf 3522841) (lf 1302673)) (node (lf 120407194820755) (lf 794717) (lf 3408255) (lf 120407194820755)) (node (lf 92919941079177) (lf 9076870067985174806694) (lf 15033172026) (lf 92919941079177)) (node (lf 31339772715033) (lf 2023635) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 7748434236364146507923) (lf 14295916691) (lf 3522871) (lf 7748434236364146507923)) (node (lf 53328528744465) (lf 140202833862815) (lf 16107044871) (lf 53328528744465)) (node (lf 3288686629) (lf 16846282987) (lf 17047249022) (lf 3288686629)) (node (lf 140200551833759) (lf 16577781975) (lf 140200551833759) (lf 140200551833759)))) (node (node (node (lf 13221568645) (lf 963883583311200390) (lf 140204310257855) (lf 13221568645)) (node (lf 118209782161559) (lf 9076770979996205891734) (lf 3514795) (lf 118209782161559)) (node (lf 125905424130181) (lf 1013431976714698912) (lf 100066832859176) (lf 125905424130181)) (node (lf 132503030849705) (lf 110620845065368920025317422) (lf 2031828) (lf 132503030849705))) (node (node (lf 84122371432581) (lf 15906513101) (lf 3482023) (lf 84122371432581)) (node (lf 88520954929289) (lf 14967087323) (lf 3449251) (lf 88520954929289)) (node (lf 127005875364007) (lf 1062975421309026468) (lf 13893025846) (lf 127005875364007)) (node (lf 1499191) (lf 13577380161132188794928) (lf 17047519358) (lf 1499191))) (node (node (lf 1433759) (lf 7583965261) (lf 3375401) (lf 1433759)) (node (lf 1279072873855746060) (lf 123160135155916) (lf 3539327) (lf 1279072873855746060)) (node (lf 792726454291169416) (lf 136905372803303) (lf 2031674) (lf 792726454291169416)) (node (lf 34638576148527) (lf 2056371) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 10268876947) (lf 117112149942421) (lf 3547567) (lf 10268876947)) (node (lf 15100813465) (lf 9371950412022486253726) (lf 17046683655) (lf 15100813465)) (node (lf 11879702699) (lf 1941613) (lf 14362992726) (lf 11879702699)) (node (lf 1450145) (lf 16712122600) (lf 1450145) (lf 1450145))))) (node (node (node (node (lf 1335429) (lf 1728707) (lf 17114816731) (lf 1335429)) (node (lf 14295441557) (lf 990910679573217428) (lf 3195211) (lf 14295441557)) (node (lf 11208532131) (lf 12987084341976316379168) (lf 13087473688) (lf 11208532131)) (node (lf 12819226791) (lf 893005) (lf 16107044943) (lf 12819226791))) (node (node (lf 188423) (lf 12175328519692063703106) (lf 1148555359906676926) (lf 188423)) (node (lf 7895918115861830975622) (lf 119311441764505) (lf 3506535) (lf 7895918115861830975622)) (node (lf 30239724216359) (lf 15369789603) (lf 14228455464) (lf 30239724216359)) (node (lf 16174686353) (lf 132507192058031) (lf 131955757547606) (lf 16174686353))) (node (node (lf 756683911430455428) (lf 15906480269) (lf 3211535) (lf 756683911430455428)) (node (lf 972865490711134356) (lf 14967070875) (lf 3416479) (lf 972865490711134356)) (node (lf 1384489) (lf 196819494158374) (lf 126456051843126) (lf 1384489)) (node (lf 1396149973036613654) (lf 1085498367919587536) (lf 139654083887216) (lf 1396149973036613654))) (node (node (lf 11879456905) (lf 62128917192721) (lf 3522857) (lf 11879456905)) (node (lf 14966579355) (lf 69825498701855) (lf 1597575) (lf 14966579355)) (node (lf 1400875) (lf 136904835899561) (lf 1867843) (lf 1400875)) (node (lf 69823216672799) (lf 17114800375) (lf 69823216672799) (lf 69823216672799)))) (node (node (node (lf 1335443) (lf 1459208065340948484) (lf 1720445434923434078) (lf 1335443)) (node (lf 30238247673875) (lf 188022797295686) (lf 3424599) (lf 30238247673875)) (node (lf 2751766563) (lf 123710025179297) (lf 117657945423896) (lf 2751766563)) (node (lf 1450033) (lf 130307833233612) (lf 17046683727) (lf 1450033))) (node (node (lf 1368199) (lf 1925325) (lf 70927023743073) (lf 1368199)) (node (lf 10330320810210796666888) (lf 123709622493337) (lf 3375473) (lf 10330320810210796666888)) (node (lf 100616656707747) (lf 128108474425541) (lf 126455112319016) (lf 100616656707747)) (node (lf 1466515) (lf 8855513644349823500462) (lf 126458870415456) (lf 1466515))) (node (node (lf 13691363460) (lf 909391) (lf 3408153) (lf 13691363460)) (node (lf 3959676955) (lf 1810525) (lf 3539325) (lf 3959676955)) (node (lf 10920724719606218145800) (lf 8781695141208057757862) (lf 1597498) (lf 10920724719606218145800)) (node (lf 1107989974220161174) (lf 1085497268139327664) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 7674638256168252833928) (lf 1008921229322190992) (lf 3424567) (lf 7674638256168252833928)) (node (lf 6509830175) (lf 140202833862875) (lf 15033491552) (lf 6509830175)) (node (lf 129204361715875) (lf 1630363545496281130) (lf 2031683) (lf 129204361715875)) (node (lf 17114325167) (lf 17114783975) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 4630585349) (lf 1026932878448541828) (lf 140204578824415) (lf 4630585349)) (node (lf 100615582834835) (lf 9076798002144061571270) (lf 3408225) (lf 100615582834835)) (node (lf 15369281699) (lf 123709622460577) (lf 131951596797976) (lf 15369281699)) (node (lf 7583703081) (lf 62129856897071) (lf 1867988) (lf 7583703081))) (node (node (lf 2751602697) (lf 1925339) (lf 3252619) (lf 2751602697)) (node (lf 10330428900450345582600) (lf 1008925627905638552) (lf 3482023) (lf 10330428900450345582600)) (node (lf 100617059360931) (lf 1062977070778040516) (lf 12214288438) (lf 100617059360931)) (node (lf 1466517) (lf 13577380161132323242064) (lf 15436906598) (lf 1466517))) (node (node (lf 1433745) (lf 1958095) (lf 3375389) (lf 1433745)) (node (lf 14631026843) (lf 761933) (lf 3441023) (lf 14631026843)) (node (lf 97318121824393) (lf 132506789404901) (lf 1867834) (lf 97318121824393)) (node (lf 172627486793770) (lf 2023603) (lf 172627486793770) (lf 172627486793770))) (node (node (lf 1220629) (lf 14430134419) (lf 3359035) (lf 1220629)) (node (lf 10805829785) (lf 140202699612375) (lf 16107233392) (lf 10805829785)) (node (lf 7315267621) (lf 16040943787) (lf 1736783) (lf 7315267621)) (node (lf 1144019320927797406) (lf 16577781943) (lf 1144019320927797406) (lf 1144019320927797406)))) (node (node (node (lf 11074183301) (lf 1035941177349128326) (lf 140203773386943) (lf 11074183301)) (node (lf 100615985488019) (lf 9076798002144061472918) (lf 3539297) (lf 100615985488019)) (node (lf 15369281669) (lf 1013431976446263456) (lf 11274764328) (lf 15369281669)) (node (lf 16174686383) (lf 132507192090855) (lf 17047388286) (lf 16174686383))) (node (node (lf 92918464454789) (lf 14832738501) (lf 3547567) (lf 92918464454789)) (node (lf 119307817394327) (lf 14832853203) (lf 3187075) (lf 119307817394327)) (node (lf 6715398561535624495238) (lf 1062977070777794724) (lf 14228570166) (lf 6715398561535624495238)) (node (lf 1396149973103861798) (lf 132507192107217) (lf 131956831289446) (lf 1396149973103861798))) (node (node (lf 927837191354318982) (lf 62128917192781) (lf 3408169) (lf 927837191354318982)) (node (lf 4228128799) (lf 1826911) (lf 10201653272) (lf 4228128799)) (node (lf 1044931881915957412) (lf 132506789404841) (lf 17046683706) (lf 1044931881915957412)) (node (lf 34638576148511) (lf 1859795) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 117108257235091) (lf 121510599237781) (lf 3227973) (lf 117108257235091)) (node (lf 15100813457) (lf 1843297) (lf 17046757502) (lf 15100813457)) (node (lf 11879702695) (lf 7584194667) (lf 15034081376) (lf 11879702695)) (node (lf 12752126112) (lf 16712122584) (lf 12752126112) (lf 12752126112))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x172e16882e10605 0x97c2e6c2d3060d 0xd7c09a816284bf 0x9b40d283cc8b9f) (w 0x10d425d84888ba3 0x10d22e9c001044e 0x111a21bc001086e 0x402884330982)) (q (w 0x13406880cf0bab 0xff22ebc0dd01b6 0x134c23545d986d2 0x177626984a08bb7) (w 0x13122efc2b107fd 0xb5418145e1898e 0x179613882968bc7 0x123a2f3c1290689))) (q (q (w 0x11ba2f4c4d7097a 0x17ae26b846f897a 0x73a2f6c2e50605 0x134c26845ef8356) (w 0x11d621f847489a3 0x12ba251c4bd0945 0xee420785f189a2 0x12c62f084b08be7)) (q (w 0x125a2fac2710539 0xa222fbc4c5098e 0x127424d45f98666 0xfa41ac83fc8937) (w 0x17f61f383fc8bf7 0xcea2ffc5f90805 0x29a13dc3df04f6 0xf7e0e681d101d2)))) (q (q (q (w 0x89c22384c1090d 0x134c226444780a2 0x784209446b88d6 0x180e26984ae8c03) (w 0x18161f582a507fd 0x1252303c5db08b9 0xd9c201460989a2 0xfa41ac83fa8c17)) (q (w 0x183e1f683fe8c1b 0x52308c1a302c5 0x1d22a7c54f09ca 0x15e402f461384ea) (w 0x158400a461589d6 0x185e04086128ac3 0xa1a21dc43b0931 0x66c02f461984e6))) (q (q (w 0x18760f481ca8c37 0x187e09781b10395 0x7a4310c3d703a5 0x188e099861d8c3a) (w 0x108a24bc497060d 0x32a312c1ed07e6 0x572313c0fd0566 0x6c40e84629825a)) (q (w 0x7d40e7462b825e 0x131c22c462d87e6 0x18be191833688b3 0x17a318c3ed0801) (w 0x180c25046338266 0x58c08381648943 0x18d626884c28c07 0x104a21cc439092d))))) (q (q (q (q (w 0xfcc0e7449785ca 0x18e619383388c6f 0xeda31dc3f9039d 0x7840e0463d872a) (w 0x6240c081628c7f 0x69c0cf805e8303 0x190e0f684228c83 0xa22322c3d90845)) (q (w 0x67402f4085810a 0x192604d805e8c8f 0x192e1cf83290695 0x193608e82130675) (w 0x7fa327c2110509 0x1232328c0fb0342 0xd8c1fe448d89a6 0x1956094814c8ca7))) (q (q (w 0x6fa13ec27d0429 0x2740e846578252 0x196e13082248cb3 0xcec120801d0429) (w 0x193408e81610672 0x114e24e84528cbb 0x57232fc11102a1 0xacc1ff40bd817a)) (q (w 0x198e04e81ce8cc3 0x742244c489044d 0xd5c19c46658142 0x90e121833c8ccf) (w 0x732230c4bd08c1 0x5f40b84669826a 0x10f621e846282fb 0x114221fc43f08a9)))) (q (q (q (w 0x3c41834451897a 0x118e1b3833a88ab 0xf7a335c0930381 0xaa41ff466d825e) (w 0x24404785d48cdf 0x10d403c80008123 0xf8c14444358976 0x5540dd46718376)) (q (w 0x30c02246738396 0x1312061c0650032 0x10e620582610872 0xc0c21dc43b091d) (w 0x123e04980f10522 0x13161f783a50695 0xa4a221c4bb0885 0x12ec23f4675811a))) (q (q (w 0xb86170828e88ff 0x16e225dc3230695 0x9441e64677870a 0xf44213467984ae) (w 0x7d402f44278852 0x68430d41f383e6 0x7ac0f4805e8853 0xafc15e82968c37)) (q (w 0x73404d8632857f 0x7419d4633839e 0x157c17285528cf7 0x1914262467d8aaa) (w 0xf5414f4645874a 0x94418f42998532 0xba4223429f84aa 0x28c0e742e985d6)))))) (q (q (q (q (q (w 0x130425642eb87f2 0x89e113839d090e 0x42a243c0a1039d 0x134c23b467f864e) (w 0x11ee23e847a88ef 0x201fc03f02b9 0x24c2a940018866 0x1a061e9833c8867)) (q (w 0x30a341c1ed03fd 0xac02440c38056 0x87e102821e8093 0xeca0a1c02f0285) (w 0x81410e43b384ae 0xbe612a82f8843b 0xec217ec25505f9 0x80c10b43b184ae))) (q (q (w 0xbee12a82fa842f 0x4fa0a2c02f0289 0x95c1d7413f805e 0x5060178140875f) (w 0x292054c02d0151 0xb405540a5805a 0x29e01680a68157 0x112137c25104dd)) (q (w 0xac02340458056 0x8561018214808f 0xea2f7c3ed0bdd 0x804107403b804a) (w 0xe76127839c841f 0x89a13ec20304f9 0x2432e4227849e 0x24601380908cbb)))) (q (q (q (w 0x142224c44900a1 0x112c0314051888a 0x41622d810480c7 0x8ea0bdc46902f5) (w 0x12ac1b7423b8916 0xdbe254836e888b 0x1292082c4d30209 0x12dc25a444b896e)) (q (w 0x8ee25b823a88b7 0x1242234c49d0909 0x12740314485893a 0x11e6263847880c7) (w 0x119a241c4bd0905 0x11f40bd446788fa 0x14625f805082f7 0x52000c4c10001))) (q (q (w 0x80c00a42098412 0x8ae11580148407 0x52103c2070029 0x81400a4235846a) (w 0x8ce1198014840b 0x5223ec5210029 0x15a400a448b8aea 0x12762b180148923)) (q (w 0x52252c5390029 0x141c00a44a98ae2 0x12d62b280148957 0x8e200ac56d0029) (w 0x2411c40118022 0x4e00982388013 0x87a11cc4e70471 0x94c10e421f84a6))))) (q (q (q (q (w 0x8160188204843b 0x9f211cc4e90471 0x138423e427d8042 0x122e27f848a88fb) (w 0x1272248c4f30921 0x13ac2b0449d89da 0x129627184a4896f 0x12aa254c4fb0951)) (q (w 0x13bc25a44ab89be 0x5627b8014896b 0xd4a25ec2030515 0xa2a1a7c34f07a6) (w 0x90414544bf87c6 0xc941f244c1848a 0xa6c1fa821e898f 0xf6c14344d38532))) (q (q (w 0x139e09381be89bf 0x18e025826300c5 0x8520d4c0550351 0xcec19c84e98482) (w 0x13b61ac832309d7 0x536091810f0299 0xa4a277c1970779 0x18fa27fc473090a)) (q (w 0x1752283c0b308d6 0x44254452182d2 0x77427345398026 0x15860b6822689cf) (w 0x4122b1c35d07f9 0xb9c223410582d6 0x2429c456585c6 0x15a61ca84108a73)))) (q (q (q (w 0x1596131825b0ac9 0x103c2b6c5e9051d 0xd440c483b08ae3 0x1c04545758696) (w 0xc8c1ac83388d0b 0x1a260c381408d0f 0x1a2e05182fb052d 0x7440c381070281)) (q (w 0x1a3e03880a68d1b 0x2ca348c371075d 0x6ec0e88077011a 0x5440a7810d0242) (w 0x546233843f0356 0x86610c83910695 0x1532345c68b0539 0x16122a6c3e707da))) (q (q (w 0xfb41fe469386aa 0x1a5e2f883b88d2b 0xd322f9c3950be5 0xfac33746998722) (w 0x93c126840e8cdf 0x37c07084128d37 0x38601c814e81bf 0x1a76103820907c9)) (q (w 0x9601380250169 0x732013c0f3060d 0x1a7e1f981ab03da 0x522350c3270679) (w 0x197a0a4c10f0246 0x5260a484370066 0x18da21bc1af0949 0x78420844a583da))))))) (q (q (q (q (q (q (w 0xcac09d834c8c6f 0x12b41ce465f87ee 0xe8e1d183ca873b 0x9e613c81af07c9) (w 0x77e0ef81dd0891 0x19aa241c4830991 0x12b60f084970bd6 0x13260d781ad0951)) (q (w 0x70a351c1ab0375 0x62409f44ff89fe 0xfa41a8834b0d4b 0x4440ca80908d4f) (w 0x19540a681c3029e 0x12b2354c0390252 0x86420744ad83aa 0x86624684d1051e))) (q (q (w 0xeda207c4510931 0x75435443b78be2 0x6c40d9820288a3 0x17c60d581d08933) (w 0x7340e7813d0c91 0x1ec05b46498c36 0x112c23840338066 0x112e07180a4816f)) (q (w 0xdb2346c68d0bdd 0x6ac0e646a98682 0x6960d286468d57 0x191e0c381890845) (w 0x1ab61f582a50bc9 0x80a357c11b0675 0xf8c14346b18426 0x1ad619984028d67)))) (q (q (q (w 0x141235bc2ad0bfd 0x14dc158842d091e 0x1a54201855f0cfa 0x155416a83330bfa) (w 0x123a35cc6050aa6 0x157c33e8537085a 0x155416a85fd0d2a 0x120c205448f8aa6)) (q (w 0x10c41c2865b0907 0x86c24783630ab6 0xa2415885050072 0x17ec2a985590d72) (w 0xb5408d851f0c0a 0x153c13a86b70aaa 0x123e2ae811f022e 0x19f604682df09a5))) (q (q (w 0x10e235bc32306a1 0xb542ad8431070a 0x6ec1eb80f10ca6 0x123c2ae82b10a0a) (w 0x6bc0d686b08873 0x10e4338c1bb0ce2 0x10e624784e50aaa 0x13fe094821b09fd)) (q (w 0x123c21c82ad0ce1 0x14da21cc55d09ca 0x10e42ab448f87da 0x6ec1eb83fc8873) (w 0x1542272c11b06ce 0x3c405844398872 0x10e414086ae8d63 0x15441fe840307a6))))) (q (q (q (q (w 0xd9c2ab46af8aae 0x6b433646af8d5e 0x1abe357855c8cdb 0x147c0ea848f0801) (w 0x24c27f448f8d5e 0xfac2ac855309ff 0xfec357851f07d2 0xfee24786310a6e)) (q (w 0xa0419381170675 0xfec21c85510aae 0x70c05b834487f7 0x7540498129072a) (w 0x157c29b85590aa6 0xf9c1f683e907d6 0x15721a2c6af0a3e 0x21c21c43fb87f6))) (q (q (w 0xfee1fd85050aa2 0x155432d82d50905 0xe142a982ad0436 0xe41a2860507fe) (w 0x154421c80870a0a 0xffa241c6af0a3e 0x10c42aa848f855a 0x15642ad83450906)) (q (w 0x21c1ac83630a0a 0xfec21c85510aae 0x2242a743458aba 0x15441a284390102) (w 0x70c23580b2868b 0xfee217863c8167 0xd0c2538485051d 0x120e25083428873)))) (q (q (q (w 0x12861f4836107f9 0xa1210ac0230429 0x85419b44a784e2 0x121414842158d0e) (w 0x1c4052429188e6 0x29614e829701d6 0xffa28fc2610609 0x10ec147453787ce)) (q (w 0x154e10d82248a9f 0xfea2aac0f10bc5 0x8c0b043fb84c2 0x7c0b0455d803a) (w 0xd9c1fe46318032 0xbe232dc3ed0c7b 0x18b2343c427080e 0x18b621383dd01d6))) (q (q (w 0x7b432083c10c86 0x1abe1f685d88c87 0xc0235cc3ed0bbd 0xf9c2ef43018a9e) (w 0x1aee1b184028a9f 0xffa35ec35d0805 0x51235fc2ab07d6 0x1762360c323064e)) (q (w 0x1a5c20846c387ce 0x1b1615e82fa8d2f 0x182620986090605 0xd4c1958187027d) (w 0xd741d28645098a 0x2dc1a3435387ce 0x13161f58652816f 0x48e09381230ba9)))))) (q (q (q (q (q (w 0xa1a093c01b0089 0x10022eac271054a 0x2540624401854a 0xe7c194834c812b) (w 0x1b1e0d1815e8c8b 0x1b2606680e30191 0x108a365c09b0195 0x1922366c3ad03de)) (q (w 0xfbc366464987ee 0xfe415385f48d9b 0x26c0e946cf813a 0x6840cd861b00be) (w 0xb44171830283a7 0x90e123824285a3 0x91e10d82e50871 0xd420e5c6210395))) (q (q (w 0xc8c08e8115040a 0x19960d986648c43 0x1b460af806702c1 0x1b4e2da842b0b61) (w 0x73a36ac1b10409 0x7840e346d7813e 0x6241b883b28db3 0x108236dc3cf079a)) (q (w 0x17a36ec25704aa 0x1b5e0d9861b0dae 0x78436c85eb092d 0x180c0a246df8126) (w 0x20410146e182c6 0x15a2371c287050a 0x78424b46e583c2 0x90612083ce8dcf)))) (q (q (q (w 0x58a374c11d02c9 0x102a375c15f0036 0x3c416a83070bee 0xb401781d08bef) (w 0xa1c11f82168ddb 0x464103423f8512 0x18f428946ef8226 0x10c42fb46f187ce)) (q (w 0x2dc0e345f784c2 0x16b41568596816f 0xf9c31e83850bee 0xe4c0b6836e8de7) (w 0xffc37986f086df 0x1b0c2dc46f187ce 0x1bc637883e70c7a 0x51400380450c05))) (q (q (w 0xc5c13681ff030e 0xf3a0c3c1a30db6 0x174413683b306e2 0x58c00d804500ae) (w 0x61e0d1818702be 0x49e0c0812702bd 0xefc1d986db00ae 0x1a4370418186e2)) (q (w 0xecc117826f0ba3 0x15c0c481268db7 0x49e0c083cf0db6 0x8f413780570ba1) (w 0x61c09383c9079a 0x68c20184a10d5e 0x732093c3690de2 0xc12074c1d101d2))))) (q (q (q (q (w 0x3c336418184c6 0xc161f58400830f 0xcec0bf83230289 0x64318802102ca) (w 0xa042744401800e 0xf4c200833b0672 0x182c31e811b09ca 0xe54123440186ce)) (q (w 0x1b44022816089cb 0x186c175805e89d3 0x876018821c8ba3 0x15d411783710429) (w 0xf7a10ac3230696 0xd6c35b43718dda 0xfe0d0803e87bf 0x68609a83f707bd))) (q (q (w 0xce21efc1b30951 0x1234149457587a6 0x167413885a88cdb 0xd9c15684028d5f) (w 0x32403280468db7 0x17e40dd4065818e 0xf541eb84030102 0x17e61f3848b055a)) (q (w 0xab41ea8081047d 0x17e62fc83e70916 0x16f2370c1d509fd 0x1b8429a46f187ce) (w 0x6ec043851b0db6 0x15341eb86f1022e 0xfac2d583e90b86 0x7022fcc5f907ce)))) (q (q (q (w 0x12c2af85d703ba 0x113c2ed845901ba 0x13f42b980b1089a 0x2c607882d50b1e) (w 0x171c06ec3850bed 0x75429a81270383 0x146c08180930162 0x1dc04080870916)) (q (w 0x19dc2fb85c68163 0x75429a811b024e 0x1ad42de44fd815a 0x13f428d82b10512) (w 0x16d405883d70376 0x15341f585ab0bf2 0x146a27ec3d507ce 0x17fc27fc2b109fe))) (q (q (w 0xf542de811b0a6a 0x2c40dd83e90b86 0xfac2d585f90b6a 0x13f41eb83e70a9a) (w 0x88613082208163 0x13fa27ec0930d61 0x146c08c853503aa 0x8c00f82890562)) (q (w 0xfa42e1854d07aa 0x2c41f383eb0b56 0xf5c04481ba89ff 0x2aa058c4ff0162) (w 0x4640dd40ab8d92 0x5fc0a244ff8106 0x2c42cf454d82ca 0xc410f40b187ce)))))))) (q (q (q (q (q (q (q (w 0x14e62c68538843f 0x199a2afc3f90cc9 0x196c20045738646 0x61e00681868803) (w 0x18a2d5c35b0c41 0xfe4345406381e6 0x17fe00586d68bf3 0x48a174c24d05d1)) (q (w 0x9342b240298052 0x5260ea81488247 0x8522b2c3f30c85 0x10c062421587d2) (w 0x190e09086988c43 0x11ae05a846b0389 0xcac31286cd027d 0xfbc1a7834b07b2))) (q (q (w 0x1996156860e8657 0x100a333c3890671 0xd405a468b8566 0x6b421b469981ea) (w 0xf3411e83c8886f 0x12fe10984be847b 0x872358c1e1037d 0x11e423646b58556)) (q (w 0x23e04781c28d93 0x19e61b281a30cf1 0x1b1e1b2811b0d8d 0x94c12b83e90975) (w 0x8a433c838e8977 0x19c21c7c5890462 0xe3c2924679810e 0x1b360f68426871f)))) (q (q (q (w 0x142a36bc3630d29 0x15f42bc82b10dc2 0x161420183fd07d6 0x1b5c29e83630976) (w 0xe3e1c785890b06 0x163214fc0fd053d 0x95c366438f871e 0x1b6e2c886cd84aa)) (q (w 0x95c09081290d25 0x1a4e1e883d904a6 0xa2c1998023042d 0x198e1fc86628de3) (w 0x94412b8363078d 0x160c2c6838f0b12 0xa7e159829e84a3 0x4fa1c7c3590975))) (q (q (w 0xe3c2c141098212 0x1b6c12884e50b0a 0xf1e3568578871f 0x9541c784bb8afa) (w 0x13942c2438f84a6 0x15e42ef83e90162 0x162635f857d04a2 0xe3c29e81d50a16)) (q (w 0xe3c14f857e871f 0x1bce33285788db7 0x1b6c28581d50a7a 0x127a1c7c38f0afe) (w 0xb9428f819702a2 0xe42bc86ad0afa 0xfb41c7825304aa 0x944379857f085e))))) (q (q (q (q (w 0x15fc07886cd0b22 0x16242bf41518de6 0x544285829f853e 0x24c078846a82a3) (w 0x1b740ed86930976 0x95c2c880b1084e 0x14f41c7825304aa 0xa7c285803902a2)) (q (w 0x94c12a83c684af 0x956256834484a7 0x95c21782530afa 0x54429e82510afe) (w 0x1612129c29f0a16 0x14f424783e90dc2 0x15f414f850b02a2 0x5462bc82530cde))) (q (q (w 0x1632129c275040d 0xb5c205415182a2 0x86c14742578706 0x5460a88524853f) (w 0xb5e0a8863d0b05 0x46c16b838d0ae9 0x8c4114858306ce 0x16340a88251076a)) (q (w 0x8a6153867882a3 0x882013c267004d 0xb9414842218436 0x94616283e48463) (w 0x1b6034806d02c5 0xc8c2d5865d09d1 0xa14010828684cf 0x99e1ad82668523)))) (q (q (q (w 0x190202fc15100bd 0x54431942d782a2 0x7ce0a881f28707 0x4a1c7c1510c35) (w 0x544008401382a2 0x260a880088023 0x19220d2c1510349 0x5442b243c782a2)) (q (w 0x11ae0a885d0885f 0x74a25dc1510bfd 0x54421441d382a2 0xde61bc810a82a3) (w 0x72a214c107027d 0x191c0a0450b805e 0x142e016850a8a3f 0x149601680310539))) (q (q (w 0xdc21efc1b107bd 0xc9c1f243718276 0x4400982028a7b 0x159610982110472) (w 0xcea2bcc1b30da9 0x4cc02f457d8aca 0xd4437585788aff 0x17122bcc3e1026a)) (q (w 0x8741aa45838862 0x7340d982668b0b 0x121c2544267826a 0xd8410f43df87be) (w 0x121e263856486c3 0x7ce37681f30705 0x12a21c1c3590d6d 0x14e2263c11d022a)))))) (q (q (q (q (q (w 0x17a2c4c38b0712 0x74a2c6c0fb01ee 0x84c04241d3826a 0xdc60078370810b) (w 0x16460dd8119047d 0x16ae08981190951 0x12a210ac3590429 0x11a2e8c07d0106)) (q (w 0x3cc0c045ff8036 0x16a4158859281e7 0x17c634485f08303 0x142e285857f0395) (w 0x6ea25ec2070979 0x46424e457f8106 0x59c085461b8226 0xda40d281628c67))) (q (q (w 0x1bbc1018288834b 0x6ec27f802d0226 0x8fa27fc0870192 0x6ec089811b04a6) (w 0x94e020802b010e 0x190608f811708f9 0xd44003810709d9 0x1a92276c3230d4e)) (q (w 0x19261a8834b020e 0x13b61f4835909d9 0x19e608b811f0951 0x13b2344c1290d61) (w 0x17ac20944ed843a 0x19f420945eb8d62 0xa7407586c48cfb 0xfac2ea821f0d5a)))) (q (q (q (w 0x136c242829e8bab 0x1a4e0b6812289b7 0x16460dd811b0b21 0x21c12984ff04ea) (w 0x6bc03e81ba84a7 0x1a961f081ba89ff 0xa6a209c2e30825 0x18e213bc2770142)) (q (w 0x190c2084639822e 0x190e2ed84d10d62 0x1902334c3f70cd1 0x16ac29946418236) (w 0x1ade090814a8d4f 0x13a22a6c54d0ab9 0x1b842a2455d8c62 0x13b4154860c8c63))) (q (q (w 0x1574352865c89db 0x15761b3811b09d2 0x170232cc3f90cb1 0x6ac21b465d87ee) (w 0x4260c18108886f 0x18820c1c3f904ed 0x10b424b40fb81f6 0x15e61eb857884ef)) (q (w 0x74a1b8c1b106e1 0xfe41ef41d387ee 0x17ae0f085ea87bf 0xdc2133c3f704cd) (w 0xfcc0f9437187ee 0xdbe1bf836e83e7 0xdfe041811f0375 0xf921fbc3ed0cb9))))) (q (q (q (q (w 0x80a197c285065e 0x4dc0e546218046 0x199e19286668cbb 0x18fa362c2910dc5) (w 0x19f626885db0cfa 0x16ba366c3eb0be9 0x1b562d085430dc2 0xa4410184990a79)) (q (w 0x28415e82c5094e 0x14942fa86ad0bf2 0xcda148c3ed04e2 0x20425442bd8716) (w 0x8c433543378112 0x5ac0eb42318126 0x1496050863a82d7 0x41608781250209))) (q (q (w 0x43e1bb8185075d 0x4962ca82a50b41 0xaf20c2c2450719 0x17ec28f42bd8aca) (w 0x1740c48686871b 0xe362fd8141071a 0x147e08d836502c9 0x81a2fcc0e3014d)) (q (w 0x32231dc11f022e 0x742a640ab8156 0x14960d585248a9b 0x78c0eb81790821) (w 0x78e1c9834282f3 0x6fc0eb81210c65 0x13b21a1c47b08ea 0xd643068695055a)))) (q (q (q (w 0x104617282948727 0x2aa276c3850815 0x6ac346401d803a 0x18ce0f0867c8157) (w 0x120e1ca84830771 0x7461f1867503a1 0x4410182070509 0x8e611c80130012)) (q (w 0x2e605c80710895 0xa160d780810b21 0x94a1f1c4010b2d 0xf8c15885df07ae) (w 0xa24199867084a7 0xfa41b684f7010e 0xac42ef840307aa 0x1400e436d8b36))) (q (q (w 0xd8c043823f0512 0x177c35c840307aa 0xcaa00ec2b10c0a 0x158a195c35d074a) (w 0x136c13b435d87d2 0xfac2ca859305ca 0x194c2cc868b0162 0x742cb85fb06c6)) (q (w 0x148200ec25306da 0x7640eb80cf01a2 0x47c352833c84a7 0x10c4276436d8426) (w 0x15e4334444b85aa 0xac42cc435f86be 0x222b1c1270a43 0x10922bcc3890716))))))) (q (q (q (q (q (q (w 0x194c2db45918162 0x19d606e83ed0b7e 0xfb433a85df0a29 0x19942cc46758b32) (w 0x73a332c6750b5e 0x6ac00780970be2 0x199633285c08be3 0x100a33ac0710375)) (q (w 0x12b22b1c3690ac6 0x16dc32980b1085a 0x14bc2cc86050b4a 0x1662256c5470ac6) (w 0x16bc2db86bb055a 0x17042ac8665095a 0x100c1b185b6895b 0x12b428a85c10a42))) (q (q (w 0x17043028598895b 0x3742df45218b4a 0x123c2cc4563895a 0x10342b185af0162) (w 0xb3c27645638b82 0x11b403b85e1050e 0x75401c863f0a0e 0xf542db83670a5e)) (q (w 0x24c156848f0806 0x10ac33285470b82 0x14542cc85630b86 0x156425685bf0a42) (w 0xb940788608891f 0x148424785af05aa 0x19942a3855903c2 0x14542b185c30856)))) (q (q (q (w 0x8fa247c4ad0b7e 0x6ec14480230666 0x1984011c3d707aa 0xabc2e080870d16) (w 0x9da28ac48f0b32 0x14542d7844b0c6a 0x1564332854703c2 0x12b629084ad0b7e)) (q (w 0x123c2e0854f0b31 0x13ba247c4ad0b86 0x6bc30b44ad870a 0x13be1588402835f) (w 0x188a28ac0410dd1 0x175205fc58d017e 0x1b842a4452184e2 0x14be28b85310b4e))) (q (q (w 0x138c00184370dd9 0x10dc1f684fa886f 0x3d4183443789c6 0xc1e01c865481eb) (w 0x138e0d18365079d 0xda4017802b0c21 0x2c25b454789f6 0x13ea2acc00d0006)) (q (w 0xfa41c145638bfa 0xbe27d8031005e 0x138424583670ac5 0xbc24786e109ca) (w 0x10dc00680030016 0xe0e27b84f309f6 0x123a270c66f09f5 0xd5c24745998bf6))))) (q (q (q (q (w 0x16962e7848e86af 0xdaa10fc341043d 0xd040a1436b8682 0xece1a083b28287) (w 0x123a191c323091d 0xe9424743298652 0xd2e1a5848e874b 0x123a1a8c351091d)) (q (w 0xd3c247434d869a 0xd561aa848e869f 0xeba0a2c3410289 0xd040a043af8682) (w 0xd6e1ad848e8283 0x123a1f4c3e9091d 0xfbc24743f587ea 0xd661ac848e87df))) (q (q (w 0x123a09ac135091d 0xeac247439f873e 0xeb61d6848e8757 0x123a1d3c3a7091d) (w 0x4c4247413b8276 0x4f609e848e8263 0x123a09cc139091d 0x197c24745af8c1a)) (q (w 0xf1e1e3848e8b6f 0x123a10cc219091d 0x1284247435386a6 0x15ce2b9848e8943) (w 0x123a2dfc645091d 0x18bc24745858b0a 0x99e133848e8b83 0x123a1b8c371091d)))) (q (q (q (w 0x85424741d383a6 0x170e324848e842b 0x123a290c3410a41 0x19a424741a18342) (w 0x175635e848e8b9f 0x123a2fdc64b091d 0xd0436a460d8c86 0x185e1a086908c23)) (q (w 0x123a2a6c3410a99 0xd7c247432b8656 0xe4e1c9848e86bf 0x123a055c3410155) (w 0xd04087435d86ba 0xd061a085f0821f 0xbe279802f091d 0xfa2247c54709ed))) (q (q (w 0xed420183ff0d52 0x138424e44f389f6 0x13cc1c986e109c3 0x189c255847d086e) (w 0xc27d802d0056 0x17521c9c00d0016 0x12ac23e84370dc2 0x54016802b0c4e)) (q (w 0xc00584fb0726 0xc00584e1001a 0xd9c2484393801a 0xc00584030923) (w 0xe4e1c984fb001a 0x14c1c982ad0c29 0xe4e27d805b00b2 0xc401682a50d99)))))) (q (q (q (q (q (w 0x139401744e189f6 0x12d42ac84e1093a 0x3400580030726 0x153c1c184aa89e7) (w 0x12d41da84f30916 0x138424e84fb0726 0x1564001800d0016 0x1b842ef84aa8707)) (q (w 0xc424580b106a6 0x11f421b81bd09f6 0x542ac84e1093a 0x2c00680030706) (w 0xac404380c88063 0xae27d802b005a 0x10b401582550955 0xe4c25a84370062))) (q (q (w 0x1564270849d08fa 0xae005800d0006 0x139424e83050c29 0xbc02d805900a6) (w 0x12d424785630916 0xc01584fb0726 0x13ec248800d0016 0x34001800b0056)) (q (w 0xb9c06f83028007 0x36001805e8017 0xe3a015c00305ad 0xc269402d8006) (w 0xc6001822a805f 0x8d2029c003040d 0xc11940598006 0x17e001820880b7)))) (q (q (q (w 0x1a72064c0030405 0xc33840df8006 0x81e00183c68407 0x10ba104c0030931) (w 0xc235422b8006 0x54600181508467 0x1632114c0030451 0xc0e942358006)) (q (w 0x95600184bc83a7 0x1b120d2c0030349 0xc31042d78006 0xc0e001863285cf) (w 0x2fa1a9c0030c75 0x7428b40038006 0xfd41f240bf8b8a 0x177c052438384e2))) (q (q (w 0xa9413882910a42 0x7842ad40a587d6 0xd842fa40bf817e 0xa461f582a5060a) (w 0xfb42a48093017d 0xa442d383ff0162 0x152205fc59b011a 0xa442d380930d2a)) (q (w 0xd9c2dc4291811a 0x2fc15885170522 0xa4604d81ca817f 0xb21b0c02d03fd) (w 0x94a1afc35f0086 0xe94210425382d6 0xdfe0d5837e871f 0x2962d7821f0149))))) (q (q (q (q (w 0x1b4c0cb83850905 0xd9c1b1852b0b62 0x16bc10d84030b6a 0x29629b80a50b42) (w 0x16c42da86d30905 0x29c0d481fe8727 0xe3409b800f0bf2 0xe4c0f685ef0d56)) (q (w 0x194c2d88385032e 0x14ac30883ed0a56 0x49410d82a5015a 0x6ea052c401014a) (w 0xd4c13d41258502 0x2942cc427b84ea 0x1a22052c5950b5a 0x25c055438d83aa))) (q (q (w 0x177c2ca40ab87da 0xf1e05285110727 0x65c1ca842b0d2d 0x78400e842f870a) (w 0x150c1e380b1068a 0x14ac25a85990156 0x294288811b023e 0xf5c1c940ab8b5a)) (q (w 0x2ac27f84b50afe 0x8fa055c0a50a22 0xac41ea81bb022e 0x6b400385df010e) (w 0x2ac05285110b2a 0x2ae058863c814b 0x8562d786b50429 0x31211fc32700bd)))) (q (q (q (w 0x3ec11a802d0ce6 0x10a21c9c1ab0c46 0x2942d943c782fe 0x173c368802c814b) (w 0x44c0dd4437826a 0x5040e6446b835a 0x53c01a844888fb 0x7a40a040358292)) (q (w 0x21c0dd41498abe 0xd7e1af85a4829f 0x8d409980bd0c45 0xd0e0f08342817b) (w 0x1732224c1e10c19 0x1234147425b84b6 0x92401c82250902 0x1602112c24d0496))) (q (q (w 0xab4052424986ce 0xa3e15480a4849b 0x292154c2b30149 0xc2405242ad855e) (w 0xace16d80a4855f 0x292134c2690149 0xbbc05242db85e2 0xbc617a80a485df)) (q (w 0x292179c2f30149 0xc4405242f58616 0x9b613680a48613 0x292135c26b0149) (w 0xc54052430b862e 0xc3618680a48623 0x292151c2a30149 0x3f4052430f861e))))))))) (q (q (q (q (q (q (q (q (w 0xc4e18980a481fb 0x29216cc2d90149 0x3e405242ed85da 0x3fe07f80a481f3) (w 0x29218ac3210149 0xc6c05243178632 0xc6e18e80a48633 0xbe2052c31f0149)) (q (w 0xbfc17d42f985fe 0x9be17f826e85f7 0xae215bc2ff056d 0xbfc16e42b985fe) (w 0x40617f810085bb 0xad215dc2ff0575 0x10342c842b585fe 0xaf611682bc85ff))) (q (q (w 0xf3218ec42b0905 0xc7e006802b074e 0xc5c18a80e501fe 0xfac14783fe81cb) (w 0xc56302858a851f 0x10ac190c5370b1d 0x120c34d83208907 0x4a41a484a309ae)) (q (w 0x182c2d7853b0a46 0x93c125824d0c1e 0x93435d858a8497 0x92c2c543218b16) (w 0x31a125c3210b0e 0x92c2c040c781fa 0xc862ef858a8497 0x162c12482250a45)))) (q (q (q (w 0xc8428483150af6 0x15ea112c58b07fa 0x2c41f483eb048e 0x162c125824f044a) (w 0x46c27f42258aee 0xd6c08d84368493 0x64c1dd424b8356 0xb2c1f2424f872e)) (q (w 0xb0c12842c98592 0x6a602e81a884a3 0x1ac40e184330a09 0x4d42af821c8587) (w 0x41c0a041a18342 0xc5611285d6820f 0x1222048c2250121 0x8940284321844a))) (q (q (w 0xd26112844680a3 0x11420efc22503bd 0x89401443bb844a 0x10ce11285d28053) (w 0xd2129c22504a5 0xaa41ff4035844a 0xc8623f8320844b 0xf921c7c3ef071d)) (q (w 0xffa21bc1ab07ee 0x2c42fb83ff849a 0x194c2de4447870a 0x2c422385c708a3) (w 0x34403c80da888f 0x11fe333857c81b7 0xc7e07f80f9063d 0xf6041803d0189))))) (q (q (q (q (w 0xff4041c3630b2d 0x74093448387ce 0x167c1da855103c2 0x49e34a853f0906) (w 0x78400e86e10a19 0xed409385270aa2 0x14fc1ae84830b3e 0xff41f585930d2a)) (q (w 0x120e21686de824f 0x7541838607037d 0x20c09341bf8252 0x9b418583608107) (w 0x72c0d88140824f 0x6440ca80908617 0xc1c070814d0222 0x1672048c1290072))) (q (q (w 0x3fc00641118106 0xedc2b440f981f2 0x11c04a4191872a 0xe3e177838e812b) (w 0xede0f5809f0395 0x624341830f084d 0x1a12244c1ed02fe 0x41c0a086a30cea)) (q (w 0x7b425286ab0912 0x164c10d831d0b3e 0x14341c285f7051e 0xd6430783ed0356) (w 0x166c32d8527032e 0x12262cb86950222 0x167c35180bb0949 0x164c25b84e5022e)))) (q (q (q (w 0xdfc35f83410552 0xfb430783590912 0x165c0d5865b0d2a 0x2ee2ce81110b36) (w 0x10c422584b10959 0x1674154834184c2 0x167c0f0842e86b3 0xd662ce83590a6e)) (q (w 0x12b21f1c3e30b39 0x12cc244c43104c2 0x3842c98461051e 0x166409481970dc2) (w 0x4442cd85970b3a 0x14fc1f1852703aa 0xd642a844618176 0xf8c29384610a1a))) (q (q (w 0x4442cd85970b32 0x2ee05d853f0b3a 0x1f603e80970725 0xdfc0b0819d0289) (w 0x46c00380410a2a 0x80c15885c88223 0x16f408d859f010e 0x584223851a82c3)) (q (w 0xc20b0c5c90b3e 0x7fa0cec0810112 0xc8c19c435981fa 0x66e0cd82348673) (w 0x14a18fc31f0635 0x10c1b0439384ea 0x81a1f1c15d017a 0xec42c244478356)))))) (q (q (q (q (q (w 0x19640f6805900be 0x173c03e81130232 0xfdc22380570356 0x17e0e9835f026a) (w 0x17c0ae8043088d 0x82202fc13503a6 0x7b432840218042 0x1722089c1ab03e6)) (q (w 0x46602f811309ca 0x122a05ec19b0179 0x13942cf419b89ca 0x17c08c83ed0bbe) (w 0x3ec1b041138226 0x171425480970346 0x3207dc113017a 0x46604d81c90ca2))) (q (q (w 0x21c07d8041018a 0x1ae405e8133025e 0x5440fc82908083 0x4cc08c40fb87c6) (w 0x10407d411981f6 0xfb415a86ca8083 0x7fc0e7850b02ae 0x3ec05e81ab0ca2)) (q (w 0x7415a41338232 0x76c01680430196 0x46405e80410266 0xd82020c113051a) (w 0x3ec05e804302ae 0x10415680ba8227 0x44c05e81190196 0x4ce15585d08083)))) (q (q (q (w 0x32c06280fb025e 0x60408c80bd0226 0x46408980cb0082 0x1f424e4041817a) (w 0x166a00fc041003e 0x58402f801f09ca 0x1a5200fc3ed0c56 0x8d400f868302b6)) (q (w 0x3142ec80410c46 0x7e311823507da 0x554021802d0395 0x7c154407d8082) (w 0xad200fc07d0562 0x8d403e80c5010e 0x167205ec01f0c46 0x32c00f80bd055a))) (q (q (w 0x7e311823500fa 0x10400f80970b55 0x16f427285b8817b 0x2f630780bc81f7) (w 0x7c04b861b0081 0x6940e481fe8227 0x3ec089411982a2 0x17c0a886830552)) (q (w 0x2f400180c10232 0x127207dc01f0136 0x47408a80150336 0xaa4341811901f6) (w 0x54404b804100be 0x2f406080030136 0x7c04b86a7003e 0x312001c041028e))))) (q (q (q (q (w 0x18ac11a80cb0266 0x2741fc862300fa 0xab406640038006 0x7ac148401581fa) (w 0x1061f98224803f 0xd2202fc26d00dd 0xbe2037c0d3019e 0xc299407d846e)) (q (w 0xb426386d0813b 0x4d4133835b0342 0x2f6299809d0b76 0x54c060c3370d45) (w 0xe1418e40cf825e 0x6ac07483f30b92 0x33c2ce40d3817a 0xbac2d4821b01a6))) (q (q (w 0x5440f5818f0356 0x2f429981a30b8a 0xcb41bc83e4819f 0x34c138808a81a7) (w 0x16ec33f81710376 0x6ac355818703d2 0x112074c007001e 0x57404e80a700aa)) (q (w 0x3ee1fc80cf0a66 0x139434082810149 0x1a41e585c506d6 0x7ac01681fb05fa) (w 0xdcc1bb80fb0c3e 0x57c2e480bd046e 0x3c067853302ba 0x2f61fc85a9000e)))) (q (q (q (w 0x5c402e80a70c45 0x42c0dd808b017a 0x1c07483d307f2 0x6ac299809d001e) (w 0x3042ce409d8d3e 0x16ea04ec09d017b 0x14cc04e80c18236 0x33e18981fe813b)) (q (w 0x86c1ca856d0829 0x3ee07c81fe81d3 0x1894213840705f1 0x30405e411383da) (w 0x276299809d025e 0x5b4222847b03ad 0x7841a240bd8732 0x13402582528183))) (q (q (w 0x13615680c68097 0x10141d781890399 0x7b417f842707ba 0x456126860e818f) (w 0x46611682730de1 0x47613882a3050d 0x39e16380e705f1 0xef2097c2d508a9)) (q (w 0x2742a5413384ca 0x54e1518302826b 0x83a0aac2a30bc9 0xd20abc2010642) (w 0x12e42ed8467011e 0xee40f281e7095e 0x4a41c28197085e 0xc2c2524035872a))))))) (q (q (q (q (q (q (w 0x7b402e80eb011f 0x73403980a682bf 0x8dc1d786470c3a 0x31c20b815f05f2) (w 0x70a039c3e703da 0x75a0c3c1e70052 0x12c4205419b83c2 0x5120d0c385095a)) (q (w 0x15c03481a58c06 0xf3411e826f00da 0x24008820480db 0x47c26441c98026) (w 0xfd410e834e83a7 0x17042b285bf073e 0x1b240ec41e58b12 0x166a0f4c1e10c7e))) (q (q (w 0xe0c2d441f38106 0xf441eb83d307d2 0x8161fc81548403 0x332099c1990265) (w 0xa22038c0cb00e2 0x5bc08540cb8192 0x16e2066c32d025a 0x135c13b824d0c16)) (q (w 0x78430285a708de 0x4842ae85b882df 0x78400e816f0db2 0x16e205fc1f3017e) (w 0x16e2055c0bf0156 0xd1405585490cb6 0x62c1d740ab8b8a 0x5be08d8202817f)))) (q (q (q (w 0x82607c80c30c51 0x1a6401481870389 0x75404985068053 0x17b420784fc830f) (w 0xd9433341c581e2 0x8b60558530841f 0x31c039815f0225 0x1892039c0ab0a5e)) (q (w 0x31e0f681130c5a 0x177c03985990b71 0x10b430280b10b8e 0x1ce218859b0862) (w 0x3e00781b308f9 0x17f2047c1ed011d 0x23c2fc86830456 0x31c19583a9001e))) (q (q (w 0x20a047c1ed043a 0x6940b140c78a9e 0x57e064833a8227 0x58e2d186310a25) (w 0x194c361808f0a5a 0x23e06383e706ba 0x23e04786050105 0xf9c04783ff0105)) (q (w 0xd8c1b4852c811f 0x696246829e818f 0x15120d9c5df0175 0x1c20d9c1b307da) (w 0x72038c005008e 0x23c1da85bd03c2 0x20a00ec3450366 0x7600e836309de))))) (q (q (q (q (w 0x11420d9c3eb07f9 0x31a047c08f0162 0xfb4201836302c6 0x18141ff824d06ba) (w 0xb0a041c01d0106 0x4a4183845d0bb6 0x8f60d284948457 0x10b42a082e50bda)) (q (w 0x8ae078822b04a7 0x8aa092c1250675 0x94c09281d5021a 0xf5c1e9808f01e2) (w 0xd8c20182b70ca6 0x58c16a8083003a 0x7ca0b1c083003a 0xed40b1822b8c0a))) (q (q (w 0x6ce06381b282c7 0x24c2f6843b0821 0x94e28e85290436 0xe44172821b0ae1) (w 0x10040d1806d0b46 0x6cc07882d504a6 0x20c2168163018e 0x8f42aa40c7811e)) (q (w 0x23c041842d05ca 0x58c11585a282c7 0xd741da80c70dae 0x136c3738344818f) (w 0x143c041842d05ca 0x20e047801d018e 0x20c28186d70a25 0x20e00e80c706ba)))) (q (q (q (w 0x7404184c50a25 0x75401a401d818e 0x13ac003854c806b 0x182c1e9824d08c6) (w 0xd9c250863d0d2a 0x23e1f382248107 0x1a8c144827506a5 0x58e0d6853c818f)) (q (w 0x171a0c1c2a30305 0x58429a801d0682 0x7020b0c0b1044a 0x167a0d9c5c9003a) (w 0x17240d980b107fe 0x6cc0b0851a8367 0xab410141618b92 0x70613081a08367))) (q (q (w 0x896265845b07f5 0x8a060c0c1085d 0x100c05d85df010e 0x139410a85968047) (w 0xaac154859b0302 0x58400e80230562 0x60632081ba8047 0x19b2047c08f0045)) (q (w 0x17dc28042158436 0x14dc01185008457 0x149c14782a50bee 0x14cc00e822d070a) (w 0x153c11583fe847b 0x7411681610162 0x18dc2f482928457 0x147410d83950126)))))) (q (q (q (q (q (w 0x9341ff860f07d2 0x10ac01185010bee 0x8f4294822b081a 0x8b41c283450a4e) (w 0x8b2115c533003a 0x94e299823d803a 0x6e1f0801b0cf5 0x75c0ec816900dd)) (q (w 0x3e418883a280df 0x6ec085819c84cb 0x56e0ad815902fa 0x38c05c811d0151) (w 0x38e1d383c88173 0x193a0bec407071d 0x26403242678566 0x26604381b280cb))) (q (q (w 0x152c0ea814f0a31 0xd3409c80f8829f 0xa8c1df82d70632 0x17ac1a24139863e) (w 0x17a0d9c42d05ca 0x36405a40ff81fe 0x7a4239845301b3 0x24c1a286b1030e)) (q (w 0x6cc04c85190072 0x740a7854b02c2 0xd2c1a783f70242 0xc8c00e821d0b52) (w 0xfdc084837a829f 0xbcc0c1410987a2 0xd2c01583c7043a 0x7941cf83c90212)))) (q (q (q (w 0xce4191801d0aca 0x27c2e141098b82 0xb9410c409f87a2 0x176c21f80288307) (w 0x1e40f38495093e 0x714118855500f6 0x10b417281d50126 0xc8c21b402985aa)) (q (w 0x19e433f84a880f3 0xb6414341b38992 0x2520e2c273055a 0x58204ac02b034e) (w 0x8bc15e41e785b6 0x866134824083d3 0x87403a809f0599 0x3408e830d01aa))) (q (q (w 0xe9c13682d90c32 0xcd41e483cf0212 0x13240dd86790646 0x4e203ac219042e) (w 0xefc0a783f505da 0x45c2c4817d01ca 0xcdc14082830c72 0x132410b832300ea)) (q (w 0x16ea03ac2190a66 0x15aa03ac0750426 0x145a04fc56f003a 0xa6a06ac519003a) (w 0x28e1fc80a305e6 0x13d2084c2ef02c1 0x161209cc4f9003a 0x674260414f8646))))) (q (q (q (q (w 0x6762a7802282fb 0x8a039c01d00e5 0x742c440238082 0x84e044836c8083) (w 0xc1a10bc2750509 0xd94088421983aa 0x7461ea81d08223 0x582118c3f302c1)) (q (w 0x10140b0424187e2 0x9be203816084d3 0x58213bc3ef02c1 0x106c0b04283883e) (w 0xa461d28160850b 0x582149c3a102c1 0x10640b0429b8752 0xaa620e8160853f))) (q (q (w 0x5820f6c1ed02c1 0xbdc0b042ab875a 0x7d60fa81608563 0x5820f7c1ef02c1) (w 0xeac0b041f183e2 0xade1788160856b 0x58215ec42702c1 0x10940b042c38846)) (q (w 0x5862108160858f 0xeca166c40d0761 0x103417d42d7881a 0xbb6206840885b7) (w 0xb1a0fbc40d03ed 0x87205fc161017e 0xad40b0835503ce 0x3ac16d42ef8652)))) (q (q (q (w 0x42405f429d853a 0xbce16c861885e3 0xba111c21b0445 0xbe13882a303ce) (w 0x18dc0b680010739 0x13440bc819b02d6 0x18a000c1e108ee 0x38a01bc037032a)) (q (w 0xd5c2dd4063833e 0x7241a540e3803a 0x9dc1ec826f04d2 0x16a424180d482d7) (w 0x742dd4195868a 0x7412285390712 0x8c40f682c68393 0x72416c859c848b))) (q (q (w 0x1042dd41c9803a 0xbd414d82bc85ef 0xbee0f681ff01f6 0xf340b2826d0089) (w 0x7c40f7800c82cb 0xb5c089804305fb 0x14c06540438316 0x21c00480130022)) (q (w 0xbda004c2d9055a 0x9040aa4053803a 0x9040b040cb83ce 0x784037411383ce) (w 0x62e0f681fe82ab 0x35a17bc2910585 0x69c0ff42c98592 0x77c21a8314834f)))))))) (q (q (q (q (q (q (q (w 0x5ac17b41dd83ba 0xbde13b829105fa 0xbfe0f682310585 0x7433b85f70b71) (w 0x97405e82e88607 0x10ac0f0819101d2 0x128430780b10a8a 0xa3c1ff824d0b46)) (q (w 0x165c0ce85130606 0x13c40c981990aae 0x7433b85b90ace 0x3a61ff8596817b) (w 0x128410d831d0162 0x19dc2dc828f0b46 0x144a05ec0bd003a 0x6462cb819d0606))) (q (q (w 0xd42a240bd817a 0x2c41f683e90856 0x742dc856709e2 0x14b4047851301d2) (w 0xd62dd8191017a 0x17fa05ec2830635 0x424122406780ce 0x646135831a81d3)) (q (w 0xbba058c0b107fd 0x220ccc27704d2 0xad40b040098566 0x7d60fa82ea849b) (w 0xc6212ec2690a71 0x2e60f3802f0172 0x14e413482b50225 0xa8c05c82b305b2)))) (q (q (q (w 0x24c01785a88173 0x2426f402f811a 0x2604382ad04d2 0xb0a089c2b30a71) (w 0x9ae13b8269056a 0x7c0a081b1039d 0x16ac0ae401f8136 0x26e052821700d2)) (q (w 0x1522098c131066d 0x320d8c54b003a 0x8c411a81a7003e 0x7e14d800d83da) (w 0x69e1b784a303c5 0xf74137866305f1 0x85e0ce859a83c7 0x17417f81e30579))) (q (q (w 0xb1a006c00d003e 0x7e120826f0562 0x16720f1c26f04b9 0x41a241f383e6) (w 0x1582000c139013e 0x66c31b82e302f2 0xa7414b425d8c02 0x129a14bc2bf0507)) (q (w 0x132010c6b30042 0x762026c07f012e 0x11cc23c845301b2 0x24c0c3866b08da) (w 0x1fe0f081d50072 0xb411981370d55 0x140a06cc3f90356 0x4de29f854b033a))))) (q (q (q (q (w 0x13240dd813109d1 0x14cc1ad864d0236 0x4c601a80ad0646 0x10a410e82b108fd) (w 0xd341a5816100ae 0x9dc14882f702d6 0xd4191835703d2 0x102c1c08432830f)) (q (w 0xcc06d814d04b6 0x104031813e81b7 0x171401a835703ca 0x1d41e280e48083) (w 0xcec16c82730502 0x17141ab847f0ae6 0xd419b81170646 0x125426180da80c7))) (q (q (w 0x754226845708ba 0x1d601c82d501e2 0x11241ab80dd0b89 0xc8c30482e300ea) (w 0x3c40f081d509f2 0x80401a842d05aa 0x11fa014c54b0052 0x17140208357022e)) (q (w 0x130a020c0350646 0x10421584ed02a6 0x152c08e82f3059e 0xb7c18b40418546) (w 0x13b43008259059e 0x12e426784dd095a 0x6dc03183430856 0xa8c02083370372)))) (q (q (q (w 0xa403f86af0b52 0x7540a38323068a 0x612014c0350a96 0xa2a020c2af049a) (w 0xf9419981e30566 0x19e40e985c304ea 0x1d6155817080c7 0x78c2b2817d0679)) (q (w 0x1fe01a83e504de 0x12fc10180410425 0xd413b83dd0992 0x9dc19180630376) (w 0x2e410e8147030e 0x6ca020c035015a 0x4840cc814f00ea 0x1dc04480810166))) (q (q (w 0xbc05c80390082 0x9dc0c385c501ba 0x51c2a581d50052 0xa601a80ad0262) (w 0x5ac1a583830439 0xc8c1ab829103d2 0x57a017c03504ee 0x193408d824908d6)) (q (w 0xd4043832306b6 0xe1c106823a8083 0x34411381230002 0x1804209848902da) (w 0x66c0ec863702f2 0x11dc268845b0096 0x13e421684c30996 0x616a834503c2)))))) (q (q (q (q (q (w 0x12e23b84d104b9 0x1ba031c2a700c9 0x125c07984dd08f6 0x125403185a905ca) (w 0x15cc10986790096 0x17141be83870702 0xb54000844b0816 0x152c299834503c2)) (q (w 0x104043842d09f2 0x601a80290a32 0x15c02a81f703fd 0x5408f804700ce) (w 0x104000809901fa 0xd40148519010e 0x14cc1a085c48003 0xe4c0da83e48097))) (q (q (w 0x264004811f022e 0x146402081870096 0xa4191800104ee 0x9bc0744001806a) (w 0x6bc0f582c88053 0x47c33c83df0142 0xd40d583370d46 0x34c1d381708083)) (q (w 0x45c09d85b70216 0xc8c35785a90082 0xd41ab81ab07ee 0x12ec136831e8097) (w 0x14e41d382d904a2 0x1be08d803480cb 0xd203ac3650069 0xc9c01a40a1864a)))) (q (q (q (w 0x2e619880348167 0xd2068c33f0069 0xccc01a40db867a 0x3a619a803481cb) (w 0xd2079c2110069 0x45c01a411b8716 0x47608f8034822f 0xd208fc33b0069)) (q (w 0x196c01a41238406 0x4fe20080348263 0xd20a6c2430069 0x8a401a41538aea) (w 0x5ae363803482bf 0xd20bec5650069 0x13ac01a4085810a 0x61e33c8034830b))) (q (q (w 0xd20ccc32f0069 0x121c01a41b78d42 0x76628f803483a7 0xd20f2c2130069) (w 0x166401a41eb8af2 0x80e19180348403 0xd2106c24b0069 0x9ec01a421186fe)) (q (w 0x89e12480348427 0xd2114c47f0069 0x5bc01a41118222 0x58e0b1803482df) (w 0xd2063c0c70069 0x60401a4125824a 0x83e10780348303 0xd2041c0830069))))) (q (q (q (q (w 0x53c01a423389c6 0x6ce0d98034829f 0xd200dc01b0069 0x7a401a423b84ce) (w 0x26604c803483d3 0xd203cc0790069 0x1b0401a423f847e 0x60c24a85ec806b)) (q (w 0x80c21682d501e2 0x17ec032834a8307 0x1a8c0c38183043a 0x12c1468371066e) (w 0x80c07181e90a32 0x5c2025c1ab07ee 0x42c06980d900ae 0x9c402081170276))) (q (q (w 0x1060d583f70406 0xd2c09e83750599 0x1961fb820306a2 0xdd423386b7029d) (w 0xacc2768011099e 0x39414582cf05b2 0x17dc10e803900ca 0x4740c3839300f2)) (q (w 0xdc419b86a3021a 0xe140cb842b0082 0xfdc02585190b8a 0x6ba020c20d0456) (w 0xb2c02d804b812e 0x12c02c40658422 0x1e403282ed01ae 0x1a8c02a81170726)))) (q (q (q (w 0x1040438211040e 0xa2a020c0010356 0xe4c135817d0226 0x1a8c2fb811d0052) (w 0x14642e28337070a 0x1aac09d81ab005e 0x22017c3f703da 0x16c018825505ba)) (q (w 0x21c108809701be 0x1aac0e7813b005e 0x6ac1fb804103da 0x2aa000c2010002) (w 0x15bc000402f80ea 0x10c40e040018402 0x1060e085c48063 0x610080010b39))) (q (q (w 0x4a426185db0385 0x2025c00103aa 0x10ac2e240598dca 0x1960c482d680b7) (w 0x1e6000814907bd 0x10a04bc26301e9 0x68c0ff806d0526 0x8d2021c001005e)) (q (w 0x68c021806d0536 0x32021c001005e 0x3600081ed0006 0x2ae029817d01a1) (w 0x93c095817b0971 0x77c0c98169072e 0xec220844300a2 0xb4c12f802701de))))))) (q (q (q (q (q (q (w 0x884170801702ae 0x98423484850aa6 0x5e000821b034e 0x8cc1e681c90179) (w 0x9e0d182fd04da 0x36a01dc11b0795 0x91414983d902fa 0x7da028c1ed057a)) (q (w 0x66205ec05700aa 0xa0c14b82c50042 0x1ab413882a5060a 0xb940d2402187da) (w 0x86c21c40d18002 0x1a4c09740d38002 0x126c26b819b02f2 0x11b4239846f08f2))) (q (q (w 0x10b416a81e10c12 0xf5c09240df81e2 0xaec10982a107a6 0x37c36c808d0532) (w 0x6540f0860905be 0xbc0b58121068a 0xb54216821f00de 0x42b784f901e2)) (q (w 0x8b411581b101aa 0xe1411240df847a 0xb5406f80e389da 0x49206fc001085a) (w 0x324043816f035a 0x44411f811f030a 0x89c037822d005e 0x38c064c0010456)))) (q (q (q (w 0x421680df05aa 0x66c0ba80e081bf 0x11c40df8479087a 0xd141c681e108da) (w 0x38e00081d50252 0x25c12d82d10691 0xb5421680f1004a 0x179c00083990736)) (q (w 0x1344229849b0016 0x10b422e84650bba 0x2e00081d505aa 0x2440bb804b0815) (w 0x754005821901c2 0x27c0d880d50252 0x416a80df085a 0x37c21682d50382))) (q (q (w 0xb9426d86e68017 0x18c0c340258002 0x1abc153815f010a 0x12e2ce85a9010e) (w 0x51c2168345004a 0x9400e8216804b 0x70406f800b0362 0x2e21680df05aa)) (q (w 0x602012c0650001 0x59400280190036 0x5ac0d181d9004a 0x8ac037802f041e) (w 0x552002c00b045a 0x95c1c2816d0266 0x11ec2f0845b0336 0x16426e84d509b2))))) (q (q (q (q (w 0xd142a584f90ade 0x10ac115806f0106 0x1672002c00b000a 0x23c115806f0132) (w 0x352002c00b000a 0x6600281b101c6 0x2c00c809903e5 0x1c415681f2804b)) (q (w 0x61c04a8359017a 0x1714012811d0372 0x2c00c808f01fa 0x200cc005028e) (w 0x9600280190182 0x65c2a0821b0639 0x942a5828f070a 0x400280190016))) (q (q (w 0x2e0fd8026800b 0x30c022801b0375 0x2c07d81ff00ae 0x1bc01781a303b2) (w 0x114c04880b48017 0xe42388473087a 0xaa40e940198002 0x6d40ff80a50512)) (q (w 0x19c02380690726 0x540e28117023a 0x240438099055a 0x58c0a2400981fa) (w 0x2ac036826f0536 0x83c0b581a300ea 0x9c4002824100de 0xa140ff40158002)))) (q (q (q (w 0x9cc09180c302c6 0x5405582b904de 0x764037820f027e 0x68c036829b028a) (w 0x56000816b000a 0xd400a80070309 0x68c036829b028a 0x374116802f02d6)) (q (w 0x8ac037813f0a32 0x77200ac001000a 0x116422980370066 0x117422f8465020a) (w 0xd1427386570776 0x4e404f82d50032 0x354078801503aa 0x5416a80310002))) (q (q (w 0x6606580ba802b 0x94c00dc6e10b52 0x5410f83b50016 0x960008519000a) (w 0x4002821f0031 0x5bc04481b28033 0x6bc07c830f0312 0x54405480d703fe)) (q (w 0xb0c08482b7021e 0x9e0008005058e 0x47c0ad820903fd 0x9bc0dd807f02fa) (w 0xf741ed826903c6 0x14037802707b2 0x411b82f0804f 0x74c13e81ba805f)))))) (q (q (q (q (q (w 0x8bc0f280db0992 0x58405f86170142 0x6ca018c001000a 0x75c0908167007e) (w 0x124c23a847b038e 0x6bc01882df052a 0x1bc002802f01ae 0xbe000821b068a)) (q (w 0x78c14f82b30321 0x7bc0fd80a9005e 0x9c0ed81f105fa 0x16a40498005002a) (w 0x5640a940278a32 0x4b407c861703fe 0x4037810f0366 0x33411d8238805f))) (q (q (w 0x7fc07c82f5061e 0xaf408482b702a2 0x2041ea8005005e 0xf5c0dd83370112) (w 0x2dc000402f80de 0x9fc034831a8063 0xc4090809b02ba 0xbf40fc81fb0552)) (q (w 0xf5c0dd802f03b6 0x86c049859d004e 0x5403780190b52 0x40128519000a) (w 0x6400d822a8033 0x1400a821f0a32 0x2c405d40198002 0x1400a80190037)))) (q (q (q (w 0x140c06e801a802b 0x1400a854b0362 0xed4021804a802b 0x66002828d002a) (w 0x8ac037815f0175 0x171413084310342 0x6600a82d50032 0x7a411a83c103fd)) (q (w 0xaf41ec81e30536 0x9600a8005058e 0xbe40c380eb0c25 0xb0c1ee826f0376) (w 0xb7c07380d30722 0x1400c85a9004a 0xa2a012c015010e 0x9bc16082790172))) (q (q (w 0x61c1c9861301ae 0xf426481bb022e 0xbf40fd8031011a 0x21c01281db03e2) (w 0x1400c85a90436 0x541da80c90252 0x2540ff40258002 0xaf403e8172804f)) (q (w 0x3dc0fe829b031a 0x10c0a18027046a 0x400a8005076a 0xf341608118804f) (w 0x314309806901ae 0x7e40fd8031011a 0x76c0f882fd050a 0x45c08e8187004e))))) (q (q (q (q (w 0x21c01283d70376 0xed4064812903e6 0x16a410d8015000a 0x5a012c0010032) (w 0x112c0d084cd0936 0x942e282610862 0xb541a280190b52 0x5e00a80ad09f2)) (q (w 0x5c00cc19d0175 0x540568137002a 0xab40b78008802f 0x5c00a8005010e) (w 0x53402740058176 0x17b406884948013 0xc5200bc5a9002b 0x11dc268845902f2))) (q (q (w 0x3c4057844d089e 0xb6a012c2d5085a 0x9404682a104a2 0x40c06c806100aa) (w 0x87c03b83370166 0xe42b784f90356 0x141fc81bd026a 0x61a012c00104e2)) (q (w 0x51c08b811d00f2 0x9e00281bd026a 0x9c35180250175 0x5c0028519068a) (w 0x1464078842d05aa 0x169c0788014802f 0x87c010807301aa 0x1400e80bb05aa)))) (q (q (q (w 0xb540e08001002e 0x5c03981310456 0x1b3c05d4015800a 0x5e0008005043e) (w 0xdf40c380950795 0x178c20586a301da 0x12542618259010e 0xc042e2839103e6)) (q (w 0x86c272824701a2 0x84400b85a905ca 0xb54002842d0006 0x166a00bc001002a) (w 0x5c00e819d0382 0xc115842d05aa 0x22a00ac015000a 0x1c00981b701e6))) (q (q (w 0x15c1e581410526 0x14c0ff810100d6 0x149400f86a30056 0x7b4355802703ea) (w 0x6f409a81470462 0x6ac28c80dd0b8a 0x1e0008015000a 0x1dc10580c703e5)) (q (w 0x113424080af0446 0x1c15c85a9042a 0x146406e80f10072 0x73c04681bd026a) (w 0x5411881ab03da 0x55a003c001000a 0x172c205807b0702 0x130c057822304b6)))))))))) (q (w 0x8542268481092a 0x3c401c86050b4e 0x73c04685170b36 0x7411881ab03da) (w 0xb5403981310456 0x40028015000e 0x8ac03982d50382 0x1e00280070262)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,102),(1,12282306713),(2,182),(3,1245281),(4,124255820947588),(5,8892091835436369838176),(6,1085468125778919521),(7,74355948493302104469954663),(8,128657491853459),(10,1040481),(12,2039961),(13,16711139424),(17,136901479833696),(19,16644759717),(20,120408805195872),(21,16174686366),(22,12819292304),(29,1085498366040318128),(32,9150665994845761011753),(36,92369178402948),(38,959367336212717664),(40,596758433750246826178763849854),(45,136355549028479),(47,72844274606351017906864224),(76,117108995465312),(78,16644497448),(81,7969961829223414095968),(83,963857191877664914),(89,1859747),(93,212),(99,972894630655221908),(101,968391031161602144),(103,995414827412619360),(108,118209782243472),(114,15637979301),(116,15906414757),(125,104465417224288),(127,8892123356786410455136),(131,783718705347731559),(138,136903493345376),(139,1351843),(141,16175177933),(142,1351813),(143,127558517031076),(147,8892308039558390743136),(154,16643440680),(160,783718705347706983),(195,16644350098),(197,100617126412414),(212,131953274978463),(219,129755526758563),(228,132507057758304),(229,104465886920854),(232,12618523306555163205702),(242,15839436933),(243,122609975935072),(245,132507057733765),(246,12819292286),(250,968374537145278590),(258,8191322759758202986592),(271,1630311),(273,1477237308465381384),(276,8892375602900999250084),(277,1376296),(280,16577388670),(285,972894631594926176),(287,15234908292),(306,72846488553451618963824736),(308,16846250110),(333,132507191599230),(337,119311441764448),(342,119311307055200),(345,121510330736736),(347,122606217838688),(350,130856783429758),(364,121510733455456),(371,108312969625746),(378,122610378874976),(381,8892326039662778892384),(383,137454926880894),(388,122609573568608),(391,122610110439520),(398,4685981960860659662896),(411,136353737359509),(457,117112149655684),(475,100616455315603),(582,3383639),(668,136355147104460),(705,136355549028449),(750,3383655),(761,38690312209628994250457136),(764,963858841145106578),(814,855784546259722390),(822,227054990180374),(834,954852741401976978),(839,963857191877664917),(849,12282265748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2446276,get4 s2446276 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2446276 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0xc11585830081 0x1c16a8015001a 0xe0038019000a 0x3fa003c2050b51) (w 0x364024802b009e 0xcdc04480a30476 0x51c00182710546 0x9c35181bd026a)) (q (w 0x7ec02f400d800a 0xc002802d03f2 0x36006859c8027 0x410d85dd068d) (w 0x33c0278012802b 0xe4c0c7828b0566 0x31c08681170296 0x5e00180050d46))) (q (q (w 0x3ec0ff85f90cb9 0x46c1e1804f0026 0x20405981b7023e 0x82c00b81b9066e) (w 0x5422e84810446 0x16a400185190072 0x6f409a81470092 0xf3a00ac001000a)) (q (w 0xa2c09380e501d2 0x143518003050e 0x4c13281fe802f 0xacc16c804f0a72) (w 0xedc01580170392 0xc00286a3030e 0x7fc2fc81ca8033 0x234336401d800a)))) (q (q (q (w 0x2cc00480130396 0x74400c81b9066e 0x61a00fc005091a 0x14351801904ea) (w 0x4c1e1801c8033 0x2cc0db8009023e 0x640dc83370102 0x7c24082230416)) (q (w 0x51c02480150242 0x6f409a85190072 0x42d4821b000a 0x47404486a28013) (w 0x342ce80050012 0x86c16f80068013 0xe140cb831d0be6 0x87c02d80bb0b8a))) (q (q (w 0x140de81350006 0x2ea003c0090002 0xc0028007022a 0x67c17d8016800f) (w 0x1a8c08b81070726 0x8c40f681cd0006 0x2600080050356 0x142006c1eb03c9)) (q (w 0xadc114818b0786 0x204347823f0bf2 0x32c00680090372 0x7b40e78029043e) (w 0x2c00282310356 0x2600083b50006 0xaf4015829b01f5 0x7b40d581e703ea))))) (q (q (q (w 0x42006c003000a 0xaf413483090076 0xa6c053818b05fe 0xc014805d033e) (w 0x8c40d581ed039e 0x1a8a006c00d000a 0x41c0a0800f0d0a 0xed40058009001a)) (q (w 0x8c40f681ab039a 0x260008003000a 0xaf417a830f050d 0xe4c0bf81890316) (w 0x1a8c08b811d020e 0x8c40f681cd0006 0x2e00080050356 0x1a3c2fc81a90315))) (q (q (w 0x7b40e7800b0102 0x2400282310356 0x4001821f0196 0x40a3809c8003) (w 0x6c05d8007000a 0xb9a000c003000e 0xab402680c7022e 0xc00280870132)) (w 0xc00080230b3a 0xa 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h22 h36 h44 h52 h58 h59 h62 h92 h93 h94 h100 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u62 (R u58 (R u57 Z2947 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2951 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2952 57) 58) 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446276 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R u1 Z1666 1) 37),(R (R Z3102 u92 92) u122 122),(R (R u1 Z18 1) u5 5)⟩,⟨(R u90 Z476 90),Z2158,Z3652,(R u90 Z476 90)⟩,⟨(R Z806 u78 78),(R Z2456 u44 44),Z3940,(R Z806 u78 78)⟩,⟨(R u71 Z1165 71),(R u62 (R u22 Z2762 22) 62),(R Z4120 u50 50),(R u71 Z1165 71)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z3258 u128 128),(R u65 Z70 65)⟩,⟨Z535,Z2222,Z3784,Z535⟩,⟨Z917,(R Z2487 u128 128),Z3986,Z917⟩,⟨(R u96 Z1225 96),Z2834,Z4140,(R u96 Z1225 96)⟩⟩,⟨⟨Z181,(R u101 Z1937 101),Z3351,Z181⟩,⟨Z581,(R u101 Z2311 101),Z3868,Z581⟩,⟨Z966,Z2594,Z4042,Z966⟩,⟨(R (R Z1364 u25 25) u59 59),Z2892,(R Z4159 u60 60),(R (R Z1364 u25 25) u59 59)⟩⟩,⟨⟨Z334,(R u36 Z2028 36),Z3510,Z334⟩,⟨(R u7 Z714 7),Z2383,Z3900,(R u7 Z714 7)⟩,⟨(R Z1020 u92 92),Z2682,(R Z4086 u42 42),(R Z1020 u92 92)⟩,⟨Z1566,(R u121 Z2943 121),Z1566,Z1566⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 (R u65 Z1704 65) 101),(R (R Z3155 u93 93) u126 126),(R u65 Z23 65)⟩,⟨(R u90 Z486 90),(R Z2167 u122 122),Z3665,(R u90 Z486 90)⟩,⟨(R u65 Z849 65),Z2462,Z3949,(R u65 Z849 65)⟩,⟨(R u71 Z1174 71),Z2780,Z4125,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 Z1889 101),(R Z3262 u128 128),(R u7 (R u1 Z100 1) 7)⟩,⟨Z544,Z2255,Z3805,Z544⟩,⟨Z926,(R u121 Z2525 121),Z3991,Z926⟩,⟨(R Z1231 u86 86),Z2841,(R Z4144 u60 60),(R Z1231 u86 86)⟩⟩,⟨⟨(R Z191 u100 100),(R u37 (R u7 Z1962 7) 37),Z3385,(R Z191 u100 100)⟩,⟨(R Z596 u92 92),(R u101 Z2320 101),Z3876,(R Z596 u92 92)⟩,⟨(R Z992 u52 52),(R (R Z2619 u52 52) u59 59),Z4046,(R Z992 u52 52)⟩,⟨Z1384,(R Z2907 u128 128),(R Z4166 u60 60),Z1384⟩⟩,⟨⟨(R u71 Z367 71),Z2051,Z3543,(R u71 Z367 71)⟩,⟨(R u71 Z748 71),Z2394,Z3920,(R u71 Z748 71)⟩,⟨(R u22 Z1025 22),Z2691,(R Z4092 u50 50),(R u22 Z1025 22)⟩,⟨(R u96 Z1584 96),(R u121 Z3027 121),(R u96 Z1584 96),(R u96 Z1584 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1755,(R (R Z3233 u59 59) u61 61),(R u65 Z32 65)⟩,⟨Z499,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3722,Z499⟩,⟨(R u22 Z876 22),Z2470,Z3953,(R u22 Z876 22)⟩,⟨(R u22 Z1183 22),Z2806,Z4131,(R u22 Z1183 22)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 Z1896 101),(R u62 Z3278 62),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z569 u44 44),Z2265,Z3827,(R Z569 u44 44)⟩,⟨Z947,Z2577,Z3995,Z947⟩,⟨(R u121 Z1276 121),Z2856,Z4149,(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u71 Z1988 71) 101),Z3434,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u14 Z605 14),(R u14 Z2333 14),Z3880,(R u14 Z605 14)⟩,⟨(R Z996 u52 52),Z2644,(R (R Z4056 u42 42) u93 93),(R Z996 u52 52)⟩,⟨(R Z1391 u92 92),(R u121 Z2935 121),(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨(R u65 Z415 65),(R u121 Z2093 121),Z3577,(R u65 Z415 65)⟩,⟨(R u14 Z771 14),Z2414,(R Z3927 u50 50),(R u14 Z771 14)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),(R u101 Z2729 101),(R Z4098 u60 60),(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,⟨(R u96 Z1589 96),(R u121 Z3037 121),(R u96 Z1589 96),(R u96 Z1589 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1765,Z3253,(R u65 Z63 65)⟩,⟨Z523,Z2218,Z3760,Z523⟩,⟨(R u90 Z904 90),(R Z2482 u128 128),(R Z3957 u60 60),(R u90 Z904 90)⟩,⟨(R u22 Z1198 22),Z2817,(R Z4135 u42 42),(R u22 Z1198 22)⟩⟩,⟨⟨(R u36 Z161 36),(R u101 (R Z1904 u69 69) 101),Z3331,(R u36 Z161 36)⟩,⟨Z573,(R Z2274 u100 100),Z3832,Z573⟩,⟨Z956,(R Z2589 u122 122),Z4037,Z956⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z2881 u52 52),(R Z4154 u50 50),(R u94 (R u90 Z1331 90) 94)⟩⟩,⟨⟨(R u71 Z327 71),Z2011,Z3452,(R u71 Z327 71)⟩,⟨(R u14 Z653 14),Z2356,Z3884,(R u14 Z653 14)⟩,⟨Z1003,Z2675,(R Z4060 u93 93),Z1003⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R u121 Z2939 121),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u14 Z441 14),(R u121 Z2109 121),Z3591,(R u14 Z441 14)⟩,⟨(R u96 Z794 96),Z2430,(R Z3933 u60 60),(R u96 Z794 96)⟩,⟨(R u7 Z1145 7),(R u101 Z2746 101),(R Z4115 u42 42),(R u7 Z1145 7)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R u121 Z3041 121),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 (R u65 Z1692 65) 101),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u65 Z19 65)⟩,⟨(R u90 Z480 90),Z2161,Z3654,(R u90 Z480 90)⟩,⟨Z811,(R Z2458 u44 44),Z3943,Z811⟩,⟨(R u71 Z1167 71),(R u62 Z2767 62),(R Z4121 u50 50),(R u71 Z1167 71)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z3259 u128 128),(R u65 Z71 65)⟩,⟨Z538,Z2250,Z3787,Z538⟩,⟨Z919,(R u121 Z2516 121),Z3988,Z919⟩,⟨(R u96 Z1226 96),Z2836,(R Z4141 u50 50),(R u96 Z1226 96)⟩⟩,⟨⟨Z184,(R u101 Z1938 101),Z3353,Z184⟩,⟨Z583,(R u101 Z2313 101),Z3873,Z583⟩,⟨Z967,(R (R (R Z2615 u49 49) u52 52) u59 59),Z4043,Z967⟩,⟨(R (R Z1365 u25 25) u59 59),Z2898,Z4161,(R (R Z1365 u25 25) u59 59)⟩⟩,⟨⟨Z360,(R u36 Z2029 36),Z3512,Z360⟩,⟨(R u71 Z736 71),Z2385,Z3906,(R u71 Z736 71)⟩,⟨(R Z1021 u92 92),Z2684,Z4088,(R Z1021 u92 92)⟩,⟨Z1568,(R u121 Z2944 121),Z1568,Z1568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1712,(R u62 (R (R Z3182 u30 30) u61 61) 62),(R u65 Z25 65)⟩,⟨(R Z488 u78 78),(R Z2168 u122 122),Z3675,(R Z488 u78 78)⟩,⟨Z859,Z2465,Z3950,Z859⟩,⟨(R u71 Z1175 71),Z2791,(R Z4126 u60 60),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u101 Z1890 101),(R u62 Z3266 62),(R u71 (R u65 Z115 65) 71)⟩,⟨Z545,Z2259,Z3809,Z545⟩,⟨Z935,(R u121 Z2529 121),Z3992,Z935⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2843,Z4146,(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u37 (R u7 Z1971 7) 37),Z3397,(R u22 (R u14 Z261 14) 22)⟩,⟨(R Z597 u92 92),(R u101 Z2322 101),Z3877,(R Z597 u92 92)⟩,⟨(R Z993 u52 52),Z2641,(R Z4047 u60 60),(R Z993 u52 52)⟩,⟨(R Z1388 u92 92),(R Z2909 u128 128),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨(R u71 Z369 71),Z2052,Z3572,(R u71 Z369 71)⟩,⟨(R u71 Z749 71),Z2401,(R Z3922 u42 42),(R u71 Z749 71)⟩,⟨(R u22 Z1028 22),(R Z2694 u100 100),Z4095,(R u22 Z1028 22)⟩,⟨(R u96 Z1585 96),(R u121 Z3028 121),(R u96 Z1585 96),(R u96 Z1585 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1758,(R (R Z3234 u59 59) u61 61),(R u65 Z33 65)⟩,⟨Z503,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3724,Z503⟩,⟨(R u90 Z892 90),Z2474,(R Z3954 u50 50),(R u90 Z892 90)⟩,⟨(R u22 Z1186 22),Z2807,(R Z4132 u42 42),(R u22 Z1186 22)⟩⟩,⟨⟨Z155,(R u101 Z1898 101),Z3319,Z155⟩,⟨(R Z570 u44 44),Z2268,Z3828,(R Z570 u44 44)⟩,⟨Z948,Z2583,(R Z3996 u60 60),Z948⟩,⟨(R u121 Z1277 121),Z2858,(R Z4150 u60 60),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z319 71),(R u101 (R u71 Z1997 71) 101),Z3437,(R u71 Z319 71)⟩,⟨(R u14 Z609 14),(R u14 Z2344 14),Z3881,(R u14 Z609 14)⟩,⟨Z997,Z2645,(R Z4057 u93 93),Z997⟩,⟨(R Z1392 u92 92),(R u121 Z2936 121),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨(R u65 Z427 65),(R u121 Z2096 121),Z3578,(R u65 Z427 65)⟩,⟨(R u14 Z773 14),Z2415,(R Z3928 u50 50),(R u14 Z773 14)⟩,⟨(R (R (R Z1074 u69 69) u86 86) u93 93),(R u101 Z2736 101),Z4101,(R (R (R Z1074 u69 69) u86 86) u93 93)⟩,⟨Z1597,(R u121 Z3038 121),Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u36 Z1773 36),Z3255,(R u65 Z64 65)⟩,⟨Z525,Z2219,Z3762,Z525⟩,⟨(R u90 Z905 90),(R Z2484 u128 128),Z3959,(R u90 Z905 90)⟩,⟨(R u96 Z1213 96),Z2824,(R Z4136 u42 42),(R u96 Z1213 96)⟩⟩,⟨⟨Z162,Z1931,Z3333,Z162⟩,⟨Z576,(R Z2275 u100 100),Z3854,Z576⟩,⟨Z958,(R Z2591 u122 122),Z4039,Z958⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z2884 u52 52),(R (R Z4155 u50 50) u60 60),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R u36 Z2022 36),Z3477,(R u71 Z328 71)⟩,⟨(R (R u14 Z675 14) u30 30),Z2366,Z3885,(R (R u14 Z675 14) u30 30)⟩,⟨Z1009,Z2677,(R Z4061 u93 93),Z1009⟩,⟨Z1553,(R u121 Z2940 121),Z1553,Z1553⟩⟩,⟨⟨(R u14 Z451 14),Z2145,Z3596,(R u14 Z451 14)⟩,⟨(R u96 Z801 96),Z2432,(R Z3934 u60 60),(R u96 Z801 96)⟩,⟨Z1151,Z2748,Z4116,Z1151⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z3099 u122 122) u128 128),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 (R u65 Z1698 65) 101),(R u121 Z3142 121),(R u65 Z21 65)⟩,⟨Z481,(R Z2164 u122 122),Z3658,Z481⟩,⟨(R (R Z833 u25 25) u49 49),(R Z2460 u44 44),(R Z3944 u93 93),(R (R Z833 u25 25) u49 49)⟩,⟨(R u71 Z1171 71),(R u62 (R u22 Z2768 22) 62),Z4123,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z3260 u128 128),(R u7 (R u1 Z89 1) 7)⟩,⟨Z540,Z2252,Z3789,Z540⟩,⟨Z921,(R u121 Z2519 121),Z3989,Z921⟩,⟨Z1227,Z2837,Z4142,Z1227⟩⟩,⟨⟨(R Z189 u100 100),(R u101 Z1939 101),Z3382,(R Z189 u100 100)⟩,⟨(R Z593 u92 92),(R u101 Z2316 101),Z3874,(R Z593 u92 92)⟩,⟨Z969,(R (R (R Z2616 u49 49) u52 52) u59 59),(R Z4044 u50 50),Z969⟩,⟨(R Z1366 u59 59),Z2901,(R Z4162 u60 60),(R Z1366 u59 59)⟩⟩,⟨⟨(R u71 Z365 71),(R u36 Z2030 36),Z3514,(R u71 Z365 71)⟩,⟨(R u71 Z740 71),Z2388,(R Z3908 u93 93),(R u71 Z740 71)⟩,⟨(R Z1022 u92 92),Z2686,Z4090,(R Z1022 u92 92)⟩,⟨Z1571,(R (R u121 Z2945 121) u122 122),Z1571,Z1571⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u36 Z1725 36),Z3211,(R u65 Z26 65)⟩,⟨Z493,Z2170,Z3716,Z493⟩,⟨Z864,Z2466,(R Z3951 u42 42),Z864⟩,⟨Z1177,(R (R Z2803 u86 86) u126 126),(R Z4127 u60 60),Z1177⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 Z1891 101),(R u62 Z3267 62),(R u71 (R u65 Z125 65) 71)⟩,⟨Z546,Z2261,Z3820,Z546⟩,⟨Z944,(R u121 Z2532 121),(R Z3993 u50 50),Z944⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2850,(R Z4147 u50 50),(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R u37 (R u7 Z1973 7) 37),Z3432,(R u22 (R u14 Z264 14) 22)⟩,⟨(R Z598 u92 92),Z2325,Z3878,(R Z598 u92 92)⟩,⟨(R Z994 u52 52),Z2642,Z4049,(R Z994 u52 52)⟩,⟨(R Z1389 u92 92),(R Z2910 u128 128),(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨(R u71 Z370 71),Z2057,Z3574,(R u71 Z370 71)⟩,⟨Z758,Z2409,Z3924,Z758⟩,⟨(R u22 Z1032 22),(R Z2696 u100 100),Z4096,(R u22 Z1032 22)⟩,⟨(R u96 Z1586 96),(R u121 Z3029 121),(R u96 Z1586 96),(R u96 Z1586 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1760 u100 100),(R (R Z3237 u59 59) u61 61),(R (R u65 Z34 65) u69 69)⟩,⟨Z520,(R (R Z2195 u44 44) u59 59),Z3758,Z520⟩,⟨Z894,Z2476,Z3955,Z894⟩,⟨(R u22 Z1194 22),Z2811,(R Z4133 u42 42),(R u22 Z1194 22)⟩⟩,⟨⟨Z158,(R u101 Z1899 101),Z3321,Z158⟩,⟨(R Z571 u44 44),(R Z2270 u100 100),Z3829,(R Z571 u44 44)⟩,⟨Z952,Z2586,Z3998,Z952⟩,⟨(R u94 (R u90 Z1319 90) 94),Z2859,Z4152,(R u94 (R u90 Z1319 90) 94)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 (R u71 Z1999 71) 101),Z3439,(R u71 Z320 71)⟩,⟨Z638,(R u62 (R u14 Z2345 14) 62),Z3882,Z638⟩,⟨Z999,Z2646,(R Z4058 u93 93),Z999⟩,⟨Z1402,(R u121 Z2937 121),Z1402,Z1402⟩⟩,⟨⟨Z436,(R u121 Z2100 121),Z3579,Z436⟩,⟨Z776,Z2418,Z3931,Z776⟩,⟨(R u22 Z1077 22),(R u101 Z2740 101),Z4102,(R u22 Z1077 22)⟩,⟨Z1598,(R u121 Z3039 121),Z1598,Z1598⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1813 u100 100),Z3256,(R u65 Z65 65)⟩,⟨Z529,Z2220,Z3763,Z529⟩,⟨Z906,(R Z2485 u128 128),Z3982,Z906⟩,⟨Z1215,Z2829,(R (R Z4137 u42 42) u60 60),Z1215⟩⟩,⟨⟨Z178,(R u101 Z1934 101),Z3335,Z178⟩,⟨Z577,(R u101 Z2304 101),Z3861,Z577⟩,⟨Z961,(R Z2592 u122 122),Z4040,Z961⟩,⟨Z1341,(R Z2885 u52 52),(R Z4157 u50 50),Z1341⟩⟩,⟨⟨(R u71 Z330 71),(R u36 Z2023 36),Z3508,(R u71 Z330 71)⟩,⟨(R (R u14 Z678 14) u30 30),(R (R Z2379 u78 78) u126 126),Z3886,(R (R u14 Z678 14) u30 30)⟩,⟨(R Z1017 u92 92),Z2678,(R (R Z4062 u60 60) u93 93),(R Z1017 u92 92)⟩,⟨Z1564,(R u121 Z2941 121),Z1564,Z1564⟩⟩,⟨⟨(R u90 Z469 90),Z2152,Z3620,(R u90 Z469 90)⟩,⟨(R u96 Z803 96),Z2434,Z3937,(R u96 Z803 96)⟩,⟨(R u71 Z1158 71),Z2753,Z4117,(R u71 Z1158 71)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R (R Z3100 u92 92) u122 122) u128 128),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 (R u65 Z1703 65) 101),(R u121 Z3143 121),(R u65 Z22 65)⟩,⟨(R u90 Z482 90),(R Z2166 u122 122),Z3663,(R u90 Z482 90)⟩,⟨(R u65 Z840 65),(R Z2461 u44 44),Z3947,(R u65 Z840 65)⟩,⟨(R u71 Z1172 71),(R u62 (R u22 Z2773 22) 62),Z4124,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 (R Z1888 u5 5) 37),(R Z3261 u128 128),(R u7 (R u1 Z99 1) 7)⟩,⟨Z541,Z2253,Z3791,Z541⟩,⟨Z922,(R u121 Z2523 121),(R Z3990 u42 42),Z922⟩,⟨(R u96 Z1228 96),Z2839,Z4143,(R u96 Z1228 96)⟩⟩,⟨⟨(R Z190 u100 100),(R u101 Z1941 101),Z3384,(R Z190 u100 100)⟩,⟨(R Z595 u92 92),(R u101 Z2317 101),Z3875,(R Z595 u92 92)⟩,⟨Z970,(R (R (R Z2618 u49 49) u52 52) u59 59),Z4045,Z970⟩,⟨(R (R Z1367 u25 25) u59 59),(R Z2906 u128 128),Z4164,(R (R Z1367 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z366 71),Z2031,Z3515,(R u71 Z366 71)⟩,⟨(R u71 Z746 71),Z2392,Z3914,(R u71 Z746 71)⟩,⟨Z1023,Z2688,(R Z4091 u50 50),Z1023⟩,⟨Z1572,(R u121 Z3026 121),Z1572,Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1737 u42 42) u50 50),(R (R Z3232 u59 59) u61 61),(R u65 Z31 65)⟩,⟨Z496,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3719,Z496⟩,⟨(R u22 Z865 22),Z2468,Z3952,(R u22 Z865 22)⟩,⟨Z1182,(R (R Z2804 u86 86) u126 126),Z4130,Z1182⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 Z1892 101),Z3272,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z568 u44 44),Z2262,Z3826,(R Z568 u44 44)⟩,⟨Z945,Z2570,Z3994,Z945⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2855,Z4148,(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R u37 (R u7 Z1974 7) 37),Z3433,(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨(R u14 Z602 14),Z2329,Z3879,(R u14 Z602 14)⟩,⟨(R Z995 u52 52),Z2643,(R Z4052 u93 93),(R Z995 u52 52)⟩,⟨(R Z1390 u92 92),(R Z2911 u128 128),(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨Z386,(R Z2059 u100 100),Z3575,Z386⟩,⟨(R u14 Z762 14),Z2411,Z3926,(R u14 Z762 14)⟩,⟨Z1062,(R (R Z2722 u49 49) u61 61),(R Z4097 u60 60),Z1062⟩,⟨(R u96 Z1588 96),(R u121 Z3036 121),(R u96 Z1588 96),(R u96 Z1588 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1761 u100 100),Z3251,(R u1 Z39 1)⟩,⟨Z522,Z2217,Z3759,Z522⟩,⟨(R u90 Z899 90),Z2479,Z3956,(R u90 Z899 90)⟩,⟨(R u22 Z1195 22),Z2813,(R (R Z4134 u42 42) u50 50),(R u22 Z1195 22)⟩⟩,⟨⟨(R u36 Z160 36),(R u101 Z1901 101),Z3322,(R u36 Z160 36)⟩,⟨(R Z572 u44 44),(R Z2271 u100 100),Z3830,(R Z572 u44 44)⟩,⟨Z954,(R Z2588 u122 122),(R Z4034 u93 93),Z954⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z2880 u52 52),(R Z4153 u50 50),(R u94 (R u90 Z1320 90) 94)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 (R u71 Z2000 71) 101),Z3451,(R u71 Z321 71)⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R u62 (R u14 Z2349 14) 62),Z3883,(R (R (R Z649 u69 69) u78 78) u93 93)⟩,⟨Z1002,Z2674,(R (R Z4059 u50 50) u93 93),Z1002⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R u121 Z2938 121),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z440,(R u121 Z2106 121),Z3589,Z440⟩,⟨(R u96 Z790 96),Z2420,Z3932,(R u96 Z790 96)⟩,⟨(R u22 Z1089 22),(R u101 Z2742 101),(R Z4114 u42 42),(R u22 Z1089 22)⟩,⟨(R Z1605 u93 93),(R u121 Z3040 121),(R Z1605 u93 93),(R Z1605 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1814 u100 100),Z3257,(R u65 Z69 65)⟩,⟨Z531,Z2221,Z3764,Z531⟩,⟨(R u90 Z910 90),(R Z2486 u128 128),(R Z3983 u93 93),(R u90 Z910 90)⟩,⟨(R u96 Z1217 96),Z2833,(R Z4139 u42 42),(R u96 Z1217 96)⟩⟩,⟨⟨Z179,(R u101 Z1936 101),Z3339,Z179⟩,⟨Z579,(R u101 Z2307 101),Z3866,Z579⟩,⟨Z964,(R Z2593 u122 122),(R Z4041 u42 42),Z964⟩,⟨(R (R Z1363 u25 25) u59 59),Z2888,Z4158,(R (R Z1363 u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2025,Z3509,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z713 7),Z2382,Z3896,(R u7 Z713 7)⟩,⟨(R Z1018 u92 92),Z2680,(R Z4064 u93 93),(R Z1018 u92 92)⟩,⟨Z1565,(R u121 Z2942 121),Z1565,Z1565⟩⟩,⟨⟨Z470,Z2156,Z3635,Z470⟩,⟨(R u96 Z804 96),Z2435,Z3938,(R u96 Z804 96)⟩,⟨(R u71 Z1161 71),(R u22 Z2757 22),Z4119,(R u71 Z1161 71)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R (R Z3101 u92 92) u122 122) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
