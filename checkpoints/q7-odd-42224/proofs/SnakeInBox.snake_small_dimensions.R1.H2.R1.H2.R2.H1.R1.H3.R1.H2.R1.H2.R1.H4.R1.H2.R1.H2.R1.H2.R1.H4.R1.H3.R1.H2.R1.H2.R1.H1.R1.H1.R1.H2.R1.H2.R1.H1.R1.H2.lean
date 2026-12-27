import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1936598 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2064463) (lf 155653) (lf 155653)) (lf 10920940892388331913224) (lf 53332690034775) (lf 3473729)) (node (lf 86321394720901) (lf 136901614182553) (lf 7047274537) (lf 3457387)) (node (lf 47832446984211) (lf 8560262142083443769480) (lf 1657385143260479536) (lf 2064519)) (node (lf 6509830175) (lf 52232641372183) (lf 3350935) (lf 12214362166))) (node (node (node (lf 873787397950718084) (lf 16913268832) (lf 873787397950718084) (lf 873787397950718084)) (lf 1062946280693907620) (lf 1585320401457348688) (lf 3162443)) (node (lf 1695903) (lf 1630403) (lf 128108608659657) (lf 3424633)) (node (lf 18143619768329) (lf 6241787981) (lf 974935) (lf 136349643374616)) (node (lf 11208532131) (lf 119311441764505) (lf 3326223) (lf 1695930))) (node (node (lf 7231862348606289805445) (lf 16040583343) (lf 59930162274341) (lf 3490135)) (node (lf 1204243) (lf 125908377182341) (lf 16040943787) (lf 10201653272)) (node (lf 7969822186296669536392) (lf 1712335) (lf 140754200363192) (lf 16644276344)) (node (lf 125905424130181) (lf 136903761928345) (lf 3244321) (lf 14362894422))) (node (node (lf 40134926016521) (lf 1532067) (lf 108203214782563847118798886) (lf 3490145)) (node (lf 86321931657363) (lf 44535120453701) (lf 909419) (lf 1695751)) (node (lf 990878240020267148) (lf 6107619411) (lf 210014909153374) (lf 16912810024)) (node (lf 127004935774371) (lf 139103322218715) (lf 3375413) (lf 125357748158536)))) (node (node (node (node (lf 548883) (lf 125358553464916) (lf 548883) (lf 548883)) (lf 8560118009301034123428) (lf 6376087639) (lf 3178821)) (node (lf 918828891648401540) (lf 12550758555) (lf 8121032805) (lf 3408241)) (node (lf 84023517546408279781031942) (lf 1695949) (lf 1007735) (lf 100065759117336)) (node (lf 6509830161) (lf 12618104422856248573974) (lf 3547567) (lf 13893025846))) (node (node (node (lf 4630585349) (lf 136354877866086) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 1585320401323032608) (lf 3342667)) (node (lf 2214731785) (lf 55531042054213) (lf 128108608430249) (lf 3539321)) (node (lf 1261025489527668744) (lf 14027432133) (lf 7986667575) (lf 12215091254)) (node (lf 55528088969251) (lf 136903762043081) (lf 3227927) (lf 15302344804))) (node (node (lf 319495) (lf 401455) (lf 13134568224772871192612) (lf 3178845)) (node (lf 1220755) (lf 8412670170696942895236) (lf 7315693645) (lf 11275395112)) (node (lf 155033153003538) (lf 1712209) (lf 1007723) (lf 12483625000)) (node (lf 25841275035683) (lf 6376104027) (lf 3309861) (lf 15302418532))) (node (node (lf 79791760605864921497911300) (lf 1499191) (lf 130857454854310) (lf 3391845)) (node (lf 117108525703317) (lf 12101532530700077023300) (lf 909359) (lf 14228185172)) (node (lf 6375612447) (lf 1531274456545771588) (lf 141304157634784) (lf 1597612)) (node (lf 6715398561535624495238) (lf 139103053766813) (lf 3506485) (lf 14227767375)))) (node (node (node (node (lf 1204357) (lf 123159664394326) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 123710025162911) (lf 3260743)) (node (lf 9961593105864873607174) (lf 401441) (lf 66527500738601) (lf 3506545)) (node (lf 118209782161559) (lf 1794255) (lf 1007699) (lf 109961363914776)) (node (lf 88521223381137) (lf 999917878962077846) (lf 3227913) (lf 125356540198966))) (node (node (lf 11074084997) (lf 11142328842871013457958) (lf 8302034753247350751392) (lf 3391829)) (node (lf 5436219409) (lf 97926681079912863791333380) (lf 136904835670185) (lf 3359103)) (node (lf 101715094462601) (lf 15906480325) (lf 25233924214) (lf 13423050824)) (node (lf 55528088969221) (lf 136904298930389) (lf 3408153) (lf 13422362691))) (node (node (lf 1368199) (lf 401425) (lf 1062977070777794724) (lf 3211615)) (node (lf 1677893651) (lf 98530627489893313900199942) (lf 139104127639725) (lf 12214919222)) (node (lf 120409073868947) (lf 53331750363153) (lf 17181941996) (lf 11274936360)) (node (lf 56628003282983) (lf 14967070875) (lf 3326247) (lf 16644595832))) (node (node (lf 110511187370117) (lf 1396180759362191382) (lf 130857387475110) (lf 3539301)) (node (lf 1237015) (lf 12101532530700077006856) (lf 131407344681134) (lf 15033491552)) (node (lf 12819112095) (lf 1531274456545656852) (lf 3187075) (lf 14228488276)) (node (lf 26940786663461) (lf 123709890863261) (lf 3424567) (lf 15033172047)))) (node (node (node (node (lf 1335431) (lf 16913186902) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 1843297) (lf 3424585)) (node (lf 1695889) (lf 581699) (lf 7047028777) (lf 3424627)) (node (lf 7895918115861830975622) (lf 1925339) (lf 8121147495) (lf 117657945423896)) (node (lf 2617548835) (lf 122060220711062) (lf 3211535) (lf 1523779))) (node (node (lf 13221601413) (lf 11745452199) (lf 7181492323) (lf 3539285)) (node (lf 14026940553) (lf 117111478853765) (lf 7315742763) (lf 3473791)) (node (lf 119309428072601) (lf 663631) (lf 141303956185273) (lf 14362574934)) (node (lf 125905424130211) (lf 136903762026649) (lf 3522841) (lf 1695939))) (node (node (lf 40133852209157) (lf 97318457376912) (lf 1892455) (lf 3375457)) (node (lf 46730922074117) (lf 7896134315035445444742) (lf 139104127393965) (lf 1105987)) (node (lf 121506840682637) (lf 1008921229322190992) (lf 8255299679) (lf 123156577386536)) (node (lf 56628540203047) (lf 53332555767885) (lf 3457321) (lf 13893173320))) (node (node (lf 110512261243017) (lf 855785096552431766) (lf 57731273498697) (lf 3506535)) (node (lf 30238650343447) (lf 8560262142083443769540) (lf 7449747505) (lf 15436144742)) (node (lf 14966579351) (lf 118761551593620) (lf 3260675) (lf 15436447846)) (node (lf 57727112224777) (lf 139103053717661) (lf 3350935) (lf 15435874383))))) (node (node (node (node (node (lf 286725) (lf 2064591) (lf 286725) (lf 286725)) (lf 101716168335525) (lf 6510338139) (lf 3506497)) (node (lf 95118293082253) (lf 101717040758936) (lf 66527500755017) (lf 3178861)) (node (lf 47832447049751) (lf 8560262142083443753096) (lf 1657385143260282928) (lf 10470227992)) (node (lf 2214797329) (lf 12618104422856248672326) (lf 3449251) (lf 13087719478))) (node (node (node (lf 1089541) (lf 126459138850916) (lf 1089541) (lf 1089541)) (lf 1062946280693907596) (lf 1585320401457348640) (lf 3195211)) (node (lf 1695919) (lf 1613893) (lf 128108608659625) (lf 3449251)) (node (lf 1261025489527685140) (lf 7315529805) (lf 974903) (lf 16912678936)) (node (lf 1351843) (lf 123709622509769) (lf 3490065) (lf 14228602964))) (node (node (lf 1105927) (lf 1450033) (lf 13134568226422340206660) (lf 3539287)) (node (lf 1543675923) (lf 8412670172896167502018) (lf 130857723322538) (lf 1277959)) (node (lf 7969822190145161576584) (lf 1695943) (lf 140754200232120) (lf 2064540)) (node (lf 125905692565637) (lf 9150593986187843240136) (lf 3326241) (lf 15033172035))) (node (node (lf 40134926082057) (lf 1532051) (lf 108203214755541699262988326) (lf 3514795)) (node (lf 117108257235091) (lf 40136939708425) (lf 7449960495) (lf 1105999)) (node (lf 990879889489035404) (lf 1744981) (lf 210014909087838) (lf 12215222326)) (node (lf 100617059377319) (lf 123709890977949) (lf 3391797) (lf 126457259802696)))) (node (node (node (node (lf 548899) (lf 126458065109076) (lf 548899) (lf 548899)) (lf 8560081976655523119240) (lf 6376054815) (lf 3227973)) (node (lf 253969) (lf 104466155389082) (lf 7047258185) (lf 3441009)) (node (lf 100615582834835) (lf 1679555) (lf 974947) (lf 12483493912)) (node (lf 10625756950164884619280) (lf 122610110881991) (lf 3383707) (lf 116560447045686))) (node (node (node (lf 4630814725) (lf 16913317990) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 141302345490653) (lf 3178833)) (node (lf 3288473609) (lf 55531042086981) (lf 136904835899593) (lf 3187075)) (node (lf 101715094462613) (lf 14832771277) (lf 2039929) (lf 1523868)) (node (lf 6778298403) (lf 119311441666201) (lf 3277079) (lf 15436562534))) (node (node (lf 581639) (lf 3288670225) (lf 13134568226422339960868) (lf 3195229)) (node (lf 10403111059) (lf 8412670172895966150788) (lf 1639370194860933196) (lf 1409031)) (node (lf 102815008792731) (lf 53331750395977) (lf 1007707) (lf 11274838056)) (node (lf 30239321546787) (lf 104576584825608357357961242) (lf 3211559) (lf 15435874371))) (node (node (lf 84122371432581) (lf 170427993604118) (lf 1071984270166769830) (lf 3424613)) (node (lf 117108257235077) (lf 12101424440460528091144) (lf 7449960551) (lf 14362001415)) (node (lf 6375596055) (lf 1531274456545771540) (lf 17249042656) (lf 13423181896)) (node (lf 8486285992611741450374) (lf 139103322218709) (lf 3522869) (lf 14228774996)))) (node (node (node (node (lf 1335429) (lf 125358687682646) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 122610245099679) (lf 3342663)) (node (lf 1187975) (lf 21475229728) (lf 57731139051561) (lf 3539313)) (node (lf 118209782145171) (lf 1925327) (lf 811091) (lf 10201194520)) (node (lf 123705863938201) (lf 122060287959190) (lf 3260681) (lf 126456051843126))) (node (node (lf 13221568645) (lf 11879702695) (lf 6913040483) (lf 3424597)) (node (lf 82209907429036952849055752) (lf 117111747322053) (lf 1117020815994978472) (lf 3383707)) (node (lf 119307280507017) (lf 15906611405) (lf 206716307161192) (lf 1278031)) (node (lf 6778298373) (lf 123709622493337) (lf 3424537) (lf 13423370312))) (node (node (lf 1630343) (lf 97318524526761) (lf 127558718357668) (lf 3277151)) (node (lf 46730922074131) (lf 98531217785703672605851654) (lf 139104127590605) (lf 1523719)) (node (lf 88521223397525) (lf 6510223377) (lf 17181941980) (lf 13892911144)) (node (lf 56628540153895) (lf 122060556427418) (lf 3375401) (lf 2064451))) (node (node (lf 110512261111941) (lf 1396180759362191382) (lf 1908841) (lf 3359079)) (node (lf 17044108140563) (lf 110514274869385) (lf 7449976881) (lf 15301640199)) (node (lf 14966595743) (lf 121510599237829) (lf 3195139) (lf 14362706006)) (node (lf 22542605918217) (lf 139103322218653) (lf 3473719) (lf 15034081376)))) (node (node (node (node (lf 1335443) (lf 125359358771296) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 53332690051153) (lf 3457353)) (node (lf 1302663) (lf 680003) (lf 66527500509225) (lf 3252619)) (node (lf 7896026205551422750854) (lf 1053962173398220994) (lf 8121147479) (lf 123155503644696)) (node (lf 2885984291) (lf 123709622509781) (lf 3244303) (lf 1597626))) (node (node (lf 11074183301) (lf 12819226795) (lf 1876069) (lf 3359063)) (node (lf 11879587985) (lf 125907571875973) (lf 7449960547) (lf 3506559)) (node (lf 6789122479188201341064) (lf 647239) (lf 141303956054201) (lf 15033663584)) (node (lf 125905692565667) (lf 136904298930377) (lf 3195163) (lf 14227767363))) (node (node (lf 40134925950981) (lf 1532087) (lf 56631493189671) (lf 3408225)) (node (lf 5704458261) (lf 8486430125394151096454) (lf 1135037413930598604) (lf 1597575)) (node (lf 720662262378037388) (lf 5839167571) (lf 7986864223) (lf 125355600674856)) (node (lf 88858040197222780681601030) (lf 1567305453124927564) (lf 3506473) (lf 116561655005256))) (node (node (lf 6198790635083801870468) (lf 101717107875993) (lf 57731273498665) (lf 3539303)) (node (lf 47830836387863) (lf 7969930299079227113608) (lf 7315529777) (lf 16643981319)) (node (lf 14966841503) (lf 120960574849172) (lf 3285391) (lf 16644407416)) (node (lf 10920688686960707141640) (lf 139103053652125) (lf 3375425) (lf 15436734566))))) (node (node (node (node (node (lf 548869) (lf 117661971955796) (lf 548869) (lf 548869)) (lf 101716705222823) (lf 6510338135) (lf 3522881)) (node (lf 95118293049477) (lf 136351858475176) (lf 66527500754985) (lf 3285391)) (node (lf 84022336846697872777953286) (lf 876621) (lf 1657385142991847472) (lf 92369177608216)) (node (lf 53328528744465) (lf 12618104422856248672278) (lf 3482023) (lf 109963377180726))) (node (node (node (lf 1409359877) (lf 136354743648356) (lf 1409359877) (lf 1409359877)) (lf 1062944631225090188) (lf 12986944728738600452128) (lf 3244363)) (node (lf 927837191354318982) (lf 46734412161093) (lf 136904835915977) (lf 3473785)) (node (lf 1261021641035644936) (lf 6241755205) (lf 7986798679) (lf 11275567144)) (node (lf 1351717) (lf 136904298930391) (lf 3178773) (lf 14362820694))) (node (node (lf 73735) (lf 3288719401) (lf 13134568226422340206628) (lf 3359067)) (node (lf 1812127763) (lf 7822338331541218279556) (lf 1941613) (lf 1278087)) (node (lf 7969822190145161560200) (lf 1827023) (lf 136904768684216) (lf 11544100904)) (node (lf 774711505958748292) (lf 9150562459341049888920) (lf 3178789) (lf 15033983072))) (node (node (lf 79790579942186610048679940) (lf 303125) (lf 108203214782563847118569510) (lf 3539297)) (node (lf 117108525670547) (lf 44535120453641) (lf 909415) (lf 1695879)) (node (lf 1302559) (lf 46734814781461) (lf 210014640652382) (lf 1523884)) (node (lf 127005338443943) (lf 139103053766869) (lf 3424565) (lf 136352864600136)))) (node (node (node (node (lf 9518817198302440767492) (lf 136353669906516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118005452542083208) (lf 105784551419033653416149022) (lf 3211591)) (node (lf 385041) (lf 105015844126878) (lf 7047258153) (lf 3457393)) (node (lf 118207768879251) (lf 1794253) (lf 974931) (lf 10201096216)) (node (lf 88521357631641) (lf 119311441649815) (lf 3178761) (lf 117659958689846))) (node (node (node (lf 9463472261) (lf 16913465464) (lf 9463472261) (lf 9463472261)) (lf 7449485359) (lf 141302345490649) (lf 3244369)) (node (lf 5435957257) (lf 55531042021381) (lf 136904835899561) (lf 3219847)) (node (lf 101715631349911) (lf 15906513101) (lf 206716307161192) (lf 1278019)) (node (lf 2751766533) (lf 136903762043033) (lf 3326231) (lf 16644522104))) (node (node (lf 1122439) (lf 401449) (lf 129757943210180) (lf 3277149)) (node (lf 1269907) (lf 1630279) (lf 139104127639781) (lf 1409159)) (node (lf 102814874558611) (lf 6510223437) (lf 141304224653533) (lf 13087604776)) (node (lf 56627600613411) (lf 14967087323) (lf 3227943) (lf 15436636262))) (node (node (lf 92918464454789) (lf 170432221601830) (lf 127558852591782) (lf 3457381)) (node (lf 117108525670533) (lf 12101532526851584983048) (lf 7449960495) (lf 14362402902)) (node (lf 10805829787) (lf 1531270608053633044) (lf 17249009888) (lf 1409103)) (node (lf 8486322024707295297670) (lf 123709890928797) (lf 3359031) (lf 14362001487)))) (node (node (node (node (lf 1597573) (lf 126458199326806) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 1008928926708908190) (lf 3375433)) (node (lf 1302673) (lf 1597507) (lf 8121032777) (lf 3359091)) (node (lf 118209782210711) (lf 1794243) (lf 1666398940256026706) (lf 13892780056)) (node (lf 123705863938193) (lf 118761685827734) (lf 3326217) (lf 136351656640566))) (node (node (lf 10000375941) (lf 12819243183) (lf 7181475939) (lf 3473749)) (node (lf 11879456909) (lf 112713432342661) (lf 1925227) (lf 3408255)) (node (lf 119309428007061) (lf 8707854109071898083468) (lf 25233924200) (lf 1695900)) (node (lf 10773348921001831055364) (lf 136903762026697) (lf 3473689) (lf 1695811))) (node (node (lf 1122313) (lf 97318390276241) (lf 129757741613220) (lf 3318163)) (node (lf 5704425491) (lf 98531217821735768159698950) (lf 139104127590573) (lf 1523847)) (node (lf 121506840682651) (lf 101553310987325458780586000) (lf 16980476124) (lf 116559507521576)) (node (lf 30239724199971) (lf 1810525) (lf 3408169) (lf 2064579))) (node (node (lf 92919001391241) (lf 101717107859607) (lf 7047274597) (lf 3424615)) (node (lf 30238247673875) (lf 119310502125705) (lf 7449944145) (lf 15301927012)) (node (lf 10671579287) (lf 120960776315076) (lf 3227907) (lf 15033794656)) (node (lf 26940786663433) (lf 139103053717709) (lf 3506487) (lf 15301640271)))) (node (node (node (node (lf 1597587) (lf 126458870415456) (lf 1597587) (lf 1597587)) (lf 130303739125901) (lf 53332690051105) (lf 3490121)) (node (lf 1433735) (lf 811075) (lf 108807751456828358694338600) (lf 3375481)) (node (lf 1253401) (lf 1679437) (lf 8121147447) (lf 125354526933016)) (node (lf 2886000675) (lf 119311441764553) (lf 3260687) (lf 13423296584))) (node (node (lf 13221666949) (lf 12819226791) (lf 55531981545509) (lf 3408215)) (node (lf 14027071633) (lf 125908377247941) (lf 109412288176133265261609002) (lf 3539327)) (node (lf 7969714099905612644488) (lf 778319) (lf 136904835801273) (lf 15302099044)) (node (lf 95119098552453) (lf 123709622395033) (lf 3178785) (lf 14228676692))) (node (node (lf 22541666230281) (lf 1499299) (lf 61029808136231) (lf 3440993)) (node (lf 5704425477) (lf 8486466157489704943750) (lf 1957999) (lf 13422362631)) (node (lf 990879889489084564) (lf 6107603027) (lf 1720442135784570974) (lf 126455112319016)) (node (lf 88859811084653856798556166) (lf 1567303803656110156) (lf 3522857) (lf 117661166649416))) (node (node (lf 7379382255801213173892) (lf 136901614297257) (lf 8121032807) (lf 3228009)) (node (lf 47832447000599) (lf 8560226109437932765320) (lf 7047094321) (lf 16644104312)) (node (lf 1318945) (lf 990910679573102740) (lf 3293443) (lf 2064556)) (node (lf 10920940892388331929636) (lf 9298167940976811344076) (lf 3408193) (lf 16643981391))))) (node (node (node (node (node (lf 286739) (lf 123159530176596) (lf 286739) (lf 286739)) (lf 6789194545579406164104) (lf 6510338079) (lf 3547567)) (node (lf 112711552966797) (lf 12819325099) (lf 57731273269289) (lf 3375473)) (node (lf 84023517438318590189256710) (lf 12175328519692063703106) (lf 1657384043480219696) (lf 11543969816)) (node (lf 6509830169) (lf 12618104419007622332438) (lf 3514795) (lf 12214460470))) (node (node (node (lf 2483101701) (lf 16913301604) (lf 2483101701) (lf 2483101701)) (lf 1062946280693858444) (lf 1585320401457250336) (lf 3260747)) (node (lf 1187857) (lf 55530505183301) (lf 136904835915945) (lf 3506553)) (node (lf 1261025489527685128) (lf 7315628109) (lf 7986798647) (lf 1409180)) (node (lf 2751766563) (lf 123709622509721) (lf 3211543) (lf 15033909344))) (node (node (lf 188423) (lf 3288719401) (lf 13134550210374361710628) (lf 3490139)) (node (lf 10134659219) (lf 8412634141899923931268) (lf 7315742821) (lf 11274616839)) (node (lf 1269787) (lf 1958095) (lf 1153058409375531192) (lf 100066832859176)) (node (lf 1368103) (lf 1794139) (lf 3227941) (lf 15301640259))) (node (node (lf 79791760533807327459983364) (lf 20669825044) (lf 130857454854342) (lf 3375461)) (node (lf 86321931657349) (lf 44535120437257) (lf 7449927727) (lf 14227767303)) (node (lf 2214846487) (lf 51132995510293) (lf 141304224751841) (lf 1409091)) (node (lf 127005875314855) (lf 121510733455517) (lf 3473717) (lf 16913072200)))) (node (node (node (node (lf 1106053) (lf 16913170516) (lf 1106053) (lf 1106053)) (lf 8560118009301034123400) (lf 123710025195735) (lf 3227975)) (node (lf 385055) (lf 105015575691422) (lf 66527500738633) (lf 3482023)) (node (lf 118208171548823) (lf 1925325) (lf 1007715) (lf 13087473688)) (node (lf 123705863954589) (lf 122060287959238) (lf 3211529) (lf 123157516910646))) (node (node (lf 10000343173) (lf 7449468967) (lf 141302345441441) (lf 3375445)) (node (lf 5436088337) (lf 97926090784102505085681668) (lf 128108474212521) (lf 3416479)) (node (lf 119307817394327) (lf 14832738501) (lf 206716307161192) (lf 1597596)) (node (lf 6778331173) (lf 123709622493385) (lf 3375385) (lf 2064570))) (node (node (lf 1237127) (lf 3288670225) (lf 129757943210148) (lf 3342685)) (node (lf 1220629) (lf 56630687899719) (lf 130307900350637) (lf 12214255623)) (node (lf 120409073885339) (lf 6510223433) (lf 140754468831452) (lf 109962437656616)) (node (lf 30239724216359) (lf 14832853147) (lf 3309863) (lf 16643981379))) (node (node (lf 92919001325701) (lf 170432221601814) (lf 1071984270166769830) (lf 3506533)) (node (lf 702645114753925252) (lf 12101532530700077023240) (lf 7449927727) (lf 15033171975)) (node (lf 10805829783) (lf 12544200348022960848916) (lf 3162371) (lf 1695916)) (node (lf 1384489) (lf 139103322218701) (lf 3408183) (lf 14362992726)))) (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 1008928926440472734) (lf 3408201)) (node (lf 1433745) (lf 565315) (lf 8121032745) (lf 3391859)) (node (lf 6715326495144419672198) (lf 1925315) (lf 991351) (lf 116558433779736)) (node (lf 1008894837821472912) (lf 999917878962077846) (lf 3162383) (lf 16912924726))) (node (node (lf 11074117765) (lf 16040468655) (lf 6778806307) (lf 3490133)) (node (lf 10805715081) (lf 125908377215173) (lf 7449976939) (lf 3441023)) (node (lf 119307817394313) (lf 1695823) (lf 141303956185305) (lf 14228357204)) (node (lf 95119098552483) (lf 119311307448473) (lf 3490073) (lf 1597519))) (node (node (lf 22541666164741) (lf 97318457409680) (lf 1062977070777794724) (lf 3342687)) (node (lf 1677893637) (lf 127008023060679) (lf 130307497500845) (lf 1597447)) (node (lf 88521223348365) (lf 123709085524113) (lf 140754468831452) (lf 117659019165736)) (node (lf 56628540137507) (lf 53332555817045) (lf 3424553) (lf 13422420040))) (node (node (lf 110511187435657) (lf 12819292327) (lf 66527500755045) (lf 3457383)) (node (lf 47830433718291) (lf 128107668906181) (lf 7449944113) (lf 15435874311)) (node (lf 14966579355) (lf 120960776315028) (lf 3252619) (lf 15302230116)) (node (lf 26940786647049) (lf 121510330736797) (lf 3522871) (lf 15302516836)))) (node (node (node (node (lf 1597603) (lf 136354475212896) (lf 1597603) (lf 1597603)) (lf 792728653582860428) (lf 53332689952801) (lf 3539273)) (node (lf 1433759) (lf 1614019) (lf 136904835916005) (lf 3408249)) (node (lf 13745439023113) (lf 5436448837) (lf 974951) (lf 126454038577176)) (node (lf 6644097059) (lf 136903762043093) (lf 3293455) (lf 1523791))) (node (node (lf 13221798021) (lf 16040452263) (lf 57731139018789) (lf 3424599)) (node (lf 14027202705) (lf 117111747289221) (lf 16040960235) (lf 10200743943)) (node (lf 7969822190145161576596) (lf 909391) (lf 140754200363224) (lf 15436316774)) (node (lf 125905692598437) (lf 136904298930329) (lf 3211553) (lf 14362001475))) (node (node (lf 40133852274697) (lf 1499283) (lf 108203214782563847118798918) (lf 3473761)) (node (lf 10182981044251920580612) (lf 1646665) (lf 7449960551) (lf 13422878792)) (node (lf 990879889489084556) (lf 5704933395) (lf 210014909153390) (lf 136350717116456)) (node (lf 88859811120685952352403462) (lf 123709890978005) (lf 3457327) (lf 123158724870216))) (node (node (lf 1155085) (lf 136901614297241) (lf 7047274569) (lf 3391851)) (node (lf 30238650327059) (lf 8560262138234951729288) (lf 1657385143260479568) (lf 2064391)) (node (lf 2214846489) (lf 1761367) (lf 3326211) (lf 12483739702)) (node (lf 10920940892388331929608) (lf 1826911) (lf 3440961) (lf 16644694136))))))
set_option maxRecDepth 524288 in
private def p1936598 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45a0f5c05103d507a602881e883db01440f64415868a1052161c29f05850b1e14f82c685930a7c16444f1868e13c220bc345082d0b7615082dc85b30a8416c42db85420b6a0bbc34502ed267e16b8466933b0d6c07e838491f316ac2cec59d0121224600688f90b4d0c1e2068307112219422b9c5730019266e15482e893331a94424844a917b02ec45e46958d661a524cbc0d50aed2656151836893271ac434e499182220e424c7c0cf04ca24940a249698f4225a24acc1110279228638281af0e39178e06d85e30d5e1a7c298850d12b2099a28cc5191141263620584091125262e1b283688b030c1c2c085c28b7b16f404842e188420b841c14989819e04f24c3c4dd08e116f62cb86ab0b79261627287aa8823043c2088390872f0b5c1cb49838ae218224c0c0f100aa04f24bfc1c703a6242c3bc459d8d0a1672195c32b06b125f60d7877692f71e9c20287a485970a7c16548a586b62294298497984ce17640fe4977810a06f411243658a260d942234975821a0e4a228c1bf08a125ce1ad836a92e30d1c1a1846e90eb137443a448392e2126c241875c92e31d3c24287e292df169434e438786b60e1a4b6c4970a5d25ae078839292d31b54052496781e225961ff839292c7020c0c881628adf1aac2b7800c8c171a6c3054961845609b24afc4890a59257625084668b231a6c2c848a5914a0da2457c2e90706169430a463f915e18fa4adc3a507252566432836a8c5318a418349578ad6150a4aac1af091a08024a9c4c50aa925461ce8636929f0f941e9494d87da0ebc1be48b186a20bba350c34f0a6a22c4350494b81b604a24a4c66d0885251e1e084b100f20bfa4a2c51106d5250e07c80f50aed25060d7826691770aa449445e38bc6099a2ecc8bb0bb124fe1d28542927b03f42dcc52904dd16ce35185b28b1316242dc45998b32024249dc2cf107f10cc22f458b8b1614a407e883e9273129429f4087810e0892463c8c70bb116162c285d8926f136448a49358a360d6c29988a506d5175e35185d692670804426c293109a175a498c34f030e0bc4149892f909a1862496c34f08511896312830690cf061c1268063040216d609485d90d1e16d2318c8670c6124ae33485d4925310cc221492782220e52492c0550401248e0c381229243111c289836c923f0aa4456491d85520dc248dc2a306e12466255853e922f018c094462781b60db22bdc3070af6189a48ac087044d244e0e7826c8b6f198c2db491189ba0b34238490f84320892486c499069e0bba485c2d7094211b2484c047009209c2483c47b03a607f231dc3e506f51696359863a81bf003406f856f0d561692482c2b70942114a481c1c10582114a480c40f071d23fe07583788c43145c29745718ae2188418348fd89ca101428448fb84de09b408081d903ae15da47cc6ad0ae523de12883530a0d23d616e84a905b120d629188348acb02ac054829287a312dc25d844282ef05dc1e884148ac70d6c1c245098aca14242b148f38a2e14c2478c1af104923be11f8237041d18ce351863291db148c13748eb84a6081a474c3bd11b9239e27284fe91cb0b5c1cc46238c460c1a471c0ab0152009c01288a691c315b42a948df81d218da46ec193027920f6133883d0a6116062c0862891b7139428248d9880a15822a3c2810962151a46bc51b0a61235610781a10421234e432836c91a30ed42a248a784ce229c149463787f20dda2a3c3c10a8d161e31b85870bd2099a467c51d0a5e233641e826691971354227454f86620cbc2a748c983ce0832451c3bf114518463428610918f161435248c585ae0e52461c5eb04cd23062198477088d22fe14f82a105fd212e133884b088d19b6336868f0c6922f611a8171014922ee2c285e691730d041a18300916f0adc22948b58d1219a635786688b0717fc2c186a10a6122ce18082ff06520b2a458c429115f160c32e48ad86b60db2302c4890c09216e42782928c0b0a4c42d860491570b5c23645bb8d5a16ea442c8850c6122a626a8550914f20ec2fe48a5908a1a7a3dec7bd0041228e2b38546914311f4297466b8d4619aa3cdc79b0daa008244fc3c10756205a44ec49f0a7d226e3588658913321442e94897873e150a44ac1230bdb17b435985ae91270244183859911231ab4311488f87da0dda446c3f90aa5222e1f583769113180c330c6630cc1221e1dc8544910b1abc32d48838d621a1a33ac6a30ce917de2c485f68d631acc3584881849a0a4a43fc6750d461ada43ec6a30d4121ee251846890f313942804877880a108a43ac3ff0ab921ce1fc855490e31adc2f8c6a30be121be35b886d8d4618fa435c187052517ae2c485ea90d3178c433c6af0b61219642b85e890c7038c1bb46958d2a1452430c1a5089d217e04880690b2e1aac2c6485d8c26168604885810b41216e29985890d512166151836c90af161c31b485590a21a72339c6b30ce5214e2fd88518d6617b2427c6a1109b1a8c2ff4577801a02442b986ad0b3115d600685770ae9212e2f388498d1e19b2423c5890c092116357863090870aac420c00d060e15d434d86248bcb160c2f2483f8bda09ba41ec69f10771abc2f14839832a063c05248378f3a1ea43d182a906d10c5e18b8020906b074c13644e783b2139c2304833820609ba418c2b706e920be244847d1045) (ReplayFast.packedGroup 6 0x48a515c35d07920daa0c2c4190ad902ce0c280b287970d741eb8403079522461ad835f11220422514c5970b3218242b9835f06d60db419282b0944f05a42b0424f867e0cf42ae40b380ba093c1a980b2944b101c2b049d18a0e14041a689d0944713a42af4a219426112c1558622839b07343a44a1b8ea6286a50fc4dd08d1287628a86b69437005400f801d0cf907360e687ae94330eec4e541cd839a1eb250bc427142b13e42844a13898e10d42224a1186ba0f5c1b54a0f8a0a107c2844a0d89c2131c2804a0b8a42205a504c09f012a09624f8c4cd0aa907360e687a28d670054359498393060aba0e6c1cd0e151f3600a87cc91b7011c022812490cf018c4aa41cd839a154a08ac115072916d616684dd08cd07362b380db0da61e643cf87a70eca236c4bd87a50a4227c41ad80f701f627fc2908187049a06bc24685b510ce015c02e81cd0afa0a4c2748a078bf628063588508839b183c2ba826712f217840e685a505a60e0a46dc187049a036c46d8a010f5228160d788a6940720ec1334a0188e612ac24f879d0f5626a627289a891b71d9446d89ff93fa1ea246dc0db049a061c2da8055035e219c3ce83a9091a099c2f485e70b6e215c42486451246248407882a313420c0c3d5834911b516d62da895493fb13542aa49fb886611ec22249f98cd2185a4fbc4c90a0d27d60c3873a93e71e2400f8015003a1a3a4d2c24d030e269414949f186b6248c1c285a50b5d26a61a785050d261a2c34885891351045608a89ef882a0e3a4f6c6610d2127ae24f844e93d312ac1d48544934b180c33085ff0c3216cc4d249e7939a0ea448582751189279646c878c93c7119c236823f09e127860fe81c708d9277e16b890b08ce08fc27881e9097e068422749dd81aa037442049db8aba21bc1c149d98552111a4ebc3690afe27561eb83d90c51274e26284dd0a0121e6334868910f127462708622939f177c32285070a0a131426e844d08ce0a8c16682e891b3148446c49cd8752272e25285449393147c272855e938f15f430782d292330ea448c49c589260aa44904037806e058a3e8c0150fa1270e25284688f8b00543e249c1898a155a4dfc403080e224a4dec05d030a04a24ddc063093208024d5c015135526e61af836a936f0f6421449b58a46073c274826d10e2157a4d9c4a513630ea429f49af80c6093424c8930935b0d3444949a5830e26924d5c01d003e19da4d4c6190cc226924d3c93d04de1d343d249a580c612641a7891713470bc44cec3670851250e262850691f722640fe48f591da1f0413647d585ae0bea3e8c01f003a1e6a3e6c01f003a1a023e4c06312191ace00f86b28f83073c3e047c5803e007434b47c1839622fa3dec5070bae1a2a3dcc33b10ba0b523dbc4a50e7d1ece26284448f07127c3b4c453089e0cc4162474d81e22682397c52304d91c3e40d84910eb105d63a8874b0aed032e0ba80cb02351ba640d81ab0dcb1f0c3f886ef0aed136e160803f09b6089a36dc83b0bdd05460a8840f07a51b0613086c08daf051409d83a102351b3639286c5835e1cf2360c2630629085e3f5821704320054359c01d0d551abe14f837a8d5b14a44ce40218de2008234dc7010d351a6636086988d2f1bf434b468f8da21a3a355c6e90f791a36376868c8d0b1be434246818d8a1a0233fc6f50cfd19f6364867c8cef1b3433b46638dbe198a325c34311e90c6e372831a8bf31b8c3254043808617e2150c05305410a5636c82948d47090447d42dd86860b7216cc34305b10b6e1a182da8cab1b9432a42d586760b52169c33b05a50b4619d82d085ab0a6416a42d385320b4a168c29905a10c6e36d831a803f007c18d4015802a0c6a00ec01d063500863e280208d371f5401046998e1e008234bc7d100411a3e3c180208d1b1f0401046858f9a0082340c72f004119fe3e480208cfb1d3401046778ed20082331c7b3004119563dc80208c971edc01045f98dae008218ac31500410a861508020852b0a54010430b8616008214fc29f004115fe2fc857e8ba317e42e845c38bf2170a2d6c5f90b5916562fc859481231954048400d8caa00322bcc6850af1164e34285928c8f1a6c33e45cd8d3617322e3c69b0b8d16a634d85a88c1f1a6c30746238d5a188a2b9c6ad0ae5181e356864a8b2f1aac2cb45dd8c0e177228ac6a30a29186635186188b471abc2d1459f8d5e167a2cdc6630b3502ce33180b28c83198c320461d8cc6187225ec68f097908c634782308c8b1a3c346461b8d1e19da2efc68f0c350f2e35983ca8a2b1a6428a45a38d2e145225ec6810979167e33f84bc879719141e5459b8c8e0f2a118c5df046102ce2d180b28123167c04845978b2e02422bec59b012100362be800c8af315e4006457f8afe003247dc4bf09e1149629288fa90cf126443348bf808e250a419c52910651a8624a86a0916722fc459485f808a217a273c52709cd26861d488c4921f134448748f5854223d20efc04903bd076e02481da820b011c08241dd80920772158c2970561103619e840c855f0a5c1574069808a01a2033c04500cd0196022806485ab012c16a42d380960b4a168c04b05a10d5619c83548213011c0844107808e041a195c34106550b1614f82c480f7013403d407d809a01f21acc34106b1046602781188237013c08d4117809e)) (q (ReplayFast.packedGroup 6 0x11cc3cc8aff0a0e132444981af0a9623643d287b902222bdc09f861f019e230a57fcab30f4e0604369879f031215f4307872b030e1c2c0be834f0f321a2434586910cd218643308a9908420f5457b82d511b2143c2a5855511261314153844295ef0ba417782a900aa1e8c0748144953310144df87b9054e0ba253ec24d08e61e9c28483ff12f629f43ce834f15b61a4c34588470c3221ac149870b02fa04441c88143059a01541774a7d880e101412684730da61e7c16f84a50f56147c2198a450a0a1a1c3498673108e2a340c48292948b09341a9841f15322a324c7c24d0d7a211c2f585dd10d60a4c385817d08e606bc4c7826694472acc2a284730f4e148c53e8459093e129425387a90e92093451186bd0bee2bda511c24d0f4e1e741a787a90a461b4c3cc879f15e213a42708a230be6214432285fb0a0e0a4c2648181031226fc522889294471384126834f0a461b4c3cc879f15fe158446c84070806288c57bcaf7160303c41374a23869e148c30f86930a0e1324511890d8c4a018430782d512192bfe27084e9049a148c36987990f3e15642a5826f01e22bdc3328693084e141c0c0818915fb13244494af7908e17ac43582930e1605f409f80cf12812bc63d3879d069e148c28285090d0e0ffc4bd885115db25ac1374a7d8a46151423987ab09ca2bc457684b10e92074c53e846095db1eac27285231566151423987a70daa1e7416d8aef15f62bb457b4afb89ca148c33d86750bee1adc28483ff04de2be6078839095ef1e8c3ce834f15e2139429184730da61e643cf84e708c2071c0e98749095a1ea41548af513921424288854907fe0e44078826f0bde17cc42888450bbe17ec41b82f107b215944df4af58d6a1aec35c86690c3a191422382f10a0a0694579c0550486081a578c50f086627243d486bd095a17dc41a874895df13943d387a512f623f416786bb0d72190430d83830a26117a576c523072a2a9407883ff0a122bae35e85f704dd2ba6075837900660502573c3e506ed2b9615c88fe935b0d4c4d644498a261122571c3f90e5527ee0d789fa95c30e1428888d893bb0f5c1ec89dc95bf00fc1624541894e1502563c7650e5615442688ac695bb0a4c429826e911322241494adb869e12642824a8b830e1c2c39583b9151524e61da8938958f1e842a984d9158d2b66199855295af0f542a94ad586a610a2569c4c50aa12b4622f86790cea190435b83830a2229e2567cac90f512b363d18acb87721c2a564c1a513d613543b24ac787d21f42547c49305522a3a561c3f30aa519b6336836895672acc56187a107de0fcc1f087d1158b13443934ac38ace1542547c0db151d2b0616789da955715442a984d115552afe0c3824d00c604a455ec5b30bfe0a4a55dc56714e92aae3d083e5155529fe1678a7e957320d4429829293531204126818713512ade2728464956b0fac559c5670aa527b64f685069563177c32f4aaf849a26ea556c7a1099a134c3e84aab87ea1f42554c6450c012a9e428826c954b0e7c1c74aa38ae618341684aa181ae00a409485b110762114133802b0c4d2a5e0d982668053009c0148a96953f098c130869a953b061c07a85730b1e2a7414985ff0c0616cc3308129084e02b41a78068953b08ac12888be953724f453886ac95330a4c30d8600951f06bc5478513152f234c1334a9590a220d2549c2d11523183c3124a8f835e212a546c46108be074454648418992131c4204a8d90ba0b42545c0e906ed11960e9883508ca2a2630d85f2950f0dd41bb8a85807a0b1a541c25d04be0a7a540c0fb01ee15da53fc527090e29fc289883514e20e0a53fc52703a6118c53ec67b0bee20d253dc88309fd29e629084050ab916d629085a50d620e0c2da855c94ef0dc450882a5112508fe2368467047e07a253ac3a50a7d18c6318812494e70aa424984430a260da2538c6410be929be4418504897712ec34a4a6d85ae119c2368115047e0c642784a6b8fbe0b5c4084a6986be0db2533c7a912161e724c9c9930ac129960b3816b0845138e21a8442848f091c2714a638c4a10dc2ba4a618d861cb44494a239446224a52fc6250c1e224c20582d094bb02140b141b18cd2211415681b11241296e19c833d0841296614d829706d118ae3158354835310dc0d444a18942113a52bc7f50f8e1bcc44941cd839a1d2226fc4df08bd07360e687ae94ab060c2be4a5380ae06c41004a51810a0102427c84f11e5293e100819903fd293611781fe89c7138c2804a2194262884525c4c90c45292626484c7088218a42bf835f01a60db2324c64907b5291e401801f002a007434d41cd839a1e8a51ec3ff0ac11ace3f586b2839b07342a94a2f8a36158a0e6ca2f039906a60d48444945f1c2c06d88f30d52162451786a50c8a1a7c422869d0d621e7c3cc86d30a56125c126856d0832216c0bf89530a2e141c2808a3d09c213a42cc86530c4629162a5856093a3141c4e883530b3128ae515836b146b28dc51a4a4387ae108a520c047008a049a51fc339067e141251ec321063e0dc242dc497049a216c29a4a3b86720cf42134a39869a0f642104a3786d60c941b64a358af619341ed46539456165c2ce86490ca610341ad88ad06d60c941ed4a3385360a5c1b64a318942277a517c05d030604a2328c5730ca21032516c17f02d6) (q (ReplayFast.packedGroup 6 0x75c45f80d704ce009c09443898b4a21b432c86b7142d07363ce80cd15661e944bd8521039a0b344e8824d0e920a0413e870b0efe03f41378a71071127463ce81cd059a1e942908ab312f61e9c36987990f3e27443d1835b070621b44d149d18f4a2acc4bd81cd059a274250ac0cd04fa1d240d78ace93a3148455987a70da61e643cf89a310da0e0c28885610d7a211c1498ae31515073656387a50a422acc4bd80cd0a7614e43d386d30f321e7c0e6828104fe1d243bf824d134626a62f8826d106a071c23687aa934717fc32e868b0d6e0a4c28488d90302062427484e10a96224c4e889ad064e10820e6c5210f4e1c2c0e6824d0e9209f43bf80fd127a26762fa85f10c821adc57041cd8f4e1c2c0c381cd052524c62eb85b302521a0e1328200839b1c2c2ff86030b66175c330842708460d241ea830100aa049c07e877f04fa1d241008955034a073445b87a88c3f2a943d145b5861e13340a4c9eb15be1132066cab30f4e187c06685b50d060524203818109ee109c27e89a90bf60a4a27bc6590cca1ac4423850909ee0a4a341c0cd0c3e2acc341897b075226743ce468395661e9c1a6861f0d0628e421387a3030e2b2a341c0cd158e187c29b86d50cb2214434187a3073e0ed43ce82d908fe12643d58749126211b2341c65b108a1964358861f15661e9c34187a506b6217451b879d0782036c385468387521e7442e850d0c8714442b045b5819a2b1c30f853715661e9c1e384030c861a0c32c865b0b6a21143d283a9073e1e743d1848b07ae0d743d48369155a0a8c2264683884e10840c383d7159916d61b084030a961ac453c84e50b6a1eaa321c403069e26a43ce865907820ed438587a3030e290a0a4c0cd0c3e2acc3d38a150f3a0f041d483b50e161e944bd87a30a420d6c32184e508ea05242a48439143a29e20a4c4e5030e1b4c3cc879f0ae2188c34189a3084e199432f88470c8a29f42cc82510291268e36987990f3e26a44d685fb14f9190e3ce83b50f460ea43d2835b07821c2c0c386d30f321e7c53786250c1e0b4c4d186430b4a211c32c8a7d135a109a537c5210a92138453c89db0d7a1aec16988470cc2183c53e842706a615f250ac0cd133b122c23f84990f521eac2ddc7490eca140e26a8ab089970a4c55485028383061c1a7825100be0a4c2ff86030b6618643308129133a0baa0d1c847052505262658502819b2b1c30f853715661e9c36987990f3e03340e08181030e062438583c1075a0ee43ce87a50f460d3c1ad885d110a15f42cc85910b76068c0a48622910b13a41248a6f0a1121761ec82a5147214564428368829314842a583d7084219642d283cb0ac603140a441a386b60d3c2a484e114f21ad435d86b9108a1874322850503460934178836d004a01920e0c1c1069e0d4c1a6879d07820ea41da870b0f4a1e8c4d485fb0cb229f421183d70a2a217443686b7142a0a4a500c5211102224c169854909c2276a42ec79d07521e9429083b50f460f0438586d30f3e268c2b182d301f6217228ac35b0a421b4c3cc879f11fa1aec35b86410ac603ec4498549087214524d4c34f0f3a0ea43d28521076a1e8c1e0870b06a61b4c3cf85a50d62268c2b180fb110223f416948c38a92230a440c6130b4213a428441c1884e19643328851108e070426e84e50f5611a449888810e91268e1d483b50f4a1e8c290899186b60e0a498c1c703ce1cbc3bf41c1884e280432c41a38a0a09343a482a305522bdc3d440cd958e187c29b8ab30f4e1b4c3cc879f07fe25ec1d683a9073e1c2c3ce87a3030e0d3c49889a313520a8c15487a9089a114c2628aad0a9a13fc1e9899100c603340d1874903821e6a57bc4ff098a11443b249a98f3e1e643698ab30f4e2b1c30f897b07521e741cf87a3075a1c2c0c385371262268c1a78403080e288c4d4874915ee177c424864505e2141402a8243049208443b28599034a06fc51087a895ef0d3c0c386d30f321e7c300865f0d7229f42148af587b2263a511c79f0f321b4c4d1834f080e10143d58a230c02197c21483d914fa1ee44df82e90c321a2c28284ff049a131426387490eca1ea4558c1bf13d529f612482929447177c32282e90a0a09243dc49a3869e101c20284e509d213843dc89bf07b20a942148ab105d124c61a7818704a2017c4c8850509ca1eac14989310c020aa44e787a893231a4c34586910b12186433089a302512436283883787aa254a30fcab30a8a11cc3d386d50da61e643cf861f0e92129c25884ad0f560b6c3ce87a909ca147c219834f15de20dc1288249121a263c35d86b90cc2186c322846109fe071c2638af5137e0a8c15484210f460f541ba498f89ca27242848549137d24361a7843309920a9c47388b5088520de3ce834f09ca141434386930d121ac4423884513921424149851107fe107455288368c3f288c3bf8ab30a8a11cc3d386d5049a187c3d4849f09561eac16d879d09ca147c5778adb0d0e1a4c35888470a1221ac1ff89910e15187e1268a230efe2acc2a284730f4e1b4c3cc879f131e29f427284e909c21eac252879d069e187c14985ff0c02180c30c86450cc2141c214842709920f242028407121a2a62461c54b1125187e3cf8ab30f4e06042a28a230efe263c53e84e90da6062439581870e1605f427287ab094a1e741a784e1049a) (ReplayFast.packedGroup 6 0x14542104ad1894e151233cc6750d6e19e43208521070614442ae49db859e14842028ad10a1e144c4ed49938a2e264c4794aff87360fac5434afb8ffe133426987c488df12a416b846e95ef144451e83d295eb0db4289844295e31104524835d06d92bbe1ea842895c70d3c2104a63886a298a570c1fd118e14ca56fc377019e099a567c56f0c120aba464c27b119105be0a2816f02812b362e6857c959706bc2254a67819a1eb424b8a6703ce1d22564c0cd0f5a2b2424487a8958f1e841f48ac695931ebc06687ad1592125c3a44ac9819a1eb424a847d0f3a1eac3b284d5037e1282533c0cd0f5a12542448a66958f0fec3e84ac1815a02a42134ab3869e217a54ec39f0a892a661cf8376951b073c0e5857694df0a8c02a82fe948b162435e489b8ac2226c2114a23873e2a941ca80c702f20ddc1e68414913307fc44c8272943f034c06c8572943b2a542e949f9888627e41744a15895a15124e9c9eb13a611a2500c49f0a89278602a817d027518fe31f84208a8309f42a049df85521e7236ac48d0da90d861b084090a42139456049d185460dea468c4b111a126a627484e11125269e23a84449313129c237493b84820a32498c3a909621512082c0c3020920fe33082e106d118fe31f83828dab06bc0fe463d88ea147c272883e89eb1484272893a819b03343d7427f858a134c0e6c32f0aa904ae1a78426819b2b1c13f877f0a462acc0668539039a13d41bf87a7069e14ec369863d0e160a043a4824d09321b54078812b15ba09bc0c081890be61cac2ef864515b6139427487ab0f7218dc3d189cf05d20aa43d446d5839a2b1c066863d0e160a043a48499049a09fc3bf8ab30a7213d41bf87a7069e14ec36986d502fa06040c489310bde17cc41d85df0c8a2b6c27284e90f561ee44e782ef0f5201544c489409263148c3d3826d106a071c3d58965143e16ea36ac499049a148c3d3834f05be1b4c3cc879f15720a4c3d585fb0bfe180430188510d62175c30c89cf0cc209b457887a9084e073c2708955080e018454c463d84fe1dfc56385231566033429c81cd09ea1e9c29d811d030e0a0c31e876512621e8c36a889501e20e5244ac89504dd1b560e682df15661e9c36a82cd05b6116428187a90552122c4d340c7872a0e3c0bc80c7022d269e0c3834f03820ba451186190cba109a498cab3158e033413f8765023a0a0c0e6853909ea0b7c29d86d514de0b6c571837506ee00f428182c711f713642aa463d958e033429d863c84ff2acc56380cd039a14ec3d3827d04fe1d243858abf0c7b033c06d87a30c6e1caa27ac7a7069e1e944bd84f50e92093424c863d0efe09fc385818700c6109c441c9310cb918f63d3834f0f4a25ec27a87490932093429082df0daa0b6436987990f3e268c57785f10f5609b40e3846b09ba16ee284888315b513d6290828104fa1c2c3bf818701fa109c13785f70cc907360668ab30f4e073427a8749050209f4385877f030e148c2dd87a512f603f427b842709fa2b722ddc0cd09ea1d2413e877f158e148c55987a705021c2c0c381cd0f3a14ec3cf85bb0f5211d43d589a705ae17bc2fa88510be229bc41d85b70cc217ec35b87a3052629f406d8251142e2a5c094840710bd16ee56380cd09ea1d2413e877f0a462acc3d382810e16061c3ce85390da61e643cf85bb0f5618f412882490eca13540df845705460adc3d180db13a218e435e8af506e118f656384e5019a09f43bf852315661e9c140870b030e14ec56e829301e217ec358861f92ca14222ddc5bb09eb07343ce8ac7019a14e40f78481091a1eac3d484f50c3e279c4ef461f958e09340f780cd0a7614e455987a70f4a25ec290861f0bca17c431e86bd108e0a4c0be81870e1609fc3b2877f09aa2b24250844d04de099c0dd80f1019e08fc179813c8c7b2acc4bd85088c3f1adc28444f5958e073424087ab091a1ea43ce80cd0a722acc3d386d30f321e7c26e84e909ea119c16682d70f4a25ec290876509aa113415182b70f460d6c1c1863d0b4a21b442286590d6e0da42138a3907ae06040c48a00839b2b1c3ce81cd0c3e09341bf80cd0a7614e455987a70da61e7c47d827f0e1621ac2fd85ff0c021ac42eb864513521eac272851f13921424282850f080e29124d4cac7049a033429c82d7142a278247dc24d03de1e74369879f0efe148c50e818103122a744d4868b0d6e2a343d589df0f5206bc50784dd08d6071c47d826c956f107c2824a8d8a460dfc2728afb1392143c5464a9d8a460b3416b8ab70f552876291824d15720a4c3d585ff05ae26a230fcac7019a14ec55987a70da61e643cf8749050209f4385877f030e148c56587a301b6187c2fd85fd0bfe214433986b1107616cc136826f143a099c09480f10332009c1c883ff1539187e0c3829314fa094430f4acb958e033413e877f0a462acc140853b14de0b3416b87ab09ca2b2c35c861b08be10cc39587a907f220c2565c2d70f5613942918a1d0cf617dc558c5091517259c1374a6f872a2a940bc8415022e0f940638376943b0b3416b87ab09ca1a4e4e4850f08bd187e29186d30f321e7c4e886650d261af450b83ff080e100c27c8429143a139427087ab137e0b5c1ec861e943b157c27f8549064e26fa27cc4f9135a15242af49d18f321e7c2f585890bee09b413789a70f56)))) (q (q (ReplayFast.packedGroup 6 0xc2428b8b830e2a14d442d869d0d521a940be817f03061ac42ee86450f9a0fcc21881df0fd603643f783a30fb2018c0ff8a4f0352157c28085050a1215242a58323060d06a637083370351077e5bf87ff092e14d435286450d5217743708337075e15543ec84c500c614040ff8a4f035313942748acd03bd03661bf834506822dfc3ff8b6f0f12200c5c1885b02fa2d74184831106261f341f98431092e14d43528645068e09341a18363078a03643fb8555098a1404272895d0ff503665bf87ff10062dbc3c48b5d06120c441898b830e2a216c3e683f3030605fc4a98b7f0ffe2dbc3c484970a6a1a7c06c86a50c8a19a4422869d0b4a145c5ae8419049a1ed437083370a0206a427485270b32158c50f865297072dfc3ff834716ba125c0f783430a6a216c34e86730ede2e441d383bd0fde1f645c189fd0fee12cc27a8b8e97070c44189830917052e460be831106260d041a2830908622e0e1f987cc96bb2dfc3ff824d092e14d45ae887d0fe61ed43708343066e0d144d187ef02220e625aecb7f0ffe093424b87f30e2a14d45ae86a896df200c5b787f316fe1ffc24b851d0a5e1aa4423869d10a20934188831306122e0c14987d10e2a05f43b787cd04c2098c1f98655170b0214073816296df2dfc3ff84970a3a14bc34e885110fa09343da86e1066e2dbc4d187ee96ff07bc2958b8d0f122dfc3fd8b851639220e0c3824d0932018c441812a971f119c3fd4b8d8a562e2e12d8b1c97131adc5074b8786860d141c74b858686028c1a3826103d211c25c1cb6f127a1fba554caa90a092e062bf84c90c512dfe126831106260c2424084e5106a200c2f887cd16d21adc50787f296fb0b3c3ec4b7b87e6155a5bcc8d90a1e099c1b3844696ef06bc2f14b758152060403385910af92dce1a1834507360e3a5b8c1890b412dbe1a1834504de03c41cc49998552266429948b980f222e25b6c0f106860d041a284310722064c3f780fd0e292dae1f48a7685970b2c17c88b301720cb25b4c56715852d9e3b989db0ed52c5e4118b1710352d961dd83a505b12d8e40480db0e392d860d7882296bf21143348af496bb211c4354b5b90a203c44764879891a21e44fd4b598a1609b25abc8510d6223b44b385608fab0ea43ea4b5594b203542b94a1d8ade1632507c5ff0d16283c1494907943a241a315c5710c552d4e06a857e96a3088c10f84c5034a111219ac3f706692d3e1f68430969b25044114b4b86060bec25282dc969315ac29f4b47849a1d625a1cb4305252d1659c848b0eb52d0e0c387229683276c4154b3f8d6223f259ec7590e9e1d5c4ed875c93cb27943c74b3b96761234240882296771d6c23a875c9673123424c87e0966f0ae40768378966b0eb41e082d895b32b642a84b33801e00643314b31876a20c2187c0db152e0c3c1334b2f81b60daa06cc0d90361034e06989b8937727c42aa84d313e5231e24b8535118e26ea596c8a508bd2cae0a7815e9653085410f4b27890212344058b2593ce2022591c1ad034e15d22cac5950c252c460b381cf0b7b16f40c54b098abe138451545ed86ee2c2443a4273824e17b41394b0b871e031c0bc88750022045a57bc14f02c129de0a783d289f30ce427c4a2b946628aa52fc29914bd136e15f84da914b0a6458848918536224228dc51b1149268e20289a2945328cc514488b911629da329c33d0ca528ae19e8a2a94bf0cf452f44db8072136a546c50d15ed0b262908b0a84ff09fc16449a9867e26a24d6c33913592a060248a8c8a4f011c54044658a4e1192014c0dd0051263619e898c937f0cf44df4b11867a2c42567c297159d0d862a583609123011c4484a618e6629820bac6c702e913d623a84f49643147429748bb88f222ea58fc27d15a101b613e806c8797152c1e547b980961ee24d5c76f13551f463d087d08f8b1ffc3e2464b80a6192a16ec05305b90b6e02982da963b03343d644df86ba0d7c2bf86130c520b4426f4b1b81e205f409f4b198cce111a04ac09500ea046c0a14b178fc2276c4094b15880a2a6a578c1e715e12c4e076869694f729ec2844b11880a100c5494b0f856e12be257844c95e3128c23648598a262164229430f83562bc20a4c46713c60c3c25f814885b3014c16c4b0d8cde19840954a85953a0e7c25684a705b62a9408a830d079a2a64542837493b711fc27289da8227044c1cc435186a206242144b0b880a2364288838291ab01f446a4b0987ee0f9c00a487586f20ddc19782c683b70b5c4cf8875071d06760ce81da89df147c277855e865b0cb41ac4b07916a1112165c33105952c1626e846a934f148c5128598927710cc4d3491791aa07b2477c43308ea1182445c29b052e0dba351c187122d0bd607483b706f9016606b80590251095e1cd888a805f04fc017814284130974150411994d61c6c4038759151e206a036c1e7094e1514036825f04121a8c13c825d009e11b415082d905ea0f04106820f11de095c08c46a3894e151410481e7048211b402982f5041a1a8c107406d84be129c2a2820903ce01b4106820f11de079c236838d04f21a8e12e825b054224ec12bc1bd012a095a104c1e7094e11a2036c4a70a8a079c582838d04f2097423482a10d460904018806d005a0824278825709820892582c1e7094e11b217ac2f505b11f3639a87cc9607) (q (ReplayFast.packedGroup 6 0x279c39843418f2e1e2c1fc872885eb09341a080db019e1484291851f0a2e0d14557834307aa0bd4183832106120fe439887390e7e1ca44f3873c8613202c21c880485eb2abc1a080d101b6033c0c38309049a148428b850b12aa123436a804500ba0bd443585fd0c0619a43308447142610a4211831f159e07244df4343955e106429085230a3e145c1a186d5038e0f1440684bd8ada044a1e2c3c5100a1f741da8376878b2a6440587db068f12944554343955e0d0c0e383c5068e2a6440584398fb62c943c543c59052205c3f2890b10490d160c3824d10990d0e55781fd08e60d0c1a38a99068a1e2a1a3c8050fba204c1da82b706f90d1654c8b270fb50d0e41488170f2a20343f2839d14d90d060c38337849a229a190c81910561e5c3f389e7104d0c463b889fd10110c2602b80d7025221a41334307901a1d041fc882c860b108c190842685eb1f3c3df872d0f761f4c1cf863683db203c3a183f707ce291a0cec3f907ca0fd43e6411790322a644074113905a22343a040fb8552189a008c01101f61ffc28f85230ff60c1c3c440fb8a2e004600887ff05ea14c2008c0110fe6200c5b4873480230f141a183470022137a06cc4a70502221a050c4051339004600883c506860d044ed87d90962028438a818701b21fac1da8301014601543c480fd024e291447e40d98022276c3ec80a10e2a061c272840501b21ed4370833706b6044c47e81170d7a1aec35c84c5108e1904330861b052629f41c28427084602c427e80fb07ae15f44d685cd0a9210e425e819d08c1045e00889db0fb2028438a8187080a200c47e86bb0cc2108c1ea855482271014356886f11f9028e13e854481430f1425883c1117100461a183450fde00441d6838e813322ec45a84fe805b159c49f40118022131438a8343068a1fbc55287eb0f6a1b8419b8b8707521f641d287f3030e0d3c3d084e508fe13fc53d84cb0d0e1a44203825104921ac433085a1131e10a418289d480231fbc1a183450612004429d838e80231fbc18483c512621f643d0845909ca11fc00888030ace1fcc1e289310fb20d3c38a81870ede00b412185050d2219845778554805b0d141a18113078a200c49885670622026408a8537005a235432a402d878a06f4108802d044d01f6554829280231e241e2880312621c542b387f3030e0d0c05180a101320d141cc838f01e2045c29b8011003601f40f6820f04862b723d0c343078a0d1c26fc7fb077b129c23343098aa2200a17ac3c506860d1c34e885105ea1ffc18482f50ffe1a9432286a70cc21a7442883c506860d1427283bd04fa0a043c4871511da24f407887ef07220ea41d287d90fe6061c26f43bd85ea1ffc27286a50c8a1a9c330869f108a1a7435883c50f6a1b841a18337068a0ef43f987a10fde2a9449887eb0fb211fc1a7850509be0944124855f0a1210744c78511054a0da23d0c3bd0fe61d4e59f869c877b200c17a87ff0ace24fc3f783bd0f12139434e86b110a2157c2878753114624f438a475385ea1ffc272869d0ce60f1423984b116fa117a2a1c5670a85137e401847f069e13fc41b8428880313244df43bd84b61e82184c7fb060e26241d1878885f715b42a842f590060bec1b1852b0d3e19a434e88510ede1cd41fc888d0aaa27f426287f709120c243c4826f01e20ef43f780fd02061c5417a87d908021fcc1d98b6c85eb200c1fc83c5076e0bd445c82a3095224a2200c6a50c8a122447b86a70cc218743708337069e141c14882490d4204ac2cc84010702181c17482a707b90ef61a1834507220e6c2b6430990061aa4423876f05f61cd41fc89fd0fee12242aa84c5111a14ac35286450d3e19a434e86b10ce61b841a083450ada0ef416f83af169e05f43028a7d04a20c243fd89c909ca18f421985490a96142427f8443063e297a184c3c509520c221decb730fde0d1c40183f913fa1fdc34e8673078a0d0c3ec84f50ff6079c23842fd8ada223217dc76f0a561cd41de82fd0fd61a7c33488450d5217ac3da86e1066e122417d84df06da144c1ae835f04ce2a5c22181ab1081137e3f582fd05f612243f7869d0ce621443da833705520aac15687d9119a10f40d584df0d2a1d4c3fd85490a962a4c31e4753878a0d1c23781c703ce09b43c444df8fb21fbc3398851078a1ed43708337068a0d1c26f87fb08de23940e381e701e209ac3c442fb8fde0f141a1834101b6099438a875305460aa43ec83ab00f20bea3a9c69f0cd21a741e28343068e23043fd8471038e079c553878885fb1fac34f8669108a1a7435888030f6a1b8419b835b0ea6037406a82fd06d20f543b789fd0fee12241328a13088e112c2878437064e15d431283c90ac124a649487fa877b25743fb42fd8ea60a8c39a80db0e2a14ac34e86b1078a0d0c1a0876f12ba1fdc15487d900f20bf417d84a9077a1fec47e87f292bb200c4fe88a907e615b23a9c35b0d3e2114401836b06da0f543b789fd0fee0aa434f884506b628dc1b5869d0d621d4c2b088d916111d4e35885a50f6a0cdc2a4854b0c4615ec306864d07b623f416982c8886315fc30943c581b21d4a1d1c1c70e5d0c4e2448b20861303643a981e712e10c1e06c875303ce129c4b841df810a05820d4c4050ac503664018b6f0f122d7420c8b7f0ffe093424b87b5066e0c441898341068a) (ReplayFast.packedGroup 6 0x11ec3f1460996160e522f6c97d0e8910961ea84248bb30fe42aa854f807a0dd426c82c6802300442f640158022005200ec0110039007e008801e8a87004445e40a580220292281c0111071134e21882d48973154c56c855116d20f8456287cc88770fe40ce82190e4d10e606d8922879b0ffc0954343881e29da165c56d15ad00b628b802d0a4610e201ec375007a0dda039c3e507ea1f12016c52305961e5c165852300e614843c683a90f0a0e943c7839f0f16147c3c9802d0e8e1e1c286850b06860f543b185030f22155424582a901f613144a443219092110a165c51717150456263889280e700b429085230a3e0c843c9878d0e8e129c0398abb0f2d01ce29183210f2e148c08a83210f161e3c28f8793005a1d1c25385210f1a1e1c286850b06860f543948555098a01cc3c287630a061e4424583cc80e70b5c1c7817708760b2c03982ff007a00e40b0443b93e2278a190c02d0a3e0c843ae827d0876150c415443b8a3e0c8440e81151016036c016875d04fa153c29088150a1a24c43f182db01f60e5431c80f10b12248a215c0b9017e083a1e6c0fb055225221a1c50d165e18cc32e86390b12211c06d802d030e29f44918343154204a42148a6504a22aca190c02d163e0c2612d874883e7134c2aa4115822a148c0f98363068104560f9851f0a46148401684b906120b7c190875d05b609f45528897079a10ac08a4321963e07cc016876107f21c920f9c51f0a46148401684b906ea07cc2918a99007a145c58e80c98192098434741f38a3e148c290802d09720c840f9875d04fa225c2b3882a83e70c8408e851f0a4600b429084b91532176416f81f30876182431884a70ec118261ba85670c1118c629f80a30ace1d82190c11d0a3e148c016852109722a642ec82df06421d7416d827d072a013c54243218a3e148c290802d09722a641ba803d023a176416f81f308760b1c1868321022907ce01681f3094e127c3ad41f38a3e148c290802d09722a641ba803d153a0c840f945d986121e4c3c282d7018d0c26184875d0fc609f4468430989be2a7405183090e9d153e3ae882304fa285226fc4a7094a1d3a25cc757102a2c7c3c643c5873e142c54c8375019e0a8c425430985ae07ca13ac39d106107ce1ca827508d9048e20783e314ed04661cf8b48805b148c28b802d17161e5a016c3090246147c25c802d103a159c08c88230ef213542ab41198a3e148401681190246207440a856714ea11cc28581af04ce179c42489c10889046606780db03e500b609181ef0a42148c08e802d078a137c1ba854f100e1e3c5a380db0bb2206c08c81af091a2a3c13387df0bce129417f8585124917664f3849f08a61f7c0d285d88a9f00b42908123078a137c1ba856714ea26cc44e84730a9e2da439e45d984ce1764557454f8ace142c0d7854f0fb6036c13387310bce212422284c516f5153e5478b690e6d137e09185211022159c44e853f1026129439c87dd151e223440243c589be0e941cf83a9100e1f7c547881b093e113426a8774805b048c28682a3005a153c1d2839f0752201c3ef80db078a189a2a7c52109bf20445b283b1077620143ee8a8f1026091e24f8148805b0a8c09185210a1600b44088567113a14fc4098473094a06bc22387dd12562aba016c12303de148c08e82470f1e0a0c01642478546048c28584df01b6153c31889e7048e206a318c3630a1a1f7c0318a8f0932206c313849f0b6a18d44f185df059a0bb22a7c3630ace26cc44e854f0585137e15181230a16097c26f856714ea26cc44e84730c121f6c404824d00c606bc4aa892b088d182657f855b8662155a26fc807153200f412e80208973148c28b843997161e521a2c9fd0ef50c2609185210a2e0c2418c8345103e0fcc3a0434587aa048c290851f0a1a0d1440e8811073e0ea440387df01b62cbc1e2ca8f0c72206c2f583c50ee90d161d283f30e710c664168821074a2062184c3d50a42148c28f851706120d14416881910561e5c126874307da203c21c88271402227421584b90fce018c18c80f112b512e64858275072d10e606d81af091a2a3c4bc87e7038e0d1a1a2c3f30a3e145c3a085670a7e0d143db8730868b018c39f824d0a7e11cc285889d0d8a08042ea86690aa21ecc39e4309824607bc29085230a3e145c08e881d103e20843c783090e760fe41a243c5893e099c26a8860868b204408a80530232227424f854d089e113401f8a828633143406d8631165d0c261f4873a85eb0c641f281ec848f06bc13385e7109212342234123848e093409182f5035e06940c3851f0a2e20a44068825120a1f944418499069e156c03e424782460c2417a85210a3e091c5b0880b03e6033c5988abf0fc5091e091830905ea06bc29085230a3e145c1238b8b0f21091e0d781a5093e27ac229824709aa13343b8876313c60b04190c0531505091e08b8321019e2afa0f9c8151532202a091c24d030e036c17a81a7035a06bc286834307b20f5c43585fd0bfe180430188450b6619143308a330c4e29043518123025226f451d82b103f207cc30485710ade03cc51484ed046212e41234343830e143459781a30c710c2617a81870a1a0f5418480db165e18e44238589025207dc149430985ea06bc0f785210a46147c28b83070682099455f832106120fe439c873f0d9a))) (q (ReplayFast.packedGroup 6 0x7ac5c5825b0e56096c12e825f026a01e413d820f027609de073879a841f096c09a8079075609ec01d8191031a09dc10787ab12f62b3213bc6910f1209e2107c25b04ee0a3411a820e959b11cc296869d0d622b1627285088ea71d4c2984a3d8a2228f41cc41eb807604d40f58a4c9567157c27784eb137d2706287855908c107ae4e0836307860b6c088827b04be097412d83990f361d940bb806f010a04ec0b0818d03d52ab64ed881695571d041dc87369553276c3984135826a2e2a401c8290ada0934401882515a621e2553c21909852a7614c829b0f7e10141c14135826a25c24c2c18d02b507ae1f48414826b2a1409a8111007607aa09ac135150902a605485bc826b00ec09a81eb84b614c434e86b10f4a10144c2850882f7093424b89a2826b14ac01d83a107560b6c09a825d04b60e643b2872b02f609e40f5809f082a0fa4470417b82f610541f487a313fa271209ac03b0756120c29a86a70cc20b6c09a813904be097412d83990eca1cac1ff817702ba056c1ea808508420d3c3314a938e5a1b0c39987370e6226cc39e4a9187d20572547c4910a5906a640c81a9101d29062848405103100ee542803b1499232634e88f28c97030c06f45ad880a079c2ae84bb89ba192a01dc4bb00762e2c29585ad14f2096c52087ae8b5b14c435386610d3e211434e81e70a561164134811d06c60f0c16f8079095216b446481bd041211b201dc27b03ce044412f88bd04b609743b2879b037a003c073806f0076081a25dc4bb150b096c3d349c792ba2646202899092bb0cec4e344bb92ba0edc25d8a7984b61e8a25dcb8b0a621a9c330869f108a1a7435885a507560b7c22c8269023a096c3d287990f3e25ec25d4a758d62169414c82c90f7d0e1e023804b070e1baa536c6a70cc21a7435885a5080a2364164851b084215242a582d3063e2a422d6c6b10b4a1dcc3b3876d080a12ee1ad8a2f07060416169860d0c26183c2d6810508460c141eb86230a9212ec53c410586b6060408288d9142228dc2a4862492bb2574526c25b0e5509162be824505250b9616584050d4e198435485dd0d3a1ac42d283510842108c1a5829103022364164850911860b94526495d92ba25c2528c0850d5529161ea8ae292bb2e2c12d895d0a561e8c520c7650ada2aaa50fc2fd07852776074890c938b14c434f87490d8a1e64369879f0f3a1ea44d9c2a90cd221140d789b293830384073825d04b61e6a4ddc56d0aad26ce223899d138a10d421b89dc933b0aa433488451316247217dc4cd05f525e60c0842292bb25744b8c25b0f5d25765c5825b0e92256e3ce85310d3e19a4422852b0ada154c2a883d507d213145398aad0f512526319865d125920fe1ad86b50d762114320883e925713844ea414988e605245a2492981c2039c34d492581c2039c346490d81c2039c3554081832201ac040890582c601041fd82c291ff15b4454438d89a20bea177c2cd071a0bbc02a813a8b2b0ba417882d50b2a019246ac4d9044d19be00a801f0cdd2336073806b032204f2016c5170059232e24d8534917b09ec0f3827891730b0447f48b58f720bba459c32f07f9148e2918796914f148440848878a422062418c80310591ffe15a87c48ff701bc3fbc0e714a11b860df88ca8cdf007434c45b58322029211cc645047907a60f4823904662a7c04281c3043d160639e877707d2098426886e08a1b12941d6853e826304c4459450b89ba08f21e2c0e701c21a5a1a2c581031501de03b8191028908f61268ada805b2e2c01685230f2900b619588a3005a221c1d6823d05022b4211ec32b047a148c3cb8b690e510cae28f85230f2508f62918747047a148c3c788a30a1a11cc24f84a50f221e140d7824d069e1e5c1a282a90ffe19bc33588570d1624341b4423d847a148c3a388a30a461e3c126832b0f2206bc24688ab0f0a0d3c1a282a90ffe19bc335861d0d160ba44188ada868b1e2c1a083c48657148c016888711460eb429f856b1216033413182610d1e1fdc2da87290f6e0d1211ec5230e8e142c0e3823d08e6127c25287910f0a06bc12681fd0f2e175433487ff088a0d044a9423d805a221c45183ad0a7e071c29187470ad609341958785047a1e440d786d50baa19a43ff87630f161fec394423d8a46071c195802d110e228c1d6853f0ad60334131826103d21a3c11c823d0fee16d439487b70516053c4dd432b8e8e0934016888711460eb429f856b0a160b5c5188791035e123436a85d50cd2111c22282a3098a155417f82f900ee0caa451c5230a421e32443c5230e1100ee2a1813a805f01bc01781410a8600ec103486985b6249a430c39510971514420c4a709620b6a3ffc50b0ffd20e60e38831859a2c12401c8a90ef51ffe24989d88ff70e7c2ec47f7807a0b042a6844c8fe70fec2aa464b88e2192c23447ef895222aa3f5c0e516251f6600b800f0d091ede1f483fb13e51ed61f483fb0f890fd61fa87148f67125424487e08f430d8c0ce81ec8f13078c052476f898a27e2104c25f04111cd600a801d003e1a3238ac01d002a007c01046e1803a005433f46c5893612443f046ad803a007c00a8684868b27f43b14307860e0d12351c04f00a60e52348c04f00a209e232ac80707e61cda31bc55309a20fa43594631837e114a23cc6310e9e11e43ae46318926) (q (ReplayFast.packedGroup 6 0x16b440a42778f2a1e343a98792841f00bc29e820f101a09dc405420f841e120c41484870fc9083e017853d07860dfc146820f105a23cc114882a851b2a5429888f110520a343f24a958d3e08a437b87cb0ff21f8c4d98822841f00bc08e8a950a6220a410787e4955b070c1624a958d3a1a9c11488510cc21bdc3fc87e30ef209bc13689fd039e072c1ea864386a229942cc857d124e16a400081068a7b1e4c107878483fb00bc0fe8643075a0f0459a853b0a7a2044403835b0fbe1e3c3ac8465103a004c40d849305522084336c5510aa613141ea866d15951196167848709ca1192549c2ab0a362a46193844a908714242af84090a1e1524137844702020ab44214a7191c20fec1f48a70950b053c5484a7185f61c52536c0af0b7907f60178643075a0f0459a853b0a7a07f2522c2cf106a29c44c841fd83fa1d543ab8761167a004c3ad874f168a0c820fec1fd0ee2203c31bc55109b218da0fec1fd0026068423c8a450fce03342a98ad90aa20fa43b5826109a2007400a8662948b29143e987c709260c82522c4050a16124c19086ff100220fe24989b30bde1ad41368a6d0a110c86154835b080a154c2a883d5098a20fc1b488d90c6a143c190450b904e03342a98ad90b02154223cc7970aa615443db84d10ec506863c687ed0dd61efc3ee8813092626cc2f7868904da071c285846a802708fc236801303421e0a103ca930f1907f654284051526291410387e30fc220d454a81d308f206bc2f885d30bc2196433381fd0d6e2de41488422840f101453f86f70f961fe4415882308f226cc32d8206948b10145228a7f0fce22a43b54a45948a20aa549c79313b61e12542c8150f1a1fb437587bf0fba206441a84870bde26cc40988a90ee51736154866908962674223832707ae143c21a843716b218942af822f0b9a0772541c26d04de04045404a6d89ba24160e3846a8b230dfc479869d0b4a1ac453a899111b20cec16985490a9629b430683d90c4506c60428904804b12441498ae1040206040c481cf0afa16440338025036107de15482e905da107c20d829303ee2672459c08502c6056c02083cf1165249e34f884514b21a74428857306be09bc061836a917b1ddc154876a913f21f40bd4875880a1d1c3aa875f11e61a7442885a50d621fde13689910d2311742844643805e0a122d6c5ad0756227c3c685350ead16b63c2874f0fca14d611488f28a3323841fd83e905f6286a146c487051a14d440688250f2a0aa42198447152a199a146c69f045219a43ca878b0f2209ee15488c084ef14c4114ca950d39083e272823d0d0e1a2c428887d106a14643ca420990ea00fc1bc41eb845202920d4c58f00cd042e15d81c30fed00be5c6802e820b11cc108402f805e2a1201dc56d148900be085882d0216041413d803b03520a3413b8819005e03c410788c8805f079c13d88bd04ba00bc12f869a8353042c3a1810b0412041413d803b051a06a42d680f104b607aa2d6c0e904f605040378a8306f106a640c8405105623cc34e85a515261f9c03c85ad01e206a22d6c27b04ba24a40a04209820a00ec1048742841f10142d286b1070a14442d6410b80760414085827b051a09dc5c581e704f623cc34e85a50d62083c20285ad0a220e1407888bd04ba096c017825f0f3509de0f3827b0222249c12f88bd04ba00bc150420984f60824070869082172934082864300f209ec01d810b0d220bf45c5827b00f2042c479869d0b4a083c202825b0f4628bc078825d04ee0502321c03b05b6249c3218829155a1f92321c8f30d3a096c3d284050f561e7416786428d2309ec104892704ba039c150428d81360274348825b0519042e08580e102812a4e47982cf0c861a72530cb670ef1291645484fb8aa62b642a883e9099a26aa212c4c509f610942aa4a43838e1b5250fcaa90e7d04165c6810492f7101439e873106b60aa4549824d069e217430b865b0d122c0c1788885084e28341eb8ac103022982082c105150925b634b895b84c22c72082c105171512163a1826112510e1e26e850885cb098434242e186b60b8428d4105861225b412d872b0f5e096c4ad8485023a0bf413487a30d3a16941c38a9d0d4e198434f88450d621e7c4bd87a50ac626441ad82e505be0412172cac90f3e0b943ce495b84b61ebc01d88df04b61e8c12d872b0076121449387ab05ae256a4c2c731093623fc549496f82962612242c485150921a617e8724841304444348395028201c41044965833a1cda401c2611249121622c84850ebe200c41644858ea6121243fc42701620a4a242c485041d16d62018a42890b00ec2da84848f1321fc2844485807604445c58531090a1a722aec63d0eb5121612d8749090a15722dac2cd124d157627286730d62117c28789650ab9081e522855280772e3401d41e384f61e6c3b2800f00de16d412981bd03c6081a01dc03b150909e6073878880eb01d413c46438d62190a3c4c0e10041190e2d28643070516d603780e700ea04ec13cc18d014900ee01d897083d725ec298869d0b4a1ac42b08511070a1e9201dc03b03d60edc53c41eb949a00ec0f58a1e80eb01d40c8813a83d70e8453c4135831a16d201dc971171607ac09a803b075603c413c8815080a28bc4b7853084f3146413c8405041d09e634e85a5145e083e12d87a4826b) (ReplayFast.packedGroup 6 0x40c09f8a8302fa092c149417b880a21442d286b104da26442328508804b083c13b802f050a0524298869d0b4a05ec01287af103212142028a2f1636216a0bdc5310d3a21441e48a7510fa1fa40bd8804804b09dc107811d045200ec36280250a621a7442883c90d5217ac53a86b110fa1a7c12788130fea05ea114c2df0696120c29a8814841f083c3b0820f105a083c13b802f02920a14298869d10a223b43d780f1090a0c9c09f420f84ee00bc142814904521d543af88f30d3a1a7c428874911da098c0788519041e1d3c130867d01ce1602114c229090d0a360e9847b106a10cc2f785f30be219a430d86b713f6111c2318461158a12dc15588a4845309dc01d802f050a0524298869d0d5208a4428828d0cda09bc07888c48cdb17ac3d58b4d11da098c13080cf01e21a142c0c07102810a3613b803b0a620a342c041df81ce077a2c0c69d10a20f2435485eb023a1eec3d1880911da09b413189410396030c06f826100461aaa146c28d04ed11960e38910804b14c434e885107921aa42ee88470d3e1f5c01287e0821701c40854277805e1ca401787470f2a0524142877f04c209dc131868f00e2039c0a2832782fa216a13bc7470f2a09dc3c5414982920c9c39d43f587ca0fd2193c327076e0e841b1814908c914de12688890255119655587250d861ccc39687390e62227c4654327864e052439d432782921c940a4802f064e2cd41e083ad0a561ca455587390e62101453f873f0642119223cc18116e11196398873d092625ec39c432782921d0c0a483268793011c024826a864f1d04193837f07860b7c2418736864f14c434f8739075607f64c28726829305240fe8820829305241dc802f03fa15a43b08797064e0e841dc81130c8623cc34e887d14ea20040bd4327874220620fec14907720bf20a4c02f029207f441083c1075a204459a880706b61f7c3c7875908ca20741908b3910360aa43d382610cda14dc11f41fd829220840a4881f005e1e3c3ac88070a621aa42ee85eb108e1a7442887c30fe209bc0d083ab1022040c538870f103606bc4a080dd1506092c2b2820083431bbc40f88070a621aa43e187f10fbe126c34f8669108a17ac3d3877504c2098c010802311fe206c0d782a91332250422380d50a1e264c4c583270792298a0a4c1fd166a0f041d681a1167a1d3c3aa87570ec2091c3ad82a902920d3c202835b16060f542aa84c514f6137423385370aa506860fe802f166a0f041d6847903422064407835b080a190c3e988010fce29144158321104e124c4d985ef0baa1ad4136883311b2093442e8955039e01844614321893e004a0d0c479166a0f041d681a10dce1eec3f488050fb6101453f880b048e2ce4404824d134606bc2eb85f1040220cc030805b150506860d0835b0b02190c19087b10fae1f840d78b39049a268c48385d70bca21b44aa86d51282264401481cb01aa10c2190c64306b6101459c863f0a160c82321c0470142242231fc33f049a16ea285c299052e0d3c4574321880a29fc31f8321080a29fc31f850b0a6e09344d185bb0be21374482826c8c7f0d6c202882316c226cc154824d069e268c35a8b030bca19ac5bc4321907e14dc1904581848e0b8c36e87b10fae1f8c41a85f1049a12044d142e386b6101453f86f70f961fe43bc89fd07aa1264126834f134618fc58185d70c660b8c341836a83431f743df86eb0fda1264126834f0472205412381a1102614dc4d985510d12250a11cc83509ca08e42f94479875a1e3459a83c1080a1e143c387810d9e276c24c824d0f26268c2dd82470bae13743c884790daa14dc48241fd83fa16043b045cd918217322c0c02f03fa190c3af88f30b021d22321c75f0eaa0b7c1d5875710ea16422c0c69f0eaa1d3c28c820f8eb61d14130875f091e098c33e808511c20f541fd83e9133a286c0d2890e83fb083c0fe83ab0b021b9c3dd87e9100a20342d6c89f11e516061d5834b0a7b20b4243c4870ef510c621882d2890f23841c687b486970b7c22c802f023a23cc2c886a90d3e1e343f686eb1032211c2ee877311fe009440941fd805e04740fe878b0dce1eec40685310d3a1aa43d188510bd60984137826d101e072c01d88091282030c06f802305df098c35541fd878607f4416837f05dd0bb61a88a650f720bb417481f506960a4c461841f0ac10bbe01787950fca1bec3e787fd023a0bbc41288f109260aa44d985ef0cb609bc13681cb090e17a42f3885710922484223836501aa037421a89d6890f1bec3e7894101aa03742bc88e10b560f54532810685df23fc3bd41fd83fa1b1424d803b0fcd00960d7824d0049093e33481af055225044ce844701aa03741ec83d70a1e0a741278a62847b1a9c330864283fb00bc1078277078607f424388f30d4a1914353861d0d3a21443f3826d0f5e071c242823c851f05c4147423d90b60d3c11e817d05de261a243c02f04ee0a3647986a70cc21aa42ee85eb108e1a74428869f023a0a3436e87b10fae09bc136803b0fc206bc4a088e1004a035406e83d504962994540428d807623cc34f8669108a27142b6855115b2154c262858107aa29ca13bc8f30d3e1b3c3c087870f0a126c4d987970ec623fc3c8420f805e083c16f83ab051a09dc4068753101509de13b8483105220d42f886b711f9120e3a98590851b))))) (q (q (q (ReplayFast.packedGroup 6 0x17bc2f986690b0a191450986d50402141c0e7806115f900de0e8801b004a1fa43dd86e7029200bc12682e110160a344028037101212341308263121a1aac011804300e207142f889a2838b0474476826d01e204040e5813d01be05f45024043900a09343f487bb0dce1f6c4d185370be206040e24037808600dc13082ee851b0b84405824d0f761b9c08e8263002620243b88261121a1aac011846302fa2b7414985fb0bfa214441d826d1282072c3254013893e28c400982bb0ee107de2f886b70be6186c0e984811382272200dc01b03a200940fb80cc83eb07d417641f7880a101c201833d029209340fb86eb0f7e1dcc1308263124a1a340118519102606bc24684b70fba01c4171824d096e12340d7811d11da09b407881cf027a11ec0be8671052628842fe85a71076041c06a894083ef01241ff8025029200bc131828d065a0c9c126840708060cf459c81f70fc21b743d881af064107de024824d080a101c20183ff069e2bb42f785f310a217c42ef85fb0d6e283c14984e909c206243dc82e903ee0a9452b432d809209342038403067a2cec41186f70f962d84190ca8b05c717bc2f988510be219a42c285fb0d6e283c510895509d215942cc428d849a0ffc096849f14620c8457685f310a217ec149841f05760a343b542bb84c21464150428d8932273a096c77904c214643424049849a20d427284810be22e2200dc025019a006c0e84037893e227407382bb00e211345a584530a9a0cb405e803680870b64190401b804a0524017804300360124098814d04c604b20fec26d132220e4284414d86760cfc3f6899110de1422098c6430dd504b608e812d026209340a681fd035e12340148297053a29d458c41fd84c21f1c33f802308ca19643328851108e20cc14981c583122a0a0a6c11d025a04c412682610f7e204c34681af091a120c23241318fba1f843eb86dd0f6206bc014412d849a18fc11c84990a6e0d3c2dd835b0c86142c4d1818103122214270885d0be218cc541889301ba2842024c5ed0ece1b2c3b687770ee600a61ad824d091a120c4d185d70bca17c436a8955128220cc0e781cb00522b044cb401b805e05240128043023a006c13089fd0a320f5402482630cc60b8425582a1047e1a12024c2df05b2091c17186eb090d006e3b3876d0ee609341708779113a11840bd876b0bf60a4c0be818103120124096801b01c205340e2815d0a9a27aa096c2610ced012601180e700e22a0c09e80f10141010e08e826300860a3408e837f04720934170812d0262011c02280490de6123444c412d84c2098c3fc87d7025a17e2098c2e1023a0dfc11c826104c607f429e81310046119432c866510a2244c23d413185421a144e684a502622312232c46507aa15540ef84d909a2053c00a446580e202140738423084205f41a48163028a0fec1f48465002914f613082630cfe208c096c0e7139a2314096846283fb093413082630fc2198c59c87b1035e039c2418a3908c605f421185b5052617f441d866903f9118e042816302b60fec1f48177002a134410c84c309ba14244388aec84730b7c59c824d04720d1e02380450092226211cc2390a6e06240c082df16720d3c44287b9049a16ec270863f090e11e41ea83d907ae27542aa8a57052e0a743b7428d86fe17b43bb84630ed60a343bc88c501e2093413783470a7317cc0e385850da9118e3b686cb0ece124c15489b30bfa17bc30b865b0d6a20d4476826d0ac2073c2a482ed13aa11e429b404386fe118c13089fd07aa146402184870cc628c434282e185c220d2243c63f090d14664fe83e907f602140e1890f0029121e12684990a6e0d3c57185bb0302062444286590cb613842ce8851108a16ac476888b01aa041a231c4610ed628c44bf877905c209b2230c24d0eda1b2c3b38239093214dc2dd834f0ef206040c484e909c2127c2d089cf13aa197c57141d1804a00bc3c587290292118c0178797080a0ffc20380cd0f1a25d43c387810d9e09343b1846104c21e443478023096e1e140e8867b090d07463c2824d0f0e1b3c08e85dd08f61b540e381d1068e1e4a25bc48d13660aa41a786170d120bc428282e900c213a427287b888f7093442385dd05262dd44aa4463829200bc231847b0f21121e1c782cd05ae18f43c9447b8f2e1b443c387810d9e06bc3b180cd049a1234241847b07aa155426c84d113e6053c0ef86c088f7098423d848584c61a3a241c6590cca196c35888470cd2158428482930a9613a40c48a210302166223dc08501ce108c2108ae302fa0d243c2816300e21edc0a2846589a2243c2a8803f0a720c0a231c02f0f2e1d8c066846189aa098413185550d1e1edc0e18085121d0d9e1668af883fb06bc4a080d501ba0d9c5318446804b00940fe874284ef10141a541fd804a09dc39281490e6e1d04479869d10a21a7c41a88ed0e7e03c40fe82df118a120c39c434b8792142419f834a872f15242ac8b2c8697158428485110a92152c13688e1045e0f54210842306d20c7c23c8628864f0b5c1c742e18be21adc562424f90a22c041cb420f92d623b20fac41d08360a4c12581f51169009613b802f041e00943a8874b0d8e1d543af875711e6101443a85910d3a1a9c4c988510b4a1ac4330854904da0b84284822f13aa11e40954025804a14f2114c8ed01e2) (q (ReplayFast.packedGroup 6 0x207424f8a3113d611340e181cd0589038e000882100021fc43e1802f0f1e1d6440f88070a6a20740a4828501c6206c38781af0a5e233c34e86a9019e0374428884711da08a40788811118a0682071c00114e21cea06fc40515c5000600080e30ec10006071874301be000407181490f5e1df413080e906c61f4c37f88010e0220641bb837903da0a8c10c8263053e22e459b8085007e209c3f3821f044a06bc2498243098a083a06fc00101d2037c54c83e707ee0524071802f0f2e1df406680e906f20a8c351826304c20a7c45c8b37010a005401f8219044a087c2628a091672105457685ef0cd22b2c41340e381c600040a488df0e49038e07580df0002052406688df0e4e1ce4202824d04c20b841bb803d01c61a02170c261033a10ec26884c304c6137434085bb15ca1cc215dc9ab13e21dda107c44b0cd6268a075c1490002037c46f872b11be1c9c130820f01c603ac340420f84c22a641bc819d04c61a0401c803f121d07f620288d713261a7435385490a962144358866104da20cc2848427045e26b20e2c6a10fcd037e06f81c50ec220b43e986ff100216b440c41c5800221a400081c503a30bf43a041c581be071436187330e5a23cc44f8738838b0bf400040df805e00040a481c50ec20dfc3cb81d106c6047441687d30dfe209c24881af0a5e233c34e87af10a2098c13088ed0e5e1a6c06181cb0046037a0e8c1d103fa03a43a141fd86ee0de41ea82a3056e20b43e986ff10021f9c24d88cb0d3a1aa435388510d62211c30e866111da1cbc0e782ec83a314d441641c5805e00040a488df0e520a143a088f30e561a7442888e10d4623b40ce826104c603c4574831680e317bc5764049838a0b82012c0a104dd004e42885a50d6207f2000c0130ec2004c392802f004a052402483ff080a1d5c4ba87470eaa0474107841f00e21d3c193841d0eba00042f785f30be2211430d86b713921d142878511019a0da4130867d0a321d6c59d82ab072d000620e8189080a101c363875111da1cbc0ec81d708f215f40e886130b52171c31786390ce617ac00040718eaa01c42f985df0e8a0e3c16682bb0916266a15dc75b05760332107c74707fe10143ab8975080e0c843a783270d8e1d443ae820f0be6214430d85fb052629f43a2874904a209842be867d0c1e1464168855c841f083c3ab43218eaa0ffc2028757080e100c363874b0ea201c42fa88510be219842fd86b7125a0a4c53e83d904a20b8e4d488c30abd01c61078746809300940098725005e1d1c3aa804900e206040c486c70e960b8c19085f50be2198435b8a3905dd0c863ae84df0e9e1b1c3a587510e5e08e40e387570642196451c82ef0d7619044c882cd08d90c862d286b11322220416942ef8a1215842a589a885c71b1c3a58751069e093c35d866114722b8c3a283d507ae0b8c08ac9a90916221408a8a7a85c727f43ad424f8a121584274851110ba230a038c013029200940248755005e01c211cc74d11d901c63ae874700e2137c11c83d907ae093c2fa88510be219842fd86b7051b285c149424f8e9e1d74363874b11da03c44d087570206093c2fd86030d621984284842706a626a2127c29314fa0e2412889c684731d1c44d84230a1e144432c86650cb613dc06688510d62211c42286690e5e1424149836b038e13743a284f304ca11ac131844505761d6a038c7470d8e1d2c09586590cca196c27b88510d62211c33488ed0a12158414980f10a1e14442a587450e92090c128885d04c2098c4d4867d02ca003c28c8085119a02943ad821516a101260098755005e1d1c363874b0ea2052408e84e50a121af435a86bb0d72211c2f585f70cd21904330861b11da1cbc07881d903ae01240c0818908f215f430985a90b8e07d411c8071000108e64c88a3908b607de46185a28003041c168800101aa18f40da826683eb0d6c1af810683a31b1c3a8857d0b5205ec0ba810701ba25ca0bdc0d5137101c622c82df05b60e5459e40498e8a11641498749084a0984131867d01ce1464042875b167610cc45d893b08861d3c0d282a300e20102021c8510d2a1cbc0ec88c2806f226c21185110a2900a612684e5140e0a4a009c02502920744009873700521d0c1ff84050e7225d439686c30e4e012439f824d006e1cf40218731094a093c2e98a43115500de26a89eb038606ec3404029802607440128149005e1cdc39687330d861d0c39382e10e7e00dc39c817b0e7a1b34014417b86b6127c26a89fd02f611341ea862f132900de39b87270e860b8439f824d023a0dfc00d873d04721cc425288c501e209bc29c88aa8037127c26a89fd1462113c226832f1559004e009880f002607440128037003507160fb8834806f101440c8405080e0cf40a4803680871014203833d0552124c4d985fd0bde185c32d86b511da09b40e781f4806f0934024856b0fa61bfc415889d104e143425b87e68037004c0e88025029215ac170801b1056227441381af0fa61bfc40080291031006e170837f003620ac286824d16720d1c59c824d006e17f43008645147e1f4c41389b30fcd00de12682930fa6200441387e7030212da00dc2e1113a20aa009c025019a006c01281d1029200bc01b83ff0806101c202880504c61fa43dd86e70092202c009880900860c9c3ed4043891a06bc126834f15da) (ReplayFast.packedGroup 6 0x5ec1e586390bd62c74133813904c2069434b806f01ce06c40be8429034603fe11584f881032994078837f0df61f3c3fe8081012a075c1a88829118a1f9204ac081020e075447c404383420034000811d11e61a743548851108e23b4078804314ea04143d287730e720984131823d012a249434680ff00de06f404283d5027a243c0b0817d029e0a4c00a8243126d0416479869d0d620c9c42883c9080a07f408288330312093a021c37f03420474021823d012a0b2c07fc8f30d3a1ac419388510e5e23b41e486a70cc21a7c42286a9108e29640bd8a65020e02042d581d50b3a03860c48293016210a204ac8f30d5217ac06e832d04cd010e1bf81a111e61a7442888ed01e21ac4193872f07921a9c330869f108a1aa42f588470ce6003400081ef023a025416f80e10eee1d9c462877908ee10cc0eb820f010203541af80ff146e010c34a8189072e21fa107c0dd152d03861bf869d10a21cbc0e386b1064e23b41e486a70cc21a7c422890b0ece1c9c3bc84fb03ae23842a683d502f6020425780dd12350256479869d0d620c9c428872f11da1a7c42280950eee22f43b3876b091e09dc07081b305c10416479869d0d62169442884050fee1642006c1a10002083c00686e70f762034479869d10a21e8c476872f01e2071c39b826104c62434355806f037a021428c8041121e0bb41d58105056a07f4359817d15090bb60de806f010a01040078321036109de06a8a68810315fc2bc85730b56041c047808b14ca269c2a489d4801b083c000800d078602043a0820d963a04e603c826104c61a5c0de8085121e1ed40ef814f01ce1ffc0204081800200341e182df034204c4107811d11e61a7435488510d6229d42f5872f064e071c040820d04ce0cb409c81058e721e944018104841b23cc34e88510e5e071c358832714ea0b7c09880cf01ba041409cc1fd0b2220cc0c48524820b01e439c87a504c2098c34681bd010a010448782f7056a083439a81391509020647986a70cc21a7c422869d0d62214413b823c801b0684107800107560034176874111fe041417d80810e5d04163a0826f010317c435b85ef0cd2211441281b303561f9415481a50dfa1bec3e787fd04ca2c74508891d06da098413183d507b214441af869703be157c2ba806f01ce02040a58625036202941e8813904a60412176c3ab001a1bf40d0820f00020bb419780f105f61cbc2f7883b04ce033c58e874104c2098c34b806f037a02140d8832100810bee07881c70dfa1d0458e826104c61a5c03781bd01ce0bea197c6fd04de1d042f7883b04ce033c58e826104c61a5c03781bd010a06c4020812f064304e403a82c304a624da176c56d106100361d5837f0342083c000811d11e61a7442888ed0e5e03c40e3823d05da0cb400687310f3a0c84130826301ce198a006c1a511e61a74428872f11da1a7c42281ef023a0cbc00680c101aa0d7c1b682a305521cf43d482610ff619fa197c26514650cb601181b30f520984131867e801b0664479869d0d620c9c42883c905c2003424785c903690bb6479869d0d620c9c428872f038e23b407886a90bd60eac1bf8267019e037406a82ed06410c9e19f833d0a110c86398879d04c2098c599866300de06f417dc1b1027223ac03a42ed823a1ecc479869f0cd20b8414b829d088e1f1a170c8f30d3a21441e486a70cc21874354884705c2101c0c0812a85c3041c2d385ab0b5215cc30881d503ae0b542be8565116108f6479869d10a21cbc47684d5047a066434e885107921a9c330869f108a09944dd83d502f629941b881070056249c2d3423d8d3a214439788ed07921a9c330869f108a1aa42f588470d62099c06e80d513760f5452d8a5914ca0d2c08384030b4e16ac5aa81d50b3a0624149822989f210a2107c7710342000408e877b11e61a74428872f04520eac3b5877b11e61a74428872f04521db43b388ed0d621a7c0f780950eee22f407081ab0366083a04ac0950e4d08a63bd88f30d3a1ac42d283c30ee60b7c20289910d221642107c77b091e0dfc35386610c3a1db436581ef041e15b42a9834f07aa0d442ca420f8d3e19a40ec88bb106e08f2070c48f0cd2173204ac8e107d20fec17d89aa80ef064403b80e101290736140810d10c106ee0f0846c82370a0450a806f01ce02140b78145028201040c8811b014a24c412988d50585068601786d100021ca43b1877f04c2098c34781bd01ce021448787b702c6258c0c680e301490526097813900ea038e1298b288003000441080e300020524075c8df0e75038e0008821000203ac40880e3100e1d64017878f0dde1f0c3f881490eea068440d81af009220745a3848d0f4e1cec13082630042008c0dd817d05262b742fd85fd0bfe040c42886b10cd2175c3978a8312aa071c0e5806110861f7c26e89c283770214130827902b6058c065814f07f604f438a8031121d06860008759005e1e3c3ba80e309aa012440e89eb0376070c01082630f4d03ae0008807005e0524075881b06fe1d643c781af0eea012440e8b47091a1e9c39d826104c609e40108085034205f4231815b02c60ffc0a783fb071e1c545358aed0512134415485ef0be2130c33486b709ba111c287855e83430a4c56e85fb0bfa03c45ab8669118a143c4ec87de81d7038c000802f0eb21e3c3ba84d50092))) (q (ReplayFast.packedGroup 6 0x1a9c0d681a70b1221143308439165e043444840978956113a030c4a7037500be0308a80801b211c2fb829304da06040c48a80800300344108001001a00bc1dc80ea80eb139433986b10d2500be006800100270bf439d4001801a1e9c00680130e760034000877500f2098c1308279004206f4042890f00820ad438a814f07d20582009c00d00021cec3ba87a704c6098413c802100de06f428c808500820b0c19887f2801b003403a8001012e0a0406c802f05020ee43a187af002620640788024805f025c017879681b315ac44b4075812e0034017856900ea003401780970ad2037c00087970ad20d8c3a1877d0f5e044c074826104c61a6c037808511e61a7442888ed01e204f41c9817701b20bd40b040df874201d63cb811300ea206206cc1730829025e0068001005e037c1dc828101b2212c08780970772237c50f8738812f0a041dc80790962251c18082b3012d043e4258931154a0e5450a8179082a0c341f28a8681bf003417e872711c20e340ce4075880a04c4298869d10fa21442d286b114ea1cbc19381fd10660b24284818905221174117895d092a268a009c261125202fc0a0400d801a004c017800100ea037c1408a150e861df43d7870104c60984494869b00de02140de88b302de01040c880a50586094c198891481bf15ac2a340998cd618cc224836880eb1d0c3cb83c1075a0a0438088190fce00943be80cd01e209844948099017e04ec03a825313b60844253882a817f01bc03b409984c206f403bc2630d35004e0068001005e004c41687970efa23cc35488470d3a21443a187af11da1c0454f80f100de039c04281bd119a04e445940138e861df43d78a9f001e01bc0738085037a05243a1877d0f5e2a7c0de88b2801b004c000800d0502068404c8ad110161cdc05f880505ba00944ed80f10fb601e4258894700ee0c0205fc0130e6e0004006802f0ee2043c3d14099875a201401280f10e6e0f043ed83ad100a2cd44ed880b048e1dc406683c104c2098c09986aa812f0d6404b80bf122e10aa03bc32906b206440a140378e6224c439c4013834200040068013000200341408ad1034200dc04c80770199026616e82810e721cfc0128aa901e201e4258894702860c0405e832906b101de000800d05022b4416e81a1005e026403c84b1128e0c04194807706b102661408a1505b204542f785f5108a198404c8405004a04bc078826104c6046c09f40998ee602641308263009e037c34641158502285416c88ed0e5e03c40e38099025e09841318115027f198c59980de822b101414081150c5e196408dc11b019e039c48f867e823704fc0be812a822b10142d286b11322142416784dd13121f6406f868481330a041308263124a1a340378140806f00340668001001a0a042a28841094e11cc50a8931034200bc01b86c30e661cb4398873d0e7e0d3c272843301321314264855507aa0e54078826f0be617d42f8861b0cc21adc2738351131d00de14085451082129c50a8931072a03c4137810f0ed61b2c01b410f850215144208395021e013c0e6826101be0c544f740df837a046a01bc5f10d6e0c9c2f7884510a222f43bb877904ee272428881a28027033459a83c1050200dc202802501e2037c3988aa90e7e0d3c253824700261cf430a862f0cb20aa4245891f084e0bc406789e081bf009408180f1075a10140a6835b02622cd41e0812f04c2098c0ea8659041a04cc14a86630cfe0d3c42e80df02560f5c0c48114841b12b426a81bf0a3209fc22b41d584c200940788405166a0f0442885a50d621cbc4c88509038e137422e8989025a1a14099c0e705d904be0128101080a05341ad81310ed604cc3bb88bd034621441d1812e83471d9c2f0862f0cce083c1b483d507b20f5c2aa8a63098a122c2214133848e2982097c4050b4a1ac44c88509059e13744c48778806f0eb41e087390ee609841318037124a1a340978133037a14640d8403784c2098c492868d0a320bb2006c0010342003401b880d0a621a743548851108e1e8c47680f10e6e098c3b882610d562434007806f037a0214466813d027305f40c68293014a090c59440ff899a113a060c19903b9010e14980ff085100de0d0800d0002010c3a08037102e10141ad8025020603c43bd88ff104a0304317865903460dac1b48423019e0aa40be87e500f204f2060c00111fe20941ad84050df61f3c0d088510d621cbc2b085090a92152c1178b1d135a04e406087e507aa0aa45814037808606843a0800d00021dec47f803703470f5458e80c191fe04e413082630d2e01bc0de80e7010a010447d82c28163037415688d3041d00de412877b06fe1d0406280370bf61854317865902f60434058820d018102c647680b10e5d04362038978818317c435b88250ef61d0437d87cf0fca0aa448e8369019e14441ae85610abe0ffc1c9810d010205f44b6806f037a06c2040c293085208b427c4037904a03143bd837f0e822144476872f0102199432d865d108e211430c817b0162101c0c08037163a0aa409c87e481631bec3e787fd023a041c2d385ab0b5215cc30881d503ae15f416a81890aca2c74149813901621f9415482ea8103214439788ed0d622094062811d01820202062c0dd055a083c4328370818321444768a650e5e1ac43bd87410df61f3c06080d5018a) (q (ReplayFast.packedGroup 6 0x4ac21380b7017a1c4427e84b115ea0844151853b060505364618893135210d42cf414784920944121817d0d7e1c34389898f0e3e129c1718165080e065c50b80b70cb20844105885104fa071c3978708825f0f1c0be86bf0e1a1c4c14985fb0bfa18042d286b1108a1914546836d05460aa421f871111ee283428385010c460d244d484e50c1a059438f82d3032e264405b87d50e31019e0338a7d0526094409786b50d762114330817b021a15da097c3c7151a0dac319865d0299019e2fd85fd0d622114546836a80870fec47d400d8086000438187070076033408d871d001a05f404c83d501be1c142468066813309842aa84d909a219bc0a7815f010a0262033c2910312060435f870d1406196c34486b500ce04bc17789a9156d0036006803a8087000401d80cd0086003208dc2610a320266131869880870a440c4818102fa1c0c38382610d7e1c3438980cf01ba03540a18a8507aa0fec06f866f04c61c1425a86990a32021438e815b091a051c04c86590cbe120c1e58645083e27dc0214099891a1afc386871300ce010c2a58403025e0d742cd86ba8087224c31480430afe1af40e485dd0da9019e08d834d0992141c04c868a8087123417789a90c4618a42028a0f0b1e15fc25b85d700ce293a006c001019a1afc3868713171a1c2400682670bc217a42f288510d62215c33085ff04da284453e829304a2285c021840702e30f64171400d8e0e1c0c35f870d0e26033c0a183d501be003438241438aaa1364268866f029e2a140b08083043a065c0b8828a801b035406e824d028600341a986650851053608682288287093414985fb0bfa17fc30186b1108a175c330812f021a10a4496834d1352157c288854906d2188c312858f0c16019c4aa82b0807700ec407803b00021c8c3d780db10421f4c400882d030e14c434e86a910a2211c2c4892302520534013816f04da2d0c2b2814282e7009c06d81af00ba018c0d38a28815b009c06d8b2f06e210a444882e7015a069c42f416f84b61e5a040c0db1422061c597810d0a2202020a6c0db107905262b281288283152442886b104da157c27581dc82671524276855f0d7a211c2fb89610525034e2f085e90bca214435885b70bfe09b4094829304561594171403b859600ea062c5af0b661ac42ff865d0519030e0d980db030e04a406185fb0d622a3406240c3830e036c0948923036606ac1498a7d01861aec330812b10be01a40798a1c818706cc5468a17018a196201dc03b00021c84406881f030e2c7437d87cf0e821dec09988250186034c31786390c66214435888470cba04bc12d879500861cba069c1b303560004390881f01b61bec3e787fd1422034c1b885750556189425a87b511c1030e01d87410ef604cc41280010e42207c40680db0b0e030a040c0810abd030e06d81870df61f3c597897306e224741338511102e0aac3f285e10bd21ac42db8661124604a4214842301e202b41ff88e5156620a201dc03b100e0b2c06141158a221524515410582522bcc14940c380021c6c29887a70d3e211434e885101b61bbc3e180d30bc62cbc4b983710a220d74015825b0f1e1cbc47680f913260664328403b800214c434f8845027e1aa42c486a70cc217ac423869d10a2030c01d87030e6e1ccc3938187129610e406d85b502820f541ec81150e7a04143978267052615941078143833208ac45f41418a621aa42c48737087203c406d818712961ccc35386610d3e211434e86b1021a178c5978429084625cc1b880270a2202b417383ff0e721cc442f88e509de1cfa01dc2cb007504c609783dd0c9a15ec2a485610abe101c276859c822b13544dd4113804e04260cc88be820b14c435485eb01b6099c0d5820f0d4e19840c38a3b0b1210e44a5869f108a211c34e86b10aca03142888a251121031607d862700d210f42c78695012b1524311403b800214c434f8845027e1aa42c481310d4e1984423869d0d622144086812f02121cbc47680e10086061c38b817b020a00ec04a4043821a010a04aca5b0e3a031404a4109800214c43538661021a030c34f88450d521624089870b0f462b240c3894b0872036c06985e3126a10a401380ad06e2042417385ab0b2601a2089c0010a621a9c330810d0d3e2114354858904b61c243c58187129610e42f18b2f0076009c44881ab0f2103ae1fd83e90d66085c268822281bf09841fd83e904c619bc34c84d1043225da061c0010a621a7c422813f0d52162409886a70cc2211c06187030e6e1ccc0c3894b00ba0b2c0c3810d01a6037a061c0010a6203ac165869f108a04fc354858902621a9c33085eb108e1a744288a5b021a030c38587a3030e034c07080df8bc62c8c12240c3821a296c09f813101be1cbc47680e1039e15f408988ff022a25040618a8101ae037438b4115827e1c745b1880901a62c8c1334113827e1c1c3b880d31646178a06fc0df022604543848b770f1503ae13482cb01d504fe14d82970f76189c3864139864a2a42075c0eb171504ce58e82610a32098c34b40eb800214c412d86a70cc2043434f88450d52162438580eb0f4504c602386e708721afa097c54b0806158208dc2ab063e1c5c0c38428822b1c7407588088227098428c82630d321aac075c5e308722cbc0d681a71121037e38387710ef623cc2f186a90d3e) (ReplayFast.packedGroup 6 0x198403487db04720ea440584e50c3d01a60c382df069e24b410683d510121554245894280371e2c38b81870eaa0a0c126886b15722b742ff880b01fa175c402801b139a202443387da80cf180c33085fb0d620c14098842280bf143c2a58447088a13244c140098ee2001600080050e3600ec3ba80cd001217f42f786b50e76010c378825b0f1e23b407a80f900d205f40c1805f04c21bc43e187f10e2a098c03383170eb2008c47a406981b61bbc3e187f114fa0a4c5a3825100ce0f1c1f4814f151a0b8c4fe8a3715421ba42c3406784c21bc438a826300ce06f418b406784c21bc438a8263121e021418b402789a20864110400d8962028a004c845107600ec00287750e76033402180010e36036c37887c30fe205243c7826700121af435c88470b1217dc322893d11da09b440880f501f20664006817d03060a4401383d50aaa27f4268881b0e2a06cc0058a770dca020c20981ea804f1bbc3e187f106d60dc41ae802b11ea15bc37285c509d206d4524843f0a01003653e82930252094401388be8013036c41d8267108a1cec02186f10dde1f0c3f88009112a23b40be818302fe17d42db8125001a0f542aa84d10e2a017e0058037810a1b02006c02701b60dac1b8851106ba157c27489a902e60a9442f400981b620ec13388450e76010c37787c301ea00241ea855513fa134440d871503560f1c0a78a8d146e0f6c0d9857f0c9d00261308009010a098c010400b87d22caa004c84514060dac0d28511121e158438a83ff16d5001601d800d030e036c00287330e5a002435e86b50d72211c2c485f70c3629f414989230252094409681a5004e00dc0058728806f0a4c126872502520154121827d00da0414108873f038e12b427288ef0e7900260c3872d0e661b0c00485fd0cb60a4c2da825101e500260c3872d0e661b0c06d883b108a284401b8729112a03d41338009011a09441a982930bf617fc30188510b6619841368129137a10a40cc88e307b215d42b986250b960502004c0db030e225407c80f51422053406185fb0bfe21442d9826d0252066401385750afe22fc2b781330b8a18944ea8009036900de0c380db00ce09441a982930bfe180c2d98661025226f4213805f0e4a101413e803680cf09a406d8845142220ec39687330d86061c13380670e4a09f4036873f09ca272447e85090a22152401b8407146e224c1a7847f049201f2023c08d030e159409485af0b66050432e89d501c100261558370800b00ec0068187019a030402180db0002052400286bd0d6a1aec35c88470b1217dc422866114fa0a4c4918129027e28ec12680ab025a009c004800b821209b2004c18701b604a451d8a111246002405683d507b227f42aa879109a227cc0a78146800b003406d81870292002401d80cd0182010c2958001064e00141288353052617f42ff86010c0620ec42285b30c8a198409f8a11025226f4214805f11c60f541ec8555098a132c28384e509c21894323849d04ce06ac21f82770ae9001619380db030e002400280688013011c44a86ce800b061c06d8299000a002400582970f0228cc44a80f90c5e18e431a8851108e17ac2c485df04da29f414982670252071c0f8885f02ea090c0d2805504160d3c23982e880d30c9c0c3812f064e061c06d883b108a099c0a680bd112a03d407c80c30bf617fc30188510b66198413681290332009c2b9857f117e163c099806913aa24b2061c0db14220c9c0c38a7d02e2055a05ec14d01b62844193818701be17fc30086030b6619844918129015a0f541ec89fd0aaa1e4426284d102a627cc20380c2815b009c06d80bd015a066c0cc824909d208c206fc14d01b62844193818714fa055c1ea83d913fa1554171879109a2101c06f89f28187053c0614157830e29f419380db01020dac1b886650a2200ac2c4855f0ac204a427084071116217a0a6c327049a06b4033886b10a623d20a4cb8d0075051e061810d87fe29da056c18714760434056412f8bfa196c09740f3829a0f641a6842881bf053c06280c280cf036c5088327030e09340d681a710d617fc30086030b6619143308923025202f40fc83d507b2155426281530a0203cc03340c18eda1d9c0c380db01be2e343b18895028e20ec06082670d7a211c2c485f7022729f4149812904da02ac0894147830e17f42d88149028d030606d8187112a03c458a877301f21db43658767107621141338a1102ae0f541ec8555098a054c046825106a60a4c26585fb09ca138442889d504da1744060415393520b8c0a982ee82af1db4365836b0a2228f44e4855f059a1de427484e105ae1dac0e0888a82a7092420d84ca829b29f414982e3080e285a0a3c76d0d961d9c2fe865b0d6a04be53e82930b6a285c20382e309f226da096c0db1405037e3b68767030e033406d824d157e21ac3b585fb0bfa17fc300860310a220ec42285b30c8a19844918129137a015c133897d034e07e406f88f50ec5037e3b6876704d202f41ea8555098a140427484e504c6149c09689e70ee502f6086889106d5019e2bf892a801b00ec00087030e0e0334021811b0e3a003413288a101be154c2aa814301321314268815702a619bc1e3817d036606ac0d287070d7e1c34389806707b204bc12182510492087c10981470d6a1aec42286690cc205340b28407032e)))) (q (q (ReplayFast.packedGroup 6 0x3e4038803301061f9c3be87430f5e06fc091809709ae133c52340f981a602fc0198071095a020c22c82dd01b6106440c87e7077600343cb80f90162272205fc0d308b20b7c16d803300e212b4041836301f60e9448080bf0ef903ee06d811d006601c4256836309ca11fc40c835b059e0d8403a85af0c5e1a1c46d8627027e28dc15188010efa06fc22b8859098a117c28086750cf2094412486b708160b8a069c0330216020c038803301a61c8a07cc6bd0b1203f407a8a6f024903d607c86b4817f06fc227876909ae133c00a40718106038403840b1822a2a6a038c7af104e00cc04180bf0dfe1f4c40081331056129c05e879700e2143c28885490a9602c43f38a1901ea03ec54d850910321af42fb823881f7020c20c811510320b5c4cf87ef040608144f184bf098208843be40f589ba156454d899f103102c606d82a9091603ec058862f0c7218d442885eb109209bc133844301ea06ac5c040718066129c04180710fce022c35e85f7127a08e440c408b81b6020c20c855f0ac21374270899f10320d6c49e85ef108a28aa038c0db10021f4c37f82df0552122c098855f0ac213741ff8139025a051c2f780710115051e41d8845061d04e62338b6505b22d7c038413381b620043e986ff0a56020c272847504b61e5c09981391536142435e86b9026217ac2fb861b04ce2a5c137863d035603d455141398a961524288843308ea139422c80db10021f4c041841907fe045418c881902720b7c0a085e10c5e199c3438267028e132422085710c920dba0a3c4430a0213fc15582510c550506428807506ce09ba09cc7e705b603ec1c88b5b0c5d045606d893d0bde211408a413388ea20043e986ff13921af435c81310bee186c3f3826f127a18f41dd80f110320b341ca41318552036c35e86b50bd62114334830f15e904be1dd800c825b2d9423340bf806602fc085c2810e4502fe01980830e460efc3a182611252064c05f814481bf159c56180de8067020c01980e18ace12e206fc5510aa62b6426683e10f9900ce041836301c21d84019811d0216037c089c9710505042e06d824d10021f4c413848d019a04144aa8a5300ba096c3cb89410db623d2082c1af01b6280c2ea40ff82fe2952045c93d103100ce3b0824d10021f4c37f80e101060d8c39183bf0efa1d0c3d7819304c224a412d87970116209c24f823f03d211a426e803301e209bc07f84c513d6070c54f403384c224a409e8033038601da019c49f13d6114c26b803305e60b1207fc2610be6191428084990fce042c03b408b849a020c20c811301fe1324263808b0a9618a408286d512aa072c02a813d01e209bc2f7883b1282083c5a941058ba61754428883b04da250410781cb16a5022e041841901fe13241268293035e1234082808b0aca25542e985d510a21ac441d866904da09bc2b08941041e0d940e580d50d2a15e453185ab0812041a089c5fb0bfe21442eb826f1302255207fc1af091a093414980ff020a143c222866710a204261368b1104dd04164da85bd144e059c57540ff849a0a4c2468565015e1ef44aa40df9402037c5b2824681f3211445640e18ec22e3407040f3844e0894075c21504b1038641580490f2d037e1dd84ab0a89034e1df8a1481870a6414e845e817b079c2538b1f16ca11b2056c3570149020e1b1800481030ea44ab406987f607ca02bc8511225011e51a894480770c9c47a4025895a13542284009895a03fa002c009000a203a004c0050f5e00144108743000200ec002872301b615ac0c387d310021df4004876104b61e5c44a80250d7a211c2f585890bee044c1334025962a206406d8187112a03e407a88010dfe1f4c0128267034a01a44138a97035615cc2ba857f0c1a172c02b882b008e17ec2fe8851108a09b411c81dd0fce04cc4ea891c808f172c0c38a7d008e166202bc4751392015c2a4854b05a218944ea8075069a1964214406990021bfc3e98919095a14fc3f38057105627ac31882470f06133c26b82a3071600540a783d307aa25241b84057869e139423f89c900fa14442a4854b0492094444983d9129228da012c0db030e225407c85e90bca215c33085ff142202041ec80d2801320043e9818701b609344d28b430fce17ec2fe85ff0d6220ec2d98923025226f402b8267034e06bc4138919103229042748526800b001439b80050f46001440380010e2e096c3c58009100a006e07e80248013000401d8005100e002412d801b0f16010c38b8069048602b43ed83a9017a030c2aa84d10d66053c1e983ff0826020c06382cd05ae202c27287890c79020e0a78a8502c2020c0cb40c384c203ac060c26314a102f6404831109aa06fc1f48217044102b601d800500021c5c004825b0f16201c00d806904a209241bf81870fd21eec37382df041a20240608895015a06ac0d988be815b225407a8267017a17842f486b10b6e016405640c189160944124818704ca035c06880bd015a1ad435d86690cc2284c095892d027226fa056c48b069e02b42b0855f134e100c20384e109e615cc31187b9086e0a9c4fc40ad89160d3c28780ad09e615645868444815b15242878509080202b205ec48b069e139421980ad098a13242638555131e26fc1ea86bb0cc22b8a056cb0709fd01a6403818705262b742fd86010c0603c442886b10c8a) (q (ReplayFast.packedGroup 6 0x19fc003816b02061584284868d0a1e137427284f308861a14154846f0cc5012e0e386210d3a2144476869f0cd21ac4025816b0206158428487730a1e137427284f30ef211bc43d88bd08861dda025c7670c421a7442888ed0d620c9c1e4869f0122168400385cf0cae02c40258a8503ba033c0cc88ce815f1d141318261170a19f204bc055010610640198071012a02b4310869d0d620c9c35286450d3e21144288293012e02bc04684e90316157c28085050b7e170c2a4854b0646181c31483db14b102be04184190066015403886210d3a025442883c907e6015e4a9805680df064c03780e7037a23a40d840ad810600cc02a804500e21c9439380ad08fa122439f81250e7902b604a808300660154022807111e61a7442887250e5e23b43938419015e090c1288249017e02b439e83ef07c206fc01387cc817f071c479869f0cd21a7435887250e5a1b0c399800702d6040c2b085090e72143c26e84e509e61cfc221846f05521cc2003c6690d62001a057c095010600cc02a804500e223cc34e88510e4a1c9c35286450d6219cc396873308320a4c04b80af0e7e049439e8a0d017e106447986a50c8a1a7442880970d86015c08584c50a0a137408885548133020c019805500e2160c38180450e0a0254041803300aa01c420c870702361c7418984890d3a1a7c42886b10cd223b439781c70132094412480d302d6040c2b085090e32143c26e84e509e61c7c221846f05521c42069c6690d62122438687130d7e001e04885a10b3a173c32b85ab009607d40ee80070332067c0838a9303ed026604180550e06026438340bf811a13a40c5855f0a0216fc054c54b1495015e310869d0d4a214432280970216141a022c083083201541268045015202fc24b86210d3a1aa4352885100ae211c32283c90526025c0858507098a034c39540bf808a0452054c045008e1dfa022c24d03de020c20c80550066025403884970c421a74354869f0d4a21443588057108e17ac2ee86690c8a0f24193829302fa025c08580450a0a141c10084dd098a02fc05480dd02460fcc096c26304c227f45c2867e82470374056811187de0f8455387cc81bb034c39340bf8e061c1c08d88a0812f059c13740718e421d040c983f30ef6098c13083c500e1025602a804701ba020a025c85109ca02fc4e4404784b6011c2ff887d012e2c72023c25b0096048c02a808308321cac3b283f30da61e7c58e8799012e1a7434f86b1108a19a4061809504a2092402387ab02221e94096840b08121664329826514421ea4092c4a30dc1011e3cc8b1d0f3e011c4ff40c3963a11cc24486e10f510256149825b163a025c35286450d3a1ac433987990f3e1b4c02a80830e560fcc0258123083202bc3d581110f4a04b4205840901860234274818b0a0a14042af85bf06460252061c125018504b60f384bb0a110446088825f04ba078a092c1690ab2042c28240c3944e042c4a98506815f0c9c27289c90a0a140406185090a92152c19180af02d20d12091c1230b06048c12d808300aa1cac3b2874907e61b4c04b84970d3a1aa434f86b10bd6177433480a913fd048e12d811580661eb2025c25b0e15011e310869f0cd2211434e86b109ca10cc4e480750a1215242a5804704ca111413d84c90095012628f8048821f147c0a0404b8096297a085c33914d901d628f807482130e7c08740fb8096257207cc3b715c903d61f583f48193096c06440d585be2d1204cc3f3052605f404c40a9835e02a414b829d088d02a61268293064e020c20c81af0daa25542b28267041e03540548a270a1e152c2238a21055206a206ec72904c61c240c983f304c21a3c0738a5d0ec5034e1f9855481630aec0348776815b1cf44fe8726812f14bc46b847d0f4a299c3d540558066020c20c86ff0fa6200441680550a621a74354869f0d62211c2c4884501b602f4045c0b10ac228b404b4055806620b402a80830e461df43a187af03260984494825b0f2e034c41580ad1032098c34d806f037a021402081630546022a056c92903260e9c05682630d3a1a6c428806f11da03c409e40ad874e1c04297831308e6125441387e700f2242c16b830103ca104405640d389ca11f4297869d10a21ac403a850907fe09bc1c08819074e050205fc50900ea152c1378381081902f60c1825105250156019808308321d8437f87d3100220b412684970a5e1a74354869f0d62211c422829300aa036c0bf8183012e02c62a4854b008d025e2af856109d2194a02ac7610dfe20043e98033105a125c29786a90e86211c3d780830d3e2114130872312520934149817d0bba1a742d288510832025c2a4854b008e037406a826515c2080402a856502121e5c054816902ce158c40c83a712b102a6022818b039215d42e040478a22011a04bc033105a125c29786a9108e020c12682931002177434e86b1083227242af8a27105613a40228955104e00cc41684970a5e1aa4423824d05261a9432286a70c3a177434e86b110021bfc04184190abe289c2748a6d008a141c10084c5034a115425082a305e21f9a045c3d50a35011602280a880e3058c04286968067020c0708097006601c4256808301a620ac05e87970efa1d0c3d781bf0c6227ac1518331099e278c52383e30686036c041841910320b6405880f50115025e04180e1017e) (ReplayFast.packedGroup 6 0x61c1a784050256031432c86650cb613dc2d286b10b1629d44238669110a0c9c4f285090f2202f4149850f0a22016408340b18e760fe43ba855509a2278a04cc4a70e720fe42aa83bd097e278a03ecb1704b6041403e808f8fba02fc3ef407d80fa03f405f881d11da2a2427a407d8916204440a834f09ca1dcc39c804307f2155426284d114f6043439a4067894e14fa015c0b100f100a603c8047023a00a4033802b004e1d5455a830900f900ae033802900f2011c08e802b156a2e2c03ec39f050603c2015c04700f2019c06f802b004e201c1268499069e023c0c3807d059a1394123880a80cf00a403c809900ce00b4002839f0e4a036458e40678ace0e94016803300ce1d5205ac02d00090266023802900f2022458e80b5073e036439889f5049a0a4c30186610e76023c09582cd013102d659c802b00c6009c12688090dce1eec403886b030e0d3c4d78601126614dc03e82a708821914203840311ee26a2044c0e100f1019e57f83eb0ab60dd2015c0270fb500a603c804700ce2c74014875700561d640c387570eb210143a782d9167a04ac24f846701121962015c52100662ad43aa402985b2037406f802b0fba1f7c2028187049a00a443587e30bf6127c23380898d620e1a015c0df0056061c4fa83f913fa1dd2015c02b049a018c044829301fa17fc30085d70c8a02d412d8105840e1e3a015c24d0932018c3df86eb1022061c1a7808f135e2afc499807d005603440d384e509a5019e03c8067008d03564538033100d019e0588ab5005a0d8c06a874f0fae1ec436e87e10fba1f7c59c824d035e10140c3886b1266017403340d5805a0354082875b0ea21d2c3ab8759080a061c1a780c50256221402c86590cca196c2d286b1108e19a446c8509052602f42878511020f13cc22283850356149a082c0d5005a0934031810707f21554262810502fe060c0c3881110361bbc3e181af12aa174c2ea85d70d6219a43458acb1426140415384e9131a0bba082c063049a0412083c063049a03544fa8105852624cc2ff85b304ca04a2078ca0105b6288a06ec02d006600142b388a90ee1036e5308774816300b405840d98d46034e1fc80c784c2022a058c0e1000901e6416804700f202bc06387af095a02c412d85230066034a058c821103202c405f8796818f02bc0238761018e2c743b088210fce047412d85230066203c51182cd011d034e08c880e818f011c0578079163a221c410881905b21f9c0318187018e20ac24f846d038e096c3cb80fd04e5031e40c89db0fcd030e1318261054101860308484816b093424f806309322abc0ff81a5038e274a04cc3ff154901e6023806f01321d840578821023a02d43cb80bf10320e7c03c40bf805a006a05ac27d01b202c640c88210fce15ac2a08b40815f02b4037408d811a1d0a04cc8270fce011c037811d03de02bc58e809904b60a0c4ab408b81160dda04cc821073e026440c40af835e011c1d88aaf0baa1d0c41d83ed15bd02b61d88743163a0236380808c815303b40b14099880a220a04bc0e501da0082044cabd024d01e60448078812b028449e408d84c20232047c24d0f9224bc435408d87da223c045c375007a039414f408990822d2203cc39f0c1101be0168033101d016e013880a808f011c02d806f0e4200b400083b311be1d02037c047105900fe01f829e80b7011c02bc0271019011e023805700dd00be02d802e80af00b4000805701c21d0c074888e80df011c0168033000203844074057877e00b4000405589ca18f433d86750bee1adc47689670a11012e12b8abb1082031a023c723005a00cc38b804b0e16038401680330e2e1c1c3818261008e050a025c3f90e05011e07280ed0d31009e00380db008e2c74003802701b6011a013c02d008a020c019874100961dec1f986fd04c2098c34b8085004e095412980a50a06052c0af40278dfa06f40428027043e089c10a84d90a06002c3e2404b808a020c019874107e6001c06d875f0ef627f4478833700661d7c126804501061d041f9800701b61dec4fe8825020a2554090825b0f2a23b436d8940808f145c00385310d3e2114354858911b628cc00385170a621aa442380bd0d3a1ac4193869f108a16240418419011501160168054800f00b402580070bfe21f44798114800f012c02a8079000e030c3b2400780aa00cc041841900961cac3d683f30c421a7435286b10c8a0c9c3b289fd000e0234047824914fa13a40c587990f52157c28085bf141a02a2003c083009601bc023803300aa106402287ad0c421a7442888ed01121cac03c876507e627f439781c70d620c9c1e4869f0cd21e643d587a900ae0944003816b0206158428487a50a1e1374279846f13be110a02bc0830096011c019805508321eb4310869d10a20f2439583f300ad022635884e500ea14241c083ff0f4a0e9c0874047808e012c3bf4079808a012c3a440718d3a14c2037c04b0e15015e02b829280970154019808300e2213c04c8083006601540228071015a064c1f9804b08e611f42448495015e04b43bc87770ed602c40348079150a002c13180e70cee06e40f08089016a082a025c055015a020c1f9809903260254019804500e210641b186210d3a1a7c42886b10cd20f24193809704a20924476872f01e2071c057804b04c609844fe806f052a))) (q (ReplayFast.packedGroup 6 0xc5c34087a113ba1aba000c00d00421a641858315062e00b4000804d00c1008600280210d35013620c83b301ea01ba010c79b001a009c355802d053e0c5c3d086af0a621a74428804d00420164346893d0191013600680270d560c5c3d0807880671064470402583b6016a00dc4a900b50066252805a802f11ac02d400f88d2016a006c0050102147400d85310d3a1aa442888470bd6013c03f80330032003c00b87010cee27f437a8081013a014c02886d90dc600642788073009a003404680bd08e2009402d407f809e006400780170e0201cc03f8676809f006400780170d0101361d980e9009a013c46e407d82aa0a2a00dc07d0032003c00b80610032005c00780810a3a14c4047801b0dda02241ce86df0d4e19840108053009e0f341cc408f803200340078017030e008200dc0810a3a0064006800f002e006c010408d81ae2a5a044c0810a3a006403e800d0d460064007801700421bb400dc01b010101f603e80818da2027404d809304b625a2039c019001e005c030c0270d55011e023870a80b71cfc415802710161de43d5805b103a0fac2aa84d909a21ab437c8081006d016e39f882b00c20fe402d4061800a20ac046880b012a00b4047882f0a5a1a9432286a70c3a1a7c334869d0d62169439f8823011201844e8807280ff134443940618e7e14ac20c84c500c101ce01687cb0dee112c2718443036606ac287851300e60d3c178850709fe02ac11689bf0ac101ce20c802d0f961bdc3f18951102a1014039807e812b0234405873f01121be418e882b0ef221cc26886ad006e1eaa047c82b13fa1de2046c419010700b4041408980b61eac39f808181da0394172407f80021c7a03ec51d000101862b6806080f724f442888c880f3106429588e080eb02140544073870a0e0c07b8430806f053c01b816080df0c6c00f8015003a0a7c1ba406d8c1618b2004c52b0011019e0b1842f0ad901861fc855680bf00b44af405987360dd202bc3850706040c07d4055835e0802025c3e715ed0126042804109b6086410f40478efe24f43d2403b8a66215449e403387e20f8c18d402b816a009c38b8737032600a41f987710f4609844ee80c102c500a6013880e801b005c0078698800b0024014800d000a01cc1f5838d0ef50096136826f03b2075c45f4005805200244708009001a00143a08025163900a6004882c804b1bf413087eb129a0ae4131829e801b015c004c005005612c40048033136200a400682750a9a2c3a006c0050012011c08e802b075200cc0068029004a288c16b82cd0d4600ec58e804901a61cf2024c6a300aa034c39f403b800a00ac00483a9006600343518b1d04c20d8c02540298012001401580af096200a2019c02b00120014258806f157602d2004c005001200cc55a83b50076228c02380590092006c02f873880931cec1fc877500922c7202cc005001200cc1da803b0da20162019c047007600240308033015a2082030c03b0f2d017e1fc895b166e022c00b868c80b31ca41fc80c71639012e3948341011501262aa82610086134404b8ae70e2900ce451801b1031002601d88a30066011c3c5880501fa0024070809501a900ee002802b04fa234409780b480570014023811d009601640158b8b14460b3416b803b0eb2012414189e88093061c3ae874b0d8e1d443ad8b3b0c7a01d433a85fb0d0e1adc05e8a7d131e0d3426488e6807700140158047023a012c02c8b8b14460b5c1668049050627a458e818716760cac126886b0bf617fc300860310a21ac403a85d70c8a1f2c3c9882314a600ec053805d016623dc499807f098a1de40d280f28057001402c83b5008e04745c582831396012c002802b00b2011c1da811d05ba018402f86c90e4a034c3a4405f96760d8c033802d000a0b7c023824d10d617ec2fe85ff0c02169435886690bae1914193806d11fa236454e8b6110461524529805e80db0c9c3df8815102627240d78a53141a017a033cb47103a206c43c84c510e61cea030c3b50956019a024c81d00921e3a02cc0b500970384015c005008e0474015804b02260202025c02d0066203c002802b07520162015c00500c202d40258061008e2c7412d802a80cf0adc17f82f9017201ec01888b680c302b40044059811a1eba025c56b127100ae45188210ec22064415879703a603f4050826a805315ac4d84009901e221c0194005963a01e40148009000a011c08e81d107d60e6c12b855506ea00f41988aff15f6103c0a88b6b01dd00160048079000a009c1834005801200ac50584bd000900ae58e800900f2009c40683eb0aaa154c3bd854f09a2136421687c5129e053c3a0402980ae002603c8047023a00a40158009004a042413e8a2305b6210402581251206030c3b2404b808e047403c802900560024012839f021209f451182db00ce2c7406c89f50e761ca401680d90e62012c1ea854d0876067449684c30cb2214435884dd1561012e1ba8555007a0cc41634025873e159c49f827d00950026015802900f2011c02c8089163a01b401284ad05b20024092890300c202fc3ba4009804a041405f8775037e27f4004819c804b1dcc01281bf13fa0af400483e50e6901b625682d915e2028c06d802506e627f202cc02b005201e40238089163a0b6403e806d00b2023c3c2405980da129c01680990162) (q (ReplayFast.packedGroup 6 0x98c34d8013104e006401f801706f100660c38085012e01942628243002e2cdc3f3892d069e122c4f64017873e0e740e2882c8027000c04282c100f600dc3d0837a801f03b4072869a801700b413687af04c2002c01180768017013c0e981af0016099c41d869f0bce161413481ef05061c8c01487d3001e015403187e700322c84416400b805a244c39186ff0fa6034406b800b0396004c2ba80d280171f4c39180d7001e002c0d7801703f5004e3e9872301ae003c027884d0025005e00b85d51076250406785850d4a176c330802d122600a41b187230fa61ebc001827101fa030440c804d105a0e7c08b804100ad005e0e5872e8027002c02a400f805a092c063400b823e23b2000c02700060014009880f0a2e1e8c04a8311091214bc35488470002098413180430aaa003c05880850d660a4c0be800a8027203c002852b0e6e06140624001901e1e8c0128755000a00c4000824300720354359814f00a60a2c03780670026005a000c083010e098c000403981621552018c0ad101d0096002852b0062013c28b852f0d52000c40481af0bba1a94015880f049a02cc4aa8a53018a01740c280ad12a60092018c005101e14ac00f8002802b209c3b087971032124401d4011812602941bb400984c60984004800f80b2016c03080b50d35002605b80e7010a25bc004803100f600440ad82890066098c12d80f904121b5c1dc828480130214073801102c6056c1e7828912de00cc12d809700ca0ccc00a80bd014212fc0228233007202a407c8009000a1e5c259800f0a6a1d8201cc11d0071011604280e70022058c0ad83cf0512025c1998015017a25bc019826304b601440358009050a04ec36b8145019602a404e4039813600aa019c06d010e0192008c0790192004401c8071013201a400a83e9001200ca01cc01100e201e4022803901ce0214033807b0186001c04b814f01221aca01cc15900ce01ec01c807c802301c404c818d01ce047401580f900220e8405380af00fe0052038c07900e20326042807280e300240648079043601c4261817d014220b412d8797104e14743b0824d0c09032604c811d00120614446802a80e7021c064407180f2086c04c8241046e01f400481850aa600a40048099030a154c073826304c201cc1bd8137007e0122026c02d151d01260768048807b02c400e402f805e2b9a00fc071030a0132001c743000629343944003803e009c39b80090e821cac131868100061ce406c8185015a028c01e40d9804e154406c8552803f0984395401d803e007201dc51d0075007600e80150043008434c40d98162259201cc23b046a019201ac035007101360268038805f00bc01c405380a600e2003c007007100de01b803880db01b401c407580ea00e206ac9370071003600680388093012401c40c981c600e2062c6370071010e02180388187077c01c40bf8bb200e205ec90f007102e610c80388163134401c40a1899e00e2042c0850071025e11280388123135c01c408f89b200e2043c1bd0071020e0db803880f7070c01c4071915200e2033c2150071019610f803880af026c041404187aa010201ac08f00ae23ec26284d1016a110c151803480af023c2aa404f892e0012026c09513f9004e0098096807300e43be404b81460dda01cc027007101060c48ad480731dc4026804b0a9a00143b2852b0e4e098413180410cee03b41bd803900cd0136002804b0a5602f42aa404b911a1c9a020c3f900e500661da8018806b0f941ba402f811e18ec05882c7014201d2003c2c1010a01040258037002a135c0278087122a02e40754003800601ec38140038e86000c0038737015a024c431872b007a09840264007823a001a00bc15d006a057a001c51d00e202fc202837f0a3a21442d286b107922a742dc88d90a12040c08085110a96152426e826d0a620e0c0e3822f0d4e0b3422e861d0cc2005c4d684730842030c062809100ae03242c685cf064a0bc4017806500060772061c4050a3a1ac446c85310d4e19842a5885107920dfc2d28a9d0a1215242dc810304da08bc4d68189084d02f60c2808e804b1914424844b004a141a04bc09700a1014e3d18a790f16203c06a871704c21eec131828700861aac01180850a322024189869d0d52214442388ed0e5e02f40618755037a243c10f86b300a6002a06ac26113ba098c14386370d5602140ef815b0a9a014c11140b7823a00aa044c0b700a100be044802e81a7022407f40c98112230a063c08911e902460448090818b02242cb40c381121f02060c089117d02d600e801f002a000200cc0190a8902ce12688c68163023c2a940578a52015a057c3e714ed02b60478654815710640cb40a988320ff2053c419082d004e0c78012814b0f7c00940a38736004a050c42f002502761d3801281370fb400940998326004a04bc195002502561f9801281270ecc009408f87d6004a046c3b10025022e1d78012811300243fe88f30d3a1ac4193408384c201ca040c03f06f501fe1fb82bf06f501b612a825300a100de10c84cf0449009618f82af00da0d5200dc01b0049004e01b80090026208201bc083100d0036006803680f3003409a403f801a00fa039c00d011501be00686c080c3003418a405b801a0c5a02cc00d0615014e006854280a30034052404f857e0cd2026c00d06c6) (ReplayFast.packedGroup 4 0x3000e002400083f9000a21cc0068043007900160028007001214ac0008003003e1ea402f869f0cd21aa42f5869d0d622144244800b07f2154c0c2802d0086007400780e501da00840088adf017e00d40d7850f08661d2412e801b008d0046051825d008d003e573808b005d0036130800d01ca03b40304009823a001c0018009019a002c563802b0aa603a40c2801110e6023c3e8400b816221cc00040098012000a003c0030f5e002400187af04c200a41b1800f04c61a6c042801503da02e4003809f0296096c145828f02b5001e01480150e46004c40c80030136061c1ea887700061ebc0148261001e098c34d8363002a07b405c80850066001c41387610cb22144005816e802b000c3d782610052003c131869b010a058414480030f5e098401482630d3601d43918013002a02ec042801700c900561308029001e098c34d808502c201d40b6805100e6001c00a8376800f01ec003401780061ebc1308029001e098c04040158052096c0558015011a20b2009c0030f5e0984014800f04c61a6c0428723002601d40b0816d009602ac05d8261001e098c34d808502c201d40b6801700ca01240338088802f2a64416869b034a00fc043837d0ec20e7405987e680271ebc014836303da02e439180030136061c1ea8261001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1936598 : (runProg 6 (evenMask 217) (s1936598,get4 s1936598 0) p1936598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h30 h31 h32 h44 h56 h58 h63 h89 h90 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u26 Z1501 26) 30) 32)
  have u22 := (R u32 (R u30 (R u26 Z1511 26) 30) 32)
  have u14 := (R u32 (R u30 (R u26 Z1512 26) 30) 32)
  have u62 := (R u32 (R u30 (R u26 Z1513 26) 30) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1936598 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4128 u62 62),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z996 u28 28),Z2383,Z3617⟩,⟨Z284,Z1440,(R u56 Z2654 56),Z3806⟩,⟨Z509,Z1869,(R (R u56 Z2881 56) u64 64),(R Z3936 u62 62)⟩,⟨(R u32 Z768 32),Z2188,Z3328,Z4036⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4151 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1124 u94 94),(R (R Z2456 u44 44) u64 64),Z3661⟩,⟨(R u71 Z331 71),(R u101 (R u65 Z1698 65) 101),Z2676,Z3860⟩,⟨Z551,(R u37 Z1907 37),(R u63 (R u57 Z3011 57) 63),Z3957⟩,⟨(R u65 Z840 65),Z2253,Z3390,(R Z4055 u29 29)⟩⟩,⟨⟨Z87,(R u71 Z1175 71),Z2560,Z3722⟩,⟨Z387,Z1758,(R u101 Z2742 101),Z3896⟩,⟨Z596,(R u101 (R u71 Z1988 71) 101),(R (R Z3100 u122 122) u123 123),(R Z3977 u14 14)⟩,⟨Z906,Z2269,Z3471,Z4088⟩⟩,⟨⟨Z160,(R u121 (R u89 Z1279 89) 121),Z2616,Z3762⟩,⟨Z467,Z1819,(R u63 (R u56 Z2808 56) 63),Z3918⟩,⟨(R Z703 u94 94),(R u57 Z2076 57),(R (R u63 (R Z3234 u31 31) 63) u64 64),(R Z3997 u62 62)⟩,⟨Z947,Z2358,Z3563,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4134,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1018,(R u63 Z2394 63),Z3632⟩,⟨(R Z296 u69 69),(R u89 Z1490 89),(R u56 Z2658 56),Z3827⟩,⟨Z519,(R u101 Z1889 101),(R u57 Z2919 57),Z3943⟩,⟨(R u32 Z778 32),(R Z2195 u44 44),Z3339,Z4040⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4159,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,(R (R Z2461 u44 44) u64 64),Z3670⟩,⟨(R u7 Z339 7),Z1726,Z2683,Z3864⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 Z1932 101),(R u57 Z3015 57),(R Z3963 u14 14)⟩,⟨Z868,Z2257,Z3425,(R Z4059 u29 29)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u56 (R u32 Z1191 32) 56),(R Z2566 u58 58),Z3742⟩,⟨(R u89 (R u65 Z421 65) 89),Z1762,(R u56 Z2765 56),Z3900⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z2011,(R u63 (R u57 Z3116 57) 63),(R Z3983 u29 29)⟩,⟨Z918,(R u37 Z2278 37),Z3495,Z4092⟩⟩,⟨⟨Z164,Z1341,(R (R Z2642 u113 113) u123 123),Z3776⟩,⟨Z479,(R Z1839 u44 44),(R u63 (R u56 Z2815 56) 63),Z3922⟩,⟨(R u7 Z714 7),(R (R Z2138 u44 44) u58 58),(R (R Z3313 u96 96) u127 127),(R Z4004 u22 22)⟩,⟨Z964,Z2365,Z3569,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4140,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1022,Z2415,Z3647⟩,⟨(R u7 (R Z317 u5 5) 7),(R u32 (R u30 Z1620 30) 32),Z2662,Z3831⟩,⟨Z529,(R u101 Z1895 101),(R u57 Z2924 57),Z3948⟩,⟨Z795,(R Z2218 u105 105),Z3353,Z4044⟩⟩,⟨⟨(R u65 Z64 65),(R Z1151 u31 31),Z2483,Z3708⟩,⟨(R u7 Z344 7),Z1735,Z2693,Z3880⟩,⟨Z580,(R u101 Z1937 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z3968 u14 14)⟩,⟨Z880,Z2261,Z3433,Z4079⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u56 (R u32 Z1202 32) 56),(R Z2590 u113 113),Z3752⟩,⟨(R u26 Z443 26),Z1787,Z2788,Z3906⟩,⟨Z644,Z2029,(R (R (R Z3206 u94 94) u122 122) u125 125),Z3988⟩,⟨Z924,(R u101 Z2317 101),Z3506,Z4098⟩⟩,⟨⟨Z182,(R (R Z1365 u25 25) u28 28),(R (R Z2646 u113 113) u123 123),Z3783⟩,⟨Z493,(R Z1844 u44 44),(R (R Z2856 u120 120) u127 127),Z3926⟩,⟨(R u71 Z739 71),(R (R Z2143 u44 44) u58 58),Z3318,(R Z4008 u22 22)⟩,⟨Z971,Z2370,Z3575,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4145 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1058,Z2435,Z3654⟩,⟨(R u71 Z322 71),(R u37 (R u1 Z1672 1) 37),(R u56 Z2666 56),Z3837⟩,⟨Z541,(R u101 Z1901 101),(R u57 Z3001 57),Z3952⟩,⟨(R u1 Z814 1),(R (R Z2222 u105 105) u123 123),Z3384,(R Z4051 u29 29)⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1167 71),(R u57 Z2499 57),Z3715⟩,⟨(R u71 Z367 71),Z1753,(R u37 Z2710 37),Z3884⟩,⟨Z591,(R u37 (R u7 Z1962 7) 37),Z3096,(R Z3972 u14 14)⟩,⟨Z894,Z2265,Z3439,Z4084⟩⟩,⟨⟨Z156,(R (R Z1233 u96 96) u120 120),Z2594,Z3758⟩,⟨Z455,Z1813,Z2799,Z3913⟩,⟨Z693,(R Z2061 u120 120),(R u63 Z3225 63),Z3992⟩,⟨Z935,Z2340,Z3512,Z4104⟩⟩,⟨⟨Z187,(R Z1392 u123 123),Z2650,Z3791⟩,⟨Z499,Z1865,(R u56 Z2869 56),Z3930⟩,⟨(R u71 Z749 71),(R (R Z2167 u105 105) u122 122),Z3323,(R Z4012 u22 22)⟩,⟨Z986,Z2374,Z3613,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4129 u62 62),(R u1 Z6 1),(R u1 Z6 1)⟩,Z998,(R u63 Z2385 63),Z3618⟩,⟨Z287,(R (R Z1441 u90 90) u96 96),Z2655,Z3810⟩,⟨Z512,Z1870,(R (R u56 Z2883 56) u64 64),(R Z3939 u14 14)⟩,⟨(R u32 Z775 32),(R Z2191 u44 44),Z3333,Z4037⟩⟩,⟨⟨⟨Z35,Z4153,Z35,Z35⟩,(R Z1126 u94 94),(R (R Z2458 u44 44) u64 64),Z3663⟩,⟨(R u71 Z332 71),Z1712,Z2677,Z3861⟩,⟨(R (R Z569 u28 28) u44 44),(R u37 Z1908 37),(R u63 (R u57 Z3012 57) 63),(R Z3958 u62 62)⟩,⟨(R u89 (R u65 Z845 65) 89),Z2254,Z3397,(R Z4056 u29 29)⟩⟩,⟨⟨Z88,Z1182,(R Z2562 u58 58),Z3724⟩,⟨(R u1 Z389 1),Z1759,(R (R Z2748 u113 113) u125 125),(R Z3897 u14 14)⟩,⟨Z597,(R u101 (R u71 Z1997 71) 101),(R (R Z3101 u122 122) u123 123),(R (R Z3978 u14 14) u62 62)⟩,⟨Z909,Z2270,Z3475,Z4089⟩⟩,⟨⟨Z161,(R u121 (R u89 Z1280 89) 121),Z2618,Z3763⟩,⟨Z470,Z1822,(R u56 Z2810 56),Z3919⟩,⟨(R Z704 u94 94),Z2117,(R (R u63 (R Z3235 u31 31) 63) u64 64),(R Z4000 u22 22)⟩,⟨Z948,Z2359,Z3564,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4135,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1019,(R u63 Z2401 63),Z3635⟩,⟨(R u7 Z304 7),(R (R Z1497 u94 94) u125 125),(R u56 Z2659 56),Z3828⟩,⟨Z522,(R u101 Z1890 101),(R u57 Z2920 57),(R Z3944 u29 29)⟩,⟨(R Z780 u14 14),Z2201,Z3341,Z4041⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4160 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1135 7),Z2464,Z3689⟩,⟨(R u7 Z340 7),Z1729,Z2687,Z3866⟩,⟨Z575,(R u101 Z1933 101),Z3052,(R (R Z3964 u14 14) u29 29)⟩,⟨(R u26 Z873 26),Z2258,Z3427,(R Z4060 u29 29)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1199 32),(R Z2567 u58 58),Z3743⟩,⟨(R u65 Z424 65),Z1763,(R (R Z2778 u22 22) u62 62),(R Z3901 u22 22)⟩,⟨Z628,Z2022,(R u63 (R u57 Z3117 57) 63),Z3985⟩,⟨Z919,Z2299,Z3500,Z4093⟩⟩,⟨⟨Z178,(R (R (R Z1362 u25 25) u28 28) u31 31),(R Z2643 u113 113),Z3778⟩,⟨Z481,(R Z1840 u44 44),(R u63 Z2817 63),Z3923⟩,⟨(R u7 Z723 7),(R (R Z2140 u44 44) u58 58),(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z4005 u22 22)⟩,⟨Z966,Z2367,Z3570,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4141,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1023,Z2421,Z3651⟩,⟨(R u71 Z319 71),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2663,Z3832⟩,⟨Z535,(R u101 Z1896 101),(R u57 Z2926 57),Z3949⟩,⟨Z797,(R (R Z2219 u105 105) u123 123),Z3355,Z4045⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1161 71),(R u57 Z2490 57),Z3710⟩,⟨Z360,Z1749,(R Z2699 u120 120),Z3881⟩,⟨Z581,(R u101 Z1939 101),(R (R (R Z3076 u28 28) u44 44) u58 58),(R Z3969 u14 14)⟩,⟨(R u26 Z884 26),Z2262,Z3434,Z4080⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1209,(R (R Z2591 u113 113) u122 122),Z3754⟩,⟨Z444,Z1788,Z2796,(R Z3907 u29 29)⟩,⟨Z679,(R u56 Z2031 56),(R (R (R Z3207 u94 94) u122 122) u125 125),Z3989⟩,⟨Z926,(R (R Z2325 u105 105) u125 125),Z3508,(R Z4099 u62 62)⟩⟩,⟨⟨Z183,(R (R Z1366 u28 28) u31 31),Z2647,Z3784⟩,⟨Z494,Z1848,(R u56 Z2863 56),Z3927⟩,⟨(R u71 Z740 71),Z2154,Z3319,(R Z4009 u22 22)⟩,⟨Z973,Z2371,Z3577,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1064,Z2437,Z3656⟩,⟨(R u71 Z327 71),(R u37 (R u1 Z1677 1) 37),Z2667,Z3854⟩,⟨Z545,(R u101 (R Z1904 u69 69) 101),(R u57 Z3002 57),Z3953⟩,⟨(R u1 Z817 1),Z2250,Z3385,(R Z4052 u29 29)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1169 71),Z2541,Z3716⟩,⟨(R u71 Z368 71),Z1754,(R u37 Z2712 37),Z3885⟩,⟨Z593,(R u37 (R u7 Z1971 7) 37),Z3097,(R Z3973 u14 14)⟩,⟨Z897,Z2266,Z3443,Z4085⟩⟩,⟨⟨Z157,(R u121 (R u89 Z1274 89) 121),Z2610,Z3759⟩,⟨(R u26 Z456 26),Z1814,(R Z2800 u120 120),Z3914⟩,⟨(R Z699 u94 94),(R u57 Z2067 57),(R u63 Z3228 63),Z3993⟩,⟨Z938,(R (R Z2353 u14 14) u62 62),Z3514,Z4105⟩⟩,⟨⟨Z188,Z1428,Z2651,Z3792⟩,⟨Z500,Z1866,(R u56 Z2875 56),Z3933⟩,⟨(R u71 Z751 71),(R (R Z2168 u105 105) u122 122),Z3324,(R Z4014 u22 22)⟩,⟨(R Z991 u28 28),Z2375,Z3614,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4132,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1001,(R u63 Z2388 63),Z3619⟩,⟨Z290,(R (R Z1442 u90 90) u96 96),Z2656,Z3823⟩,⟨Z514,(R u37 Z1876 37),(R (R u56 Z2884 56) u64 64),Z3940⟩,⟨Z776,(R Z2193 u44 44),Z3335,Z4038⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4155,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1127 u94 94),(R Z2459 u64 64),Z3665⟩,⟨(R u71 (R Z333 u69 69) 71),Z1723,Z2681,Z3862⟩,⟨(R (R Z570 u28 28) u44 44),(R u37 Z1910 37),(R u57 Z3013 57),(R Z3960 u14 14)⟩,⟨Z864,Z2255,Z3412,(R Z4057 u29 29)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u32 Z1187 32),(R Z2563 u58 58),Z3733⟩,⟨(R u1 Z398 1),Z1760,Z2753,(R Z3898 u14 14)⟩,⟨Z598,(R u101 (R u71 Z1999 71) 101),(R (R Z3102 u122 122) u123 123),(R Z3980 u22 22)⟩,⟨(R Z911 u90 90),Z2273,Z3488,Z4090⟩⟩,⟨⟨Z162,(R u30 (R u26 Z1305 26) 30),Z2619,Z3764⟩,⟨Z473,Z1825,(R u63 (R u56 Z2811 56) 63),Z3920⟩,⟨Z705,Z2126,(R (R u63 (R Z3236 u31 31) 63) u64 64),(R (R Z4001 u22 22) u29 29)⟩,⟨Z950,Z2361,Z3566,Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4137,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1020,Z2404,Z3644⟩,⟨(R u7 Z305 7),(R (R Z1603 u96 96) u127 127),(R u56 Z2660 56),Z3829⟩,⟨Z523,(R u101 Z1891 101),(R u57 Z2921 57),Z3946⟩,⟨Z785,Z2205,Z3351,Z4042⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4165 u62 62),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1139 7),Z2467,Z3691⟩,⟨(R u7 Z341 7),Z1732,Z2688,Z3868⟩,⟨Z578,(R u101 Z1934 101),(R (R (R Z3073 u44 44) u58 58) u64 64),(R Z3966 u14 14)⟩,⟨(R u26 Z878 26),Z2259,Z3430,(R Z4062 u29 29)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u56 (R u32 Z1200 32) 56),(R (R Z2588 u113 113) u122 122),Z3746⟩,⟨(R u89 (R u65 Z430 65) 89),Z1765,Z2784,(R Z3902 u22 22)⟩,⟨Z631,(R u56 Z2025 56),Z3198,Z3986⟩,⟨Z921,(R u101 Z2304 101),Z3501,Z4094⟩⟩,⟨⟨Z179,(R (R (R Z1363 u25 25) u28 28) u31 31),(R (R Z2644 u113 113) u123 123),Z3780⟩,⟨Z484,(R Z1842 u44 44),(R u63 Z2821 63),Z3924⟩,⟨(R u71 Z733 71),(R (R Z2141 u44 44) u58 58),(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z4006 u22 22)⟩,⟨Z969,Z2368,Z3572,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1051,(R Z2432 u127 127),Z3652⟩,⟨(R u71 Z320 71),Z1659,(R u56 Z2664 56),Z3833⟩,⟨Z538,(R u101 Z1898 101),(R (R u57 (R Z2929 u25 25) 57) u58 58),Z3950⟩,⟨Z799,(R (R Z2220 u105 105) u123 123),Z3359,Z4047⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1163 71),(R u57 Z2493 57),Z3712⟩,⟨(R u71 Z363 71),Z1751,Z2700,Z3882⟩,⟨Z588,Z1957,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z3970 u14 14)⟩,⟨(R Z887 u22 22),Z2263,Z3436,Z4082⟩⟩,⟨⟨Z141,Z1220,(R (R Z2592 u113 113) u122 122),Z3756⟩,⟨(R u26 Z450 26),Z1791,Z2797,(R Z3908 u29 29)⟩,⟨Z682,Z2033,(R (R (R Z3209 u94 94) u122 122) u125 125),Z3990⟩,⟨Z928,Z2329,Z3509,(R Z4100 u62 62)⟩⟩,⟨⟨Z184,Z1375,(R u56 Z2648 56),Z3787⟩,⟨Z496,Z1853,(R u56 Z2865 56),Z3928⟩,⟨(R u71 Z742 71),(R (R Z2164 u105 105) u122 122),Z3321,(R Z4010 u22 22)⟩,⟨Z976,Z2372,Z3578,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1112,Z2439,Z3658⟩,⟨(R u71 Z328 71),(R u37 (R u1 Z1678 1) 37),Z2671,Z3858⟩,⟨Z546,Z1905,(R u57 Z3003 57),Z3954⟩,⟨(R u1 Z823 1),Z2251,Z3386,(R Z4053 u29 29)⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1172 71),Z2551,Z3718⟩,⟨(R u71 Z369 71),Z1755,Z2722,Z3886⟩,⟨Z594,(R u37 (R u7 Z1973 7) 37),Z3098,(R Z3974 u14 14)⟩,⟨Z902,Z2267,Z3469,Z4086⟩⟩,⟨⟨Z158,(R u121 (R u89 Z1276 89) 121),Z2613,Z3760⟩,⟨(R u26 Z460 26),Z1817,Z2806,Z3915⟩,⟨(R Z701 u94 94),(R u57 Z2070 57),(R (R u63 Z3232 63) u64 64),Z3994⟩,⟨Z940,(R (R Z2354 u14 14) u62 62),Z3515,Z4106⟩⟩,⟨⟨Z189,Z1429,(R u56 Z2652 56),Z3795⟩,⟨Z503,Z1867,(R u56 Z2878 56),Z3934⟩,⟨Z758,(R Z2169 u122 122),Z3325,(R (R Z4015 u22 22) u62 62)⟩,⟨(R Z992 u28 28),Z2376,Z3615,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4133,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1017,(R u63 Z2392 63),Z3620⟩,⟨Z293,(R u89 Z1484 89),Z2657,Z3826⟩,⟨Z515,(R u37 (R Z1888 u5 5) 37),(R (R u56 Z2885 56) u64 64),(R Z3941 u22 22)⟩,⟨(R u32 Z777 32),(R Z2194 u44 44),Z3337,Z4039⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4156 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1128 u94 94),(R (R Z2460 u44 44) u64 64),Z3666⟩,⟨Z334,Z1724,Z2682,Z3863⟩,⟨(R (R Z571 u28 28) u44 44),(R u37 Z1913 37),(R u57 Z3014 57),(R (R Z3961 u14 14) u22 22)⟩,⟨(R u26 Z866 26),Z2256,Z3424,(R Z4058 u29 29)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u56 Z1189 56),(R Z2565 u58 58),Z3739⟩,⟨(R u65 Z415 65),Z1761,(R u56 Z2754 56),Z3899⟩,⟨Z599,(R u101 (R u71 Z2000 71) 101),(R Z3104 u122 122),Z3982⟩,⟨Z917,Z2276,Z3491,Z4091⟩⟩,⟨⟨Z163,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R Z2641 u113 113) u123 123),Z3775⟩,⟨Z477,Z1831,(R u56 Z2813 56),Z3921⟩,⟨(R u7 Z710 7),Z2135,Z3302,(R Z4003 u22 22)⟩,⟨Z952,Z2362,Z3568,(R Z4112 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4138 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1021,Z2409,Z3645⟩,⟨(R u7 Z314 7),(R (R Z1604 u96 96) u127 127),Z2661,Z3830⟩,⟨Z526,(R u101 Z1892 101),(R u57 Z2923 57),Z3947⟩,⟨Z788,(R (R Z2217 u105 105) u123 123),Z3352,Z4043⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1148 7),Z2480,Z3707⟩,⟨(R u7 Z343 7),Z1734,Z2689,Z3875⟩,⟨Z579,(R u101 Z1936 101),(R (R (R Z3074 u28 28) u58 58) u64 64),(R Z3967 u14 14)⟩,⟨(R u26 Z879 26),Z2260,Z3432,(R (R Z4063 u29 29) u62 62)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u56 Z1201 56),(R (R Z2589 u113 113) u122 122),Z3749⟩,⟨Z440,Z1773,Z2786,Z3905⟩,⟨Z635,(R u56 Z2028 56),(R (R Z3205 u122 122) u125 125),Z3987⟩,⟨Z922,(R u101 Z2311 101),Z3505,Z4097⟩⟩,⟨⟨Z181,(R (R (R Z1364 u25 25) u28 28) u31 31),(R Z2645 u123 123),Z3782⟩,⟨(R Z487 u90 90),(R Z1843 u44 44),(R u63 Z2824 63),Z3925⟩,⟨(R u71 Z736 71),(R Z2142 u58 58),Z3317,(R Z4007 u22 22)⟩,⟨Z970,Z2369,Z3574,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4144,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1054,(R Z2433 u127 127),Z3653⟩,⟨(R u71 Z321 71),(R u37 (R u1 Z1666 1) 37),(R u56 Z2665 56),Z3835⟩,⟨Z540,(R u101 Z1899 101),(R u63 (R u57 Z3000 57) 63),Z3951⟩,⟨(R Z809 u96 96),(R Z2221 u123 123),Z3382,(R Z4048 u62 62)⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1165 71),(R u57 Z2497 57),Z3713⟩,⟨(R u71 Z365 71),Z1752,(R u37 Z2703 37),Z3883⟩,⟨Z590,Z1958,Z3095,(R Z3971 u14 14)⟩,⟨Z891,Z2264,Z3437,Z4083⟩⟩,⟨⟨Z155,(R (R Z1232 u96 96) u120 120),(R Z2593 u122 122),Z3757⟩,⟨(R u26 Z454 26),Z1799,Z2798,Z3912⟩,⟨Z689,Z2055,(R (R Z3210 u94 94) u122 122),Z3991⟩,⟨Z932,Z2330,Z3510,Z4103⟩⟩,⟨⟨Z185,(R u89 Z1378 89),Z2649,Z3789⟩,⟨Z497,Z1858,(R u56 Z2866 56),Z3929⟩,⟨(R u71 Z746 71),(R (R Z2166 u105 105) u122 122),Z3322,(R Z4011 u22 22)⟩,⟨Z982,Z2373,Z3579,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4150,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1123 u94 94),Z2444,Z3660⟩,⟨(R u71 Z330 71),(R u101 (R u65 Z1692 65) 101),Z2675,Z3859⟩,⟨Z548,(R u37 Z1906 37),(R u63 (R u57 Z3010 57) 63),Z3955⟩,⟨(R u1 Z827 1),Z2252,Z3388,(R Z4054 u29 29)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1174 71),Z2557,Z3719⟩,⟨(R u71 Z370 71),Z1756,(R u101 Z2729 101),Z3895⟩,⟨Z595,(R u37 (R u7 Z1974 7) 37),(R (R Z3099 u122 122) u123 123),(R Z3975 u14 14)⟩,⟨Z903,Z2268,Z3470,Z4087⟩⟩,⟨⟨Z159,(R u121 (R u89 Z1277 89) 121),Z2615,Z3761⟩,⟨(R Z462 u14 14),Z1818,(R u56 Z2807 56),Z3916⟩,⟨(R Z702 u94 94),(R u57 Z2074 57),(R (R u63 (R Z3233 u31 31) 63) u64 64),Z3996⟩,⟨Z943,Z2356,Z3540,Z4107⟩⟩,⟨⟨Z247,Z1430,(R u56 Z2653 56),Z3803⟩,⟨Z505,Z1868,(R (R u56 Z2880 56) u64 64),(R Z3935 u62 62)⟩,⟨(R u32 Z764 32),Z2170,Z3327,(R Z4034 u29 29)⟩,⟨(R Z995 u28 28),Z2382,Z3616,Z4127⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1936598 ok1936598)
