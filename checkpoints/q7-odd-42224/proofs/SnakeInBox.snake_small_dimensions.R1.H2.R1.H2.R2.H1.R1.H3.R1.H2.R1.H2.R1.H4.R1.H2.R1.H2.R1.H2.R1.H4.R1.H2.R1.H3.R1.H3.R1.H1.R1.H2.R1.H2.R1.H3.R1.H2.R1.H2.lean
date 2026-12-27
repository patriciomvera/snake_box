import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2292762 : Store4 := (node (node (node (node (node (lf 57349) (lf 1053937981860438178) (lf 123709622509721) (lf 3178813)) (node (lf 253969) (lf 104465954168998) (lf 141302345490641) (lf 1597575)) (node (lf 396334361072549896) (lf 106115624272048) (lf 16040943787) (lf 11543273516)) (node (lf 3020202019) (lf 15906513101) (lf 8523833435) (lf 819279))) (node (node (lf 1089541) (lf 4228243499) (lf 122060556427418) (lf 3227975)) (node (lf 3288604689) (lf 4501275802401721630746) (lf 486445941139456036) (lf 85772107743256)) (node (lf 981886983952629915) (lf 11953940561512599404548) (lf 68726792429613) (lf 12214632502)) (node (lf 25841275035683) (lf 1712209) (lf 572022031244836926) (lf 1015908))) (node (node (lf 581639) (lf 3288670225) (lf 123709890863261) (lf 3244381)) (node (lf 237587) (lf 11658900734477227884572) (lf 130857387475110) (lf 92369446043676)) (node (lf 6375612447) (lf 44535120453641) (lf 7449747505) (lf 1597632)) (node (lf 127005875314855) (lf 12470404365078690807826) (lf 3260675) (lf 127005875314855))) (node (node (lf 79791760605864921497911300) (lf 3691405331) (lf 140202833862875) (lf 10201653272)) (node (lf 100615582834835) (lf 106115691372703) (lf 7047258153) (lf 100066832859176)) (node (lf 53328528777233) (lf 1925325) (lf 549504032302579762) (lf 15033172035)) (node (lf 128105521160357) (lf 999917878962077846) (lf 3277077) (lf 128105521160357)))) (node (node (node (lf 286739) (lf 97318390292621) (lf 14564270233) (lf 3326269)) (node (lf 1302673) (lf 104465886920854) (lf 1153045214564942040) (lf 1695879)) (node (lf 972878684850667656) (lf 140750441873584) (lf 8389501035) (lf 117659287601196)) (node (lf 55528357437477) (lf 15906611405) (lf 68726792364093) (lf 1015887))) (node (node (lf 303109) (lf 7449600047) (lf 68725718605853) (lf 3244363)) (node (lf 14026940557) (lf 12752216234) (lf 61029942616135) (lf 102264782405656)) (node (lf 6241361947) (lf 918844288368394372) (lf 7449960551) (lf 12886425658)) (node (lf 56628003282983) (lf 6510223433) (lf 140754602934462) (lf 17046683772))) (node (node (lf 1630343) (lf 106114751783081) (lf 53332690034775) (lf 3244383)) (node (lf 237573) (lf 69823216705591) (lf 57731273498697) (lf 12886179868)) (node (lf 6375596055) (lf 3837319124235667931144) (lf 495455339618631728) (lf 14362869846)) (node (lf 8486322024707295297670) (lf 52232641470535) (lf 3350935) (lf 8486322024707295297670))) (node (node (lf 110512261111941) (lf 1499191) (lf 140202833862815) (lf 11275395112)) (node (lf 118209782161559) (lf 105015911309487) (lf 7047028777) (lf 13087604776)) (node (lf 1335331) (lf 1925315) (lf 974903) (lf 15435874371)) (node (lf 8560081976655523119240) (lf 6510288983) (lf 3178785) (lf 8560081976655523119240)))) (node (node (node (lf 1204357) (lf 792728653582860428) (lf 6376104027) (lf 3350935)) (node (lf 1433759) (lf 106115288604825) (lf 7181475939) (lf 819207)) (node (lf 87421711769747) (lf 680003) (lf 68726792478765) (lf 11543740460)) (node (lf 3020201989) (lf 663631) (lf 68726725247036) (lf 126458199326806))) (node (node (lf 11074084997) (lf 12819226795) (lf 68725718491165) (lf 3178833)) (node (lf 1204243) (lf 4094124077) (lf 4353927054535982596134) (lf 109961363914776)) (node (lf 10537353356) (lf 98531217785703672605851654) (lf 8523735087) (lf 13893058618)) (node (lf 56628540203047) (lf 101553310987325458780586000) (lf 17249059040) (lf 56628540203047))) (node (node (lf 40133852209157) (lf 106114751733905) (lf 53332690001951) (lf 3211631)) (node (lf 47830433718291) (lf 69823216672799) (lf 7047274537) (lf 13892812828)) (node (lf 12819095707) (lf 114912455598217) (lf 974947) (lf 1572988)) (node (lf 26940786647049) (lf 4353854988144777773078) (lf 3326217) (lf 26940786647049))) (node (node (lf 110512261243017) (lf 279253416822489110) (lf 9371950412022486253726) (lf 12214919222)) (node (lf 6715326495144419672198) (lf 140200551866527) (lf 15638003880) (lf 123156577386536)) (node (lf 6644097059) (lf 5436448837) (lf 7986798679) (lf 17046683715)) (node (lf 10994736874783114616866) (lf 5973401625) (lf 3309861) (lf 10994736874783114616866)))) (node (node (node (lf 1335443) (lf 1433647) (lf 4501428942933745877018) (lf 3293509)) (node (lf 1187857) (lf 1531963) (lf 106993846205060452603936802) (lf 1015815)) (node (lf 120407060603027) (lf 1613893) (lf 8389501005) (lf 12214362166)) (node (lf 95119098552483) (lf 1712335) (lf 572024230805094494) (lf 126458870415456))) (node (node (lf 1105927) (lf 1450033) (lf 123709890977949) (lf 3277139)) (node (lf 5570224147) (lf 68723570860061) (lf 130857454854342) (lf 10201366552)) (node (lf 14765236364) (lf 8486430125394151096454) (lf 1076488969238724782) (lf 126456320278586)) (node (lf 96218610196643) (lf 1008921229322191048) (lf 3187075) (lf 96218610196643))) (node (node (lf 40134926016521) (lf 417827) (lf 69825364418591) (lf 3252619)) (node (lf 47832446984211) (lf 106115691405487) (lf 860261) (lf 126454307012636)) (node (lf 14966841503) (lf 12175328519692063703106) (lf 1007667) (lf 1597519)) (node (lf 468400752277356552) (lf 122060287959238) (lf 3260687) (lf 468400752277356552))) (node (node (lf 112710479126669) (lf 531458844581478422) (lf 436900847076180048) (lf 1572999)) (node (lf 2214797335) (lf 106115691389105) (lf 7449960547) (lf 139649252048936)) (node (lf 93469629776035) (lf 7315497029) (lf 8389615723) (lf 13422788680)) (node (lf 129205167038635) (lf 5973286937) (lf 3195179) (lf 129205167038635))))) (node (node (node (node (lf 155653) (lf 1417261) (lf 119311441666201) (lf 3244349)) (node (lf 385041) (lf 104465954168982) (lf 141302345474265) (lf 13422878792)) (node (lf 101165338640520) (lf 140750441922744) (lf 130857723322538) (lf 13087637548)) (node (lf 6778298403) (lf 14027432077) (lf 8523833403) (lf 1695844))) (node (node (lf 73733) (lf 7449468971) (lf 1810525) (lf 3342663)) (node (lf 5436088337) (lf 4501284809600976371738) (lf 468429893160960036) (lf 92369177608216)) (node (lf 981886983952621714) (lf 13758963909) (lf 68726792233005) (lf 126456051843126)) (node (lf 30239321546787) (lf 53331750395977) (lf 141304358887647) (lf 17046683748))) (node (node (lf 1122439) (lf 11215841098488869093392) (lf 14832738461) (lf 3277149)) (node (lf 1946361861) (lf 1564735) (lf 1908841) (lf 94568469331996)) (node (lf 2080595991) (lf 44535120437257) (lf 7315529777) (lf 13423345736)) (node (lf 127005875298467) (lf 1810649) (lf 3285391) (lf 127005875298467))) (node (node (lf 92918464454789) (lf 3959840803) (lf 123710025195679) (lf 10469212167)) (node (lf 118207768879251) (lf 140200686117047) (lf 57731139051561) (lf 102265856147496)) (node (lf 53328528744465) (lf 1794255) (lf 1040503) (lf 15033983072)) (node (lf 128105521160329) (lf 122060220711062) (lf 3326229) (lf 128105521160329)))) (node (node (node (lf 548883) (lf 95119232770189) (lf 123709622395033) (lf 3244351)) (node (lf 1695889) (lf 106115288719529) (lf 1153045214564942032) (lf 14362001415)) (node (lf 972878684850667656) (lf 1597507) (lf 7315742765) (lf 123156845821996)) (node (lf 2751766533) (lf 14832738445) (lf 68727664902236) (lf 1695868))) (node (node (lf 565253) (lf 12819243183) (lf 68725987057741) (lf 3260747)) (node (lf 11879456905) (lf 12752216218) (lf 61029808365639) (lf 12886147096)) (node (lf 4093911069) (lf 1630279) (lf 8523735147) (lf 12482797626)) (node (lf 56628540153895) (lf 53331750363153) (lf 1153061708313116862) (lf 56628540153895))) (node (node (lf 1122313) (lf 106114751766697) (lf 69825498701915) (lf 3277151)) (node (lf 1243008891927805956) (lf 69823216705583) (lf 57731273498665) (lf 10469531676)) (node (lf 6375858207) (lf 3837319128084159971336) (lf 60480119504944) (lf 15033958496)) (node (lf 1384489) (lf 47834326425623) (lf 3178761) (lf 1384489))) (node (node (lf 92919001391241) (lf 34638307680279) (lf 140202699612375) (lf 11543085063)) (node (lf 100615985488019) (lf 105015911309471) (lf 7047028777) (lf 109962437656616)) (node (lf 2617548835) (lf 1925339) (lf 8523800679) (lf 15436636262)) (node (lf 8560118005452542083208) (lf 53332287348761) (lf 3178789) (lf 8560118005452542083208)))) (node (node (node (lf 1597573) (lf 1062946280693907620) (lf 6241869907) (lf 3178821)) (node (lf 1695903) (lf 105565532897432) (lf 6778806307) (lf 1106020)) (node (lf 102815008792731) (lf 811075) (lf 8389501029) (lf 139649520484396)) (node (lf 6778363941) (lf 647239) (lf 2089087) (lf 14362312790))) (node (node (lf 13221568645) (lf 16040452267) (lf 12839366271999406604316) (lf 3244369)) (node (lf 188435) (lf 4094124061) (lf 4353900032388126785574) (lf 13892780056)) (node (lf 14765236378) (lf 98531217821735768159698950) (lf 110621361574202983892762670) (lf 117660227125306)) (node (lf 88858040197222780681601030) (lf 123709085556937) (lf 17249059008) (lf 88858040197222780681601030))) (node (node (lf 40134925950981) (lf 797232803100295312) (lf 69825498701855) (lf 3285391)) (node (lf 30238650343447) (lf 11732412989545260630046) (lf 7047274569) (lf 117658213859356)) (node (lf 14966579355) (lf 8560262138234951729288) (lf 974899) (lf 17047224446)) (node (lf 468400752277372964) (lf 4353827965996922093590) (lf 3162383) (lf 468400752277372964))) (node (node (lf 86321394720901) (lf 531458844581576742) (lf 1843297) (lf 12482723847)) (node (lf 7895918115861830975622) (lf 140200551833775) (lf 1925227) (lf 11275108392)) (node (lf 3615787041520735256611) (lf 6241787981) (lf 7986798647) (lf 17047249022)) (node (lf 10994736881380318609451) (lf 6510288969) (lf 3211559) (lf 10994736881380318609451)))) (node (node (node (lf 1597587) (lf 3288719399) (lf 14967087323) (lf 3342661)) (node (lf 2214731785) (lf 34638710399019) (lf 59930162520133) (lf 1106044)) (node (lf 120409073885339) (lf 55530505183301) (lf 8389500973) (lf 13087719478)) (node (lf 95119098552453) (lf 1695943) (lf 572024230805094462) (lf 15033401440))) (node (node (lf 73735) (lf 3288719401) (lf 14832853149) (lf 3342675)) (node (lf 10403111059) (lf 4094009373) (lf 130857454854310) (lf 126454038577176)) (node (lf 1302559) (lf 8486466157489704943750) (lf 1144045712696787118) (lf 12483264570)) (node (lf 100616656707747) (lf 941365585509941392) (lf 3195139) (lf 100616656707747))) (node (node (lf 40134926082057) (lf 417811) (lf 105784551419033653416149022) (lf 3187075)) (node (lf 47832447049751) (lf 106115691405471) (lf 7047258185) (lf 10469998620)) (node (lf 53328528793629) (lf 1695949) (lf 811091) (lf 1695939)) (node (lf 97318121824421) (lf 999917878962077846) (lf 3293455) (lf 97318121824421))) (node (node (lf 95118293049477) (lf 105015777091735) (lf 436900847076180000) (lf 548871)) (node (lf 1677910025) (lf 141300197744825) (lf 8255299691) (lf 100067101294636)) (node (lf 1351717) (lf 7315628109) (lf 8389615707) (lf 139651399532616)) (node (lf 102816082649251) (lf 15101272279) (lf 3309867) (lf 102816082649251))))) (node (node (node (node (lf 286725) (lf 59926403964965) (lf 15101272265) (lf 3277117)) (node (lf 9961593105864873607174) (lf 101167352037526) (lf 9445746397716005191888) (lf 1695751)) (node (lf 118757524684936) (lf 140750441922736) (lf 1941613) (lf 109962706092076)) (node (lf 3020234789) (lf 15906480325) (lf 68727732019293) (lf 15435874383))) (node (node (lf 2483101701) (lf 4228243495) (lf 68725987057755) (lf 3162443)) (node (lf 5436219409) (lf 105015911211163) (lf 486445941139210276) (lf 94568200896536)) (node (lf 1286173) (lf 13490495621) (lf 15906717900) (lf 12214829110)) (node (lf 56627600613411) (lf 5436448841) (lf 140754603065566) (lf 15436054630))) (node (node (lf 1237127) (lf 97318524526761) (lf 1008927827197264028) (lf 3342685)) (node (lf 237593) (lf 34638576148527) (lf 7047274597) (lf 100066027552796)) (node (lf 6375596059) (lf 3837319128084159971396) (lf 60480388137040) (lf 1572943)) (node (lf 127005875364007) (lf 14765719748) (lf 3293443) (lf 127005875364007))) (node (node (lf 92919001325701) (lf 499749) (lf 140202833862871) (lf 10470088732)) (node (lf 100615985504407) (lf 140200686117039) (lf 860233) (lf 12886278184)) (node (lf 10625473221738958618640) (lf 1925327) (lf 974951) (lf 819267)) (node (lf 6789194545579406164104) (lf 1777753) (lf 3227927) (lf 6789194545579406164104)))) (node (node (node (lf 9518817198302440767492) (lf 130304007577765) (lf 1008925627905540248) (lf 3277119)) (node (lf 1302663) (lf 106115288719513) (lf 1153045214430691536) (lf 14362402902)) (node (lf 118759605084296) (lf 565315) (lf 68726792478821) (lf 11543543852)) (node (lf 6778331173) (lf 8707854109071898083468) (lf 68727664902204) (lf 17047347326))) (node (node (lf 4630814725) (lf 16040468655) (lf 53332555702301) (lf 3293515)) (node (lf 14026940553) (lf 104466155389082) (lf 61029808136231) (lf 10201096216)) (node (lf 51131384602653) (lf 56630687899719) (lf 8523735143) (lf 13087752250)) (node (lf 30239724199971) (lf 5436416017) (lf 140203706269886) (lf 30239724199971))) (node (node (lf 22541129293829) (lf 97318390276241) (lf 53332690034719) (lf 3318163)) (node (lf 1237015) (lf 69823216705567) (lf 860263) (lf 13087506460)) (node (lf 3468267126628559306774) (lf 3837319128084159954952) (lf 59380607877168) (lf 1572964)) (node (lf 26940786663461) (lf 52232641372183) (lf 3211529) (lf 26940786663461))) (node (node (lf 110511187435657) (lf 34638307581975) (lf 8265145767599913156766) (lf 11543830572)) (node (lf 118209782145171) (lf 140200551866551) (lf 128108608430249) (lf 13892911144)) (node (lf 2885984291) (lf 1053962173398220994) (lf 8523800663) (lf 1015875)) (node (lf 8560118009301034123400) (lf 5973401673) (lf 3195173) (lf 8560118009301034123400)))) (node (node (node (lf 1204359) (lf 1062946280693907596) (lf 8255152219) (lf 3195205)) (node (lf 1695919) (lf 101717040758936) (lf 7181492323) (lf 15435874311)) (node (lf 120407194837147) (lf 1614019) (lf 7315693645) (lf 102266795671606)) (node (lf 6778298373) (lf 778319) (lf 69827243663423) (lf 139652339056726))) (node (node (lf 11074117765) (lf 12819226791) (lf 12839492372788972978204) (lf 3342673)) (node (lf 221203) (lf 8389107771) (lf 4353927054535982366758) (lf 117657945423896)) (node (lf 120956816408716) (lf 127008023060679) (lf 140203773485287) (lf 123157785346106)) (node (lf 88859811084653856798556166) (lf 123709085556881) (lf 17248813248) (lf 88859811084653856798556166))) (node (node (lf 22541666230281) (lf 450611) (lf 69825364451415) (lf 3309935)) (node (lf 47832447000599) (lf 11732696719070832476190) (lf 7047274537) (lf 123155772080156)) (node (lf 12819095703) (lf 630851) (lf 1007715) (lf 13423370312)) (node (lf 468396903785332744) (lf 4353854988144777674774) (lf 3211535) (lf 468396903785332744))) (node (node (lf 95117487743109) (lf 531458844581576726) (lf 53332690051105) (lf 12483354682)) (node (lf 7896026205551422750854) (lf 140200551833759) (lf 7449976939) (lf 126455112319016)) (node (lf 11208532131) (lf 7315529805) (lf 7986667575) (lf 117661166649416)) (node (lf 102816082665643) (lf 53332287234073) (lf 3309863) (lf 102816082665643)))) (node (node (node (lf 1597603) (lf 4228259887) (lf 14832853147) (lf 3162439)) (node (lf 3288473609) (lf 4501284810151336230954) (lf 59930162520101) (lf 17046683655)) (node (lf 120409073868947) (lf 55530236715013) (lf 7315497005) (lf 13893025846)) (node (lf 92370051022980) (lf 1827023) (lf 572024230804963390) (lf 139653010145376))) (node (node (lf 188423) (lf 3288703017) (lf 15101305037) (lf 3178845)) (node (lf 10335994003) (lf 8389107757) (lf 1071984270166769830) (lf 10201563160)) (node (lf 2214846487) (lf 1646665) (lf 7449976913) (lf 139650460008506)) (node (lf 127004935774371) (lf 6107619411) (lf 3227907) (lf 127004935774371))) (node (node (lf 79790579942186610048679940) (lf 3959873587) (lf 105785658223678075989245982) (lf 3219847)) (node (lf 84023517438318590189256710) (lf 140200686117051) (lf 7047258153) (lf 139648446742556)) (node (lf 53328528793625) (lf 1679555) (lf 811059) (lf 14362001475)) (node (lf 101716168335497) (lf 122060287959190) (lf 3326223) (lf 101716168335497))) (node (node (lf 112711552966797) (lf 105015642742935) (lf 436900846807679008) (lf 1597447)) (node (lf 18143619768329) (lf 141300197744817) (lf 7449960491) (lf 102266124582956)) (node (lf 2751766563) (lf 14027432133) (lf 8389615675) (lf 14362992726)) (node (lf 129205167055019) (lf 14564384969) (lf 3178801) (lf 129205167055019))))) (node (node (node (node (lf 548869) (lf 97318390292645) (lf 15101272217) (lf 3309885)) (node (lf 1187975) (lf 855785096552431766) (lf 1013431976714764496) (lf 1105999)) (node (lf 118759605084310) (lf 1153027620231119024) (lf 7315742821) (lf 13892943916)) (node (lf 24741763391493) (lf 13758931085) (lf 68727731888189) (lf 15436734566))) (node (node (lf 4630585349) (lf 7449468967) (lf 53332555816989) (lf 3195211)) (node (lf 11879456909) (lf 104466155389082) (lf 1892455) (lf 100065759117336)) (node (lf 4093878299) (lf 13758931077) (lf 1957999) (lf 139650191573046)) (node (lf 30239724216359) (lf 6510223437) (lf 140754603065534) (lf 139653412798566))) (node (node (lf 1368199) (lf 106114751783085) (lf 1826911) (lf 3211615)) (node (lf 204805) (lf 34638576148511) (lf 7047274597) (lf 102265050841116)) (node (lf 4228112407) (lf 3837283095438648967176) (lf 60480388137008) (lf 1695936)) (node (lf 6715398561535624495238) (lf 1761367) (lf 3326211) (lf 6715398561535624495238))) (node (node (lf 110511187370117) (lf 4026941476) (lf 123710025162911) (lf 11274616839)) (node (lf 118208171548823) (lf 140200686117023) (lf 860201) (lf 11274838056)) (node (lf 10625756950164884652048) (lf 1794243) (lf 974935) (lf 1597540)) (node (lf 8560118009301034123428) (lf 53332287348809) (lf 3277079) (lf 8560118009301034123428)))) (node (node (node (lf 1106053) (lf 130303739076749) (lf 1794139) (lf 3309887)) (node (lf 1433735) (lf 101717107875993) (lf 6913040483) (lf 15033491552)) (node (lf 1269787) (lf 581699) (lf 59930565189677) (lf 126455380754476)) (node (lf 55528088969221) (lf 1695823) (lf 68727664771132) (lf 14362116182))) (node (node (lf 9463472261) (lf 11745452199) (lf 68725987057693) (lf 3342667)) (node (lf 936845489248239752) (lf 12550750362) (lf 4353927054535982596166) (lf 13087473688)) (node (lf 6241624093) (lf 98530627489893313900199942) (lf 7449927727) (lf 12482895930)) (node (lf 56628540137507) (lf 6510223377) (lf 141304358772929) (lf 56628540137507))) (node (node (lf 22541666164741) (lf 106114751766673) (lf 69825498701911) (lf 3309923)) (node (lf 30238247673875) (lf 69823216672815) (lf 7047274569) (lf 109961632350236)) (node (lf 10671579287) (lf 128107668906183) (lf 1007735) (lf 15436611686)) (node (lf 26940786663433) (lf 4353854988144777773126) (lf 3227913) (lf 26940786663433))) (node (node (lf 110512261177481) (lf 65425170161703) (lf 9371954918371161129118) (lf 12214255623)) (node (lf 118209782210711) (lf 140200551866543) (lf 15638249672) (lf 117659019165736)) (node (lf 6644080675) (lf 1679437) (lf 8523800631) (lf 1597564)) (node (lf 8560118009301034107016) (lf 48934106505241) (lf 3227941) (lf 8560118009301034107016)))) (node (node (node (lf 1335431) (lf 1062946280693858444) (lf 6241869851) (lf 3227973)) (node (lf 927837191354318982) (lf 105565532782744) (lf 6913024035) (lf 15436144742)) (node (lf 102814874558611) (lf 1630403) (lf 7315693613) (lf 12886392886)) (node (lf 88255274378863047984037892) (lf 909391) (lf 69826438225983) (lf 15033204832))) (node (node (lf 13221601413) (lf 16040583343) (lf 15101305051) (lf 3227987)) (node (lf 679955) (lf 68723570860077) (lf 131407277777095) (lf 123155503644696)) (node (lf 120956816408716) (lf 7896134315035445444742) (lf 140203773452463) (lf 12483067962)) (node (lf 88859811120685952352403462) (lf 123709085524113) (lf 3162371) (lf 88859811120685952352403462))) (node (node (lf 40133852274697) (lf 483379) (lf 69825364451359) (lf 3342703)) (node (lf 30238650327059) (lf 106115691405495) (lf 57731273269289) (lf 10469802012)) (node (lf 14966579351) (lf 745539) (lf 1007699) (lf 1695811)) (node (lf 468400752277372936) (lf 122609976533143) (lf 3244303) (lf 468400752277372936))) (node (node (lf 95118293082253) (lf 531454995955236886) (lf 53332555735073) (lf 1572871)) (node (lf 1253401) (lf 9371810785588483047582) (lf 7315742763) (lf 11275305000)) (node (lf 11476983971) (lf 6241755205) (lf 8523849851) (lf 13422592072)) (node (lf 102815948431523) (lf 6510288921) (lf 3326247) (lf 102815948431523)))) (node (node (node (lf 873787397950718084) (lf 7449485359) (lf 14967070875) (lf 3211591)) (node (lf 5435957257) (lf 4501284810151336230938) (lf 486445941139456068) (lf 17046757502)) (node (lf 981871590655615122) (lf 11953832472922519257092) (lf 68726792429645) (lf 117659958689846)) (node (lf 1368103) (lf 1958095) (lf 572024230268092478) (lf 15435874404))) (node (node (lf 319495) (lf 3288702993) (lf 15101304989) (lf 3195229)) (node (lf 204819) (lf 8389107741) (lf 127558852591782) (lf 139648178307096)) (node (lf 4228128799) (lf 40136939708425) (lf 7449976881) (lf 1572931)) (node (lf 100617059377319) (lf 5839151123) (lf 3252619) (lf 100617059377319))) (node (node (lf 79791760533807327459983364) (lf 3691405347) (lf 123710025195735) (lf 10200743943)) (node (lf 84023517546408279781031942) (lf 106115691372719) (lf 7047258185) (lf 94569274638376)) (node (lf 53328528777241) (lf 1794253) (lf 679987) (lf 14362894422)) (node (lf 97318121808009) (lf 118761685827734) (lf 3178773) (lf 97318121808009))) (node (node (lf 918828891648401540) (lf 855785096552431766) (lf 436899747296051232) (lf 1105987)) (node (lf 2214797321) (lf 141300197695665) (lf 15906726059) (lf 12886310956)) (node (lf 55528088969251) (lf 14832771277) (lf 8523833451) (lf 15033172047)) (node (lf 129205167022243) (lf 14564384921) (lf 3326257) (lf 129205167022243))))))
set_option maxRecDepth 524288 in
private def p2292762 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17021e0c659078117be32c85ee8bcb19642f246218cb21882313c65d0c4d16ee32e85ba8c5b197431f46158cba18522e9c65b0ba5187632d861c8933193c24c43c18c6e0f022edc63b0781175e31c83c086b318b41ac40858bb602122e9c5d3010917162eb8084801b171400645c18b8200322e3c5c70019202e16e880a90c700f443147c980761f223d9c5730f65019e2048066910b131c4124821862e208240bc25d102d09261458248836f00fc0db41b3807e06ca0dac03f03690f0618883c089330c4c24c4533872e14ca22ec39508b9116e1ca845a86430c34190431f861a0c7a030c03b00c1017e01d805e80bb00ec02e433380820cca198c04106610cbe020832e87630e441d840df807a037a06ec03d01b90eee17685ac87330e641dd43b987320ee2079c04501e503d602280f481e3011407841c9845e072229cc39f0a71071e02381c688df0e742374329862a0ca229dc39f0a7511c61ce847088db0e74236433b862e0cea19bc317066d0ce618b8338846708cc442481d873a20723e8c0450fa1242e2968909891e12c2483c2e3120b16bc183490385ae0c022ecc5d9010924062cd8547047616642a3814b048220ae41582d291ff035413b48fd81aa1cca2ddc5bb001923ee03181e491f30b0c13988391187067c46148f78a5a166a47ac1ab03a923ce189856091e3111c2d648ef8fa604ca476c57d056a1632475c25504e523a623985b091cf157425045eb81da0a0a2dbc00d032e16dc32d85ea91cb1d340c686e491c7093404b48e1822e0aaa46fc1f705512376152821091b7111c1ec48d981de0a0a46bc28d050523561c4838b0429234e022804705111fce14787f291a30114023827e8ceb1cc433a48cf8aee162a466c28d1197039414148c9857e0ad436348c7819a0f8a45bc8b704e9231616e82a888b3116422a87d4918713043c348c186560f7a45fc5270b5917a62f4808482cb02140b285e98ba6196c2f448bd8a6a169a405c5af101522ee0d5852d096922e615f88888bdb065c2f9865d0bd90f8619a83e0916f033408348b5819a012c08248b3819a0412458c2d5105720ac04245d98ca61762457c2950601211e2b18846915b063438648ab84aa20e2454c41d0555229e2b385690e3d2296161887b0d3e1f9439e48a385860c12450c2dd0609227e1488308913b09543dd489b83f20aa244cc2c305511fce141828101ca1fca0aac155012d225e20d83d89087158c42147cf8a4e1f3a16fc2e105be025a44ac193030a1bca449c66909d61a0a3f1c18510c90bd612887e285e70bcc17a8096912303a4085488f80d602ba446c3a90a99222e28d8590911315dc2c746758cea025a443c0cd088e0f72442c5010401220e0cc81f7042122060fb817890ff045c099406f80de07b243ec3bd08920f3a43dc5770b3921e603b813890ef196c2db800c8c2f196430b48758436151a439c3a90a95173e32c85ce90e315f4437c42f0b1d18be317835890db063426e81d890d7095413b486987560d2a3f6c2b50fd92176025885c90cf0cd425c486584aa20b2431c0d3019e16fa430c3a90699217e22383e290bb067c0eb485b81aa15d413a42a782260a9a42cc32d0965215e1278247012d17f612185fd010917562ea808490ab0cb4429c48f095d21460a98122909f07041404845898e2112426c55b0941212e1d4847e909303b414248478ad21c9a314c62906b120fe05d883e908b123c28b84a0908715943d3464384720c020c3c18703b118ae32185c386b2170c3154841834e0b14139483f829e048a41ec55509411f0615882570f8120ee27483a9069520e62b981ab04e520de01e803f04ed20d62b685770ffd20ce26581ab03a520c60d584d703a920be16b82aa905b0af4133482b8bb2194c30648298a261632413c00d019616dc32d85de8c4b136436b435381ca025a033c067064a0d4a2dcc5b90c4a0d62412c48f0941208e1d7854c90430cec2768336903f15dc2c6481d82a6107c23745a18692027c1a2459f8b42153c2cf481b8b060a7240cc5530ab2167240bc56f059209d240ac5590b1d204e406809705d7044c17582aa901b07d440648118a5a1512407c33507c5189e3138358901b0ba4154480b88d216a2404c2ef05e2025a403c4650b5120160cc81e4900707dc15747e585b21f92400c1f505b20aa23ffc44f0b391ff617682828ff70ecc24647f985ca0b9c04b47f783da05d40f747f585ae0a0a3f9c1bf012d1fc619a83de8fdf15dc290858c8fdb15f42c747eb83760a123f4c2e30b4d1f9e00f8315062e0d4a3f2c2db012d092612481bf03d91f8e12480968fc3123c26384a28fbf0cd425f47dd8a2e136425247db881204222fcc65d0bf11cb63968675003d1f660a9811e8faf0b242ce47d5810a0d642ea865d0c4d1f4e087829e8fa3053c05d80f08f9f111c2cc47cd82a210823e5c3f10ee91f2604280610ba6196c2e547c782260aaa3e2c5730962157413b47c380ee085a2eec6230b9302142e485dc8f83061413347bf857a1ef60c98266839305dc0e447bb831a099a2dfc00d010a16ec32e85d48b7b00342df85bc8f73095c13347b7801a0d642de86590c5117f62e9865b0bf90da61b4801e8f6b15d406a83eb07a51ece0d8852f09611ec61e8855f04e91ebe1d3842d08fd1eb6213844908f51eae26c84cd0f3d) (ReplayFast.packedGroup 6 0x39414347db81c21f6a506c0e907fe0f7a505c2510601276e21782bf0a2616424e7c57710511cbe339872b0e5e1cec15f88150306065406085bd0eaa147c2868629085310a44ed4815857e099c06080c90ab2096440a85bd0b1a10a421889ce941320b42ac858c940f109c225847890ef21dc309831e940b0afc40f493192620f12448c07108120a3c4484a03851e03940854a01818216f21a3c34d068e0fb419949ff8aba1eea4fec2670aba128a4fdc1830b7927e60c684a493ef136439b49f5813a027c2a649f3813e026c23e49f193060f3a4f7c8390356157425849ed82d6099a4f5c5790a2216324f4c25510b5279e0b181008b7f069c0d185be81e3055c07848c184ee12cc06688c093c715cc06a83ef065a278a4f2c9970ba9278e13b89e18abe0f4a4efc99704ed277621289db8af6163a4ecc58f0b1a0dec212862893af114422487d493ab155424f49d38baa02fc2dd49d191ce099a412c513031a20924e7c50d0c51273626e818d03a5272e28485790b192726298852b0fa9271e0cf84b4938b133c196834a90a713142b5852d10a5242e262890a90ab15b42968854938715542c549c1875211f24dfc8f70aaa12ba4dec32d096926de2bf89b6929b141c4a649bb863a1d8a4dcc52d11ee167c2bf8924936f16043ea43db819a0f6a4dac55b095d26ce2c08598923b0ebc48e43eb81aa0fac42d855f07a126c619583d4935f0ea4274854a935b145c2a349ab84a20c224d4c7150afa1c924d3c27704e617040a385e701b926962dd89a38c3e0cba4cfc22f133d268647088df0d5d267e0bb8200933b0cbc31086288bbb12c425781a90bba0cba4c4c5590b350d4e14682df05020a0c0e283528a1f143c4c4499b877a0efc3db4999831208f4419499784be09842dd4995863e18542e64993889e11e24c8c56d089e16624c7c51b0b19263607687f089f313e42b042c5858e0b142e2498b80fe04e23e1c24f0f85262624889368eb704f40a4847a84c7098c3ad4987844e087c0e949858922127a420c25d108125b612e80d312d9260e2ad84b2930318a424985bc92ff09044b140df81be04024bec2c90b3525ee0ae80d302012366295859a8c570c0446c8856886718ac21949798a32162a4bbc0fb03a925d641b866e92c3124c4b0497385c6201a0c3c04f030d244e139891304e925c60ec816b03ad25be0db81d692db0b1c13a496b8ca214ca4b4c2e30501259e3c5801d0026006c357496584720c124b1c2d1059e17524b0c17f0941257e0b0847e9257153449583af0ba900960e9802503ad257607f81d892b7016c0ea495991e6097438c4957892e12ca226c44d08f525562dd85f29283160c0a489408bd304fc0a0859c82cf17a40b34953872e0e542cc48f3862223ca4a8c58308a62502495c54d0a8e0e9c495494f8b060b2c298859a92971bb44a5494d8a2a18a24a5c013003a006c32649498c460cca4a3c447128b14b42b585989287141c24884a092830b342ce493f83a6067c25d493d86120c0c17088569277067c0668288922f004c48b48ad830a22b249cc92d0b4d24de0c484a0926b1c7400e8013003619b2499c58311ed24c618c84a2925f08f428b888c845b08b429c492d8a4e151a495c52b0c4d1ffe2b687fe91ef15ac47b49298b8a188419849278ae606ac265848f096524660098918924b112c22987d49247016c27481d89243013c0ea491b8026246a48fc56f034e09ca48ec3a70fa917ee27e81f1801a17ec0f8491b8036007431f4919803a006c396483b80b620ea48bc01d0036196248ac05b07ea20ea489c1a70346218a488c3930bba0cca487c5170a9924360c481d8919715bc139484b8f2e138437840f5829e02ec07a41dd833e09dc066810503ba041a31bc5350a050c2e18586370b7d06ee0fb8199037605e2410c2d7051a0c0446588568f97092c14883008ee7226c00d476f8cfa0fc432e476b8ed61f2c358476b87da0fe435a4767823620ba3b1c25904b616f21b3c36705551d7e17682a880c7018c05742a7848e093c153475b892615823acc5130de50a9e3f282a7012d1d562c8858d085210c42bc86288e83043408183ff01e91c6e360818d0dad1c0e12a827486cf04741b346e983ea07dc31c80968d9b1d1c0fc80130e8e07dc0fc801b0cc91a3e1f9884a803f1a3c00f46af8d361ba233ec6610d5d19b633886cc8ccb19e433e465d8d1a197232dc6970cb5196633286588ca71a4c329464f8d3e193a326c6690c9918fe336863e8c771a0c31d4681873620821b6c68906d918de34386368c2300e4308431780920c5a185c67f0615072602381c886770e6c19d433787360cda19cc39b067118e6344863886670e4c199433187260cc2197c393065d0cce187833286630c3c198432f861e0cba1b6c68106d9007600e836c8027004c1b6401b80360db200fc763003d1ba63b7801e8d5f1abc00f46cd8e36007a33ec741003d19763af801e8cb71dac00f46598d9a007a329c767003d193e3b9801e8c9b1ba400f463f8e06007a31dc755003d18e63ad801e8c6f1d6400f46118cfa007a1b3c367003d0c5e18b801e86170c2c00f435d86ba007a18ac315003d171e30885c68c13184430445ff8c2217fa2fbc6110bed178e30885e28ba318442e843598c9a0d62042c64d01090036326800c8c33193430c45c18ca6)) (q (ReplayFast.packedGroup 6 0x1e2c2be87570d0a095c15a8a6505420a7c4e58267005205b4463c22103e11ace359810f06c6024c4638731024602c43c5857d056a095c4bf82a104420a7a53ac57d14470ad4414497f8f1615f43ab868504ae0ad453282a104ce272c06388e782da07c2463c78b09ce1acc3ab8685071e29ec511817b14ea1e342b188cf0f0602fc53888e712c20ddc06385bb10ee29a4491897f118d29ee3c58a798a261e0a53bc5bf04ed288e3c586b309ce29d43c685770ac60a64342839b06c60d941ad839f10ca1c1c40f8747057e245c08b8a2304d20b5c48088df0a5a18e43c3807b0982067c13281d30472149410b4a2386b60d8c1b2878b09ce1acc53a878d103e0afc48b81170e8e233c43287070ac6072c342838f0e3a1f4414a8255118e0b0c46f86390042288c3be83f101aa09dc0d186430a8e1534295859706e6266c1e84a75873a0e7c1dd871d0ad2095446382c30b5921963c5839d073e061415e881f0f1a0eec432871c94e704bc095847a94db18e4513c07b027128062ab8944838f124c0b9417782ee071a463c8c710b61df22e7c05f0b9e17124ffc1ab04e11ba615f8a268d131a24049808b0c721ba40cc821287970f2c25948c787360e74463827491cb086c0ea48e385ae0c0a465c18d03a9221e500862891070d8c1b2839d06b60e7c2be857712320eec3c64809816609da17bc59305ed1d161dd871c8c6f098406782768aa70974465450393561f941814279831a1e7a138c2790aa609c211ac4f1097d083e2ae855104e50836443859c81af005c0fb820f04060a640b48125046a220444188df0586083410a85050a061a643c4876d0f42138431b87a90ac6200c4fc855513fe166c01585310ea20b0416b87e50c06181439280990b7a176406b87028c6f23143a8450383ee083c10682150a0a140c47288ce8a0708d4440820f1106005c0fb88df11c605e40bd820d042a141427382c302d2049428187530ebe202404c874d0cee1d1439f87170ad2095438189f9016600ac48988268a072314281420d83ee08d44718179041e005c53682a7041a29cc09c8423088629d431b801c94eb1d4c517874c94e7005c0fb82a70ea1238e11a8881041e220c00b81f7033e05d41088239054e27343a6420f841e237a440c1bd1101220e00b81f711061bdc0fb86f3042a0844282817b09b2238c281c50311cb108c09c48e3918a1b92441c2a70dc908d611a88de90070854108850502f6128211ac20f002e200c0a8823511c6220a11ac20f002e07dc11a817b04220a9c4724235802e07dc11a801703ee083c2828215054e1d3400b81f7041e141410a82a70a261d4211ac235098a23143f288790846140c3d088850f49140e2c585550aee12843d142358dca1d3c11a8750846f10fc2434235904a1d32107c1f7002e29b403e8077003a1f9440482af02a2204c17b8235046e083c28144c5898a1374268879e898b1bcc26286f494e3144c252486980b221a2465c2c9119529be064876294db046c4014a6b8b02112c2cc853d08f129a6273805b1246075444284a512c208ec18e8a678b7617cc0db4a6584ae0af41508267040a1632531c2c310f50b662ce82290b3107f616c81fd055124d6221843b126929860fa82108457046c155407380e604e20aac04306120c0c11580ab02a9297e28f8a5d88561642486c18b02fa16f2440c1991101138e271890c94b7046c2104a598522295e0358102948b01544f349ef80ae27ba4cec30f1339004600a801092a7011c02484bc9203254c480492f89d224ba4f2c03b13c927be1fa886893af0c3452249c9872e272248ec39112390e561ca89d68f6315d43d845bf807e16fa1f5c57507d518462b989ee88b30e5422c430b8c220c2a492c395124926d62b889b4933b0e544ce414f8516053a52ac28b14a92096268882490ef0c3443b499b8622266a438c2b910e12156262885491f7093447d49118082244248dc7071235246639889188d030124340433b80920cea19cc049067128d609c813300f6045c32740758f1a004c03a49e580aa013c4f2436783f20aba103c437087a007208ec31d032a128a03ac78d003a006c327403180ea00c410380ae8023047400c801106d60d9c51a82ae899f133c19689b5936a0f4a47dc19b11f51f7e0e084ed0fbd2676227844b1339295618189ab05bd0cde024833694a70b5c1404a51837e0ba41404a4f81e60a0a512c4cf0a5a2892526c1bd0975292e07683e290b30eac23e44c98992123c42c4a49943a2762523c3ab0699291618d831d0f6d290e2bb859894830bb42d34a3f8a2e064c4424285808a011c142498393060f4a51ec2b505621c4251dc51b103d03ce05d80f2829f0b5c1418281037e0c041288097029e20ba51cc52d132128de2bb88f6946b08c41004a338a262212518c56f12c61754229859c945f144c467490b8ad6242a079c14f01e50d3e25d834f098128b620483c4945711842d4419d802200640ce41eb83ce02ac0f548e38456238a514c2bf0ea1289e2bb886e922f1b4448b4a25865a15b422784af0aaa166211ac231046a05e2511c39b073a0f8a510c25504cd287e05f802b10ed28762bc850d0b191486290819311ce20b250dc521057a28660c984d913a1285e12a8a1585761ef2509c6290bae15fc2b04a1183820a12507c3a908f126062488980850f) (ReplayFast.packedGroup 6 0x2842019c5b5006615942b4868b0b5e02b43c889730e4502b62b481c300661a2c2da85af0ff611940568725046e153c4148720846f16bc23280ad0e4a0ad415e87150df60b74125830481df0afc36240ad85c616a2019c0330a9e02b43a840ed89821a0425d40ad90521d32019c813114a16d40e185630ea61fe4318863907f61f9423283fb07b207041ee80ed01de00cc2d682f304f6093447d8237062e02b44024033887e14dc25b8097049a08dc01980ad062e06640f447338f260ad439948a58ad21c5a425c751056a1ca2403c015001e005c33245b58386153c2da88070aca15a4391879f0f4a053c5118738829f0a2c0a7804714a51e462b285670f21201e2b485b50d16070c2a78807018a212c36287211052219615a82bd10ca1c5437d824b033601ec10881f9126a04e2432c2b5057a1c5437d82dd11022384336484b812a070a403c5690e4a070c34580950b691fee453809583820b8c04a45b58d16070c2b285670ad21d443a787490e2e1f7c3a1874d0e96137c2b487170a9e16d4414851307520ad42a287290a4e29023bac4e509b21dda345c563108e1fcc0e1884303820a2c529873d0a9e1ea415a820790521e8a0e1c5630386215c10380c50d821bcc37c85690dc20b8c2a7882914360ad436f86e3113623843b3882f0226035c406864d1296234c04b8551888601ca103c6f70387215c0e188650aa216bc3ba85650ad21a2c17188a70e46119421b82070a6a1692103c43d07f6081c009801b062e0f623bac857038615442d7877505c6229c23283fb09111dd642b81c30aa22194345c5af100e15a42b385650b5e28ac453868b0eba1e443c7887f031a212c05f87fb114a1dd22a8c1c30ac61e8c2a8843f018a1b722a8c5630ace1e541fd8550914b144c534455189c206342a889308ff710f420287fa90cb070c42b88a50b5e159c2b48864914b158c3d4489585661b6a432c72512e61e4a425c0130036007432e483b8036004c00e801e87770ad413341c38776070c3cb884b0d65070e1dd856503861e7c27086b283870eec1fb88650ace159427386b30d221d940e184f10eee016c41d832b0666031c05f84bf0c3e067c2dd817d03a9070e2b484e707ee1acc39085670f1e153c1fe83350fca26341ec844708d6070c1e284230b1e162c23d847904ca150c4ae41c386460c9418a81c3003a221e29a84c0907f006c00e8314877721943cd83bb018a1b6a1ddc7a109c206342b3879310ae15a439282e307ee15943d285510776128c250871106f220fc3bc84f100b620ec0ea832b033e12fa41fc319024a1a6c34c876d067a0ff419a8a1f0fe20f644c683c502d211ac1ce8369113601ec41f81309107006c00e80130cb521fe29a87e890cb158c3d484e70f461ace2a886b288ef11dc3f6432788860c9a42bc6e50d1315443a8874d031a13843444821864a0f12409c5650e9d1fe62b387488fe7158c3a947e5808a01241ef478d828e04023c3c3190f0d1e2e161827e8f0f108c1e24503912a22b436f40f181e20f6222ec47f08221172045c08b0a05035e04580d682ab022c0aa42f581160bd2103c08b040d053e045814e8f07022c52a435381160d4a315c08b0c551df6045893c8027022c009401b8116006a3b9c08b0ee51d5e0458856854f022c153401d811600723a3c08b10410b7e04582de85e7022c179474581161fe2398c08b11491c7604587f28e0f022c40946ed81161f9204bc08b012d1b4638982bd0f511ace0c686898a261282342c07d11aa04e231cc751057a1bfa193c327078918c651486c88067066c0f480330789182605f85c6877715441dd448389ba12821ddc51709ba24da1cfc36b07390dce23d837308f90e7636d84430876259a1cdc09f0a95022e045878a871f0ebc4af43658c120b021b1c5c70c450256145828081170d8c045878d012a1d1a1b1c57d056a0e721adc0bf018e171a045c74701160d941ad87830a4a144c40f88cf057a0afc15a84230e0e1b44398824b027201ec43f868885a70afc414408b81161bb204dc09b0699022e3c5808b0e6215f4169408b87761c7412a856907360e7c47c808b05550b4e15a825701161e2c1b1836506b6163428c850904ce1fb40be818b08460b4c3c587570d0a0e3c21488868777022c3c5836306ca0d6c3a383bb056a20bc48c43bb8f16220c1ceca790b190b4e099891681630b0c15540938a3210c42c8408b8116024a04ac36506c60d6c48c839d073e0b742d6409381260d8c08f80b106b60d9448b897f12321e2c3ab8685071e0e741cf82bf139610a404a878d07761c7412a8267121a1d5428c8628812b1e2c53c881e81170d941b1835b12fe24643a2839b073e022c38e8095058622ac46188ea812b0d941b1835b12fe24641698707073a0e7c2d6809485a71e2c28d8864812b1e343c5857706ca0d8c1ad897f1232045c53d858b0846237c536408b86ca0d8c1ad897f12321d1c16b836506c60d6c4bf8919073e0e741dd878d0f16220c1348745022e1acc27381cb0eae1a141c7809501160a3418183010b6208e41298473050603a43be84830f0e14b447b89451202152c0a584550a3214241ac85b90c1e18c41698083044a26f41d8448389ce0a040cf81c303ae18e4025807b021a120c09c4745873a0e7c2b185690e8a1e324bfc10f06c6024c14c81230162))) (q (q (ReplayFast.packedGroup 6 0xd8a11bc56509a60cb411b43e782c6015423f80a503b1083e22183231459014e275856703560cb41f38a7d10fa12d4228855d092e12541078277045203640294185857a061450448c78fda15f412b89cb017e163428c8433082e0a84463829e8f731ee43a64aa19542212a504c51b14112a8655086388f730634270875114361ee437f8aa10846144c5364aa38a0a27e2550c0d7027204cc03d81170cc92a7e15a8a9d8afa095c00e87ed143a16341bd8433093a2a6e209856090a3107c4284a99803a095c2c18560937f08ec12085d881c7038c1ef405390d21f542ea83a30b76014c1a5499b877e0ef44cd89d7137d037613b8273028e037227ec2230052206c14f859b09fa05b405a81f08bf7088c01482c9102e154c40d859b016605ac2fd483f864a0c8c41f4895919222523fac31f0c3217d22b6c56d0fe92a5e2fa81b494ef14bc0d484b480b301644ffc24103ad279e164820c92fb160c4be49e580ae279a3dcc72910961ee24b6c25d12da29da4aec4d712b912c60d589ff099609dc11489e4846f035425889b5046e0f52319c6170c652a5622783d4828b0b3414f81450b392a4e4f58a918b2210ac3144a1f8a52287a547c25703260ac41334a8d83f20a9c10a4a8b89b229c2544ca490b1a16f424e896e83ff07fc154429d8a261e52111c2cb053a088c2cd4a878a7e20ca3cac7950b192a161e883cf01b602b2532c23d14c92a0e2cc859f043a26da540ca1d13d61c3253fc65b098e194a0a4c1490e0529f62b3832d09a612ca3c6c13f0f1929ee1bb849e92df02dc2b041eb83d625bc0f34a79888e0f5242fc85f138120ee221843b107529be314857b13b116de0b585b693f706544fd47c78f8e025a536c9c3094129a62aa848293c3095412b8714896315d44f04297899a12c2141c2970505299626e818903a5298636d84410f351f6620f87d883e7005c0fd8096838f07cc0e341b991d6128a0bcc1b902f1126e2b0849b0b15295606b86fa905b16f43b18181105929064cb85608cfb0054007867c946b09cc13a81b1035e218a1f5c44f07d528ae38780d706ce196a514c25d10b528963e884208a23148c288862e91bb23740984a1f892a12ba4f0c0d513c108362c1820d102d284601b83c493c3278442d4a0f877a0f4246bc05311ad2806221843b06cd27c6020803f0965195e2fb8656937f147c24f49bd83820a22453c30d0626229c3b2498d822e196a4c0c13d0bd2156413a48138a62069c4094143828a050c40c827487b715cc1ed49358afa2992265c573099523462b3893490b3007442c43e78ae20f9a315c8d10c55247e167891e8ff315ac3fc48d58ad62352475c3131301133e2b884ce9087035c51a44cb8996210a056c041015913262b884c88d030a343404703803a1c0a117c01d11d500de1c3803682ef08bc0bb498980d607924bfc4e703ad25ce2a3854b06ea0ec24b8c99704e925be1228096927724ec080496992e225ba4afc30d0626127a088c117022204ca4aec05b03ad044621c844106cd03ae0758111017924f6035810c926b130419583d292630c3c18984ae908b06244224929844a12c231ac5d10c6924664f98100922f1d8c1e085609213185c18f48fb8b76173403048f98b02112c2ce47fb86ee1fea46bc0590b7d235629689be833306640de81e891a7064c510409b813611f22edc5c70bb5230e15c88289153144c3a648a789b2128a452c24514c10f9e1f384d7065a27c2432c44f07ce283a42cc20d0e05215e3b6857711e5211e1548847055d1fe629687f8908f054408f41c5834607121b3c11706ce006a1edc1ab09aa12d43e2832b07b5210e0d58908902726241394805804a017a138c03d007e09c201bc03706510d8e1b183308ff70dec252468981421a222cac5610b2a12c23fcc4b10aaa25123faca0107a1042614781088fe7289431d47958ab2099a3c8c14707a11d760898130812b030404a470781d2041a359c37910ed1a26052847c8c8706fc0f241b38b7617cc0d9406580ca040a2a8c30f06221d7422783ce8a9f11441ea4393807a01041ea41c38086070a0e2c0b3104d03be0b08858812b243404a40ad872624a204aca6f04cd00ce0e282e90511007600e87910aca15a439180330d7603a44218643102600762b4801d0f2a15443708721012a1c942a785130b1a219407740958ad21c5c00ec0ad0f2a00cc2a7868903820254171828b04fe03a435e86b9003a20a2344c0ad0aa21e5401986a301d21b94321c2e311ad16d61a485a100b902b62a887950ace00cc35a86ef051e07044b487f8812b02543fc80e9015a215a04ac7950aa200cc35180950d5515462b485510e4a15a427386b30e4115462a886890f2a0b8c14685b501d209fc0cf84e70206012c32181d68b6b159c3c9854f0b6a20a43c745b58f2a1a241718551051a23442b385b501d2235a2dac7930e660af43a387088aa300cc3ca86890ad21a9c35e801d0a9e20a435c401d85c60ad415f82bd0d521a84352876701ae226c47088d3002619f42a887068027004c00e85b48f2b158c01986bf0ace1e541ff88470ac600cc35f85670f2a1fcc074828d020d1a2e1eb85ac8d0303a43fa45b5803619f218bc107021a039c035809685e7004c00d801d0ca509ee4548a5a846f0b0c29384470b5501b6036810c838701b404b40ad851e) (ReplayFast.packedGroup 6 0x442222c9e90221097e00b81110cfa27a400b800f002a007c0888569043219f406a8285078e10341a783d108a21ed419e867f0072097c34b84450cd2291402789de888b012402384ed097d097e00b800f002a007c0888569043219f406a8285078e10341a783d108a21ed427e867f0d0e133434984b10046097c19e8687044a12b43e4809d0735097e13b87c504be098412e822908890d3e08885690432005c0078015003e13f4327833d01aa157c1df885b04ee0b0c27f844708a20f2430581630202027404f834f011229fc45f89b4869f0a141a785270d26195e26c854a8c17089408882190cfe1a1c01c85d30b9617ec08080230b7e01822fdc687044a00e42ec860d08ea0b543f6869a89ff04442b482190abe216c06a8277044a0ef41df855b002e003c00a801f067a0f5427f81ab035e17dc2fd80c7061517ee33f80390f1a008c47d45f782c624622f6c885005a127a27fc225067a086400b800f002a007c33f86870662188c31085f709fe06d40b5869309b2253425044ff8c42188c11281110cfe1a1c01c8a45034617142e3804f0f190d3e023834e89fb0cf408880d5089e0fac54a83d1059e0b442af855704ee264425685270d2e02b44a98a4509da19a2142c2850fca1a3226dc81d08de106c09944458cfe1a1c01c88b105aa058c3058101004616f2142c017001e005400f81c90cfa0a1422281110ad208644f480d504aa09dc112867f0d0e00e426d855707a21144224869b0fda15e4458891d02c611fa26dc2850d36162c2898692888b04442b4821913d2035412a8277044a19fc01c844f05a211e41e88557077a2644295891c850b005c0e4867d001e005400f87e50d1a04442b480d50846023c0468087002e003c00a83c50d361a4c12a89e9018a031c3df82770586196431f82850cea08ac15481f906da0e1c09c42858222095433f868700720ad41dd857d02d62a2213cc0b307a108661f28049002e003c022801504320f7c3b7421987ca0726021804502090446088869b0cf20ad412b857d0ce2011c00b800f008a0054144828505860b8c146869f0cfa2224062842311de1962088c671011e02340438047002e003c02280150cea0a2416b866481131e9404485fb09b60724391825504ce00a4504817b04aa1114088874f003a1a5c0e5829103ba079427f810700d6146c28980cd012e09dc10c816b0bda06d20e4c7a5011217ec26d81c90f3204443a7828d120e1e9c4e7879e8113022421187a509b61d3c0e487990fda222439c880b0f4d02263d284db088a07243cc874f003a1da434a86570f4e15dc13c873904ae196c0448723059213f41334089811204443a7869705be233232dc2790e721e940e487990e9e111432b87a70aee2a9213cc1c90f321d3c22286570f4e1e9426d82db04f228ec38742798f4a136c088874f0f9609e43cf46578b5e11a424445fb8e9e1a5c17a87570dea061438744ff89b607243cc874f0b1a207c51689050f4d136e0e484db0f31111608881c9080e1e62119c6570a6505be2d385a902de08cc154416f80321f6415541118e9e1e940e4879909b61aec06286d9088a1c3c0b781110e7111160e4879909b6111437a86bb018a1b6421f87a50266043c34b851b131e24d440f8a2d0e721e9c08985af05ea0c12262c57d154911163d281c90f321e143b4869509b606144e5870f02de1ce408886d90852024c04a862882230724088879882df1aec12b857d018a031c0e4801d0f0a1da434a83bb0b1a163c4e585190866104c2b0816f118d10b615e8a3a883b21341e841c98e9e072437a84c5085a108c3c287690d2a1e940c285910fda272c2c7870f0a0a146439c857b0cb618a404a86d88717160c2fd427f851a0c0411c875701ca040c42e827e839307243d242138b0613f20e4c42d084607243f687388393131421684230392222c38741c98e9e131427f86bb110607240bd829d0f3d07261258291085a11cc34b82170f56084c1c58445083a20bc3e581c913121bb2441c4c5085a108c28285908f57092c3e587ab11b913fe3a784c5140e1e92262c42d0e9e108c34b87a5057e0ad415e86d90e721c3c3d5898d0a0a0e2421d8883145613fc153879f042205ec0cd84c514d92636216874f0f4a0afc15a82bd0db2263439c4a83875e09042a64a07885a108c06286d90fda164439c85050a36263632d870e8f57035c34b8aaa84f3144c37a82790f2910b63d2874f0f561e7c28985210e1e2a9c3c287690d2a10b41328279032a060c41489cb0b221bd4516842b0f961edc05f86ba885b1eac3cf85210e1e10b436c83bb131a1ce2432c5c5155e1f52216c79f13b61e92077c3a9140e2194227842d08fa03bc0ad89c91506152a4b5caa71396207c2c8842b0c4e25aa0f7c071052207ba557c9fb12852a3616187ca94030c24181824f0dd9196e06b86971402110c21d865b110601ec546498d81ae04cc513898c8777095c1dd47c78dda20043e34aad940204ca555c07700f61bb4470865a9553095c1504917803a245a553c57b084a162a0c3c23d030d204e16788128faf160c3eb4aa5856e263a53ec505119d277e19880ad0c3e069c4ef4a2d8afa15dc39c82dd0f4d230e2be88c2941309e437a44db8f4a0af415f82b50e1e1b6439c8111887e035c51381110cb50d8e28984db093d03461e883cf01a2)) (q (ReplayFast.packedGroup 6 0x8d21f7c57515090a7e2be829e846f0fbc11b42238b06088a398c13f02c905162c1814489db04fc4c044d789da1cc21a7c4d7069d1cb62b78812836700fc0d941438ade050a391c4d114ed0166274805887eb0fd44f2471d852224f2071c40301c5121e2b787d685330a6444a447388122082206c47308190ee623983b888df11cc237446d88e611b200fc487003d122e245801e8913122400f4485890a007a246c48d003d117e22f801e887310e400f4437886e007a1fdc3fb003d1006200801e8817102c00f43b5876a007a1dbc3b7003d119e233801e8903120400f446988d2007a231c463003d1186230801e88cb119400f443d887a007a220c441003d0ece1d9801e887f10fc00f4407880e007a2d7c5af003d1016202801e8e1f13642a2470b8616021a37ac01d0b311bc650e8a908db30e8c215847e88b3166c2cc82cf08b10cfe3f08831067e249a36ac18d10291a6e2898a690b15007e34d879b003e0afc15a86d50e6a035c36c8a270e151b6634d879b003e0ad439a82bf0daa1d2c41d81f90db223143ce46d98f36108c51787968d6f09540c6801d017e248c2dd824112c6244a00fc01f0de21e6c3cb85b18a2606343ca42a7854e0842094c24d048a025a00fc79b003e1b542d88735057215f40e5869b04061dfc3b0858d0a261464284858f085218a42f782b90afa0eec06481290db2065a2d8c74b0d36007c36a824b0b62227c35b45b1803e1b543a5869b0b621f2c35bc0c50d6d16c62d8874a803f1c3c39a869b01ae1d2c12586f5003e066c03d8a27042207e441d470f8f3623b43cb85130f351c2e00f86f5822e2ab2376c51313f61e5236cc16d155118ce1b8831f0c660ec235dc527039100b626c858d0aaa127c25080930eaa00b4484469f857a1fba34dc79b0e16286c3cb4697857a234a2d8c2dd0b611a5615384ff0412044c09a40e38616038a349c3fd06691a360c987dc821701ac08546878a2e2862341c2cf0a6221d4117467f8aa6205c0da80cf12a919f64488017141919e612b82b304cd19d626782aa8ce3067c1404669819a1c0a330c29105fa0a1c17a42358a5a133419689c70469196e00e897c8cb30a3c25b460b83ea025a2e7c0e5012d07ee0d58255003a09dc45581471066232c10e809d0b9d05e60fd817884ff094444741f385fe0bec15480af03e5006600c81f701ae211a007c00f04fd17ee0078a008bd3003c3e34539801e20fa0f5c00f03d50c5e00783168117003c04542f5801e0bd229bc00f0f050cee007833a8a6b003c3be44ff801e1d5a18ac00f062913f600787e686d3003c1b442a7801e0a9a1aec00f06b913be007874685bf003c16f44ed801e1d1226dc00f0e39133e00786ec812f003c04b4417865e255a1bfc2b10afa16343f68935082e1442018c00f06fe0e2403d81130eae1a1410b81f50062025a260c71514aa1b1225fc4530bd211ea25ec3fd07b1129e11e8546846b0cb4269852d099e03343c588d481e303c41ef422d894e08b2044c235011112ee4de80888973293404444b7909e02220ccc199011100ce0198088896322f4044447790fe0222222c887011103b6076808887c30f8404443998fbe02221c3c80f01110db6440808886a7219c044433b86a6022219cc93f01110cd63f88088837b06f4044430b866a0222142c5370111097e29a8088838307040444219896e0222100c4ed011107362538538839313040444111897a0222047c4bb0111021e25f8088808b12e40444043894e0cea01cc4a709dd005e2538338802b0c14181824b0529003e022800f002a005c01c8111008619640478087087e04e40e4867d039a0fec34689e90586086403f836104020aa210cc111002e00e40078015008619640e4867d008a07341fd868d13d20b0c44d830a839b005c0078015008619640e4867d087e04cc08d81390222021c1e287e5070e1a341b6807f13d207e444c41c9880e0722022c017001e00543968045007211cc33f86870d360eec15a8a9d0d25011601c8043808601140628661080e0412046c383073101260d58296808f074c04e81d480731a6c40381110ad20864142825f07fe1a342048683002e003c00a801f04d2023c04680870092011c021867f0d0e00e40e682bf056a0af432c86750c7e1d04148866900a61a5c222830b110e07e439882a886170c2c09c813300fa046c1b644458092011c00b800f002a111c227864f110e0c2c09c8a5b00fa0db20e6c807022215a410c8255050a097c1ff868d08121a0c07b8017001e005400f8269011a011c021867f0d0e00e41338029088a1d0414886691126014c0be8697104e02dc0598277039a23442938872888b044412a8267002e003c00a801f088a060c349444582220954133802908520304217858f0af219fc343803901261eda185c43b08860db212fc11104aa0c2c0078015002e007c12f868d050a0ff434182190092011442f434f80b623d2185c0170cfa03e400b867d01fe086400b800f002a007c33e81110ad209d413b834f0d06097c112868d02be19640ae8163011a01243438039008a031c05f830b035e24441f1869309b6137c2c9834b116211dc34d434f84be1a341fe828484bf005c0078015022215a410c801f0cfa0a141e3840d09fa03541a783d104be04040b18451022203542b48445096217ec13b44b184aa) (ReplayFast.packedGroup 6 0x81613286d7139e1b6a05bc45507a101d600280b70d821b6c3648569040a09ac15e86c30f960b0c03a84ce84d70a442b48205103e146c361824b0602101c38e84ce840b095433186cb0d8e232416483bb11da206c1028212816f001436b84e103961c6c12a80f70cc61b2c2b484071056068c36d857714e20c6401583c5104e108c05b849a8137036402cc90d0b8900162b483e9089e095442b809b01ee016452186e9000a0b44167826912ea03bc215842504d6108c13c8aa10d9109e61f4844f000a0b44167856904d209544ba809b01ee016437480ef10ae290c215842504d6162415e842305920b0c2c982790b2623a418282390eae139c4fb86c10d2a1b7a135c26b04cd09e614888e9060509ae40f802909ea18bc2f180cb016e09e202cc0050ea2026c12a83e90586113c2c9837b00b21b6c25588e906060a4437b820f831a1e8202cc09b07d2113c00282d1059e15a4134825512ea03dc09280ef084604e4164873b0ea20b0c1e3826b0132083c19b877900b2067c13683d10aae1aec4c840598b260162107c20f08e6268403f426b889e0b4416780ef0e9e05943168373086a0ef44e083ee81df13340b2847a80b3016447486f705220c0a04dc4a90dd215a42278a4304d209544ba8857000a0b3c16883c7079609ac19e83a3081a108c1e28319089e0fa427283a9013603ba135c3e909521ba41e586a1000a0b2435486ab0ad2113c521826904aa25d442b826b013217a435c87bf0d4909ae16782d1089e09ac0b2887d06e627221e5c56907d2113c2548a430a4e001406a83cb10660f5419687ee895315a41f4844f0d7a035441983d107aa067c2ab832b1322149c25681c887d71ee436443cb889e03542fb83d504d7113c13582cf05a202b41f584a9095a0f2a1d1c005059e0b4422783e90ad2233c23d84cd08f213d40b283a301aa283c3a544cd8ce211ea255ca7304cd04460cf826d13620442077c44f07260f1c2a880ef0da109ae2af826b07a10f2e1e5827687d7113c2ad83eb079d0f2e1e5859487d71554255899086f7001422783e90ada133413687f8810b01c4204810c800b0fac22783e9078e15a413885510f621ffc2cf881901b603642ab85810afe149c13983cf033e089c19584ad02222474261847906f6174c04283ef0f32172c2fa8377069a1e6c02e800503690dee227856907d21ffc2c08271078e15442cf857f0f62036c40c8273044e155c1e784ad123a11e423e819f0a4e0cac08884c3106a0dec4f98161069a0ddc31e4671814611e21bdc081089e0fa41e385510ffe19c42ab85810afe0f3c48e833108f2187c313837b0a991b460b289c08ce3113c34445c38ce2242a20dc5c30c95105e18c8407087e0f121b3c7950a1a099c4fe89bb0fa90a9614581c114a509ee15a82bf0da21cf401886dc8417035406985c50e8e188420b4209932e25c413980cf034616ea03ac703019a2962018c0d700620d841b581f906ce193c03d82a702f6066c3d187a90df2210c211869a8063210c0188209071201d420d827b0e1e04c2104c03104161f0c267883b055a082440a420b854a00c4156820b102900c608d807501ae045c018864e9077035c10b807b11c2193a0c7c18f124120ce00e886a906301544ff482b84aa232c45a827690431a7440ec51305b6060c0ca84d90d0b0afc2c685550af215ec24f859101820ddc3c1887685b70afc14e42a58ea6133c03b82db09fe2054152811b0d0a01d240ac1350876110c03a481385ea0944089867481d7038452b80eb012d203e28989c306c5202e0cf808e809b090402681d8890b111c1d08484900f146c2a347f1813215d23f7c19f065607223f3c9990eff08f40c484d90a2e18cc2a6854703b2261c28784a507520e9c0138533063e186432a4615847a062426c85170c661cb42a681d9126e12941d483a7075e009c2aa831f0c2a1dfa319c4d90a2e062411e81d9094a15344fa8027068618ca3f2c337008918f621a85b90c791f7e23285a88ec700744fd849d04b625ba24cc01d0c521d8c1ac879d093225ba3eec41f08dd1f5e18f86f18c2e18a21dfc99500c1014619683a9138a0f4c1ea8051077e11442de85c487230e4437847d5872229ba36ac3910da91ade1c886b6805b0e4401641fb872207ea077c39101dd1f261c8896a86ff0e441bf47c787222192029c39100a51ede1c8899a8f6b0e4454947ab872226fa3d3c39112991cc61c887308f4b0e444b6479f87222a7a288c3910a211e761c887b683730e440dc4575872215d23cdc39111ad1e661c889b68f2f0e44475478b872220aa0b2c39102c917f61c885fc8f130e4452447858722284a3c1c39113ad1e061c888148eff0e44518477d872226e23b7c39113b116fe1c885be8ed30e444e94761872222c22eec3910bb91d5e1c8892a858b0e4416241678722059a3aac39112251d3e1c889628e970e443ea4433872210ca1acc39106b116e61c885b88b870e442e146278722189a317c3910c5d17261c885c88bb30e442ec45d587221752042c3910109174e1c885d28c530e4431445c5872217123a3c39110c51d162a9827711fa1aa2387c077099d0e5e454875087231e043c483970722144c38744bd861612f23a0c4650b491ce6205848c8e6b15bc1c544598ade1162016c513005915d62b98a34841b15bc10642358ad6)))) (q (q (q (ReplayFast.packedGroup 6 0x144c26f82870e0218e4022870913d20b0c03c87130b5e0c1411c893880f3035415f85130ad2233c132894309421fec219855b016d011638882bf0d8618e407086fb00421a942b4870d0a2623b437e8255018e137c380866b07f604b448d836f064e06cc2d787130aee233c022801f088e119c43d89450b320b0c293852b0866104c2b084930d6e1b7c17a83010266045c31f84b903c2078c0bc809700f207ca022c3830902011409a41b38912123422383a1076a153426b8964825b0fec22f8a2507b901163e883dc8043038437d8569050e1394388833d00420cdc38487010cd61c3428982e1025a101c1e2831906c626142ae8555008a149c2a283a1074a0eb422c8713003e168c2464045880e038437d8569008a07240ee84f0825b19ac07086fb0ad20a1c010870909ca1c44170851301ee1c0400283a9111a2a9c2a2821f025a144c272880f0366261421581d0825b144c27280e10df60ea42a28701111a087c3e48aa7000a0c6c09684910a6607461ac8654825b0c6c18e851309ca038437d8569050e0ea42a2888d043e19ac25081d105fa270423c868905d604b406d816485fb038437d85690e0219ac1e482fd014211fc2c3832984aa158217ec451072a17542bc8a4085d70ea414380e10df615a433589c107a211e4344812d0abe1cc413a41d18752151410f834b13ea074402e85cb0ba6036c2a742e1891e13241968363035e287c18c831d078a1edc20383d310fa03643c141b3893e2614247853280430ffc19e866b0e1a137c38882e10a260f1418c803706522a2c01081830d0a06ca170c3ff078a0dbc19e82870e1a1c441ff83c70e020c6401b837d05c2137c407851306c60ea42128985091e0d14314862106650b8600f84650e2615dc17042878e220bac1f98423087e1c44361828711721c4a175c3e5067a0a1c3898577078a1c3401b82e190520afc0d9428787da1c241f983e5067a11941ec8017050e16bc37f428788ca1d0412f8489087a10dc48d428181c21bec1fd84070e1208dc352427d844a06d2130c7350775096e2bc857b0c510966011802903a90946130880883db151c0f68544849320f441440498ad20122116c74f0ea906fe2cc859b05a2116a0d9c1390d85053e275895a80df0704100806e81c3053c38986ff003a09a433587110e1a136428988ed119e1bf4211822d054a1b7c28189f903661fec18c8527078a091447481bf01c2238a122c40507f608d627887e4845b15dc134866b146e14b44a2814b1202151c2a2821d03db02942fe41b38aee0074476890082cf170c25b414f82ce053c0d986fc83b7144c38641cd865a1c220a7c14f0dfd059e0b386ff0e0219ac36f81cd0dfa1c440ed891b0ece1b0c0efc2bf0127024c04a41db839a1bf437f85030e1a0dac36f84e705c61c0433588250a261b544fc869b08ee097c36183770b5e16b417581bf08da1a0435241cd8dbe1c4451e85b10e19059e37f81b30dfa053c37f81b30dfa1c440b3836f06c20b8c36f875f133e0a0407081bf8dbe19ac386850301d3144c07441b38e2205d651e857d10521c320b3c1670e19025615f8429012a272c31441678dfe16bc3f4852705c61364388851312ca151a0a8c0bf036609644f6412184ce27f44e8825904b600ac35941098402059a075c4d1117503a605f84dd01d212944b080c710ed03a628984e9017e25844fc8943154e1e0a072c1ab1065038614686a5030a1af205cc0b901aa0f0205ec3fb07bd01be14582e105be0bd4037406581c20a3c07487eb006a019433288490bd61c1c0df81c10806005c05e406581d20a3c03240bd851e1c1c20080e901d602f45258151083e1f743fe812081c300d43a44043848a190a01ac251006a077c1478366806b0f2c084824904a20d94147867d0086038401a819b074609e406680e505ea025c0f68063033e09f40ba83b906be0d8423681cd0b5905d60ba83d50f1d05d617e87050eee1dec34f82348213094414781750fee0bd4170828681c30424203804301c20d9433e825106d219741f081db045a19843f4837a87c3010c14781ed033e03841b2867d0cba18ec17e80cd0745042602180e106ca19f414781091406033417a87f703da18ec32e819f05f9010e1b2867d00860384147840900ce280c27e82f50fed0f2e1e5828f01090f5651f8708877b0ef41e940e181c20e8a1e5c03906c90e8e147810284a3094429b437b8fe6193a17ec3ed065a134c2b28982846b1de41f6823484a30a3c128830105be01ac0f2827d0205094612882fd09b508d63d48779046a1e4a1b3c06b05be0c021b2c36500d60cea1b2c65905c614dc14788e904f3101c08642058b1e137c215858d0a1a0d9c3b1876e83b30de41ba8344837b0edc04b417188ca12220b3c1bd0e15027e38583e1033e0334419407580ea1a8406a83f102ce040438182d10cc60b3c05f80c7040a0764360825504ce20cc40b86cb0ad2189404f81710dad027e04e809f00ae152c36785270b2e14b4100811082e317142e985bd0c0205c425085130a2e0b020b3c00500ea1a8406a83f10e060b4433182cf017e031c10281d90d8209541338833102e1b2c2b480ff02ce028405186250a9a152c29385970a5a13d41e88111077a080436786d7069a0c6c289851704d70d9431741d98d4220cc36585bf00aa040405084e703b1) (ReplayFast.packedGroup 6 0x944413428184a2269a121c4cb0d710116247852d0ade214c3d98171065e011431186210bfe1e9c2a28547075e090a129c23d135908fe2e6805f0baa2394436423784ba158210fc54d043e15120a6c4d10a5a0ea41d783a702e205343fc859f0b3206a42aa85570afe1e64257862703c2268a0a6c4d10a5a0ea41d783a7089e114c2ee8495124a2674391414388a60b443ad814309da05320fec43903f908b60d584dd031e20c428989610e8e08ec297854683ff15cc46041fd94c2259a0f9c4e511190786228879083b710945358aa6838f10ac4bc409d8752189c3a5861f066616841a5809d004e071c0bc41cd85b213342ea41b18a6a0082028c32d13de15c44f180d5035e06c402841c78a2622320dfc5770b1615142cc8423090906f631085c482ff0a440bf41b38dae1b6c289857d053216320bfc30306120b9c17a4179861a1bc419040a380ae0d2c051810082ef0fec1ec4175838e189a070c0e108fd05c622589b281c3104423e40ab845224a2053c3fb13cd02963da858d105a15640c8826680f318543f34073847e208a022c52d065e188c31080451022151c05283a70b920b443be40458a1614744ce89b30c5100be11e890e805b062419e823d0a2e28fc278886d005a0ce429383430a9100b60c984a4804300b4382804509ca1c4401081710dfe00bc352866b02e901160b8802d0e0a1c4421f8021147a1bf437f804500e6029c16182dd00f21c4a053c17111c207fc31f40798aee038437d825502e21bfc01786a50156216c42c870880e710fc0998073014d00b6388802d00421bfc33582bf0d8600bc352807902eb1c340638513154e0586132809f817e29b4250842b0f2d00b6016807989b21c32016c711013e1c2401086ff005a0fc4352802f02c100b607086fb0e2205dc0168713013e1c2401086ff0e020afc361802f0d4a01e4386402d880a1c440ba86fd00421bfc07085af05ba00b404882bf0d8600bc182830305ea0a520bbc711004210fc0b0409f87fa00840b880e10dfe00bc51e86fd013e05dc181829510260c120bbc0210dfe28f437e871105860b74389857701c2216437d41718d86008415f8710813f0084388809f02c30afc361409f8dfe027c38987110042038401782b50dfa0b7447080f106161c341328a3282b727341288259048206ca0a0c4e70a5a056a04fc59311d20f1c37f80e10df615a433585af0e221c4c2bb809f0986050418582010dbe1c3428988cf02c2149c0b8848710f61bf416181c901c205dc15441718616236a0b0c5990b36151c0a584110f56192c0df41418986038437d852d0282056e0d58178828314b426180e10df619ac3868513146e0b4416781ec813f027c37f85af0e26050419588530e1903ae2b480ea8283027c1ec86ff0b5e1c4c3888577128d027e37f85af0e261c442bb80e10df615a41a987cf013d040e0ae82d10205025627085690356132c4938637065e187c10485bb132e08a40bf8277008e082a016c489091a11a40de40218e22025407086fb13960954133802900420cf437f87010cd61c34414802d03a2060c2bd86c306ee1e7401780bf0d4900863888021084602560ed85908043078438980950e0a1bfc07086fb00421a940a085af008a12c412f82c30b4a27a423287088283038437d87050e22008435280bf13960954133866b13ba1c340c1878303a102563888705050e078438980e10df6095437f87010cd6099c4e580950b5e050401086a5017e07f20a0c7050dfe078438980950b5e0ea438880e10df60a1c26989cb0e0219ac21181f30b1e16443478479005e15542bd851902821b0c3d9862702c2175204ac71101c21bec382828709a6272c12a82670052078438986ff0e0219ac0b884230b1e1fb42c8857b0dfa144c28c862f0c520b742e88617064207cc07b802f0d86056c04a87df039a16d20f9c71101c21bec382828708461644289825504ce00a428c87011396163c2bd86290c2e0c8433586a5018a07cc21f86c282e31c4407086fb0e0a0a1c4e5825504ce078438987010cd6008435280bf02e207f60f9870d040a060c2bd878283e715a426980bf04aa099c01481d110c203ec02d85b704ed05c607086fb00421a9411b8709050205c20adc0e10df619ac1d4868f08f205840ad84470b5216941618527045e22ac2a581b10bf9078638881e10e19078e2dd822c83c3038437d82550ad21c0433581dd8aee207c286851f04ce22243b1849d153618a20e8c51309b227542c641c789f613e20d9c255106608bc0a385d50b8a17e42dd89fb038d0556402897e8207034c0a18453029902ae07086fb080e0fec35289e90e1100be3358103005e0a4436f80ab084600841e283190e1a22b42708121094a162438840ab805e0a4436f870d115a1a6c38840a7822607f404b402f805e040c01083c50e0a0c94191806d131500be0178103020e039c066810d01c21bec21f843b0886246c381883302aa0b0c0cf830105ea02ac36f88e904a606ac142868b088900be0818107019a043407080f501c21bec38182c3026604c41808443014e00ba081c4090e0a0f0c010407f8cd2040a017c02f00fd05e63fc844707b504d62be82b5040904b60ae844c808b1c4401086a50e1a137c3358513008a2a0441489d1017e15542bd81830f060d8a022c71101c21bec01086a50e1a)) (q (ReplayFast.packedGroup 6 0xea411085150e9606b43ce430f861e1b5a18bc1b305561b1a04ec52b0139096636481b30d8e1b5c12c82a5051628fc0cd830085fb0b440f6425981ee1f4436286d705fa0964187ca1b0db5096636481b30d8e1b5c0cd830f0dba01d436983fb07ba0f7c20f87d906560844429843d066a0f1436d8319006e0e1412c8a8a861f05bc36442fd8dae136436586630db6144c55380bf02c21bb41c842eb81b2151c10d821d045d088634185fd0a9907762b182b504ae0772085c4070522042a0b7c16f0441037601488ed0afa002405a819701ba17bc3b742e188fe11ec1b884490fad0b1e1d483f306990ae62b1894e856f0554180422185ba16bc2d48221114105be16e85af02dd0886234820a82b7063412a8493034608bc0b9822102b50a9e2c988e8814302842a6428183fe1a8213dc049150e22120e7c28d0361053626385650a5a242c0a681710352195c4088241039e141c28a877d0f1a1d2a0c7c9f90f0e162a074c18d01d1052647c844b05b21e2a04ac4e1012a06ac0c740a5814a27ac41681490edd09de018873c84b71e2452f825a84b305ec0c54251948a1e9206ec4f71551008606e80208087010c010403180620082101c2031479006600c8020825304a4010419983320082127c36d0041005600a8020849b17ec010400f801e00820b7c20302dd092e4008020848f229401041eb83d60082121c2030c7108b640180208453237c01040118406004210bc62b00410856366802084231dcc010420f8f960082105c4ff004106ee0dd802083ff13bc01041fb913600820fcc879004107de406802080ef01dc01041f5848e00820f3c1f9004101ee03d802083af07dc010419b849600820c8c215004101f603e80208317085c0104175833600820afc24d0041055612780208293148c416825a82830b0c3f884ce81d7095c15b80ea82130af412a826713ba060405f835b0a220292075c26706fe06040c8860881230a44048831681cb07d401040dd951a08ba01cc1e503ce01c401c40d9844e08a411740d782960522061c255003a20dc0d581fa817306343f0409b84220082033c0e3061601c4100810900ce13f2032c71700ca1b9202fc52d009101662bf88d880a709ec3a9402580b2009404d80d701ee15a426a81ab01b20974134897501ba017c02980c307fe02e202fc05f0ef103760d580d9081203dc02f882b0f41035e2b484d507ca0fa4061c0f70356036405c80f70356036412e81ff091e017c3d040b980be1e4a04dc05910e2083c33c409381aa06f423f80e10c92191c21580b902e9009602c81ab0aa6024c35f83f70ad2097413b80d50c6e135406c8839058e09a44ba8841009220c416285d90c96009406181bc804b06ac41880d90a820ea40124093812615a426a81ab01b2026c35e856900bd026e12e88390586012429388f100b20fdc2b481ab0126135406c825d10720b0c134897504ee210402480d70135036618783130965035e1f581ab09aa09a407e81d70472072c45740c381fa24340ea409b835620c423e89c10a820096012820a812715a426a805910e2097441c82c704d225d40d582771082012435e876d07ee030c0af81ab0a5220c43d7820b0e960ea4070405980b206ac2a987a904ba016441c82c30092149c2d385af0ea101662b48269035615f44ac809300b1017e12e826912ea017a049c0f704ba09a44ba809300bf0eec0c5817d04a101662b482690afa256412e81ab04ee154c02480590d7e08b43d140598356097413b88390586149c262802100be016435540938572024a02fc4c50042033406a80590e920fec23283dc80b316bc2d5846909fe0c12024c25500b2035c02f8401078e03dc0d584d50ad209a42658975028224c402483db092e1194140875304f61e8202fc05f09aa06ac06c81d70f2608ec12081d5048615a449884b50f8a01040a3809a81b3035c02c80f7035613542b480d9096a0a9c2a5834102aa18d44b940d989961d3406b805f0f2608e412182c30356135418285af0f5203ac07283cd0ff1017e06b805901ee06ac26a85690486012425a87c50aba01040a380d905c21eac2f3805f065a037202fc243035613542b487c5028e0a9c25a804100b203dc06b82e10476174c2e5825900bd0b8615385470a9614641a083b10c6a0552153c24107350366265878f0ad213540d584b50082075c11d82430f8a051c12085c503aa24c406c890c85030954133818b050107ee0c6825903f5035e06b83e50ad213540d584b506561f1406683df01ae0fa4265878e8487135430841bd88ba11f206ec0b301b9035e26a80490aaa06ac3e2803d099615a4498805901ee1e8406b886f05c1035e265874d0f42135430882c303561f1406680590396090c0de8099008e05ec15a82bf0a061cdc36b80d711c2194c03d875d0c160a9a121c21d03ae012c0828409135e1dda0dec4cb0f42012424a84d50c2206ac3e28147007a15a425a893100b203dc2e485d90c46183415a82bf05aa05940028171065e1b643a54059848606f40d584d50ad21f14498803d00b106f60d584d501aa1f1202cc4d5048606ac4188569037a18dc3e2895d069e034c11d8058837b13540d588310ad218dc4988049096a1f1424b804105d60cbc069823b03790bae4ae802513490b860d584d501ca02cc0248259092e209a143c25904a3) (ReplayFast.packedGroup 6 0xd4148807104021c9413c8005008902463a8809102a202f4133415184ae09540a2c73b054a1c9205ec09102a20f1c3b686990f42065400e833d017a1af405f81830b8e188c19985bb04b21d44062834513de051439d82a50e4a040c3a78769045e09d447c822701f6166c1a4857f0f05051600e8223028a1da20a8c091017a1af400e87a103961d443b686990f26054439282a50e76095c1338a8f0516084c16184b682a302fc12a8a2110b603540638183059e20cc0068a96817b00743d087510eda1a6401a82910e4a09543de826703360e2c39d824d01320c02048c01d0f421d443b6869902a21c9412a87bd04ce0e2c39d80bd0d7a21543c983ff0e3a024408ec24b012d02f63d0825504ce060c247811d067a1db434c8259017e27ec2e085bb017a1e4c42d832d01aa028c3a740bd818a0954247833d003a0f1c05e874f00ae0d140b183ab148e03840b3434584660fec1a1ca11027102f61e38255091e047419e8017003a15d413a8057019a02f400e88f9148e059e18d878482a300743d0848f023a072c3a8876d04d200d435e81670e76095c11181511215059e14582d702cd0d061578037027105de02e8176833b0b9c172809682af0b8419041238d26055c25e407580ea062c0ce812286730fec02e83dc864f01dc09b42f7888e03341c340238056008c12942af84660f1200cc1d70032046c157424782260ab2118c21b0a95056e1ef815782ae0c9a098c1170cc904962938316815f045c1ae406980d20aac1578231015e085403e8341026d02be19c8421048e0bdc05a40698226045c08d812900321994034807b02b6025c1db80ae823f049408f4075826201d209bc13700e90d062208074867310e403a407780ee01d203dc07b00e901f603e8074866b110c03a411b823601d208ac11500e9044e08980748233046403a4117822e01d2197c5930b650c9e2c9846e864b164c29d43238b2611c2018c5ad00610c862d48030863b169c01843178b5600c2187c46900610bc62d7803084bf097c01842ef85de00c2176c2f100610b9e173803085cb0b9401842e388d600c2142c28500610b7616e803085c30b8c01842d58b4600c2138c2ed006100b60e5802c84df0c3417041cd897e0732068c39301a1050e2b78142841309c4104411184de0442163c48f0bd90a662b78744852f09c44b8428989ce129a143caa10c61094e27282c6842f0a3c10b4197861a1f5a017c4dd005d05fe26e82528153009c1df408d815202320bcc1e7055902d62308030814b0324060879c807b00f401f88330cdd020e24b829680ff0dc41ba84a480cf00742be825711e50176232803080a710240334009801200d439086910eca207c28d820f01ba098404c8736801300d439082550522072c07b8765006205fc3d085af014a049404287770eea099c4ee80291396014c1ac85b902f217c430785cb0bbe0b1c065804b00ba002405a807f010602040cb893505a902960bf85af0f4201d405288710e6d02963d0817f0b5e01d4348876505ba277406080c9014a083a141c291010905be01a86f30fda21c4211816f00e908ae1158074827304e403a4281833e0a22099c13300e907f60fe807484ef10ec03a426184aa0ad4130425987ee096421f8276814f15a4053425984ee0f941e2803702710836164820c848f118c3e6423f89760a0a103c54b100e081a0fec12503f9081e1d4877883670fac372415b82ea091a0a5c01d01ae13b44e040ab89ee07c2045c0ab029607b2029c51914b900c63d18031047e1ea2018c08b0d7e06cc3b8869d018a01d402982650f5204243a980310e7a15f4103405383660954029413582fa068c4bb883280a7099c02987a881171ea4045815b0df1022e3d187a900a6022c4108075082e0742035c06b00fd022e04587a881bb066c44f408b8ee21a74045882100ea1d4c14880850ef604d426f873d0a4200c2045c1b304aa014c133802913ba072c07b877111d21d4c14889cb04b210bc21585b90116177c39e84c501ba032a12cc0530b221fb428d824d0e7906ce3a9825903661c9c37c88e90a6d09de062807484b31ea43d1823f80a61dc4410829d0ea601d43cf819304ed08ce21f8074842f0434083806b0b9d07e62dd823e8367056c3d441ad842e293a0b7c1f905be003a0adc0530b621e8a0a0c517031229944c3850f12c208cc0db40e98d7a1e4c514873a81131cbc0c6867880eb01d43608089030a1b6a044c6db01121b1403a871b0d821b5c26c86c90d96198c4128513053a2a2c464869b12c20ddc0158281017e16ec43b85f3029e248c11d81b681131b5c26c80750e36250c360801d0d921b2c331889d01121a8405f80c70db60a6454588c90d36056c1bb80e910ee05bc35b86dc811301d436086d709b21b2c33180f7003a1c6c4a1814102b60a1c0cf8088828301d436086d705322272044c0750d821b5c38d827b0db62a2c34d831908460f141ff8409066e022203ac6d70d9206cc36380750d4200d414886c50db61a5c085c24d041e026616182dd099e1c0c47480cd021501d606386c903661b1c0a082c305ba0b5c04c86dd0d8a01d436983fb10b215dc36d414184b20c5a04cc30f0d9206cc36381cb003a1b5c26c86cb0cc60b0c16e82d7099e1b74362809900ea040c02c88f904aa050411787030da6033406786930d9e))) (q (q (ReplayFast.packedGroup 6 0x2402b851305ba23b4371404985e20c1200ac00909c2015c1788513002a0b8407740158012029400a402d80ae00240168049016a1af43928a3f021502d602480b5030a1a8a05ac02d00ae0bc405a80eb0dc102d60c28049805a015c17880bb00921af405a872481770bc437086a3016b0a3405d4049805a015c178800900921a9c170830509c20bc411c820b061e0c5c289892c8093002402480a5831a0b6a024c05700120bc40248303051a0052024c2dd05c21c544d48a22805b012405286bd005a285c004402d8012015c37b82f1021213844cc812503fa02d40168778816b0bc4205873909120ecc05a896682130b743e0873a814b028c024c05705e2002405286f70d7a04240868407060a082c18783170912149c21e84370092259c092c25f063902960848009014a199c40e40a58212015c00480a50111043616e8088821309a400a40ef860a08e41058547061e0492075c28d05c20c0a05dc22704160c3c0ab401580ae0bc40758295002a02ec18440eb8466015c178840703ea0abc246813306a203aa052c2f105ba0d2202bc75100ae028e50d800880af1d4402b8677103a0022050c2bf0149015e004803702121aac28984d911da1ca4086829300ae01a43a140578e52043438b82eb04aa19dc1fc80a30e92216c15b80d50586067c07780a10096015c0f28761027604a2050c1010f1a1d841d680a081470fe419e8729021a1c5c33b805d02ee0ce41958017019a028c381883305861d840cf80ef006204ec10c81ea821b08cc0fb8279065a025a077c01902ea03bc3324109846600242038287055e0c640e840a582121e040c18429143a0292084c4310a3e1642068c56709c222144b080d0806f00dc3a840f5840e09e404b40eb8912041402e80f4815704e41038279049500de3728009031a0a7434d8423050d009616b829e8013009418380370f421d3401282bf001102361428030806f1bcc3d080250eca1a440ef40258f42023401b80250f421d9434880ab0e9a0b8401a828b0d7203ac39b810794a2282c16740ab804a1e840c286f2806f00dc3d0808d885a009201bc7210f4200943b28691006e1ae40848025011a1d3411982f10f421d3401284c50e6e0b74099830502260bd2046c7a10fc61bca01bc74d006e0092035c2c300d6067201bc7a1057a061400486f2805309c40fd4025804a00a41538036804b1e840148577003a1d94348808d0e6e095c15a80250d72099c4448423017e031c111881f0266043c05582a0804b1d340128036811b00a43a687a1049a02340a984cf05f2108c13b833505e601dc0f38a7d032102363a68305020e082c0eb824680531d3401b87a10eca1a44046873704ae15f415a80250d72099c05f80c70b1e2774211842b0266043c4e582a102da1e72012c7a1056a15f412b87650d22002437984e702de163439085190a12009413389dd005205f424c408d8e9a0bbc16e8229011a09dc0fd82f2815705b405541078e9a0c140468277066a082c179811302f102ee173820a806f00dc3a682f1046602ec39b81070d720564165810d04c10a7e0cd828b060109863d082b504ae15dc3b28691103e02fc06385090542239c13341598f420ad412b829f021b043c099410781761cdc01b874d05e21e843b28691003e0a341308720817702ec1198229011902ee11987a1006e1d34178857705860bec0a9873704ae0ad400f80bb0e420c9c16f40bb8d721e842bb8158803f08cc20382af03ea0434083813306a202ec428801e82a70cb4267408d826604e408b82ec806f1d341198037060a082c099813902a6122c2448405011900de3a68233006e1c84191c32d05bd07d61198407068100de3d0874d03ea1cdc119834f058615f447b80370d7205664f4878f07f6216201bc233080e0abc244813302720564428841f006e038c191434f85861e8415a857d04ae0674193c7d3064d07d63a68233065a133c182815503ea0b3a1a4c32106770c14187820a80df0b0c499806e865b01dc09c4307818a1ae2177c33500fa04e2176c07b0ca50b3e33a8113012d0ade2b488fe84f30bb413c420785de081a13cc1130555092e03b809684130fa44c9409581aa1e4c066876d0d321de404a869283570354066876d04da06ac104861f0f261a4c19988690ef105fe02d84e2828301dc17081fb073a04e2085c2e106760a3415b810b006a1bdc134814102fd089e17082f1060d084e03d8138840f039415441818656021a085c4d90f4103be08b82aa817b00d4392876d0d3203dc11c819b05ea04ec1818085054e1de427283f30752081c2a6852701b213d428e80bd022604cc0188423088e03ba05ec2bb018203245108181014a16f4213838f0b8902461488091017a083c1808303151e0bd4153873b022608cc09940bd803a00d4392825505220b0c13a80cd020e101c00283ff0f25024601a872504aa0a4433c8a1502161cea022c7a10d32024409087510326066c022825704aa1cec392828b120501163a88193033605ec3bc801d0eda1a6402286bd018a02f4145872507161cec0a880050f260ff40b3809b03ce0e7409b83c5023614e20b3c07700f6133c11486af022e19d20a8c233027204cc00c807b022e1aba05ec193003a066c3b6869906120a9c1198139060201dc16184cf04261cea022c77903961d443b6869903de) (ReplayFast.packedGroup 6 0x22434c889d04f60324060812f02561a3c3bc801b0f260fa43d6826f00d606e200dc69301c612f407382e3023e0aaa00bc00f018a00dc00686f70336003c004801d0eda1a6400a86bd006a1c9412a801702f606540c1802d0042006c3bc83a9018216ec2f9802304e60b0c1074023836a03641184021806e00d43928291001a066c01c819f0041006e10081ee802f00dc37b800f0012003433c872f05ba083a007c009003a003401b8015001e1af400b81cb031a02fc00d872505c2012c0638051004600c419e814f122a13c40cf818080630634270801d1286031c39280bf07ee1db434c805d148a00c40e981d501fe01ac030849312c2128c2a180e1032d01ae1d387fb08fd01860c6894310ee1e744fc854301c100c63bc876d0d32067c03081a10b7a01ac01880eb0f2501864a18a67092625842518515032e0c7c30985d3025a105454d405d831a0182011c72505c20fdc0928075029e248c10d802300b901d639282e1024a0e7427083f70ef201844a180750926258425185150632065c18f83c50c260ff430e879306620ef203ac4e10eda1a642dd85bd0be601ac0db896503a501ae1ce876d0476261c2a58547074214143d3840f0a72259c03e838c80c3033407d828103a9014635e801d018e02fc0c684e107ee1db434c88850fc20de44a1805110ee16ec3ce814f12460ea40d4824101c205742ea4051834a020c29f81d28097095c39d814101e9006e35e801d017e063427083f70eda1a6444e80c704f604d42de80510c06025412882c0802f003401b86f7002e1c94170829e802f002400a800f0d7a0fdc01b802d001a1db434c80c7002e006c1d480bf00a2060c2dd85f3009620cc13e87028097034c02540518d321db41d480bf07ee0074063894300a220cc38183f5033e089416180610d1e270407087fb01ae1d2a030c69902ba03fc01185c9069600c44a4405187520fdc06980d501f603e412980e1037a0c6c20d404b8306035406789fb0b76192430f81bd066603f41a5401b8dee0fdc3bc8201017a20cc381819f044a03bc1ce819b017e008c080804b03d206640ba86af05de04cc08c801a80470e743b6869902c605741778139026617544b3807b023216ec0b486ae802f002400786bd002a0fdc00e80c7005a00343b68699091e1ecc01180510f26005c0c180bf00ea27ec1fa808d0ed2035c4e04017867a005c1d4848f07ee00743d980c70fc2250c05f8061106606bc3c185bd011a0382030c0cd01f2217a011c48f07ee00743d980c70046060c05f89fb0b76173403a808d00d604040408060811b058c0ae810b021101d606980f900d5008e0638a21110a1f84011851505820c7c30c860680d7031c1fb8183017e0d6c2de87690c8a0ebc070847f0f4e29ec21a4023818e007451088850fc2034428a80bf10ed003e0068037001201ac37b84e10046003c3924023806e003403586f7001201d40c684e105de03dc3b68699002a09ec04b84f10ef2008c06d82c3019620cc0cf808d01df097c04740cb84da02cc0a381d301961eac2f040db845e0714381409780d61bdc00e818d04f61384177876d0d3210244158107033e068c0d380eb0f260fa406d8031011b0e744b381390266045403b841f011a025a018c25f039200c41958a7881b706344a180f7019a02cc06d8105104e012c015804d10da27e40b285d50a2a150c070862681d712f418582d5039101d60048037001a01ac37b84e101ee1db434c81cf0e4a03bc07582c3033a08bc3818077034602cc09c8827073e00ac551807481d70bbc0928305073a259c075820a820f0b0c17382e50e06070c45940ef839e1c940c684e101ee030e19f80c2801f0b84007406b806a0a44107806b0e4901d6006803705ba0b9c0ce820b00ee01d205ec0cd01aa1a4c3c9400d821a0024077877f017a00240c980ef006e00540168a1b0a2e1a1c34c876d0dee1af4101873b020e031c25080730e4a02fc24982eb001a1d1c2fa81b5106502f601b8009002a1a1c50d82030dee1cec14882dd017a0c02086c2bb0d0e0022085c25d058a15d2083c2dd0516041a084c761052e1752077ca3f001100de01b80090ea2136428b824303260922075c115026503462478255030606bc0b9829b04e502ee2c48585040900de00a8009017600da02bc57d00ae0eea05dc75113b6144c26c88ed0e5203d405582ef02be01dc2118277042a270c11640b584aa0bac0b2813f027a09d2036c2710455017602d893b029d015e12d876311d90126204806d01e900b626c8008802b015c17880150a6e015c016804905e20c0a024c02d00ae005417889ab033900b602b801500ba1c9405a804905ea0c3c01640b580ae0b0c02e801504aa0a4435e85690175017602e801500ae002426c82f1060a08e40cd82f5061e0c5c293880680bb015c16e800900ba230c397405d8012015c0ce8a1b04660cb2016c2f10641005602b82f1005a005402e815705e203ac392405d816a00b400a86f700121db4223805d0f2613841f88189047a145c0c3817f0906156c06840b580ae0bc405a815700ae0bc405a82e1067502d6016801500ae0bc439280b501d70c842b482c305ba1cec12e80bb90b61e4c13a80cd067102d639282f1088e0c3c02e820b0f260fc406a88a30f6100560048a1b002a015c00480b50a26136417880ee816b)) (q (ReplayFast.packedGroup 6 0x29441288a712861fec2198411031e16642938244802f1af40048033031a1384008800d017e229c4a18035080a009c13480c504661a64039873b0b06095c15c80c7078a04cc18c810f09461f842498a6703e216f44188017054500d60048033031a1af40088027018a08cc09c8133068a01dc079877905be0a040a740278d7a003400880c5046601b40134033806a1b9401a8033080e0102019c033080a00d4020c0110dee199c0048a75103a1b8c119801980320162019c0350d46003400886f70012144c2bb866704b213c441488cf08460b4c15a805d0dc60d0c1fd86ef00821b8416b803303f60c9411a404180ba003412a805713d20adc2938597022100d601a804100120124289800d0506010c425881e80870a0c03884050022012c14781bb0fb6085c33281750085012e1418009009219dc008881d00d101261418750808300240258049006a1014008873f0cee29d4020805d0e5208cc030806880971d44024c04900c600242898011001a207c46782bf0846012a031c06300120124006803513c229d435486730e2a017402b82010a4e0d4c405829880c7004401280090092144c0068035080a207c46782bf084600f402e824f00b1015e004800d0a26136400882eb05fa015a02cc139078a04cc03d81170629015e12a80090a261364006856312be207c15f88cf04ea21ec02c89e9019e034c208845b086619244fd87fa80930034008819b006a012402b873b051601bc1804057801a1014392873b0592160c42c80e880931af400880c502a100d602b803500921d4201ac05700121dd40fa80350a2628140064035801200d4008819b00c60acc107889f0e5e0264392405780ae1d4400886bd00d60314039c23300db059c09c406b801a1af4062823300d6009e013872480d700440254063808a003202bc009001a144c2bb80111052233c21182bf00ae19dc425805d049e04e4099807b026100ce072803305d203cc156406183820034197800909b2158c28981bf0a4e03b40e4848907ae111c531823e80af00342bb800910520afc28988cf0846004402b8139026601dc089811c80bb0024006856309b2144c2bb8011091e14b451b808b1289015e00685770ac6002441482bf14ea144c26c88cf08460044354867304b2015c1fd87330096278438a885b05d6035416881ed04ca165c20e4057801a15dc00488290a26233c21182bf0685012e191829e8093002433b873f014207d2020c0a1001100e644b815b07b100be008800d0afe160c135401181460042013c73b0592029c074401180220024013892f0c65009e00481930a2e00bc0138009001a158c0c9833d005a145c12a8837142a1a3425089430ab6124c3a886f701220d1435e876b0f2602fc06a80b70f05009e00481930a2e22140138a8f0ea2051437b4027805a00240c98517001a158c250855d0d1a0c6c1d4821f00e6250c4af888507e6001441b8a170296249448889c1069603fc05a4011802200243198011004e00240c98517005f1c943a88885151e1bdc152873a804f002412a8a150d1a0c643bc8405055d00460088009001a211411e802d0a2e0a240178531074e273443689610d1a009c01c87f5036d00e611e8009139a00fc03c40118ef2004400485170326221401c87250dee0e643c940398012145c0068193110a00b42b1844f07d220f437a85310ffe1284039855b079e078405640118ef21d44006800504d2002428b8193110a1a1c15886f70f261cec0488010806f15bc3a7887a8057033c2ed40298b0608da011c48705ee205a010c56304aa04d406381e2802b048c00a84bc80230c2c1fe8123002203c200bc2cd0b89005613b841f0265003e2ec85d6801b003c01180170012003c0068037002a00a4016802100030634289869b1516250c0288aa7085601040008915032d008607b802105c200ac0d6882e805729d414f86e280430fdc289895f14ea00f40248051032a060c010803d003a08e40cd820b0a8e1b8409d80d904aa00e2014c015001e005c00484d90a262a9c014818d13f21a6c4a18051018e10ac0cb803f029d00a60078009006e003453a802b05161b8c036802905de252a015c009002a003c00b8037001a00ac028817b01ee0a540cd80490032012c03b818b0136079c2928389070204dc03180ae80a3144c55384d9018e027a025c00d0012005400780f5009300741fb8513154e13644af8a750e2a278417580c7013e060c01c808101ae05744bd826506e6270405481d0807307b401c8163075e27d4049810080731d1c084402b8cce0a2c01e40178012003c00b84e1002a06342898a8b0d3620944a188a7154e10ac31386290ca2185c015831f03e60ea411d85330a8900c60c684e10185005e00780150012276c00b4023802a006e4ed8008802f003c0068037002a002400b801b0d46066c0108a750d51008616e83008037144c53a801b0dc60b7402483010dd608e40f9401b841e02140ce82ef077201dc13f4017802a003c01b800d001200b400b86ad0cbe006c35482dd00270bbc15582a90236079c009401b856a015a00bc00f001a00dc004829105de1d6447686e305ba006400b82ff0156108c13b89c3129608440f3864d00f608b200bc2dd060a055407a400f801a00dc00a8009001e005c06286bd01120b7400d81ff0e49006e0c684e11286) (q (ReplayFast.packedGroup 6 0x2c4381400b800e005c006800100221ba401b4007802e003400080070dd21af2003c0c50001000e3a8801700360006000873f000e003400087510aee000c134801707d6002c0078a3900c9003e00686ab0046233a005c001002e06cc1f5800d0ea215dc00182690382002c03283c7089e1bd429380ec8017000400b8677000e00343a880090d56233c212881f005a0062001c0070012002c263848f00021d4400b800d0006233c3558717000a1d2424f83ff0f0d002e00083eb00021d4400b800d0ac6002c35586e50cee1c5c01680050e92014c0198742801700040018750800f00041cb4003807a00ea000c001061a00243b68007000602e4373400380020044001802500ce1caa003c0010eda000c004835706aa0c4c186800b000e19ec188800d15321cac15286e709c206340dc4003801a15dc0008719001a158c1898311065100060098017001a00241fb80010d3200840a68017001200842708013000200541fb800d031a000c1f386990ac609a4013800f0b02112c0b8812d05b211e40a4801f0ab614f425040278012138400b83f7001a01fc23c8209088e1e4c25e877900b60c6c1a6400f802e002401084e10026000400883f7001a063400183e7017e1a642b18029097e009c2798491073a128427a859b132201b439d8a990596003a014c0090ab200bc3dd40278c4e005c00484e107ee00341f386990ac612fc0e6874b088e113c4c387930b3612f410e89230ef1000e00080150042003400b80130d3209a400185810896251401340038012003400b818d09c21fec05f83f7086a18f432084910afe179425084f50dea264422984750006245a013c009001a005c00980010022005401084e108461a642b182690b02112c20982d9003e01b439d401f801202fc00b800d12a2098c06385bb003d008600680170002004401380148003004c00b80090042138400040038006013c06f40238012003400b848f0ac6131c4f88577084a008c2c682c702c1008e00b842b084a00342bb80090a1a02ec2c486290ec60482010c0150046008433340238076004a010c00d002e004401c40158026005c00680090ac60fdc01a86990e4a031c00a84e1031a02fc0108a450356011a00ac013001200d4392800d002e031c00286990ac6004437b819b002a123c263804500521cec0b38023045a079c1ce40298012123c00b800d0592205c01480d111f200aa011c01100d900560098009006a1c940068017018e00143c9869907ee158c02080150e76160c164865b0aa6205c243802311f2036406680cf088e1de433f83e309be124c0b5832b0942245c0ec803e802b004437b819b001a005c0048103000a1e4c34c816700da0e7400a81e70ef213641d4868f0322058c2828220808300d400980090e4a003400b80c7000a1e4c34c85630022108c036873b0b060b2432d8553102e008c47c80d9019e1de433f84df092605ac25089170ff600fe27a8628806b00342bb8013002e002401e80348077002400680170aee00d6414826500a1006606381608027004c00c80350cbe1af401d805c806b0064006856b0022005c01d8035000a00fc12a86f70f260a4410783ff058622da01ac011002e00d4006403f807a017201dc019001200ec018872480770064412800880330064009c01d002500e614582a70361004e35e800d0cbe004400481dd0d520b5c009401d8022005c00682a7039d006601e801d00321af4353800d002e001435a8009002a1ac426f803387e600342bb80170012144c1d481db05d6071c0a5809d0a89005600b80150019006600680110066005c00c8035806a1b8200cc011002e003400c8037806a1bda00cc00d002e00140088019006a1bba00cc017001a0ffc00a83430846006201ac2a701b900ce00484e1006600ec01f88ca806700cc35e800d0ac6002435384e1006900ce019800909c2005c0068563002200dc392879307fe00541068779068609541f9842300721eec415814306560b040d388690bb2181201bc0330012005c00680370e3e144c1ff8015119e108c1a14037801200342708563006b00240c6800d0aee144c01a83e5031d00d60068577002e0024289872d1286071c0ed8a83124a00da019c009002e003400880050e4a144c46781dd08461c540998213022e00d2013c2a70dee0a2c0d8401f8be6175402a824112d100660068a2f0011005e0138751004e00cc00484e1001a004400b8407008208cc00c801f051a0074157831901ee1a643b6873b0e4a06344f085830592247c42c881701b616743c989f9128202cc02684550a2a1f1a020c033001202940088041067a0034019800909c2158c00b840701ee1a643b6818d011207fc090872500be03240608127025e20ac0d185c70b7a16ec30d8043063e14541b884a10a9a155412081f90e9e035c2ce4043801200340c6876d09c227e425187a70aaa156c20c844708aa12f43c940378c4e00da020c0170066072c278800d001213842b1840700220634052808903fe1c9434c876d0ef2017c44e894301920304093812f1056067c0d185c70b7a188c02083190f060f142078581087a021c0478967066e140444c88588083003402f8009031a13844fc84a30f4e15542ad841908ae16fc3cd83ad068d00d6260866c802f005c013c033001213840068577031a158c0e5869b0a26) (ReplayFast.packedGroup 2 0x3001a005c00086e90ed9000e0018007003a000c00480010016063401e87810e4a00040058009007a06343c08089000e03dc018889d0022003400b80050f26003c3bc4011800204bc095868f002d003e00b800d0d26048c25e80cd083e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292762 : (runProg 6 (evenMask 217) (s2292762,get4 s2292762 0) p2292762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h26 h28 h32 h56 h58 h60 h64 h80 h94 h106 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292762 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1072 u69 69),Z2256,Z3598⟩,⟨(R u7 Z304 7),(R (R Z1389 u89 89) u123 123),Z2469,Z3914⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1653 u80 80) u94 94),(R u101 Z2742 101),Z4003⟩,⟨(R u26 Z869 26),(R u101 Z1934 101),(R u57 Z3117 57),(R Z4120 u114 114)⟩⟩,⟨⟨Z35,(R u7 Z1143 7),(R (R Z2325 u105 105) u125 125),Z3645⟩,⟨(R u7 Z342 7),(R Z1472 u157 157),(R (R Z2563 u58 58) u178 178),Z3939⟩,⟨(R Z649 u69 69),(R Z1737 u42 42),Z2771,(R Z4044 u114 114)⟩,⟨Z918,Z2011,(R (R Z3236 u64 64) u191 191),(R (R Z4156 u114 114) u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u56 Z1201 56),Z2370,Z3745⟩,⟨(R u26 (R u10 Z446 10) 26),(R Z1524 u32 32),(R (R Z2646 u113 113) u123 123),Z3960⟩,⟨(R u7 Z714 7),Z1825,(R u56 Z2869 56),(R Z4066 u32 32)⟩,⟨Z952,(R Z2086 u42 42),Z3323,Z952⟩⟩,⟨⟨Z164,(R u57 Z1251 57),Z2411,Z3896⟩,⟨Z522,Z1585,(R u60 Z2662 60),Z3982⟩,⟨Z773,(R u101 Z1892 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4089⟩,⟨Z1011,(R Z2221 u123 123),Z3417,Z1011⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1105,(R u106 Z2264 106),Z3604⟩,⟨(R u71 Z320 71),(R (R Z1393 u89 89) u123 123),(R Z2484 u80 80),Z3920⟩,⟨(R Z596 u74 74),(R (R Z1658 u80 80) u94 94),(R u56 Z2755 56),Z4009⟩,⟨Z877,(R u101 Z1939 101),Z3178,(R Z4128 u126 126)⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),(R u7 Z1149 7),Z2339,Z3665⟩,⟨(R u71 Z364 71),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2600,Z3944⟩,⟨(R u10 Z659 10),(R Z1761 u114 114),(R u56 Z2807 56),(R Z4050 u32 32)⟩,⟨Z924,(R u56 Z2028 56),(R (R Z3260 u123 123) u125 125),(R Z4167 u126 126)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1213,Z2383,Z3753⟩,⟨(R u26 (R u10 Z457 10) 26),Z1566,Z2650,(R Z3965 u32 32)⟩,⟨(R u7 Z723 7),(R Z1842 u164 164),(R (R u56 Z2882 56) u184 184),(R Z4071 u32 32)⟩,⟨Z969,Z2181,Z3328,Z969⟩⟩,⟨⟨Z183,Z1341,Z2418,Z3900⟩,⟨Z529,Z1590,(R u56 Z2666 56),Z3986⟩,⟨Z811,(R u101 Z1899 101),(R u60 (R u57 Z3003 57) 60),Z4093⟩,⟨Z1019,(R u60 Z2229 60),Z3469,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1123 u94 94),(R u37 Z2278 37),Z3613⟩,⟨(R u71 Z330 71),Z1437,(R u57 Z2493 57),(R Z3927 u114 114)⟩,⟨Z626,(R u37 (R u1 Z1677 1) 37),Z2762,(R Z4015 u126 126)⟩,⟨(R u26 Z881 26),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4142⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1169 71),Z2349,Z3689⟩,⟨Z387,(R u26 Z1505 26),(R Z2616 u179 179),Z3948⟩,⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z1788,(R u56 Z2815 56),Z4055⟩,⟨Z935,Z2033,(R (R (R Z3311 u120 120) u124 124) u126 126),Z935⟩⟩,⟨⟨Z156,Z1225,Z2389,Z3820⟩,⟨Z497,Z1572,(R u56 Z2654 56),Z3970⟩,⟨(R u71 Z745 71),Z1857,(R u57 Z2920 57),(R (R Z4077 u32 32) u126 126)⟩,⟨Z982,(R Z2193 u171 171),Z3359,Z982⟩⟩,⟨⟨Z187,(R (R Z1362 u28 28) u155 155),Z2434,Z3906⟩,⟨Z540,Z1595,(R (R (R Z2699 u114 114) u120 120) u124 124),Z3992⟩,⟨(R u1 Z827 1),(R u37 Z1906 37),(R u57 Z3013 57),Z4101⟩,⟨(R Z1046 u5 5),(R u60 Z2233 60),Z3495,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1129,(R Z2299 u173 173),Z3639⟩,⟨Z334,Z1447,Z2511,(R Z3935 u126 126)⟩,⟨Z632,Z1712,(R u56 Z2767 56),Z4036⟩,⟨Z891,(R u101 (R u71 Z1988 71) 101),(R (R Z3232 u64 64) u191 191),Z4148⟩⟩,⟨⟨Z88,Z1182,Z2359,Z3703⟩,⟨(R u1 Z402 1),Z1510,(R (R Z2641 u113 113) u123 123),(R Z3954 u114 114)⟩,⟨(R (R (R Z704 u74 74) u80 80) u94 94),Z1814,(R Z2855 u120 120),Z4060⟩,⟨Z944,(R Z2058 u120 120),Z3318,Z944⟩⟩,⟨⟨Z160,(R u57 (R u26 Z1244 26) 57),Z2401,Z3854⟩,⟨Z509,Z1581,(R u60 (R u56 Z2658 56) 60),Z3975⟩,⟨(R u71 Z751 71),(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),Z4083⟩,⟨(R (R Z996 u28 28) u148 148),(R (R Z2217 u105 105) u123 123),Z3386,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z288,(R (R Z1366 u28 28) u155 155),(R (R Z2456 u64 64) u176 176),(R Z3910 u32 32)⟩,⟨(R u10 Z547 10),Z1637,(R u37 Z2712 37),Z3998⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1911 37),(R u57 Z3110 57),(R Z4112 u126 126)⟩,⟨Z1058,(R u60 Z2243 60),Z3519,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1076,Z2258,Z3601⟩,⟨(R u7 Z305 7),(R (R Z1390 u89 89) u123 123),Z2473,Z3916⟩,⟨(R (R Z593 u74 74) u80 80),(R (R Z1655 u80 80) u94 94),(R (R Z2748 u113 113) u125 125),Z4004⟩,⟨(R u26 Z873 26),(R u101 Z1935 101),(R u57 Z3118 57),(R Z4121 u114 114)⟩⟩,⟨⟨(R u10 (R u1 Z37 1) 10),(R u7 Z1145 7),Z2329,Z3651⟩,⟨(R u7 Z343 7),(R Z1473 u157 157),(R (R Z2565 u58 58) u178 178),Z3940⟩,⟨(R Z651 u69 69),(R u106 Z1749 106),Z2773,Z4045⟩,⟨Z919,Z2022,Z3245,(R Z4157 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1203 u32 32),(R u106 Z2373 106),Z3746⟩,⟨(R u10 Z451 10),Z1553,Z2647,Z3961⟩,⟨(R u7 Z716 7),Z1831,(R u56 Z2875 56),(R Z4067 u32 32)⟩,⟨Z958,(R u122 (R u106 Z2155 106) 122),Z3324,Z958⟩⟩,⟨⟨Z179,(R u57 Z1253 57),Z2412,Z3897⟩,⟨Z523,Z1586,Z2663,Z3983⟩,⟨Z776,(R u101 Z1895 101),(R u60 (R u57 Z3000 57) 60),Z4090⟩,⟨Z1016,(R (R Z2222 u105 105) u123 123),Z3420,Z1016⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1108,Z2267,Z3609⟩,⟨(R u71 Z322 71),Z1425,(R Z2485 u80 80),Z3923⟩,⟨(R Z597 u80 80),Z1659,(R u56 Z2757 56),Z4010⟩,⟨(R u26 Z878 26),(R u101 Z1940 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4129 u126 126)⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),(R u71 Z1163 71),Z2343,Z3666⟩,⟨(R u71 Z366 71),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2606,(R Z3945 u32 32)⟩,⟨(R u10 Z664 10),Z1765,(R u56 Z2808 56),Z4051⟩,⟨Z926,Z2029,(R Z3262 u123 123),Z926⟩⟩,⟨⟨Z141,Z1219,Z2385,Z3754⟩,⟨(R (R u10 Z462 10) u42 42),Z1568,Z2651,Z3966⟩,⟨(R u7 Z725 7),(R Z1843 u164 164),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z4072 u32 32)⟩,⟨Z970,Z2185,Z3351,Z970⟩⟩,⟨⟨Z184,Z1353,Z2420,Z3901⟩,⟨Z531,Z1591,(R u60 Z2667 60),Z3987⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),(R u57 Z3010 57),Z4094⟩,⟨Z1020,Z2230,Z3488,Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1124 u94 94),(R u37 Z2281 37),Z3632⟩,⟨(R u71 Z331 71),(R (R Z1443 u90 90) u124 124),(R u57 Z2497 57),(R Z3928 u114 114)⟩,⟨Z628,(R u37 (R u1 Z1678 1) 37),(R u56 Z2764 56),Z4016⟩,⟨(R u26 Z882 26),(R u37 (R u7 Z1971 7) 37),Z3211,(R Z4145 u126 126)⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1171 71),(R Z2351 u42 42),Z3691⟩,⟨(R u10 (R u1 Z389 1) 10),(R u26 Z1506 26),(R Z2618 u179 179),Z3950⟩,⟨(R (R (R Z701 u74 74) u80 80) u94 94),Z1791,Z2832,Z4057⟩,⟨Z938,Z2048,(R (R (R Z3312 u120 120) u124 124) u126 126),Z938⟩⟩,⟨⟨Z157,(R Z1231 u120 120),Z2392,Z3823⟩,⟨Z499,(R Z1574 u32 32),(R u60 Z2655 60),Z3972⟩,⟨(R u71 Z746 71),Z1868,(R u57 Z2922 57),(R Z4078 u32 32)⟩,⟨(R (R Z992 u28 28) u148 148),(R Z2194 u171 171),Z3382,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z284,(R (R Z1363 u28 28) u155 155),Z2435,Z3907⟩,⟨Z541,Z1597,Z2700,(R Z3993 u114 114)⟩,⟨(R Z833 u145 145),(R u37 Z1907 37),(R u57 Z3014 57),Z4102⟩,⟨(R Z1047 u5 5),(R u60 Z2240 60),Z3500,(R Z1047 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1135 7),(R u101 Z2304 101),Z3641⟩,⟨(R u7 Z339 7),Z1449,Z2547,(R Z3936 u126 126)⟩,⟨Z635,Z1724,(R u56 Z2768 56),Z4037⟩,⟨Z902,(R u101 (R u71 Z1997 71) 101),(R (R Z3233 u64 64) u191 191),(R Z4151 u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u56 Z1189 56),(R u106 Z2362 106),Z3706⟩,⟨(R u65 Z424 65),(R u26 Z1517 26),(R (R Z2642 u113 113) u123 123),Z3955⟩,⟨Z705,Z1817,(R Z2856 u120 120),(R Z4063 u126 126)⟩,⟨Z945,(R Z2060 u120 120),Z3319,Z945⟩⟩,⟨⟨Z161,(R u57 (R u26 Z1245 26) 57),Z2404,Z3866⟩,⟨Z512,Z1582,(R u56 Z2659 56),(R Z3978 u126 126)⟩,⟨Z762,(R u101 Z1889 101),(R u57 Z2926 57),Z4084⟩,⟨Z997,(R Z2218 u105 105),Z3388,Z997⟩⟩,⟨⟨Z290,Z1373,(R (R Z2458 u64 64) u176 176),Z3911⟩,⟨(R u10 Z548 10),Z1639,(R u37 Z2714 37),Z4000⟩,⟨Z864,(R u37 Z1913 37),(R u57 Z3111 57),Z4113⟩,⟨Z1060,(R u106 Z2250 106),Z3524,Z1060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1083,(R u106 Z2260 106),Z3602⟩,⟨(R u7 (R Z317 u5 5) 7),(R (R Z1391 u89 89) u123 123),Z2482,Z3918⟩,⟨(R (R Z594 u74 74) u80 80),(R (R Z1656 u80 80) u94 94),Z2753,Z4005⟩,⟨(R u26 Z875 26),(R u101 Z1937 101),Z3166,Z4122⟩⟩,⟨⟨(R u1 Z38 1),(R u7 Z1146 7),Z2332,Z3661⟩,⟨(R u7 Z344 7),Z1487,(R (R Z2567 u58 58) u178 178),Z3941⟩,⟨Z652,(R u106 Z1753 106),(R (R (R Z2800 u114 114) u120 120) u126 126),(R Z4048 u126 126)⟩,⟨Z921,(R u56 Z2023 56),(R (R Z3258 u123 123) u125 125),(R Z4160 u126 126)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1209,(R Z2379 u126 126),Z3749⟩,⟨(R u26 (R u10 Z452 10) 26),Z1564,(R u56 Z2648 56),Z3963⟩,⟨(R u7 Z720 7),(R Z1839 u164 164),(R (R (R u56 Z2880 56) u64 64) u184 184),(R Z4068 u32 32)⟩,⟨Z961,(R u106 (R (R Z2165 u74 74) u105 105) 106),Z3325,Z961⟩⟩,⟨⟨Z181,(R u26 (R u10 Z1305 10) 26),Z2414,Z3898⟩,⟨Z525,Z1588,(R u60 (R u56 Z2664 56) 60),(R Z3984 u32 32)⟩,⟨(R Z779 u32 32),(R u101 Z1896 101),(R u60 (R u57 Z3001 57) 60),(R Z4091 u114 114)⟩,⟨Z1017,Z2223,Z3425,Z1017⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1115,(R Z2274 u124 124),Z3610⟩,⟨(R u71 Z327 71),Z1426,(R Z2487 u80 80),Z3924⟩,⟨(R (R Z598 u74 74) u80 80),(R u37 (R u1 Z1666 1) 37),Z2758,(R Z4011 u114 114)⟩,⟨(R u26 Z879 26),Z1957,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4131⟩⟩,⟨⟨(R u1 Z45 1),(R u71 Z1165 71),Z2344,Z3668⟩,⟨(R u71 Z367 71),(R (R Z1497 u94 94) u125 125),Z2613,Z3946⟩,⟨Z668,Z1773,(R u56 Z2811 56),Z4052⟩,⟨Z928,(R u56 Z2030 56),(R (R Z3263 u123 123) u125 125),Z928⟩⟩,⟨⟨Z153,Z1220,Z2386,Z3756⟩,⟨Z493,Z1569,(R u60 (R u56 Z2652 56) 60),Z3967⟩,⟨(R Z728 u143 143),(R Z1844 u164 164),(R (R (R u56 Z2885 56) u64 64) u184 184),(R (R Z4073 u32 32) u114 114)⟩,⟨Z971,Z2188,Z3352,Z971⟩⟩,⟨⟨Z185,Z1358,Z2430,Z3902⟩,⟨Z535,Z1592,Z2683,Z3989⟩,⟨(R u1 Z817 1),(R u101 (R Z1904 u69 69) 101),(R u57 Z3011 57),(R Z4099 u126 126)⟩,⟨Z1021,(R u60 Z2231 60),Z3489,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1126 u94 94),(R u37 Z2284 37),Z3633⟩,⟨(R u71 Z332 71),(R (R Z1444 u90 90) u124 124),(R u57 Z2499 57),Z3929⟩,⟨Z629,(R u101 (R u65 Z1692 65) 101),(R u56 Z2765 56),Z4034⟩,⟨(R u26 Z884 26),(R u37 (R u7 Z1973 7) 37),Z3226,Z4146⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1172 71),(R Z2354 u42 42),Z3696⟩,⟨(R u10 (R u1 Z392 1) 10),(R u26 Z1507 26),(R Z2619 u179 179),Z3952⟩,⟨(R (R Z702 u80 80) u94 94),Z1799,Z2843,Z4058⟩,⟨Z940,Z2052,(R (R (R Z3316 u120 120) u124 124) u126 126),Z940⟩⟩,⟨⟨Z158,(R u57 (R u26 Z1239 26) 57),Z2394,Z3824⟩,⟨Z503,(R Z1577 u32 32),(R u60 Z2656 60),Z3973⟩,⟨(R u71 Z748 71),(R u37 Z1874 37),(R u57 Z2923 57),Z4080⟩,⟨(R (R Z994 u28 28) u148 148),(R Z2195 u171 171),Z3384,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨Z285,(R (R Z1364 u28 28) u155 155),Z2439,Z3908⟩,⟨Z545,Z1598,(R u37 Z2703 37),Z3994⟩,⟨(R u65 Z840 65),(R u37 Z1908 37),(R u57 Z3015 57),Z4106⟩,⟨Z1051,Z2241,Z3505,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1137 7),(R u101 Z2311 101),Z3642⟩,⟨(R u7 Z340 7),(R Z1469 u157 157),Z2548,Z3937⟩,⟨Z644,Z1728,(R u56 Z2769 56),Z4040⟩,⟨(R (R Z914 u90 90) u114 114),(R u101 (R u71 Z1999 71) 101),(R (R Z3234 u64 64) u191 191),Z4152⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u56 Z1195 56),(R u106 Z2366 106),Z3742⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R u26 Z1518 26),(R Z2643 u113 113),(R Z3958 u126 126)⟩,⟨(R u7 Z710 7),Z1818,(R u56 Z2862 56),Z4064⟩,⟨Z947,(R u57 Z2076 57),Z3321,Z947⟩⟩,⟨⟨Z162,(R u57 Z1248 57),Z2408,Z3868⟩,⟨Z515,Z1583,(R u56 Z2660 56),Z3979⟩,⟨Z765,(R u101 Z1890 101),(R u57 Z2927 57),Z4087⟩,⟨Z1004,(R (R Z2219 u105 105) u123 123),Z3390,Z1004⟩⟩,⟨⟨Z293,Z1384,(R (R Z2460 u64 64) u176 176),Z3912⟩,⟨Z551,Z1641,(R u37 Z2716 37),Z4001⟩,⟨(R u26 Z866 26),(R u101 Z1932 101),(R u57 Z3112 57),Z4117⟩,⟨Z1064,(R u106 Z2251 106),Z3545,Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1103,(R u106 Z2262 106),Z3603⟩,⟨(R u71 Z319 71),(R Z1392 u123 123),(R Z2483 u80 80),Z3919⟩,⟨(R (R Z595 u74 74) u80 80),(R Z1657 u80 80),(R u56 Z2754 56),Z4007⟩,⟨Z876,(R u101 Z1938 101),Z3168,Z4123⟩⟩,⟨⟨(R u1 Z39 1),(R u7 Z1148 7),Z2333,Z3663⟩,⟨(R u71 Z363 71),(R (R Z1494 u89 89) u94 94),Z2594,Z3943⟩,⟨(R u10 Z658 10),(R u106 Z1756 106),Z2806,Z4049⟩,⟨Z922,(R u56 Z2025 56),(R (R Z3259 u123 123) u125 125),Z4161⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1210,Z2382,Z3752⟩,⟨(R u26 (R u10 Z454 10) 26),Z1565,(R u60 Z2649 60),Z3964⟩,⟨(R u7 Z722 7),(R Z1841 u164 164),(R (R (R u56 Z2881 56) u64 64) u184 184),(R Z4069 u32 32)⟩,⟨Z964,Z2170,Z3327,Z964⟩⟩,⟨⟨Z182,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2415,Z3899⟩,⟨Z526,Z1589,(R u60 (R u56 Z2665 56) 60),Z3985⟩,⟨(R Z782 u32 32),(R u101 Z1898 101),(R u60 (R u57 Z3002 57) 60),(R Z4092 u114 114)⟩,⟨Z1018,Z2228,Z3427,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1121,Z2276,Z3611⟩,⟨(R u71 Z328 71),Z1428,(R u57 Z2490 57),Z3926⟩,⟨Z599,(R u37 (R u1 Z1672 1) 37),Z2760,Z4012⟩,⟨Z880,Z1958,(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4141 u114 114)⟩⟩,⟨⟨(R u65 Z62 65),(R u71 Z1167 71),Z2345,Z3670⟩,⟨(R Z386 u80 80),(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2615 u179 179),Z3947⟩,⟨(R u10 Z671 10),Z1787,(R u56 Z2813 56),Z4054⟩,⟨Z932,(R u56 Z2031 56),Z3300,Z932⟩⟩,⟨⟨Z155,Z1222,Z2388,Z3773⟩,⟨Z496,Z1571,(R u56 Z2653 56),Z3968⟩,⟨(R u71 Z742 71),Z1852,(R u57 Z2919 57),(R Z4074 u32 32)⟩,⟨Z976,(R Z2191 u171 171),Z3353,Z976⟩⟩,⟨⟨Z186,Z1359,Z2432,Z3905⟩,⟨Z538,Z1594,(R (R (R Z2694 u114 114) u120 120) u124 124),Z3991⟩,⟨(R u1 Z821 1),Z1905,(R u57 Z3012 57),(R Z4100 u126 126)⟩,⟨Z1022,Z2232,Z3491,Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1128 u94 94),(R u37 Z2285 37),Z3635⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1446 u90 90) u124 124),(R u57 Z2503 57),Z3930⟩,⟨Z631,(R u101 (R u65 Z1698 65) 101),(R u56 Z2766 56),(R Z4035 u32 32)⟩,⟨Z887,(R u37 (R u7 Z1974 7) 37),Z3231,(R Z4147 u114 114)⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1175 71),(R u106 Z2356 106),Z3701⟩,⟨(R u10 (R u1 Z396 1) 10),Z1509,Z2626,Z3953⟩,⟨(R (R Z703 u74 74) u94 94),Z1813,Z2850,(R Z4059 u114 114)⟩,⟨Z943,Z2055,Z3317,Z943⟩⟩,⟨⟨Z159,(R u57 (R u26 Z1242 26) 57),Z2398,Z3825⟩,⟨Z505,Z1580,Z2657,(R Z3974 u114 114)⟩,⟨(R u71 Z749 71),(R u37 Z1882 37),(R u57 Z2924 57),Z4082⟩,⟨(R (R Z995 u28 28) u148 148),Z2214,Z3385,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z287,(R (R Z1365 u28 28) u155 155),Z2450,(R Z3909 u32 32)⟩,⟨Z546,Z1604,(R u37 Z2710 37),(R Z3997 u126 126)⟩,⟨(R u65 Z849 65),(R u37 Z1910 37),(R u57 Z3106 57),(R Z4108 u114 114)⟩,⟨Z1054,(R u60 Z2242 60),Z3506,Z1054⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1139 7),(R u101 Z2317 101),Z3644⟩,⟨(R u7 Z341 7),(R Z1470 u157 157),(R (R Z2562 u58 58) u178 178),Z3938⟩,⟨(R Z647 u69 69),(R Z1734 u42 42),Z2770,Z4042⟩,⟨Z917,(R u101 (R u71 Z2000 71) 101),(R (R Z3235 u64 64) u191 191),(R Z4153 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u56 Z1198 56),(R u106 Z2368 106),Z3743⟩,⟨(R u26 (R u10 Z443 10) 26),(R u26 Z1519 26),(R (R Z2644 u113 113) u123 123),Z3959⟩,⟨(R u7 Z713 7),Z1822,(R u56 Z2863 56),(R Z4065 u32 32)⟩,⟨Z948,(R u57 Z2080 57),Z3322,Z948⟩⟩,⟨⟨Z163,(R u57 Z1250 57),Z2409,Z3895⟩,⟨Z519,Z1584,(R u60 Z2661 60),Z3980⟩,⟨Z771,(R u101 Z1891 101),(R u57 Z2928 57),Z4088⟩,⟨Z1008,(R (R Z2220 u105 105) u123 123),Z3412,Z1008⟩⟩,⟨⟨(R Z296 u69 69),(R Z1388 u89 89),(R (R Z2461 u64 64) u176 176),Z3913⟩,⟨(R u10 Z557 10),Z1650,(R u101 Z2736 101),(R Z4002 u32 32)⟩,⟨Z868,(R u101 Z1933 101),(R u57 Z3116 57),Z4118⟩,⟨Z1067,(R u106 Z2253 106),Z3551,Z1067⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292762 ok2292762)
