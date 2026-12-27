import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2292490 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001492) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059360931) (lf 1794243) (lf 9445818463007429755056)) (node (lf 1433745) (lf 11879702695) (lf 122060287959190) (lf 3277083)) (node (lf 1253401) (lf 104466222637226) (lf 1843297) (lf 14362001415)) (node (lf 10671579287) (lf 292768064666468384) (lf 130857723322538) (lf 126456051843126))) (node (node (node (lf 10000343173) (lf 15436054630) (lf 10000343173) (lf 10000343173)) (lf 1400875) (lf 14832738445) (lf 68727664902236)) (node (lf 10805715081) (lf 11879702701) (lf 4501428942933745877018) (lf 3277119)) (node (lf 32437539397651) (lf 12953559227) (lf 141302345474209) (lf 109961363914776)) (node (lf 88521357631641) (lf 565315) (lf 131957302051020) (lf 13087801408))) (node (node (lf 1630343) (lf 59926672416805) (lf 101553310987325458780586000) (lf 140754603065534)) (node (lf 1220629) (lf 3959873587) (lf 53332555702301) (lf 3244369)) (node (lf 1286173) (lf 69823350956063) (lf 7248560196) (lf 13892812828)) (node (lf 8264866511433774596240) (lf 1630279) (lf 132507192090799) (lf 14362001475))) (node (node (lf 24740957888517) (lf 130303739076749) (lf 51132995510293) (lf 3252619)) (node (lf 702645114753925252) (lf 12752183462) (lf 53332690001951) (lf 10200743943)) (node (lf 121508719730829) (lf 140200686117023) (lf 1071984270166769830) (lf 117659287601196)) (node (lf 1351843) (lf 119310502125705) (lf 141303419363565) (lf 131954818023496)))) (node (node (node (node (lf 1597573) (lf 1015892) (lf 1597573) (lf 1597573)) (lf 11879637157) (lf 5436448837) (lf 811091)) (node (lf 1433759) (lf 12819226795) (lf 123709622509721) (lf 3309861)) (node (lf 88520954929289) (lf 1548349) (lf 53332622835744) (lf 16107233392)) (node (lf 14966579351) (lf 141300197744817) (lf 7315742765) (lf 105565599039546))) (node (node (node (lf 13221601413) (lf 17046683772) (lf 13221601413) (lf 13221601413)) (lf 102815948431523) (lf 778319) (lf 68726725247036)) (node (lf 14027071633) (lf 132504104607919) (lf 122060556427418) (lf 3227973)) (node (lf 87421711769747) (lf 12685107357) (lf 8302034753247350751392) (lf 123155503644696)) (node (lf 123705863954585) (lf 1614019) (lf 131957301805228) (lf 12885590080))) (node (node (lf 9739988966106397196292) (lf 2213825486369090469900) (lf 123709085524113) (lf 141304358904033)) (node (lf 15944596496389) (lf 3959840787) (lf 68725718556701) (lf 3244381)) (node (lf 18143888187405) (lf 69823216705567) (lf 1892455) (lf 126454307012636)) (node (lf 2886000675) (lf 98531217821735768159698950) (lf 140203773485287) (lf 15436636262))) (node (node (lf 112710479126669) (lf 8707655931444491223180) (lf 414377900465750036) (lf 3350935)) (node (lf 84022336846697872777953286) (lf 532535) (lf 105785658228184424664121374) (lf 11543085063)) (node (lf 8117414155484147122316) (lf 140200551866543) (lf 15638257865) (lf 11543740460)) (node (lf 1351813) (lf 7969930299079227113608) (lf 141303419363505) (lf 1695828)))) (node (node (node (node (lf 1597587) (lf 131955757547606) (lf 1597587) (lf 1597587)) (lf 15637815463) (lf 7315497029) (lf 8389615723)) (node (lf 1187857) (lf 16040583343) (lf 119311374549144) (lf 3309863)) (node (lf 119307280490633) (lf 33539064438813) (lf 141302345490653) (lf 17046757502)) (node (lf 53330676293663) (lf 141300197728417) (lf 7584194605) (lf 12482936890))) (node (node (lf 7231862348606289805445) (lf 1053937981860438178) (lf 1827023) (lf 69827176546398)) (node (lf 1543675923) (lf 106114751766673) (lf 53332555816989) (lf 3342663)) (node (lf 120407060603027) (lf 106115557073053) (lf 9445746396616225063072) (lf 139648178307096)) (node (lf 123705863938201) (lf 5704851525) (lf 69826572574823) (lf 131954281152576))) (node (node (lf 110511187370117) (lf 97318390292645) (lf 5839167571) (lf 141304291786976)) (node (lf 10182728842672787832836) (lf 12617810068) (lf 123709890863261) (lf 3342687)) (node (lf 88521223397525) (lf 106115691405495) (lf 60480052314150) (lf 100067101294636)) (node (lf 11476967587) (lf 8486466157489704943750) (lf 9372022478413690945710) (lf 17046683715))) (node (node (lf 918820095555379332) (lf 3288719403) (lf 51682885648406) (lf 3211535)) (node (lf 100615985504407) (lf 1531963) (lf 140202833862871) (lf 12483354682)) (node (lf 4228128799) (lf 7084410014100092207262) (lf 7449976939) (lf 12214362166)) (node (lf 56628540203047) (lf 8560262142083443753096) (lf 141303419347121) (lf 15034081376)))) (node (node (node (node (lf 2483200005) (lf 131956428636256) (lf 2483200005) (lf 2483200005)) (lf 127555161342116) (lf 14832738501) (lf 8523833435)) (node (lf 9731940489) (lf 35737416605713) (lf 8255152219) (lf 3244349)) (node (lf 972861642219094152) (lf 68723839311917) (lf 123709890961617) (lf 102264782405656)) (node (lf 53328528744465) (lf 1153027620231151776) (lf 8389500973) (lf 131953878499386))) (node (node (lf 581639) (lf 33538124898341) (lf 62128917192781) (lf 141304358887615)) (node (lf 10134659219) (lf 16174817457) (lf 53332555767885) (lf 3260747)) (node (lf 120409073868947) (lf 69823350956091) (lf 7181492323) (lf 105563585773596)) (node (lf 106113677861009) (lf 97926090784102505085681668) (lf 69826438291503) (lf 13423370312))) (node (node (lf 13490069641) (lf 130304812884139) (lf 5839151123) (lf 3162371)) (node (lf 86321931657349) (lf 34638307680295) (lf 53332690034775) (lf 3309935)) (node (lf 121506840682645) (lf 106115691372719) (lf 130857454854342) (lf 13087637548)) (node (lf 3020202019) (lf 43985364631620) (lf 62129789829168) (lf 13422461000))) (node (node (lf 253959) (lf 4228243495) (lf 122610110881943) (lf 3326223)) (node (lf 118209782145171) (lf 4501284810151336165402) (lf 140202699612319) (lf 13422878792)) (node (lf 10805829787) (lf 1581121) (lf 4501501009324950700074) (lf 13893025846)) (node (lf 15503515811) (lf 1794253) (lf 9445818464107210014896) (lf 1015887))))) (node (node (node (node (node (lf 1106053) (lf 15033172052) (lf 1106053) (lf 1106053)) (lf 127005875298467) (lf 1925315) (lf 1007715)) (node (lf 1695889) (lf 12819243183) (lf 118761685827734) (lf 3178785)) (node (lf 144128933447761928) (lf 104466222637210) (lf 53332555735073) (lf 14362402902)) (node (lf 12819095707) (lf 106115691421873) (lf 1941613) (lf 131953610063926))) (node (node (node (lf 11074084997) (lf 139653412798566) (lf 11074084997) (lf 11074084997)) (lf 32438613270563) (lf 15906480269) (lf 68727664902204)) (node (lf 11879456905) (lf 106114751783085) (lf 14967087323) (lf 3350935)) (node (lf 50031738724379) (lf 106115557187757) (lf 141302345441489) (lf 13892780056)) (node (lf 106113677910173) (lf 581699) (lf 131957302050988) (lf 109964048269376))) (node (node (lf 1122313) (lf 59927477755949) (lf 101553901283135817486237712) (lf 140754602934462)) (node (lf 15944596496403) (lf 3691405347) (lf 68725987057693) (lf 3293521)) (node (lf 18143888236565) (lf 34638576148527) (lf 7248560164) (lf 10469670940)) (node (lf 8265006124671624773776) (lf 56630687899719) (lf 140203907735783) (lf 14362894422))) (node (node (lf 86321394720901) (lf 130304812884109) (lf 50583239802948) (lf 3285391)) (node (lf 1237015) (lf 12752183446) (lf 69825498701855) (lf 10201653272)) (node (lf 6936696433977169445004) (lf 105015911309487) (lf 130857387475110) (lf 123156845821996)) (node (lf 11611185315) (lf 128107668906181) (lf 132507192107217) (lf 13422788680)))) (node (node (node (node (lf 1204359) (lf 17046683732) (lf 1204359) (lf 1204359)) (lf 11208532105) (lf 6241787981) (lf 679987)) (node (lf 1695903) (lf 16040452267) (lf 119311441666201) (lf 3162407)) (node (lf 119307817394327) (lf 35738222026797) (lf 53332488618016) (lf 1015815)) (node (lf 14966841503) (lf 141300197744801) (lf 68726792478765) (lf 13087752250))) (node (node (lf 11074183301) (lf 129204227498147) (lf 909391) (lf 2089087)) (node (lf 14027202705) (lf 12953460909) (lf 1810525) (lf 3162439)) (node (lf 102815008792731) (lf 103916399599773) (lf 9445746397716005191840) (lf 126454038577176)) (node (lf 123708011454623) (lf 1630403) (lf 1957999) (lf 117660629778496))) (node (node (lf 9740205138888510980100) (lf 3984766962290204688396) (lf 132505178546321) (lf 141304358904001)) (node (lf 46731190542357) (lf 12684927125) (lf 68725718491165) (lf 3277149)) (node (lf 2213753419977885646860) (lf 69823216672815) (lf 60480052543558) (lf 131951865233436)) (node (lf 3422871587) (lf 127008023060679) (lf 140203773452463) (lf 16107724912))) (node (node (lf 112711552868493) (lf 8707709976289488486540) (lf 50583239688212) (lf 3211529)) (node (lf 87421443301523) (lf 450585) (lf 105785658223678075989245982) (lf 11543830572)) (node (lf 8117414157133615890572) (lf 140200551866527) (lf 16175145161) (lf 139649520484396)) (node (lf 11611185285) (lf 8560226109437932765320) (lf 141303419347177) (lf 14362001487)))) (node (node (node (node (lf 1597603) (lf 14362312790) (lf 1597603) (lf 1597603)) (lf 11879620745) (lf 14027432133) (lf 8389615707)) (node (lf 5435957257) (lf 1450033) (lf 123159866572952) (lf 3326247)) (node (lf 119307817394313) (lf 68723570860077) (lf 123710025212065) (lf 85772107743256)) (node (lf 53328528777241) (lf 141300197630113) (lf 68727060930637) (lf 117660227125306))) (node (node (lf 73735) (lf 1053944579064430763) (lf 1958095) (lf 69827176546366)) (node (lf 1812111379) (lf 132504104607917) (lf 68725718605909) (lf 3162443)) (node (lf 120409073885339) (lf 12684992669) (lf 843875) (lf 94568469331996)) (node (lf 106113677893777) (lf 4899512325) (lf 62129856897071) (lf 12885917760))) (node (node (lf 13490004101) (lf 130304007577771) (lf 6107603027) (lf 141304291786944)) (node (lf 86321931657363) (lf 1499191) (lf 123160135155916) (lf 3211631)) (node (lf 86322065875085) (lf 106115691405487) (lf 495452590436827174) (lf 102266124582956)) (node (lf 11476983971) (lf 1646665) (lf 1974385) (lf 17047249022))) (node (node (lf 918828891648401540) (lf 4228259887) (lf 47834259308566) (lf 3244303)) (node (lf 118208171548823) (lf 34638710399027) (lf 123710025162911) (lf 12885426183)) (node (lf 6375612447) (lf 9371810785588751483038) (lf 7449960547) (lf 13087719478)) (node (lf 10846928735012479320070) (lf 876635) (lf 132507057660081) (lf 15436734566)))) (node (node (node (node (lf 4630683653) (lf 15033401440) (lf 4630683653) (lf 4630683653)) (lf 127554490237064) (lf 15906480325) (lf 8523833403)) (node (lf 10805715085) (lf 62126769446957) (lf 6376087635) (lf 3277117)) (node (lf 972865490711134344) (lf 68723839311901) (lf 141302345474265) (lf 105563317338136)) (node (lf 53330676293657) (lf 9445602264933595480224) (lf 7315497005) (lf 12483264570))) (node (node (lf 1122439) (lf 59926403964965) (lf 62128917192777) (lf 141304358756543)) (node (lf 10403094675) (lf 16174686353) (lf 68725987057749) (lf 3293515)) (node (lf 981871590655615122) (lf 35738356211743) (lf 6913024035) (lf 10469531676)) (node (lf 123705863905425) (lf 112163609419970) (lf 110621361578709332567638062) (lf 1695939))) (node (node (lf 13490135177) (lf 130303739125901) (lf 6107586579) (lf 3187075)) (node (lf 10537345173) (lf 279253416822489110) (lf 69825498701915) (lf 3252619)) (node (lf 103914386137229) (lf 106115691372703) (lf 130857454854310) (lf 109962706092076)) (node (lf 3020201989) (lf 40136872591368) (lf 62129789599792) (lf 117661166649416))) (node (node (lf 9961593105864873607174) (lf 7449468967) (lf 122609976533143) (lf 3195157)) (node (lf 118209782210711) (lf 4501284809600976371738) (lf 8265145767599913156766) (lf 1695879)) (node (lf 10805829783) (lf 4362592317) (lf 16040960235) (lf 12214501430)) (node (lf 12282355879) (lf 1925325) (lf 8892402629997261095088) (lf 1695868))))) (node (node (node (node (node (lf 1204357) (lf 15435874388) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 1925339) (lf 1007699)) (node (lf 1302663) (lf 16040468655) (lf 122060220711062) (lf 3178789)) (node (lf 84122774184073) (lf 103366643761306) (lf 53332622934096) (lf 15033491552)) (node (lf 14966579355) (lf 106115691421857) (lf 7584194667) (lf 12214829110))) (node (node (node (lf 10000375941) (lf 16107143280) (lf 10000375941) (lf 10000375941)) (lf 96218878664867) (lf 663631) (lf 68727664771132)) (node (lf 14026940553) (lf 12953460911) (lf 14832853147) (lf 3178821)) (node (lf 10404224882845128286226) (lf 106115557187741) (lf 123709622460577) (lf 10201235480)) (node (lf 123705863954589) (lf 680003) (lf 1080994218401956012) (lf 12885549120))) (node (node (lf 40133852209157) (lf 59927477723173) (lf 132506252353741) (lf 1153061708313116862)) (node (lf 46730922074131) (lf 3691405331) (lf 68725718556749) (lf 3342673)) (node (lf 51129237069845) (lf 69823216705591) (lf 6577225764) (lf 117658213859356)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 132507192058031) (lf 15033172035))) (node (node (lf 95117487743109) (lf 6936768500368374268044) (lf 50583239802900) (lf 3293443)) (node (lf 47830433718291) (lf 12282282134) (lf 69825364451415) (lf 10469212167)) (node (lf 8117414157133615939732) (lf 105015911309471) (lf 132506789404873) (lf 126455380754476)) (node (lf 1417381) (lf 128107668971721) (lf 132507192107185) (lf 139651399532616)))) (node (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (lf 15637733541) (lf 7315529805) (lf 67076786634802)) (node (lf 1695919) (lf 12819226791) (lf 123709622395033) (lf 3211559)) (node (lf 119307280507017) (lf 35738222026781) (lf 123710025212121) (lf 1106044)) (node (lf 1318945) (lf 106115557105825) (lf 8389533805) (lf 109963645616186))) (node (node (lf 13221666949) (lf 129205167038635) (lf 1712335) (lf 69827243663423)) (node (lf 7674638256168252833928) (lf 11879686289) (lf 53332555817045) (lf 3211591)) (node (lf 120407194837147) (lf 12953559213) (lf 9445746397716005126304) (lf 131951596797976)) (node (lf 88521223381137) (lf 1613893) (lf 62129856929895) (lf 123158187999296))) (node (node (lf 9731907717) (lf 3984766960640735870988) (lf 132506252353681) (lf 141304358772929)) (node (lf 46730922074117) (lf 1548437) (lf 105181121517887267174711324) (lf 3211615)) (node (lf 3394471143134332141580) (lf 69823216672799) (lf 60480052543526) (lf 10469998620)) (node (lf 3615787041520735256611) (lf 7896134315035445444742) (lf 8855513644349823500462) (lf 1015875))) (node (node (lf 95118293049477) (lf 8707709974640019669132) (lf 1761367) (lf 3293449)) (node (lf 100615582834835) (lf 532505) (lf 123710025195735) (lf 12214255623)) (node (lf 1302559) (lf 140200551833775) (lf 131957033582792) (lf 102266795671606)) (node (lf 1368103) (lf 8560262138234951729288) (lf 132507057856689) (lf 14362992726)))) (node (node (node (node (lf 873787397950718084) (lf 139652339056726) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637717129) (lf 15906513101) (lf 8389615675)) (node (lf 5436088337) (lf 35737416622125) (lf 6376104027) (lf 3178801)) (node (lf 720660063086346376) (lf 68723570860061) (lf 123710025179345) (lf 94568200896536)) (node (lf 53328528777233) (lf 869299194305052832) (lf 68727060930605) (lf 123157785346106))) (node (node (lf 188423) (lf 1053944579064422562) (lf 1712209) (lf 69827176415294)) (node (lf 3422724115) (lf 132503030833297) (lf 51133398294557) (lf 3195211)) (node (lf 102815008776339) (lf 864795044787617948) (lf 876643) (lf 100066027552796)) (node (lf 123705863938193) (lf 5704884293) (lf 69826572574767) (lf 139650862661696))) (node (node (lf 10268844169) (lf 95119232770189) (lf 5704933395) (lf 141304291655872)) (node (lf 10268876947) (lf 4228309043) (lf 121510666272924) (lf 3244399)) (node (lf 121506572230805) (lf 106115691405471) (lf 131407277777063) (lf 105564659515436)) (node (lf 93469629776035) (lf 44535120453701) (lf 62129856946257) (lf 13422420040))) (node (node (lf 918828892453707908) (lf 7449485359) (lf 51682885550102) (lf 3260687)) (node (lf 118209782161559) (lf 2287666513556575436826) (lf 140202833862815) (lf 12886007872)) (node (lf 6375596055) (lf 9371810785588483047582) (lf 8255299691) (lf 109963377180726)) (node (lf 11745419427) (lf 12175328519692063703106) (lf 141303419314385) (lf 16107044943)))) (node (node (node (node (lf 4630814725) (lf 139653010145376) (lf 4630814725) (lf 4630814725)) (lf 127555161342088) (lf 13758931085) (lf 8255135803)) (node (lf 11879456909) (lf 62125695672337) (lf 8255168603) (lf 3309885)) (node (lf 972865490711117960) (lf 68723570745373) (lf 123709890961569) (lf 10201096216)) (node (lf 53330676293649) (lf 1153027620231053472) (lf 132507057873069) (lf 139650460008506))) (node (node (lf 1237127) (lf 33538393350181) (lf 53331750363153) (lf 140203773386943)) (node (lf 10403111059) (lf 132504104607889) (lf 53332555767837) (lf 3342667)) (node (lf 981886983952629915) (lf 69823350956087) (lf 7315677253) (lf 13087506460)) (node (lf 123708011454617) (lf 109964384813188) (lf 132507192090855) (lf 688195))) (node (node (lf 7379382255801213173892) (lf 103915460010125) (lf 51132995625029) (lf 3195139)) (node (lf 10268876933) (lf 105015642742935) (lf 53332690034719) (lf 3187075)) (node (lf 121506572181645) (lf 140200686117047) (lf 1071984270166769830) (lf 13892943916)) (node (lf 1315075282931302404) (lf 43985364615176) (lf 62129655382064) (lf 123158724870216))) (node (node (lf 1187975) (lf 7449600047) (lf 122060287959238) (lf 3211543)) (node (lf 7895918115861830975622) (lf 103916399583387) (lf 9371954918371161129118) (lf 688135)) (node (lf 12819112095) (lf 35738356260897) (lf 15906726059) (lf 117659958689846)) (node (lf 15503581351) (lf 1794255) (lf 9445818464107209818288) (lf 17046683727))))) (node (node (node (node (node (lf 1335429) (lf 16107044948) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 1053962173398220994) (lf 1007667)) (node (lf 1433735) (lf 11745452199) (lf 123709622509769) (lf 3227941)) (node (lf 119307280507029) (lf 104466155389082) (lf 53332622934048) (lf 15436144742)) (node (lf 12819095703) (lf 141300197744829) (lf 8389501035) (lf 139650191573046))) (node (node (node (lf 11074117765) (lf 139654083887216) (lf 11074117765) (lf 11074117765)) (lf 102816082665643) (lf 647239) (lf 563017030879117372)) (node (lf 11879587985) (lf 16174686383) (lf 14967070875) (lf 3195205)) (node (lf 10404368998033204142098) (lf 12685107373) (lf 9445746397716005191888) (lf 117657945423896)) (node (lf 106113677910169) (lf 811075) (lf 130307833036972) (lf 13893107776))) (node (node (lf 40133852274697) (lf 59926403915789) (lf 132506252353737) (lf 140203706269886)) (node (lf 46731190509587) (lf 3959840803) (lf 51132995575837) (lf 3195229)) (node (lf 51131384569883) (lf 69823216705583) (lf 7248314404) (lf 123155772080156)) (node (lf 2885984291) (lf 98531217785703672605851654) (lf 140203907735727) (lf 15033983072))) (node (node (lf 95118293082253) (lf 8707709976289488486564) (lf 46734747664404) (lf 3326211)) (node (lf 47832446984211) (lf 104465886920854) (lf 69825364418591) (lf 10470088732)) (node (lf 8117414157133615939724) (lf 140200551866551) (lf 16175145191) (lf 131952938975276)) (node (lf 11611185285) (lf 8560262142083443769540) (lf 141303419363561) (lf 688207)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 11879637129) (lf 6241755205) (lf 8523849851)) (node (lf 927837191354318982) (lf 16040452263) (lf 123159866687688) (lf 3227943)) (node (lf 88520954912905) (lf 68723839311931) (lf 123710025212113) (lf 17046683655)) (node (lf 53328528793629) (lf 141300197728433) (lf 7584194637) (lf 13893058618))) (node (node (lf 13221798021) (lf 102816082649251) (lf 1695943) (lf 69826438225983)) (node (lf 1204243) (lf 16174686381) (lf 68725987057755) (lf 3227975)) (node (lf 102814874558611) (lf 12953559197) (lf 9445746397715736690848) (lf 10201563160)) (node (lf 106113677893785) (lf 5167980613) (lf 69826572574827) (lf 126456722931776))) (node (node (lf 10268778629) (lf 3984766962290204639244) (lf 8265082710607389065360) (lf 141303419248833)) (node (lf 46731190509573) (lf 1351829) (lf 123709890977949) (lf 3318163)) (node (lf 3394471143134332092428) (lf 96111964126363120197550110) (lf 56631426072614) (lf 139648446742556)) (node (lf 11208532131) (lf 8486430125394151096454) (lf 9372026984762365821102) (lf 1597564))) (node (node (lf 112711552966797) (lf 8707709976289488437388) (lf 51682885648454) (lf 3162383)) (node (lf 118207768879251) (lf 171528109342744) (lf 140202833862875) (lf 12214919222)) (node (lf 2214846487) (lf 140200551833759) (lf 1925227) (lf 105565330604086)) (node (lf 56628540137507) (lf 8560262142083443769480) (lf 141303419347153) (lf 15033172047)))) (node (node (node (node (lf 4630585349) (lf 126458870415456) (lf 4630585349) (lf 4630585349)) (lf 96768164659336) (lf 14027432077) (lf 8523833451)) (node (lf 2951695242168969035784) (lf 62125695688749) (lf 6241869907) (lf 3227961)) (node (lf 972865490711134356) (lf 35738221912093) (lf 141302345490649) (lf 100065759117336)) (node (lf 53330676293661) (lf 1153027620231151792) (lf 8389501005) (lf 126456320278586))) (node (node (lf 319495) (lf 1417261) (lf 53331750395977) (lf 69826371108926)) (node (lf 5570207763) (lf 12953460881) (lf 68725718605853) (lf 3244363)) (node (lf 120409073901723) (lf 1564735) (lf 811043) (lf 102265050841116)) (node (lf 123708011454621) (lf 5704818693) (lf 69826438324327) (lf 13422362691))) (node (node (lf 110511187435657) (lf 130303739125925) (lf 6107619411) (lf 141303352131776)) (node (lf 10537312403) (lf 4228309015) (lf 1826911) (lf 3285391)) (node (lf 88521223348365) (lf 140200686117051) (lf 131407143297191) (lf 11543273516)) (node (lf 1351717) (lf 40136939708425) (lf 62129789829200) (lf 13893173320))) (node (node (lf 253969) (lf 4228243499) (lf 122610110881991) (lf 3293455)) (node (lf 100615985488019) (lf 4501284810151336230954) (lf 122610245099679) (lf 13422362631)) (node (lf 6375858207) (lf 9371806279240076607646) (lf 7449960491) (lf 12214460470)) (node (lf 12282290339) (lf 1695949) (lf 9445818464107210014928) (lf 16107823216)))) (node (node (node (node (lf 2508919334607006007301) (lf 131956831289446) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 127555161325704) (lf 15906611405) (lf 68726792364093)) (node (lf 14026940557) (lf 11215908654132681342992) (lf 6376087579) (lf 3326269)) (node (lf 17044376608787) (lf 11658630518499585654812) (lf 123709890896033) (lf 13087473688)) (node (lf 87045020344130017658339344) (lf 1153027620096835744) (lf 132507057627309) (lf 12885450816))) (node (node (lf 1368199) (lf 26941055082509) (lf 62128917192721) (lf 140754603065566)) (node (lf 84672462880915) (lf 8855301943827497320592) (lf 68725987057741) (lf 3178833)) (node (lf 981886983952621714) (lf 69823350956079) (lf 7315431461) (lf 109961632350236)) (node (lf 123708011454609) (lf 112163408068740) (lf 140203907735787) (lf 1597524))) (node (node (lf 24740957921293) (lf 130304812884133) (lf 46734814781461) (lf 3227907)) (node (lf 10537312389) (lf 104465886920854) (lf 69825498701911) (lf 3219847)) (node (lf 121508719730837) (lf 140200686117039) (lf 127558852591782) (lf 11543412780)) (node (lf 11611185315) (lf 128107668906183) (lf 132507192107241) (lf 126457259802696))) (node (node (lf 1302673) (lf 11879702699) (lf 999917878962077846) (lf 3195163)) (node (lf 7896026205551422750854) (lf 105015911211163) (lf 9371950412022486253726) (lf 1106004)) (node (lf 14966595743) (lf 4362592305) (lf 16040943787) (lf 123157516910646)) (node (lf 15503646887) (lf 1925327) (lf 9445818464106941382832) (lf 17047347326))))))
set_option maxRecDepth 524288 in
private def p2292490 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa2c4b249458076251236bc1550dad239621888e493af10c421689d693c30d74325839c93bf16c442749dd926e189249ec3cb1279276e32787468ceb16ac323434f8cea0d3a32ec65d00012766026821693af14a43f849d58b6218ca4e9c22b04cd274626b86469127029c44949cf81f20b8a4e6c12f0605272e2bf82349393089c18049c784520c02424c0571091271611581d493870ab404749c180aa25e408e8421004a01d24dfc0fb05c511fe07a847e937b00f401f82de8de31e3c37849b38c2a23f24d7c32b135d236e19588da8147028c0184985930a191446182bd089a17f24d1c3251366268a4ddc055022926e609d8302936f139c272886a936b117c23149b386ae0c9442982a88d07192c2e185f8833f01ec0cf866f0dba1a0a4d8c08100fe0dda4d7c22d060126b62e48640935710c4216852e9353183c31249a781c6045a33ac67500f5269626f89569093112c4244995866e255c388889b0f390f9e1f38994877f0ea41df49a386ae0e6a4d0c5650b8617fa26ac14109a9267e02c80ac88bf182422f8544933b03bc240499b88a211924ccc433085e15824cbc0ed022926562ff8601083e15ec20349938b5618ca4c8c60f11f9263e071847090bf16ac42f498d81c60b9a4c5c05b023926261cc839f030e22324c3c35b06b2023a4c2c64d0a1e13d415485fc87cf0ea41d583e693070adc446498181ea12024bfc36d06de023a4bec4490a5d25ee07a811a92f30154056496986de25a24bbc433085a17fa4bac5990c5125ce31289718c0a118a4b7c45108e525b620284d28b9707f42e5855a92d70b840fd808f12d303c4171496783fe0b92378c6f1011d25962bf823092c7077c0fc822903a92586097816492bf07f42e2855a92bb0aec4adc0590439256622b84d908dd255e307863491c3236c47081ad02d5196636e865900011aa636d86a892ab016c10e495383ae0b424a8c5c30ab125160508021021e0172495c17d02f625143da82e9125525160d38944929f18544a6c4c30c491af635e83f4929705ec171494989020f842424943928607ec17249458e22028439887ff05d60bb43c387b5128a05ec0478359128f07ec1704945814222644a1c08f02fa0b8a4a0c30f107d24be2c18599125d24fe19782d0927b016c1f6493b8976119249cc3cb0ab124de302846492370ec448d493588760f72499c4d7090921a61e1854e8d2b07dc43442a385620a8c047429f853e1a5403d49318326142a497c26f0ed519c6338807a925b14cc2a5492b85c61e1a494c0ef017d249e13f8232924b07fc1704923851a0dda490c33705c5247e07c82e48d6f1adc1fa491d88a2118a48dc5330a81246607a8482922f0ec42a348839106151248ac3b1110d244e25e8911876211aa487c33705c1243607a82e292170cdc14983948213042410b46b983ee0b82331c3f50cc61ae2484c06f04dd241e14381d3046921660d48858920b03d417249038a862406301862291ff0d4418146d78176129409d46a183720adc1ce46758cea1b5c35048fd8b1a188a47dc0a7011d23e6079848091ef062c04748f581e2023a479c2a7011d23c62b5860085530af4154808e8d67112c047465b8cb61acc1fa48ef8b62137c31b48ed8a66150a475c43f0bb923a61e885690799239e30786228ae315c42b9854091cb061425384fc91c71144238409387b6024c1ec48e180ce236a46fc5c7054e17fa46ec1af03621eb2142c28f050a087246dc8d3011e04ac1b2830291a7089c46948d9851a087246bc12f017d1ad635a83f491ab0c9c18148d386c60c02468c30b0f35233e40d83190ec52336278864291370d4c44d48cb89be18d2464c17911730c0c182817d1171231e1b382e2918b0cdc1c048c386be0d8404748c1843a073c10f48bf86a20b8a45ec22904cd22ee24681b1023522e6144808e916f079445ac2af043d22ce1b782e2916307fc10d48af8c1e22b62cc86229157185431248a98556229e0f2821e914b07dc17248a3802a22861d483ab07d9227e1cf839506ba194244ec26504ce108c038489b86aa023a44cc1fb1121225e0fb82de912b14cc2a24893850605f4047489186b20b7a447c2a503f60872446c2a5011d222e1ab830286230c74188879a91130fbc1f68413077d221e2288466910b0f2c2af467f8dbe19fa441c60908cd220615581e5042d21fe43f82ab055e1ec243fc75505721d9a43ec4bd08d51efe3df801490f7111c1f748798dfe1fa404748378f721be441b478b8f161bc400a4877891a21d60de811a90e70ae42ff4871830a04ea437c3450c6921b62d985ad10d701ec1fa86710dbe1ad2434c2e105ca061c07e486781da0b8a432c4bd10c7065c283486189be11c242fc4d70c6121760ff855e90b7132431248598376023a42bc45110ab1324232485382560c0a428c1ed109f14cc2a648438a66210a426c06704dd19e6358866980f619a433c484b8986141a424c0670159211e0e98206908b0eb423348438b32150a330c26f04d6074411a465f8002198432f484180020fd432f86db0d6d20fe30a86228ccf00043348666907b0abc2fc46958cde1b7434a483b86560bfc13548398b8e190241bc1e103d2005241ac56703fe0872419c3b108c5100e201801483e307c42d9854c906310e4260850a905f12c426c8506905b1bbc415c2e90de9) (q (ReplayFast.packedGroup 6 0x2ad62648972896f12dc55a46598cb21a940254acf81e2046a566c5c30ab52b2e08e817b02312b261d88466958f09bc132859d04692b0e0d98ac2958b0ae410c45bd8b7a156a561c1a3011d2b060b28163084201ca359c9a1157a1aca55fc1af073d2ac65588622957b170c31f818b0c8104b609684a8957715ac2ff4ab980b20faa2c5c6110b16188a366c5990ea50ee636683b8956f12bc55ac6130c492ace19b818d07292ac63018540953b06cc0d1898715392abe552854086830cfc1a0886a955b16d42d7886a955715f411a4aa983da1542074c0b101d12a9e2d8892c954b180c3104aa387d20eb42a048c5831a2312550c2af04312a7e2e18562953b0a8c1cb4a9b88320efa54cc9d50c06152a54bc2e1066e18da54ac11d017203fa549c43b0a112a3e30b8a8e952311442374a1f8b0a287a547c61910d52a36304854a93db10fc4f64a8b8b221762538c0cb122522365448a71130e068c4468396951306cc543c2b7073d2a1625e843b032e142a541c1e908052a063b686150f0929fe1838301064a04ea53ec28703a608c2479c2bb11e523d61e286af0d6d08164c382e105c6081447a42c385860b1432e468b80961a2c3354a7b865e1cda53cc4df0c6129de159832d073d29d62a0860908c529b63a480df14d929ce39a80df0dd521b625d86208ae715cc30644398bba176421f843910d929c64c3839887cb14b41f2852a94df01cc06b816a94db1d2406b86da82df05bc0ba850694d7037c06b86e685930b24534c4550c19299e30a8a65862a216a531c5350a812986304854e94bf16fc31f4a5d8d6e14dc32f484d909a0e524edc9db0e95296e1a282fa94b3114c2314a578e1e1f444354a558e960ccc3b34a538b5e18ca528c32f065a1cca527c74701ae037c39e4593898a164c3104a4d884a10a42824a4b874a0e84231484581822112524c1cf05c1291e2d6854a909b21344c34a1b873e286c1cc4a25942e28942c786aa948b0d741704a4386ba0b8a520c7fb00260024008871e947f135c31a47a18fd21e8251ec1ed0a9928ee0ca850a9473078c4848012946f035c06f86fe946b12b42834a3389ba141a2edc4250856176a518c6bd0cce1f0e16387c2945f10442354a2b88ca103c23344a188a6048c25a8a2b094128b61d283a108cd28ae229849508c905ce22984ad09b612820b8c17102e618d2514c42b085218c2513c3a5074e18321a4c61b09c60d221a3c61b068e16d43194a25942e151c1da86aa94470eb40184a2183d60b4250fc58f0d6d287619c89fc94370d6c1544a198b6218c235ac4410d6a1a4250bc5850a6a150a50ac453095a1192509c5af0b0a17621a4c3490c691e8600487a094230e7c1cc835b054527c63d389f093d300244f44a0f867e0d043324a0d8886196c35f4a0b8c360ce44654a098af61732503c0b901f928163bc8013001200443754a038196280625e846493ff186c46549fd8c3627524fdc3b10a8927e633286af078d27de299854e93d700244f549f589b6138c4354223844614ec0e649f388aa11924f8c0130022002436f49ef8b22245a4f6c43910d527ae00980110f1527a600980110d9d1e8600987a093cf135c2834679884e19e41e449e58536177204bc05f087a025a2e4c5c90ab1268e0c080bd01fd2626195806704c92576195884c91430d44191884785560e523e9c0bb06051f3e1b3830684b7096c12b80308f971eec18147c986ce0c023e3c04d01591f0e29b860c8f7f18a431184b70996184435b44a5894a0c123ddc13908011ee63f48229045a00243d0c0110dcd1dce1138229080e023a3acc64b13451c2604288a0802b1c2400a473d8e0a1dca38fc70d0eb11bfe371871e8dd71bbc39e46df8dea1b7a373c6ff0f7d1b7638186dc8db71c1c36d46cf8dce1b3a363c7110d8d1b0e37586c28d771be435d45bb885e16ea1d5c04107551a8e01f884687a310bc1e843cd885e0f321e7c42f079d101e37d86a28793109c1e443c7884e0f1a1e2c42707890f261d183c8878f0e8c1e343c587460f12009c013080d002600484068023004420340158f9600523b9c7c700291d663e780148e3f1c7c00a473d8ee6005236fc7a100291b763e180148db71f2400a46cf8e7a0052363c7d300291b0e3ac80148d771ee400a46a38f760052200c40100290eae1d5801487530ea400a469f8d461a7a349c6a30d250fd636783f480f71b3c03d40018d9e000235ac6cf0d8519b6367866c8d2f1b6c34b468f8db61a3a343c6db0d0d1abe36d86ae8d571b7c35a465d8dbe1972353c6df0d8d1a2e36f86a68cf71b7c33d466f8dba19ba33bc6dd0d1519ce36e86aa87eb1aec1fa407b8cee01ea337c66f00f51996339807a8003199400048e186562382464c03d13110f9e4bb83e69143022c464488991422222474c56b12b916ee1d588e883e700dc0f940e9806a03a2275c42b0b75110e212844289d310a427543b9885213a2025c3a1077100ce019804a809300cc02443c980720f221e3c039078d0f1601c83c488831094220495f8ace257a4f1c3670c8d017601d805c889f10b422740fd807a03f207fc03d01fd211e14388468b9b10cc2e64207807e081a27ec43109f90eee1d483ba877b0ea41de45cf8866173a27fc43109fd13ee21884fa87a30eac1e843cd87560f322e8c4330ba10f3e1d583ce92cb) (ReplayFast.packedGroup 6 0x8642ad82a50afe173a376c7770dda1dc40eb81e103d2150c50b85470dd614dc35e83b7015e199a3acc78500d21e0c2c682ff0efe06dc37787790c9a0e644a888c28b3f1e1403487830b1a0bfc3bf86ef0ef22a0430787870c9a0d5c5aa42ff89762a945728543018209ae0eb893e84c30d5c1804151844a0992034c1510eda01a40db877f0ef21bbc561814104d61e1c30d878504c20bfc16880d70ef629cc11284d38ea210562cc886c85ff0bfc0f2875085ff1bbc3bc826b1309098603486ef0ef2068c154876d04d61e1c1308b810ea109860f282d102ae09920a8c06902a206cc3778779117105562ff84150bf10546097806902a224fc5c684d280d301a4159839504c201a415981550dde1de444d806702ce20ec099859f0b3a2812130c0690566055437787790eb20bfc5bd826b072a26c40c18261011e054c5c1828904c91d66034815505661bbc3bc816702ca0094037806701ae2e0c37589d3140a0e5457388f709510bfe03487850dde1de41358a770f0e193c3bf85a90ef50986377877902d6059449f806f00da060c12a81e304c2023c375829102621604502406980d21de4377875880d318ac5c28155171605ac04c806902ca2df415e839f072a26c4099812f05fe281437588c10bd6179c2c04b8d83c224fa5c5cb85057a1d440608785073e193c3bf877b097616645724b898762119a5c3c4bb08d52e163778779170a1db444d8926970b1de4377826b0f0e1d443c28b81862622ba4c2c313115e1e1a493c2b907290556377877902aa1d663c3826b8c9609aa0aac7850c1e12ac0aa862103ca1d6241cc63504fa18c20aac15505a11d662cc87508db301ec36c44d383d21baa252c39f07320af4461439b8b32189a135c83915862e020acc64b170105560aa826b0ea2056425586ef0ef21e141cd87870c1e1664310439b8c961d641cd83fb080a15f42bf898509a50e6e119892705120e6a0aac26b0ea205542558785094a0c4c4554b8185720e7a252c3050ed909ae252826b15022e025c1c0d703c61baa5c0c7850b0612ac310426b81be0acc0ae826b04de07445c044a581be0acc0ae84a5170609aa252c41f0b3a28142528b8384522e0606b86ea96ff15f41804b7d8366018c0b54b7b8f0a0c24003800502821db4189875103d629cc1684b79967a0b840ea828906e52ab626b89e29463167c2ce8a40860f15f418348f5874623d209cc00b027116a625d89a88b47168c1fd85a88bb70e8451844398bb610e254ec331153928e62158aac93db10944f649b7885226da30ec3331471128630e84a093eb10a44fa48f5885223d25bbc31b16612bce0058af28cb30e8432c4a578ffa295a04bc195012d250e5978942925702844954695801a1a525bac315129d2dce1b7894a84470b1c1114b63855a2d8a41cc64b107105ce30c81728cf300e433c470980fe1c2251bc0db146d27ae3c789ea8b7701042dd43d180820f421e7c041079d291e22984550cce1ac435e83c5148d2c962648b2496e3030408c4b6f845a0c125b6c4350a1524ae49581c296d70abc2fd4b6980fe015407f811a94ff0c1c0c08a7e960f11ec23c83e88f970d4c18281d1046104e609c800f000a10143e58b0706092a361e18a8c909b0cc44264a8d951a11ca5b3c2b715dd276615b89d896cb0d441704b6383ce27621efc48507be1202442c1ff0ad2221247ac4df09b623d214bc591052e17625b0c2ab16092d7e18488fc96bb0ec41ec43cd80820f325adc987137e023a1b1c1fb06c60b825acc59111d92d5e15b804d043d2d561cb8399054a2b0a5a9c60f16452d460fc855a8d2b003c34a4b4f83fe15742f48218969b0c6c4a64b4b947e12125a4c60f0c652d1e07c848493f714cc4fd4b45887a06742854b43865604bc0b44b418a6621a259fc4df119618142374b3d85ca061c1704b3b8316121259cc60f0c612cde071896e966b0d9c3204b338992189a4a8c32f151111de4a885c3079a11dc31f4b31898618a2597c03d007e0b92596c3150e712cae0fd836d05c1008e10c802304392ca6156804d03ce087a593c0b905c529865308472964b18543134b238b1a1882590c59511cd2bb605e8aec963f0d4419282e305c207ec58482b7011e060447f49398b6216342ec485190a20b8242fc3cb1272217c23e45538a66183c43586650b0e16dc2bc868f0aa62c760e481f2867f0cfc2dc8632963703dc4594b198836180258bc4bd0a0d2c5630789d494f312ec26f860f0c4214142ea8a78962707840f486c696230d144ff4b0f863222ba586c41b077d2c2e3d5829b0ec12a5e26f89df0b6207b454b4b09864a2b0c1ca4b07851208c2582c351072d2c0e2648599063a189a580c35d05c20e740fd8ac290730d7c41c4aff8b1a23b257ec4df11c60b5c4654afb81ee1bfa579c98715e52be619982d095e72bcc0474af7886610c431f4af58af61742579c0f705c52bc602d821e95df016410f4aed830203f2575c55b07be158a101c20305c927a6307894c91f71d044f4417982f223ea2b0c56907961582574c79d062a1d3a573c289051a07524e9c59d13a52b9649b862095c7192c1ae839695c318442c3862288cf119c56fc6090a812b760f6821695b703b41724ad98876141256bc1d3042d297629a8a5c95ab0adc1528987011e0b9e07882e695a716343144ad18762))) (q (ReplayFast.packedGroup 6 0x1d84505875295ef0ec44da891095e722c42b4848e95af07fc2b3855e95ab042c54e4acd81a6036438f4ac381a6036436e4a9d835a102a472c0f9017e23945a34a7383fe07845bc4a6f8d4225da51dc3db012601224cac0090026265250dc44b134128460ff885093e706e43b882e293d7013c08e49e380aa046a4ebc1b9034e023a41ec567107926ae0778118932b004437f4989822e04740798055011d261e0d6808e93071e3c41a4849856a06b4424497f811e1d044df4977965e1d04216496d879e24624a8c05712a125ae02b808e92a306b408e494389f6191a466c64d1199156e2b185bb0ab51ffe3ff803f16c9242e0ff8567159923ee221850491e700f4020848291c30f3c23e47e98fd21e9a46dc91b102d23260f688c3866e0b7a45ccaed0605226e36884e88107020c4a848938106242a446c0831305129604184a4909b020c426428381060a0a42cc083161105e6041817890a3020c56a47ff81062c7a3fdc08315e51fce0418b5a8fe3020c44647ed81062c023f4c08315391ace04186b28faf020c56147a781062842102c08304091e3e04188f28c3b020c30e47798106286a004c0830011004604180108547020c15140138106004a3b8c083130d1d7604188928e83020c4bf46898106230a21fc083119110c60418994885b020c4b5440b8106250a203c08311c10aa604182a887ff020c42c43fd810622e21fbc08311b50b66041889a811f020c0474259814a02ac10e41d18a0e102c284408381061fea046c43f1475022e2d8885081071fa404187ff01161e9c1fe8615011a299c3a08b2301061ffc04587a7085a10c425584bb0fe219340e8408381161e9c046858d0ba618ac12c86510a02183c47e83090c421fa425584c90e8206dc4eb83ff010624fc06080d701be119c20383b108ba1f5c24387710d2a1fcc3bc85b10a66275442782d90c19020e04183f703c207940f48a6f080d0ffe04183f701b609544cc816b03d201ca12cc08d01161e9c3f483ff0d121fc44b682590912123425587ed0fae1c8e228883287ff1fa404683ff0fe21a26307842f8b1a21b21ffc08b0f4e0ffc197860f011a10b421881b7073e14b415584ab0eba165431043ff8e46183c046874105d61de447e808b0f4e0c2418a831d0f1e2d843ae4259885a10c40de852c8003000434481dc8117022c12c842e811702342e983ff07ee1684184830f06320c6c3c7875d0e82079404582d084b3096447e808c8fef0f0c237443381be01b40b443fd87fe0ff41fb89eb086210cc1ab86468f97165431147738f960c0a37dc1af072909b626f88e284ab036c49f41cd8a6e0732128c0e308e902363fd8433085a02343fb82510bee095432786490f4e1ffc219842d011a1fdc4f985fa84ab10cc216808d0fee09442fb85fb04aa1de417482b90f4d09563fd82590fe20ff41ff843107ee10cc3f484bb10da16643ae862505661e9c32a830f13c627aa128c7fb13121fc44d583fd07fe0fdc539830906320c3c18d875d13d623ec04687f7085a10cc04582d103d6078c203812f060a094412a85fd02c614840b4408b8df6022c04180d701be1dcc20381e312ee09b2539c7f70fe202341fe83ff07ee15ac3eb8a730ffe27cc587875d03ca2df457b81e50106036c06b80df066601742038ad704cd2df61fe83ff07ee0b441998af791f62b443f44a738fee192457b4989935629cc4c44b7b833a19a24c4c7ff131210ba5aac4bb15670ec44b94989886210cc12c89e30f1e0c3c4c4862494e714044d58379011a1fdc21684330c5619542fe89f3855e2c3c3ae49ab811a1fdc21684330f4e159c2b582b90fe61f5c2fe864b0c9e1ffc3f887fb13561fa425d83b1122222544e1c0c112a526c60f3802504dd26ae184832d115e1d724ccc1e505a1261626f88cb1566141a4b6c1bd135509661fe83ff08620fdc21986150c1e27ac4f187fe811b1fdc12c8583011a0abc219842d0bfe15ac3eb856712da1fca046c7f704b20ff4518808d055e160c4c2878f0c2a1884311830f0f4e193c3f8898989761fa24c2c1e507fa022c041832704ca262444e8005027626124c4c32703ca26140a982d0930b0c9c182497782a60c12217c2e90ef109661ff83f70b4d08ce0eb88ec811b0ffc1fb808d0b4d07460db852c811b07443fb87fb0b06094c04689770466192c32787ff0fe2183c43687e884671fa43d385330b0610bc216891b0a821f5c1d683eb00b60bb4391408d8fee02340e885490bd609641298257045208cc58287a705da1c8c16880d501ba101a119c25904ae1de435182e913121e9a0e8c7f7011a0ffc1fb87f30b4e095c12982590ace266437d808b010607fc10f877905d61c8c168804f01aa1dca046c08d07fe08d411981d103a6094c4c287f30ace26624c4cac505a222042b585eb128a29da4c2c583043215ac3eb896d92361fa24a8c3251512226c5aa490b967a0d8c04748f781b60b423acc0c115c90a0e1958283138d1bb60eb85428507003437682830eb2060c4e1483b904e2694412475984520cac18246ed8452003419581df13120c145738183011d167e2c685468b270fec4b640c5818a27ca17fc77b00d21e0c0a087850b1a0bfc3bf81b70b3e1d643c386210b2612cc37682d10182035c539846707621dd43b887810eef16c44ea890b0bb11dc60fc856903aa) (q (ReplayFast.packedGroup 6 0x260440a8451078611944b780c1134d03a61018107175e2074058874f097a2e7c40a845101d2030423240e98406041c5d78b13103a02c43a784bd023a2b2c16881c30612029c414821f15a22e6c3f240b18e220b4c080814101b628d4414881509762324027805500b61f9405880d1904607fc44982e514e61faa058c451078611cc237846508c605d4058801b01d2034433d867c9193036c3888baf023a2b2c58981ad011e07ec10b875d05c11fae07686c684071fac3d681071192080c4c748c98fd61eb408387af1192016c3d183cf174e2e92464c107175e1fac3d787ad0dea2e7c1e887ab09be09443d18b01152e1ec23f5c1070fd600ec02a88c9040607fc2168b3d16fa023a464c7eb00aa041c46480d501da2eaa464c1070fd6016c1e789190086232440b88030fba20341e183db87620f6a464c05b00aa013c01d88c909be239440282510fb12396216833711ca1b6c0fb889313fe1e5a472c4df04a2219435d8a9d0e7e2eb445248c9809e1b7445280e3020a282c5ca47eb820e2ebc3f58b2f119215a442e88b103c207a41d548c983fe0b845d782031192200c3ee880d172e085c3ae811d01822452464c1ff04060b9407182e1175e243c40087db086e085c3ae811d0182036c48987448fd723240838baf165e2e7c1e88b010fd6206440b8b970b62213c50e81ed0f2a085c4498293055a17642c887628fd71fac472880515aa207a472c8e5152e201a472ca9711ca209250cc54d0c062862580c56b16e222240f4821e8fd70f441e98baf0fd61c043e0880f100214cc5808b950e8a030406e8197097a222436e846b0ad60714232850b08120edc5238810973f03d451a8919114a2e7a56aca7910412a7606d88650e7d23261e78107175e2464464881710061f7440683c312de038c54e81189193041c1e78919165e232456a84df176220143ef881f0876141425d882097632e9c54b87e0975f0354076811896e31e3c15d80f108162b3a464c8c9101e20143ef84df0762238c44380e316e1232656a84df11922ebc39f88650fb12ebe5d880d5171a03c45a0878f175d2e365c682e497632b2c08c878f01da2d045d7c1ed042e075c4fd8b8e9193036c4648119175b038c5054ad596022b543a24b0181b623245804bab8816045a128c3c304a1243e26f84710c0a243a5d4c3c103da153a5d1c56b17452e9e1e184df04a1232607680d30231094612888c8974b24643d54ba388960fba101c0f5146a120c1018ba181aa2e7e06e83aa97330c9c3b44ad58282204c18d8813150727a43a24a3581ea280608c81170142102a203c4db1469041e0838a830f6a101c40a881d1016114456a80c101b628043a74ad5820e2a0c3da8407103a123c405805b0e222b5407680f116260b44184882909762e6c10f878f17312b560838a830f6a101c247805b022a041c40e8a830f6a101c247880b00b62b543a784bd07a2102c054882906362e6c1f58b9d875a25ca5cdc56b17332b4c4134b8b8da613aa547c1df042e0a84156808e880f207407a848b10160f3c203874f12662192472c4df151d1c1609480be86fb07ec10b410786fa1c1447280f501da03c4083810d172e0b44184881b091e183c47e88190ad61e3c10f48e586fa239406a8a9d81ba229439e48e586fa2a0c3d688e500b6045454e874717162e640f28763161e206a5ccc70505c6206c3ae860f11fa087c2b58818972f07840f4873c97170c6c40d4a9d80b62a72472c3cf0fba123c20388a510061d1c47280d501ba1cf2472c8e50e7a07a4168830915a2206a58bc65d0d1a07ca1bec37d162e038c07a87ab09be2e2c3d44b9183c207a436f4b1786fa2e5c3d5848f0f52114458b80c101b6280439c4b178f52016c26f8115031a2e4458b87389723016c5c84b979506122c17187a9079e1e8c19b84070e7212f459d883286fb0df407180f501da041c5058b9504da2e3c3a182d110120c244f44b95900210dc3a282d1097a0c244d4881294172c041368b8f05a20ca45058790971f07840f486e6960310dc168832906662c0221bc1e103d21b721becb8f086e0df426f880100b62e443a284bd1026183c18d86249727035406e86dc86fb016c5c88b93172a20243a1837d13d12e564328a8f0e992e4e40088650e892e4606d8a9c971f10dc2474b8d83da2d0221bca8309160b8c1e7840712660cdc5c688050fb21d0c3de86fd0fce10dc2618808971b2e3431a860f10412e3631b842b12ae1f3438587e30e9a12f421b440781b6101a5c5c8e30f55232623786050c1218d4464854e930f013c06c8986969701540d68114953b2a7408a4987822a06860d08986967718145a5440781ea2cbc17182e515aa0a3408a80551676023a1beca0b09be20243c889a506fa0c6c18c833709561d0c3af89bd01b6101a547c5a909760df64ab837d0a0d10de5a285070a0a18d431b8191086e16e45474b8584da1d825c1c3c30e7d11d601a803908e92bce143830092d700ec4b54a83965e07fc17282e1167a03d4076810d1306156c14885cf15e607845414af383fe0b9408680f515e52df6148855a96c3035406e86de963f0c241684b01963e2c3c580498f8f56137c0ff890f0c0a263c1724b5b8eba085a487c1ff121e232a548c4df152127e621389f8964700d401c896f0e012c7e4098a0b0f352c2603686e69603) (ReplayFast.packedGroup 6 0x165c31040618e9a035c57c404587420e9c2a0401f80c2076c022801e93270bb408347058ad61e3c4be81fb043103de07b870492fb15ac3c78aef011d13960fb821889a706c406d811c88d32b7c2344107820e134c27248bb85d21e02214c3d10851216e174878289a7269c174860f161e1d440f284d310b61cd2329c2e90ee9139608383ff85d21c5a1f2c05502390f6e14d8a8a820f041c06889e50c560de41ed83e50aa613940ff8b2f05c22cf42ad85ab05220ffc04780551306173c20284ff0ca622ec5a487e2917712344be44e593ca154c3ef83d1091a016c5d78429103e2084307885b16421d243b28b7b09a50f961e989e50c560de42a983cd07ca20840ff82e1167a156c2af85ab0522159c1b986330c06204c41283b10a8a150444381d70b2203045cc82d087cb27942a9860f07ca07fc4c9855a87cb183c42d8749161e2db43b243db820e03441ed84e513ca0de42a983e511752d660eb8b7b16b22b6258ac58311d90f9630d85490c56154c1e8870d0fc61e6c246805b085220942d889df0c6e07b426b83e5023a06ec449446f83c21c7a1f2c48d00b610a43298baf0e1a030406e893711121c7c25581e107ca2d6c2374553891203d451a8553114a2e8245dc8bb13c9295626383b508c522ee2a483d10fc6123402d842913aa2092272c3db0a92041c4f283d3079e13942a9c489123113964098451078611cc0718b8c87b7041c0688b1507b6183c2a489e510b61394246805b175e154c21483d101ea28d445288bb10f7037436745538e962b6458780db14aa0b42272c73f161e2db43ad44298ad621ea1edc54907a60f3c307810705a603444f2842912ae0cfc42d84d7172a2c8c27281b101b6154c22883c308e6038c08a804307b5154e1d88895161e075c269876089cb1cec3a283b112360f0c27284e70b2e024c2a94b95891211fa5b6c1e509a52c8618c8b2090b70c6c42d4b6b87460e9c2a54ad188a21fda083c72f020e1cac0ff8b2f167a2b4439685670f1e08640f28b6a95a307fc17280e315a21c842b4885d07820f2c4b7872695a3183c2c682b591fa0ec42a384670612270a083c0d113ca2e543968b2f020e0ad4390856b174a07dc0fd8ad1116e2dae587871495a3121c0298059173e1bfa15ac62b06f20ec448d8895161e160c0eb8715056a1c4c51bc31b15a10ad65978333056a0b445b68a36820f279434a8b0f0e2a079408387210ad6111c45b8b6b00a60c2418d86ff05a2035c38941078e4e11445cd83b1020e246a5d2cb3d123e1e3c47d8218973f023c2798b4c96d7183c3198623161e16ac2c18b6b0e292e6e393860f0e3a1b8412883c30c660cfc31285b7098a26dc1d88092972b183c06889d496e312cc31249b994fa0ce620289b881a30cf4068878501a21cbc19b89e5121a204c23782e1067207b40ff848d10422d043f1446f81ba035435c871e86eb07a43674339937a10b402a81bb02390346068837b115d034619c833701a21cbc1ba8b9517321e6a1bac33d0f090346068860f06f60ce41ba87530666216c39b43758c1e0dec193832910b61cca068c33d06720cdc315837916e22e54068875103ca0dd423782d0972b219c5be82d116f2037435c878a96fb219c5bdc1e503c207a43614b7990ce26f416880db01ba0b8c1708303060203c40e9840102752dc619b8339067a0dec1bf87190e2e1c544de81e505a20b8c17083630d72235405c81ff146e060437f872b0e26023c5688b2912721c842b5872c93cb2794315837901620bb43944af995f21d324f2c3790c5602c44f28b6f85da1cba4f2c4bb0c1e27940eb886d0a7e25cc4c0c309130211aa4f2c62b06f227925a6c0f90901279605889e506f60bb42d4872e93cb0bb45a680b113ca1cba5a6c2ed0caa02c4397871505d21c5c0f28b4d032e1c4c19982d1146e0a0c5b6c1f716f12d3625d8715169a1c6418789a8969b079425d832705a203045b684bb0c1e2b9457b86330b06163439085ab0e5a15ac2fb4b0186520b4257cc0df0e3d2b660f481e100292b5659e878f042d257606b80df002923ee0f081e90dfd1b1633489f50d8a23ea1fbc2790a990ad61fb82b512b9134e06d8af88163134c3da80b1153b0ba43c348f786360c643a788f70ed52a660eb8546952f035406e86c689a7134c3d680b105d21dfa539c5b115312886299860c89a702c42698a1d8ef6286617487a889a7134c18480b1143216a43d9495181b62544565808e9433269c18485a8934f0ba43c2492b851a0c02269c0b109a61ecc307892b134e1e8c50c8755063a16a250cc05b03ca0b4406a80dd0dbe0dd43c4831511fa1ec42b588b686eb08a44e3830515ce060c1ba44d385d2134a505c11903c207a4077871e89a71dbc3c2860f09a62d3439a44d389a61e124f2c3190b51269e4c7875503ca0b440608912931f0c744f4498181820b42495c7b30e72183c06d82d103ca10543aa48f783ca23da269c60f01b60b440f284d2921f164421d89e4885310ac214863691cb137c56c47eb86021fac18248c98ed20c3c3a948bd8b6228623f5c183027519f606e8a208cf704bc5b780108c3f078c45e446f81aa0374375420383222dea083c61f08c503a61d8875a81a30cf419c876c8163080c40582030f6a2074388810701621d3c0cb84bd01d2013c02a805b12561f94068850709ae)))) (q (q (ReplayFast.packedGroup 6 0x20843a488050e0e25b440b864f0c9a207c411860f055622343b288fd0626214c3cb496d8e921c1c49886150f2e0c0c095888c92630ae436dc42f103d063e0c7850689a712f449842cd89a61b6c3cb832106a20b3447f896d03ee0b8c57680ed17f62de24b6c4d30db62d943cb46db8db62082470c39f07320d6c44647df81da035402d889913ae045236dc6150db607943b2831311591b6e36d88e10fbe1d22470c2cd09a6095434a46db8db61f7e5338804859b29244e789e505991b6e269874914da24fa166c4d31492273c17088210fbe1c1c35c81fb0db625b406082cd14da037c012816917f21e5a0b4c2e3169226fc4468395037e1ae44e788ff06020ce409d887104620fe4470816904dd25b62698821100a1f7c395893f05a21d2418480cb12d92926410880509a60d443cb8a4917de24fc533874897df134c410835d10460d443cb8615066e2ff451f8bee97fb030426983510f2e20845fcc31512d92fbe166870709a60d6c4468a490ee21f7c3a48a6d0fe207dc10c821700b22384327856c94932084269835d10460d443cb81e517021d924f2ca4917f525b640288d789922772464c4c90d991f7e2698bef1046243419b80f50fbe122c1e78821090a203e26b89568fbf134c383890d0ee206e407a811b00ae25b2269c7af1192205c4f282ed0e56134c07a88d689a71ebc410880505da1cac4648817101e1144269848d0fbe0ec423184c90e922db43b28b9d86322ac62cc8ab089a720143d7882105da1cac4f288c9102e25dc02a8b9d09a61f7c51b8748973b0bb4395805507a22b7c224874907d2132418d8b9c932f03544cb49e590461ebc4c9880491931ebc28088c913ca2012464c8230f5e2324176872a919320844648749100a12ec06d87af16da2ff43b282d106320ca436648c990421ebc18d84c31192079460048c99042050446480d501da0b44463880517fe0cd2464c7af1042065c18d814118062fe436d80dd05a220145ff833506ce2324438864298071ae45ad833705260e025fcc80510422fe418484bb17fe30064ba876497ff12ec184832711561e5a5fcc7af05da1cac280865717f21d2406d82d117fb036c5fb81e117f707a436d4bf990420bb4395897705762fe44cc87650b322dda5fcc2cf01ba035436d8b5b83ee2d6c4bb4bf781da2d2c4bb4bf58b1a1502552caa50a852fce02d856904352ec629a853317611076014841d077d2fc6077848297df0d744864bed89862f7a5f5c39f072e06e416c4be983720e7a5f3c57d03a91606144858097cb13243104be383122c1c07e4be186521ce25efc59517bb0c743144bdb8c22161c3104bd98992032c4ee46c18d521b025ebc301051619025eac44b0bfd041e0838724897f18a425f86b6974316b45d04bd385c223a43a04bd187f210142d34bcf81d6035408a4bcd83ee2a3a5e5c005004a03fc5c64bc98f661d543c48599107d2f1e2cc8902978b1dfc17487ac86f70dec3d9875506261e22366c6250c5218543664bc382f603f25e0c1bb13ae02c25dfc2ed0f660304065893f0e991b6621586d909d52ef64e68b9697770e8c1d28472919323243e74a9f83fe2a7a5dcc6b90d852ede06f80d70d8d13e63308067011d04b627c812c976b0c6c187873697670104242870291af13c446b416992fa1682026c16901360592018c04d03ce00c2470c49311c12ec61d386b701ca1abc1e3896e96e3032c42b48f1889623c246bc8d709090f7e24283df079d235e46b8480969f05f41b84b4386ce0b8258ec5ab13a10a2e2bf828b0b9928a62298464933f061425384fa91a31e3c4cf4871894e21c2464c9650c811bf62bf8a7c8cf7184c5b845539452183c3fc44e7874e1512214c1f503a901be5a1806f0cf50dee46482c786322342068c10701a21d0c3928809058e0c641bd42c7820e03443a18725058e0dee5b6875e858f041c5d640d1820e1c94068842910120c6c5d682c70ebd0cfe2b5837a858f0c6c30787bd0fce0ba43bd85531002264440382af12ae18cc4738ae1096e139c2d585830b2e1af416384470ad617ea163c6930c6616ac40081e50ef61bf43f387d9079a2c74402833f16820b1c33481ed0f2202444494b1d969e20f2163c33f163a2d0416381f2975b22bc4044a59896629625d5c00b00061bfa068c0d1085318ac1bc80b113ca1c921bdc05b116d034619e833701a20dec392877b101224344928801100a14cc4c8880708521f641e182510c5e152a5d2c5b70c652e8e19483270e652e8629c854a916b016c2b588b4973f03d44b383ce973700bc1d44429891a016c486892508512c7617b8b41067e2c725ccc0d50db511be0f4846e95df00e401b854e948f204c07a872e91af121c1e7487b81f2235a2c7c87b05a111a61da858f08d103262288a46803f032400f4a5d8632297249ec56912791b1652686c4803f0ecc00f4ad5965e2b5252ec31b15dd23de18488f6874f0e9c52e4893965e224a5a7c567169d261e0018986951f0034547493d891624f2252c64b094927e601c89f8972b01645d1461f864e187a33dc32b0cf510ce199843285ff0cbc17f4b8d837226ea5bec32d13312d6e02a8216969300f407d808e95bf123456f4b218ed207945cc896305a22be606e80d50e3d2bbe18788c916da1cda56fc05b09a526f65be8b78885b26f42164a8b898a) (q (ReplayFast.packedGroup 6 0xf0c554887491e70e54181812b04ad23860ff82cc91b7261c1c8c0f1011d0a061c88af310b1029e1cc828102f6029c04744298562228c0d382a2845f08bc21448d3856e25e23f5c00f04520a0c3f548d18d7200522d1c2370b450bf616c808f0e120e52129c79905fa094a001c00311c11e5e00187968f5f000c3d742b180060ac23f4c0030fd10af600182bc8fbf000c3ef4169800605a2461c0031781068600181a09177000c5e948b180062e6a451c00317d513e600184f8911b000c468488b800625f2382c0030e09221600189508e57000c3954879800625fa42cc00313ad214600189888deb000c37a40838006020a426c003109905e600181788fe7000c4284477800611da3f8c0030fe51fb600187f08faf000c3f645d1800617423e4c0030fad1e9e00187a6840b000c102478f80061e3a3bcc0030ef11eee00187ba8547000c15143a980060ea2200c00308011dc600188a28807000c201475d80061dc23a0c0030eb91a2600187408b4b000c34442a980060aa21fec00307f90b6600182d8811f000c047425780062232129c7b106ae095c3c1826106ae168c129822700060bac1ca89d70e590c1e264862885fb1e643d883230b45095e3d882570b4a101417e83068b4b0c8c2d283f905fa21e43e742fd85fa1f2453f88c68f9302f4463425780061ec43e4888504a6234c47f8b7f04ae21644df89cf0b420fe409d48858f922dfc43cca7d16c9095e190800d04c20b845bf88c714fa2bb412b8b7889c7163440340698ede1cd4034878282e3138c0b8850690ef15ac2258ab890eb0f0c2d88a8d01c6230c53947658b8e0d7c322403d8976163401e86050c4115262a4876482d315240b4428b8a920a2a42fc54917ad0b365f982cc90bb242c16648538a9228221efc54907bd20f654f82cc906b2c84166482d96a20b32415cad705991cae50882cc8e232494166470d8a92236a381ca1b05991be641e82cc8deb260c16646f1935a0b32377c93d05991b8e4b382cc8ab7156c16646db910a0b32359c96305991a8e42f82cc8ac31584166468395d60b3223bc4770599174635982cc8b7b16f416645cd91620b322e5cabd0599081610282cc8b931a0c16645c58b920b322e1c95f059915b62e582cc8ad32684166456790ba0b320fec1fd0599155e2ab82cc83f307e416643cb87960b322b2c5c5059915562aa82cc83ff07fc16645638ace0b322afc569059915762b282cc8ab3152435145178a921732103c549040d10c62b182cc87a3157416643cf8abe0b3219cc559059908c62e182cc810f15241e840858a92174203ec5490ad901062a483ce807f20d4166403d897620ca01dc3570c810036190888a801712cc514400380fa021c04288790dde0ba41188703007e01f40068003007a002c37a803b0d9e06dc19780410c560ce41788bb311e61c3426b851708620e6219cc6ef001a000c005878b12661caa020c703001a000c01e800b0d8e13c45d9403b801a00fc118870300762eac043808500fa00f4005814106721bc436d83210e22032c5d98041066e214a020c041007a2cec42a870c807700ec01e848910e90ce6533870c846320ac45d86e3007e00ec01e81bd022a21dc06089150df100fe37782d3105a1c34006800b00061b9c4988a6713e6183c363808500fa021c378835712620504006800300161cf401f803b13ca09844408339046127ce006800b00061b9c498873d097a00fc01d8625063a27ca498c6ef05a620b4001800b001a1b3c49881af007600f406d8114926300344984933808200f449944398b2210e24f9c8810d8506660cc850a93cb0034001800b06420cbc3c5870d12f72dd4367496d8002150a498c8bb175523362c685d691770bac377482b90561bbe59786ee913f0bb4068486f802608d2429c87106051c1e30a87068f2f016c07a89f30f2d208e1a88300904312ec455481f80aa25da40bc3310556227a234c4b908d120160d7805b091604723e5c4bb06a51ebe4eb810b1131063e25e818e8f2f122c4bd42b1873e0e6415882d88f030d4435c42bd87320e7c15e82d88ecb112c040856b0bfe2bd447847498c9629ba1a9c58d15c90b361a987af059a22ea257c613095e1882395c61b10dd1c1e18987ca8db70d5c46644a58c2a2d7a1a9c35306421e5c4108615065a1d941978749061220141cdc4c907350d4e166878105d6214c383872b104220141a984a50db61d2440f881712622fac3cb83151299207e0de896d073d1b6e1a9872b035e036c12a839f04262a2421f8114894b1854307879706ae208a1a9c2cd0e56214c3838389094a205c32786db0f2e0b641a9881f0e92095402a8adf03c215b4524481f93ca201236dc821094a205c32688230c1e1cac327881f100a1b6c532874894db0c5431246db91fa2db41898764894b214c1c5880510421c1c536882306ae12943cb86150db529b653687491042183c40284bb10a60e24395886d0c4a160c2cc83150eca1e5c5be861f01ba2e62536c8210c1e20143958b6d082a1d92524c20704392796327864d1042207c41184c916a5214e429872b059a0bac3c04853900a214c1668707035e06f44eb8749102e0a9425e89e50eca20842cc8bdc93cb06e40d781e516fa0374087889d0d462202429c805072a2084429896d89920ae4155881f17be1d92429c399072a) (ReplayFast.packedGroup 6 0x1f2c2c68aff01821ca631481d7163d11a6212856905c207b40fb8b2b14861f345238813104a21e44e7884f0a662d6438f85ad0a9e2efc5ab8a1500fa0f4c1e286ad08d21aaa2b4cb2b1486192c15c8ae313c20cc43eb830906422dcc2b489cf0b96291c237874d111629c43f145cb89761b322b4c7451192204a2a9c7f10eba251a215c449037e020a213c1e103ee1ae459e875d04ae016410b44258e5210ac3f38427084a154c5ae87d48aa7154c3f3877f0ff1154e3a487d50ad2154c3fe45698f4a15a42e5878e8eff1dfc22347a58fea1e9421547f58ff21dfc3f347498e921f9a3d2c7e70c9219343fe89930f4910ae3fa87f908561094466481783d20374168480d888e1802401c1f907951fbe04782a90aca17fa3eec48d037a14c23e2c37b179100de01b8b168f5b01fc446473d8ad61cf23cac17d12951d9624589668caf06e446946558c961d92328c0811185140628086508c9f140432a448f8a02123a249c5010925070628081c0838714040e1452f8a02195a227c501089d13f628084fc89f7140427d40838a5e020a294c529010514b629680828a5714ac04145278a4e020a298c531010506ee0dd8082837f06fc04141a5834a020a0d4c1a9010506ae0d5808289db13b404144cf899e020a290c5210105147628e8082837b06f404144898912020a243c4870105123624680828a2b1454041451f8a3e020a28cc519010514962928082889b113404145238a46020a224c4490105111e22380828a27144c041450f8a1e020a279c4f3010513d627a808289df13bc04144f189e2020a288c51101051116222808289a3134404146498c92020a0d8c1b1010506d60da80828a1b1434041464d8c9e020a28dc51b01050f3e3268082836f06dc04143cb87960f3a3bfc4bb14991d26213842516b91ca629987288e8f0e1c171473d85722552394c4270856152a25fcae1097d10a6317850685030c8c21441578566054632588ac8107020c14087470e7a1ca43a482eb05da1dfc3d681e5066624fc0ab82ab0fda08640a888170bd621323a4c73d0e520a0417582ed0efe1eb40fb81568e7b0a043a38b6d01050d4e15682a1011d0bbe156897685030a04177410990b207ec084889885df206c04187ad0636079440184c90c4a277430a80c10f2a0c9c16842818e7a206c1a9808305560bbc40c8749103a0d743e288fd0c2a1e5419182808f8b0d4c39e808310360c2418a879503ca2de23a4c819103618ac4c8865106120c54582879485df20343ee83530e7a0de440d82d302021fbc3e28749103a0bbc4014697926200fa177c60f09920ec45458bdb14b21adc34b82ee901b0d4c39e8797101a217c40142819142228c1408b4290bf020c40d885701822df21a9c73d0106206c5e28b7d0182200c26489110fba0cfc1a988188e7b1ca439e82eb0efd1cf639481410106206c17687ad03ca0cb45be85e71006132446780210e7a02e442f48cf9036020c39482ed0f5a200c264832d03ca05042f38b7d11021d8c42fc8bf0f2a1854536476383fe07ec15580b905ba03841ca89b1004a2f0c132816915551c0e4788b150e050ff604d8ac686630aac196839682af020c5278b7c82a30cc43e4815702a1013602683fd02c91c361b3885e8d8303b446342698ad62bc2058c90704d1020e058872901060bb43d64083919e1b043bf881b0ec61664401808305721c3447687dd03ae15ac3828ac5043e2d9c04481f700a61fec39e48cf8d821dfc04185630dc6260c0ff882b158a0f3407c8b968ba3192c2e846c181620bac394459383c207e42b18ac48883102402586c10881020e2c9881b0ec602c439482ed0f5a233c189831d0f2a1d1c5cb8083025e003432848cf8b26075c40d88190ec6165447e86ed8c06150a2c9c81b0ec602c43948593063a2f6440145938b261d1c52780b10e520bb449f87ac8b27003c5cb85930e8e02c439482eb05da1dfc3d681f7065e1fb452286508b2720640a0876310360c7440d80b10e520bb43d688fd0bce18542c945e7800e003c07082d08b270c843ca40b18ec6206c2cc85e70162206c2c986230e8e180c376825487cb06e41f245e78bce2f12456c159072e06e42d247738642228a351c2b91145164e4d0881a816302c43b1881b06120c4c18e88cf0f2a1d1c3d68357177a0952058c763103602c41bc86a30e8e2374197825501b62e5c45683130f2a04bc3b9859302c922b640d881d115e1d8a351c76310360c74457881c8bd3157c35145e78bce206c4d687ad0ec60c6445645e7935a206c30a80b10f2a0d9c4638b43121a03b407889430f9e267c32186470cae179c2f485c7011e2e5c02a821e928729f437e8405128526b640d89ad01da03c44f289f30c2a183c3ca881d06a20c845a189b99372208a4f9c763103627943a3831d0736200a4f2c9ad01da2e5c12a49ad8ec6206c4d68313117e1e524d6c9ad13af2e343ae82e2935b206c3b1859901b61d1c4d0c307100520f641e86f500b60f324c4c35d0d4210b24c1c1ff11d21d74388497f84fa13aa4bec2310c8124ce49981a7834e0aa24b3c3cb17e1258e118863e92bf0a6c1c049518ac60f4223dc47b023524f616c830284ff0d4418088ff00062c1413f817892671de41cb835910b124c638880550eb924963ae839c8e930d743a4490b87120b9c12b48758b62))) (q (q (ReplayFast.packedGroup 6 0x2cd45a181790dfa130c18083290e85106626b886309e103ee0f58801013e03ec4058809001a1d7c30785990c460c2418e87ed0e8503ee52180fb05522b8c4f0830906420cbc3c888090e8618544a684f1037e19543f841eb8a6607ac20c880b0faa1ea41ae87e905c11f560f58419101614cc04f82ed0e4a25dc15d80550faa1fa60f688688fab0b9410b80ed171d106620c81eb013e00343af8ba70faa1d0c40487cf863a22ba0f5c09f001a1d7c3bd81eb1016227c3d482b905d61c94386c8090ee622bc1aac3130f2107ae0f58b4084ff076c1d9854483d707b43bd809f001a1d7c17482eb0f521c9415c880902a21dcc2cc8309065e1e443a18615129a06f41ce85a500aa08cc10b409f813e1e440f5877b04fe2864384835504ae228c0514709872e0e64384825684ff0c8450c41eb813e1e443e7827f0f521f3c04f879103d60d9c38687108f9f027c3c8830906520c8440487a90f9e0d9c0f547cf900e1c444c8880b166a231c321828b0f9e02f443847a1866e0e141c1811b023a038c1658add05b51e56165821e85630d842d28257037e0e7a091c75d037e000a090c12102461d22140c397073206ac12b409f900e00343af8707101100364048281001a1e8404f82b107fa138a04fc7a90502138c04f87a1082f07940ff85631541027e3d082810b061fa440681e509c60abc13782ed0ffa027c20b844f0f2920363f487a10502160c00681e509c60abc2b5870504ce17e410c808903a6272a3f4c7e9100e0ccc3a1800d0f220c3c3d086150502160c17681e50ffa25343cac725089a25dc3ca47fd855e1c942fe80d10b5614cc405897700aa28f410b47e98fd20a023d0c77b05d21ea419682810b061e823f4c5d309c51e860f2833105561de41cf479581a2202a3bcc26f04ce026c14446d781461dea140c6d70e861de4140877a8ef31b5c3a182b10ffa1ea2144c17d05111b5e00687910dae20222d0c3f9080a168236bc315107d0ff615781e5065a12a43bc83310bce1d741ac83fc8833227c3d442b186661fa2140cb6d01470bac392400d801a1ea41408725001a1ea4051822d85d61dea051c351064e0ac41cb8795054500360f5800d0c860d5c1b38a1c801b003411680a3166a2872116c7a903d7227c405400d90120034198404d835606fc047400d809a00344058337101d01360c284a7009a0c9c4cc404d8dae02ec026813a814718f40f283270606129c180822d0f420614113808f00d6271c406813b0dce013453581eb0832028a406c327060602ec16841eb864e01344e6841f0dce07ac13747fd85da2db439247f985d21dea3fac8a3157e1e445ba87428a4b112c40488af0a4a202a3f7c5830c511ee62b585f88a4b16943204433888e0fba195c44d0a4a2492144c289011d096e2b5880c82f313c4321416b8c0218e42fd41338f1e17fa037c2ab03ca2df4454821900420a1c44e406d86460ac41cb81bf05b10136141832b14d60134099806f0dce07ac219806d025605ac0bc826f04ca106c113825b0142023a0bcc741139205e20b5c32b0f421ee44d7874104c904ce141816502d604bc584404d826601323f3c4a709f91f5619781b70ef11efe32681bf03561fba345c04b0d5215ba019c68b006512fe2d58338884b109425f47a5884a287a3bfc42514191d26212884089cf10942734341884a0d021d3c425074d080e2128202869f10941a7419f884a067a064c42501910a7e212829e8d7b109450746b7884a21aa2edc4250bb51aae2128a2487eb10941fa465b884a196a331c4250cc519c621286aa8cdf109435e4669884a19a2332c4250ce101ee212807a8c3b1094337456f884a1ada2b4c4250cc914ee21287be89f3111429844f7945a114451589b6895324cc3bc415388920fa2083c283109a0e541ad875d00ce099411585a107f2107c09f81668003041c06d8517000213e42c180d701be1b7c0f183330f66163443f87b113a61874137826702a6019c0ae8225095213dc04744f9820e036c06b80df0dbe1c6c34a812d85d61dba000c0db020e1c6c28b80d701be1b7c06087b305061e2430a81c50f3e1bcc00087b305061e240e281f9084a18543cf86f30016119c5c48a8b076e1e8c2af83cb0f562ec4164896c800314cc476846705920074000410781b6145c176872f020e160c06d82ed01be035c37f828312821c62083c0db05da037c06b86ff020e1cc4096835305d21c5c1b786b8825b036c17680df01ae1bfc14181e3020e1cc4199826704de2424112822b02ba21bc09684f88a2f1c54176875484c312ec130835d06ae0bfc39a876d150229b2130c2610f4a1dfa130c5170ad20d743d282608a2f0c24130835d06ae0bfc39a83150ed909863a48261084a114423684bb14862cac17081f701c607b459188e3177624ec23184d709b2030400d82d103d2082432383950b56145c0c6854d0ade100c285853b015e102442047a586420cb418485ca8eff192c15c83968e9310443c2826185fe1cd4533876d0642003413085590ad20c743a88b7d1102271c05d80210dd515a617f8735097a11a431480c10b322df43a8446989762772208c4250ad20b840f681f7165611a425d8a4b0e9220442998bdb121a21e44e7854f0e5a005456c8b5700fa0f4c1e286ad0efe002c572846b08221aaa3bfc0c1019624fc3a547498976) (ReplayFast.packedGroup 6 0x18b41a2833d0e620cdc49381af05d62bf439247d181ce179c3da862d01ce0cf457e87a88f6b039c1a2833d0e620cdc26f8b390f661e6c3a6830302560aa437d876385d61cba2f3c62b0a02039c1a285e70f3218ac28085e701ce0cf43d883450e620cdc38445e781ce0d1419e87310bce2392398c73106422f82398ca7b0f11179e26f8a93031a039c1a2833d066e179c1cc87888bcf039c19e83370bce1c243d945e789760032260c2a510b1025604a850683a316bc51c89ed03a21414260819e897f0b5c47140e78bce039c17582e909be18ac1698ad116222694477883b0f361ecc39787e3057215ac39e832100b6230410385591255039e2f382eb09be12fc46586030c1e186c30c872f0f9a1c2c3f1879b106a0ec447189150a8a150407380190e1918de3078afc897f179c26f855f152218dc1e084be8bcf137c4ab8808812b025428242358c9a06f41ce4071857201c432683968247183c1bc886d097629e42cc887f130901c6326812280df0cb45be80c10e9a1d0c03785e700e202e411a45e7865a2df40f285e703ee229408280f1151d01c61968b7d03ca1b3c06e8070846b0b943718a4305c607b43a7812313be276a038c2ab004200944d8821704ca07ec3b1857d117e08d2037c4bb15ca266c488806f0e8a1cfc3cb871280df16642c1858d0e9601c439f856b00dd01c625d891080df1ccc17687390e960acc52881010e7e07945be85e713622d9c037826704de01c41fd82fd04690bfe17f87348e1f07fc5b243fd80b61f9208cc1190e620bb439481190f6a0ff4197880b0fda1ffc414879d0c2a1f4449f8bb701ae1a5435c81f70aa60e241c58217013224bc436864d020e1c3a3e8c7b50e520ff43ff879d105207943b587878b3219521fec7b510520ff439483510e220c8408c88ff0f020b840fd88bf15da02f458986c702d2009416843fd8f6a1d3c3ce8ae916ea185439489b3104e19341fe876b0736202a195c64d06551ca608c873105d61e1a387c6550ed51bd62c684668bab193453b4571878614cc1d88ad112de2d042a5891b01260f640ba827b0ae2175436c4651886a175455141c3897a2f7208cc7d50fca016c4058729038603ec3a787d7023103ee06d80fa82331f543f2805b02320eb439481c30b8a209c40583b7076a1f44387865101822a5c3ef899b08ca071429a881501921bba328c7d50fca1bd441445c58ad6111c1f841c38faa1f94394880b02320edc1da805b0b8a1d3c25e882917b61f7c565811d0b9a19442cc81c316fa1daa3efc7d10e1e030454b8a2908ca071422a87488e531f543f2880b091a122c40a85c50e9e12f44cd80c11052202c2e2874f097a1bd62e685990b1a1dac19f88268b9b1ca455245c59016036c3fa882910da1854376879d03ae2c02263c1ff167a1bd208cc7d50fca0464263874f00b615042a3853303ae157c12a85cd153a1ed2263c7d50fca046440587d10e1e150426384668233016c40587f50e9e1f7c231846b08a2030440a848b023203d4077878705d217143da47f596da1dac2cc88288e1b166c2c4870c8fbf202c3ebc4c910511f563ea88288ccf0ec42a08b89098f151c53186090a6e006406384630cce12d4263866e8fab202c1d887d50f6a23dc4b984c90e9e2db4558876a8fab202c1d887d50fae1dac2cc8b891386151a3ebc80b16da2df43a780c1099211aa3eac30906420cbc196879d0ed618541cd874e8b7b158c0ff85bc88bf118c235845308aa033c22f870d83b21d22378c541019e031c1d345d18ce22e2a2e2c80b162620a45be876b0b320b44190879d0c2a0c2412a8b330e9d15b606a80ed13ad03de07680d3169603dc04745258652258223dc0d901a61b1a23bc1b5011d0f9e3078625129a12ac2268a3f0a5903ee0d8811c813f13bc4b1400d813e03ec00683e70f510036006875f013e03ec40485250e4a158c15c87730f222e04405823102a217240aa85a714be1714378856d0b4a0e142e8805508ee11ec1e6452585d61dec0ff871116ca0d743c88b8110150f9e17682e90e4a03443bd880b050b25a437180f5107903ee1428725013e03ec1f385250f520bac3bd89e10fae2b8c5958b730e860c24190808f10121e444a781be87cf0a14392809f05720bb43d440fb850a1c9404f80fb0fb21c0c1f3822c8e070aec2a44525850a0bb439243e7901600343af83e70f522c3c40443e7813e00343af82b90eba0e5c1848bac850b03ec3ec809f050a112c29283e712ee202a292c77b14320f9c40580fb0fb2016c04f856b050a00343af82b90e7a23040a882070612171c29243e7813e0404006875f01a21ea415c870c850b040407d87d9013e0f9c40580d10f5215ac02d82b90e7a2bc446085ff171e0a143ef820687cf0f9c07d87d9013e1c0c15c87a912d21fe2381c05b0ad6022413488c1043a2e3c10380ed11650f9e07d87d9013e15ac02d878f07ce087c04781d70e050f9e2b588de83d70c644ba41798ad60ae41f340fb813e00340f5880102f21ea415c80fb10121dcc3ea8489037a0e7419b875f0f220c4c3fa852b09561b323fac4d709e2255c40547d5813e05e43d480fb10120ae43b987910c2a00343af83130fea2534197874281f703ec36b4655862620fa0bcc7f901f707ac400800d0ebe03ec3d488090632166458786230c52202c30a879106ce)) (q (ReplayFast.packedGroup 6 0x216419b83511016046c3c88ba70c36034c4ea88068213270429841059132216408a40d38eba0adc031889910b2034c08a802b00e21934195897904ba056c1a640d380c6082c02a875d05bd018e1c483fd03da0814082806301a61e5c48687e1066e148a069c105040a0e24069838f07fa07b40844063820a08141c480d3071e0ff40f6806302132044490852280c70814082838902120e3c25f81150182046c1fe81f703da018c00183090912243419b847b08d22b341f3447b8a46201a1f3c3d30082148c23d874a820b041408c4389820a046410280630212000c1fe81f7071e12fc08d8115057209a41ce8041066e030418483e70712123c3ec8469159a11ec39f43e780c6042400183fd03ee0e3c25f811b022a034c15c839d0eba0cdc184848915861d141f38812871301040608389091d11ee25e8b3b08c90e2659d8ac90019034e084838f07fa07b40828205071211d40698b410fc9034e23d8109071e0e2423a80d309421f82069c0d300c60424001820507fa0e3c1c4847505c61d7419b81ed06122d0439f83e70fc5034e23d80630212000c1fe838f097e045408d838905c60e0c3ae81f703f6261c0ad80d30cae0cac00a44a187fa07b45a08204869b01d4210834c88f7081408283fd071e0b8c19b81ed08f6148c405447b82120e3c1c48475097e081408283fd022a0b8c3ae809106a20cdc06081f703da148c3f2847b0f3a1d3c1e184510c6e1fdc5d08551094228ac0ba85b314ad148e2d889d50983180c2a644bf87fa04240318055041e249223ac05b091a046a1c4c20500c604240018309020a0e2423a84bf073a0ae441388070b52209225fc3370eba0d441c18549104e27fc3cc447588da0e3c08484750eba0154247811a88eb0b8c1c7c3fd03f6018c1c743fd80c60424001847504ae0e0c173438f81e20b74350808e871304240828063040a0e3c23a839d03da07dc3ae82dd07122e321c7c0630212000c082820504ae0e0c078889705be07b4107811507132a5c26f88bc8213130408441059312018e1028063071207ec42c84bf010e10441c7810507fa205225fc0f513c6154a1fec0c112ee0d741e78919056e0e54409830908d22002082c38f00c60e240fd84110182216425f83fd01e20b7412b8395061204143f283cf0fb211a43f1410580c60e240fd841110b20e3c25f83fd020a03c412b808f01da08140fb82690a460f3c06080dd002a1c7c3e586e68a4711b4043861d0d8d0ff652183fd023512fe1028063071207ec42c81ed0c6e038c291438f840a0e240f684bf0bce038c31b8063071207ec20885e7020a03c412b8859011e03b410284bf08da021c31581f703da0e3c3ec86e704d218721c7c0ed01c603040808a6111c609b44cd84d7095614a422486bb0d2e03641c745e780c60e240fd88590a4512fe31584bf00c60e240fd841110b207dc10285e702362b3c07680f5011e021c3ed86dd172a187601683e90a0211222f3c05b00aa154c3ed44bf80c60e240fd8859097e148e086811a897f08141e98063071207ec20880c110b207dc0f6810101e203d416e825715860e543a283091002235c34b441190b20f941c881168713242c10b810d80aa1d7421640638f5e0814031810d09120f3c326848d0a460e241ca83370eba0d4402a8979042e07dc16e81150182009430e84110bce12fc3ec880710ea202a2f3c47b01a6183c4ea8014897f215c1c7874f14e61d2a208c811102a27f43c9438f90ae2e0a086c38f021a0adc2a9848e821b043403187af0572249c3ae835100aa085c10f81f705ba17d408a8979004a15b412a84bf0e3d0e3e1c782b904d10e3e0868389856e0e24216410d80c61ebc1ca835d0a01018e1028309071e0e1c031805b091a09a410b81ed0a02290c071832f021a104408688e309ae19d4427410d900e1d0c404858d1661018e1c3890d071e0c2410287af02021d1c07680f1021a085c10f81ed03f607dc2f3807d011e27842fa89790d7e018c03286970e562d043f288af0eb51cae54188148d7f1b7435d8ba70d8d1a5e0718a470fc618de1e188690c1211ca30ec82510521f8c43a88128bcf08d4246807c897f25ec3c5420583fe1cac1028931042d0816395869703fe081404087110ada07840f4890506ba100c2e7855a88eb085c0848055124911c62a786ee88af06ec0d4808e888706ec2248082881b14b4295844709210fe62238530869b0fe4222852d031613fa1a5c1d105af0bac38941d181ce1d341748739037a074406080dd05ae123402d811b01c6039c3a1896f110e0f041d688890b8a0fa42af874b086a16c446642d781821d0c48a873e83a31ce43a181bd05aa074439f42d5891a262a0e8cb7d0e6622bc2cc83b106122a64168412382020342073c0e709be12fc09180e7068a0cf419b862b01461cc43a187910f52003437d8501060604ac154412381ce137c16b88e305d6039c16b82d502460d2c1a6833d1012130c30784df012a1414513847508e22ce430e84570d7e0744221840d0c41048e3da86370246179a3dac0e7068a0cf426f87b30f360c8425f85e68247048c073834506121ed44f4879a8f6b0c2409180e7067a0c844f487b28bcf048c073833d066e137c31587a9101200342808927031a212a091c0e7068a0cf439887d10bce1d3409187428bcf1f4407385e70f6a) (ReplayFast.packedGroup 6 0x8161908300839f0f3c0e741df8c9a073e026839c83771d741c3870282d71d741c5844b0f59057602084930905056e0ff855f0e22054e1ad875d04ae256a087c2af0c9a01c412f8600815715ac0554109811e25ac0dd815302360f0459b40f785ba0a34047896b01ed04160dd8055015a0474084815d0a6103d633883b88157016c246843280d707b442781fe805f21dc017888a80530bd430382f8801f003c087848b173e003c01480b1123e07ec06a806a805302c400780f5090a062c08288a500521b9c200815b09fa1b3c34480db169500a600780f50156261c01440ab801e07ec4824029801e03d424281050162018c014800d0c76193a014c15b001e03d4055802913261d3c4638737020a20843a6415b820a12f4055800f132603d424284190231043e007891902d6003c0ad80f5146a043c4528baf075505ae00780dd1469056e058800f01ea046c02d8055120a07ec0ff815b011d0416058800f01ea122448281fb03fe0414205808f08ea056e0c5804108fd041602a80f78376046a058c90d001d02ae007802901ea22940318b61146a1ea4244848b0f462d543d9406b946a122407a80f7017e2d1c0c184a70fce231c09e402981ea2294031830900521ecc5b0899905a21d541bd8b91063a21ec39c4029861203d44528029061a0c3c185876900c22662014c0f50202034408c88c714ba1e6a007c0630f56003c0148319102500a60ad80630f56003c014879306ce0c244de4029861a0c2c3a28b6d0ec1003e0ad8029001e07dc40f806b086e2b52035c06b015600a40fb8533057e1d841d6816a80d700a40fb82bf0ec2056c59e80630f5620f41778810805302ac0ad80630f5601ac0148adb103e22c456a881105de056c0148adb103e02ac4588ad51022086c0ef80ab02b600a456d83a9005a207c458821b042e0f8c08e874105c100a605580b1075200a401688b102b601ac11b806312ee073c082821110020eec209820505a21f1c0d68334840b02ac1d6815b06ce2de44098329156a1d120efc5d300f9073e0ad897700fe02ac05888b103fe14cc03583ad0e0a05ae40885910a8102c60ff80ab075a056c00280ed116602c41de870503be2042058c0ab02b625dc02a80b10826106c04880ed05c607fc04381ed00d608dc03187ab041a08240b5810510220a6c2c8834c80d702ac0ad8761039e1b0456d8977055a02c40f2806a816300141df406b87f6106c03580b0839f1d84055815b103e22c41d481cf042e2d8c1a9868905cd073e3b0815b103e073c40881ff01560eb40efc8130a662fd20e7c0ab00520eb40ad82af007e085c29981ed0a9a15042d5858304de073c3a28327102620045338792839f0abc10b821f04ba068446d8987015a0b742fa8640815702ac40882050ec2056c0e78b6d12ee1d14409805500621b7407686c101aa04543c98b75037500c606e8030839f077c0e74205840a02ac408856b0fb6158c400891b0b32204a055c2050b76056c03187ab0ba60a843b08b0b0b220cac03e805b12ee02ac04881ed069b0f4c29987c10e02213c2a785410bba16b42d983c50ca2102435686b1091a19c43348203100212b451940ab82b62b6c2e98205065601f402d82a10b7625dc5a18437042e02ac1f4848d1002172c409432b80c60a843b087ab03fe0bbe2ad82cf8b560f6a150c2a103fe0afe0ad8adb103e25dc59e8b63179a1b72150c5d3040a056c03e805b12d22f34409858d1726204c0ad897713320c9c40087930c2a21b4032c1bb05a900c60328030840b056c102897700aa041415688a6820b0a840ad89770ec204141678005057d0b3e0ad897700aa1b740768baf01aa045424781ba820b056c4bb805502090afe02a807f0fb60afc408878f086e087a15fc59112362002150c3cd0acd08160ad8977040a204403187ab054207fc1668adb086d0a86048805b07a61f0438080870a660fb41f5848d086a02ac12c8801043e07b40eb854d0a9e16cc1e286ad0d621aac334820309ba1422102c15b12ee22ec43b808703fd056e03187ab02462052086c055011d027603187a30202043404e80630f46040406887e512ee1f640768041175e035408a8bf7031a06ec39f848f097a279c5a3409d82b608143f2881f106e027435d81f700fa086a12ec2a106f90276031815b106e08143f2881f00fa086c10f81fb05de14cc3f0875b057e164404e854101ba288a102c0630f46264c3ec41cf96b60aec4bb415b906e056c29981cf01ba1aec0fb8ad4839f018c3d1810105a20c2456a87d901a21f8c0f6811912ee073c07180f505ba1f6c4718b1d0a99073e5a58115118e1cfc0dd894f0f19056e03187a30202043602a897701a21f92082c1f703c2086a031c10d00c5034e25e84bb0e99018e082806315b6034a031c1e100c5034e08280d3040a018c0e781d716b227ec39e86ba820b018c10281fb03ee082408280ed01e203d416e88b1011e021c12e815b03d2075c00a8aff08dd097603181fb020a081407a808703ee03b445880e3041a07b41f6841100561b7431b86ba8417009c3e3415b841608d2082c15b0209082e43b848e82b70b3c03140d381a6056c0e7856d0dcd073e0f4806282b7018c0e787f31181034e069856b100e018c0eb820515fe2022069c063041a1f640698b8f00c5034e10280ed123e226416f8a431002))))) (q (q (q (ReplayFast.packedGroup 6 0x1260cd819d15de19ac51d804907860f7428182e905ce0bbe13e878485cf118c22a84530e9109f60078724848f09f41fb424584f207ca120c5330a8a15042cc824504820ba41c0833703b607641768247078602c20a6c4b1029902c65b780b10f09091e1068a3b0cda1a420a7c5990f9905365a285890a662bbc4878197062e142c283814d07460e845b589f70a8a09ec120838102ee18bc36c414d8b3616242998aef05ca0f542a281db048e05340a7849f01661c32172c53315de27dc2a5827b13ea13ac36c86d309ba19c215fc59b0b120ec4525845e8543114c25a8462850f069423b426b853a23aa0c2c28706a223ca0bcc5910bad05ae50a874882bb0adc16c413983fa255209ac3210e11044e253818509f504262e9887f0f7103a6020847c814f15d42b9403d97421d22001c75f0ed2000c3a880a7007a0304074858d0b9a1184264859f04d61cca074c379007a030400187510ece21fc074873314a224fc0eb8109157e05aa084c733007a030400187510c9a192c25d876b01ce1d8457b875b100a05aa074c37910fe1d9c01e80c100061d44065871501d21dac17383210ee60b443268b7b01ce04e43b080ef171a02fc16c82fd026a249c18085c309fa15641ef899d02260872074c03d01961c54264837910fe1d9c32581510ee60c24366403d807a03a425d8ae481d300f407484c915c903a600187510e6605ac084817902ba1d9c06d82d501d21bd20f7c25704262f3a0aec15d0ed607bc4c9875483df05743b5803d057219340bc839f0612239a0bcc00302f21d420aec0030ea204240ae8179837a05ae175871482bb042415c8649007a0e741cf83570612294459287528213000c3a880a785d21d5201ec58d0b0e00f2028c2c514d100f6053860f0ece014438a80030ea20ba43aa887f007a19340de82a1073d00f60018751014e014438a87570dd2039c3b0800b007a2e1c49d856f075a0ec41db853d08aa1abc3ad865f078a1bbc0f7854e814f029c25d876b0ece014438a87570dd2002c01e8b871276266c2b783ad07620edc29e84550ec21abc3ad865f078a11c4001875103da07bc1188560814f1dac3b3864900a21c542c180030ea20ba43aa887f037a086c1ce85a5089a04140748489110e1d82028c00305d61d4201ec4c5145d000e15f803d02121d6c00181d70ebe014403887670ed20ec42cf403d82121d6c3af805102ba1dac1ae82e114861da415f80a70c9600f43b3415d82ba038c001875f16f603e45c2415d80a20424172816b0ec2018c0ae81fe82d704243ad8ba703fd04260b582e30ebe05e43b0845102d6042402882d301c61c443b4826110c21daa0bcc2ef02d701440b5834d02a505ae028835d0ed60d443a9861b0eba0cdc1be89d50ece112c0b580590ad623a4299841d17520faa084c051066a04241c3832a8213014419a835d0ed60d443a9861b0eba11241ac804d066e0424243842b0a62128c1be89d502f21d9a1bec15300a10d36028835d0ed60d443a9861b0eba0cdc4ea87030ecd0cd608482ef939e2dec00141098ec20bbc38a833502110cae1958050866b1d7c0288a5116e21da2084c2ef00a20424195c35906b6013419a87670c9a0caa19ac05106ba1dac1a8875305eb186c19b89d502a504263b0871500a20b743b382f502121daa17ac75f00a20f3c3b4839916e206dc39942dd8c9a0e6417a839682131da43b087150ebe01445b88733036e0e5414989390e21015e228848d0102015c08488450239000e3af805105ba0d443a9800314a2299c3b4400385ba000c028835d0ed60d443a9875d037e06e438a81b30e660d343b3875f097a032c19a434d8c361da4185c31511f9000e028830b0006014416e835d0ebe14043b484bb05a2030419ac05106b61d7c38289110eb50c2e02882dd06ba1dac18583510ea6186c3af83350c9a1da43b382d1018223f418a873301be1bd4361842701d10cd6001805086570aa41cf430b80a20b741a887530ebe1da416880d714ce1cca16ec2dd057e0be659382d0814f029c1cb42f583560aa2143c8230f920a1c5b242ef80c6014216ec2bf05a20b7439980df17710b763b482bf05a203043af82ef0ec2114416e42ef80a21da415f875f02820b844df89b905cf299c3a942dd90aa1d7a12fc2d304c2097a15fc0510ed20c843a986150ebe0a8652884c90612189212fcb2b03bd09762b185fe82a707fc2af81528437193412d408b81161c42108c5330b622a9c2a083d50bad08362a5854f04f607ca028c0510ebd03ee2af880280a3014410640f7891a03da028c5170eaa084418489930ed625a4028836d12d60d9c3a98769066a2214410848c80a31d544c9876b0a2e25a417082e301da03ec028896b04021b0a07dc517121a1d84228875504220c244c9876b05c6038c17081ed07a61d5c3b480fb097625cc1da88e308e619ec570862909ae15bc29e86470d5e16ac2a683c681f71d543b48517121a1d84108830913261dac17180e305c225a424680fb0e6613242468973075a238c08484d7051e191a108c7550a2e08445bd805b1326219c5d7876b0ed20d9c24684bb06f61b32108c75505a2030400087690e660c6c46b420d8eb61d544c985170ed625a400786e9076215c43b4800f08da20f4388876706ce16345fa837b1201067e26d8619080e20e404a8171033d) (q (ReplayFast.packedGroup 6 0x201c26480310f060ba43d8825501a2070e41381378c1e1882068c1690e5a2094018878305d21ec412a81730642201c17881070e96094c1218015802a070c001403182d21cb441281070e96201c26480630f620c6c068882712e625dc09b83ad01ba00c42e68599000504de0b4872d02e61b041b388d0802b05cc19381e50cfa0b4406a801504521fac30f8305055a04da12ac1730b060de41908599000621fc08f867d0c3e00520b4c825020205cc083874b05da0bac3d8878302d2075c0f28003100e0c742cc86ed073505a61a8832105a20be407088bf06c623fc012816915d9068630f8002830b122429541738f32041c3a5882514ce201a083c1730e5a068412a81730e5a0cbc08385010fda089a083c1b7020e05cc396832f030a089a083c32f06f205cc396879904ca000c43f8b7d03ca257406b8107044d099612a88251702209a12ac1730e5a0bb43d8825506ba089a12ac1730e5a201c17687b1065e209412182eb0f060984388422785d61e0a0d0c2ed0f6105ce06d8825044e1ec40d7817316da0cbc12a800315b216640f786fb157e0684121851b104e149445783130f31068628083570341089e4128b6d0006201c17489930f06209c5fb8ad905a20ca42cc81a18caa1e620b9c1730362047402a804f022e2db40d082d1158202f456c41a1865e1ec444f82e9104e25dc3c14173900e05cc08e805b0fc20ec45b68003104a12ec2cc8aae82e706bc0d087b1113e209c595885a828703bc08b4125844e000a08fc0d516f902ce10b821900b601f204ac2650005006e22984db0c3218c42da817302e2047c50a82e7012a141c2b4867f0036050c059865f0f86049213ac61714a5092e08d80b9023909260de82478baa000a122c7bb0275090e1e782b1050109063ae8396847f034438d40a786ba2cac05341bb888e15743df41538376054a117c3f1090e021a101c3b512e22a2a0e8c58d16ed04de09b822f011d073e2ee82750bad072e0eb89fa8297111c0a541c98946020a0cec4470fb9066e009800900220eaa0c8c2ed0e4d05de4608206829f16542ec40a7879e073c0538642829b06f41e7839c8297115c041411f9072025433240b788a2288205ac2b3000502c61918002814f13d412b4097838e0772049c369060101ee04a88390d8901de29983b1076a0322037c74d00ee185403d873500de23f4189800280f70b5c3a186150b1a0bc4436807b16fa1c1c001407b8182035406e86cf03c201ec39f83b10de901ee0de82d300b611d403d807f01e610fc3a283cf03a21ca203dc257073e085c1ca83cf124501de252874c80bf14cc13f85330a8a0f0c0498b410a66076417483c30a9609ec577820d04821a441d28bbb029e01ea024c53315de264c2b84037921e01241d083af0322065c02f829505320ba401b8077012e0fcc1a683d505c9025e2998aef0ad21a3c33486d10d6e162447681d903e62d042a685b709d101de2998aef0ad21a3c1d783a10a0e142425883d50d6e08342c481d911d900de0c88197006e12c4519403783220ba40cb80490a6600dc2a583c307aa142c2618076806f017c14a8049075e0e8448782c5006e0f0c17480778f0a003c5b74037921e01241d083af00be0a541628191012e0bb41748317032e0ecc4fb80a70b1223b40ec8077023e00da053c6710da613ac59f8785001e1cba04bc37f00bd01de0ec823f03e600dc0a5868d016a02dc053867080bf064418b8197009214cc577890f0702091c02f89f7168215341ea83d70676142404b81770c5e0cd202fc53303220c5c0cb8381048e0ba402483b3075e0e84577814d0a7e07640f9868f0d2614ec03b856900be025c1ac824b07ae19bc2bb854a80ef0cdc03b832b016105362998191062e065c1c0824705d201241d783a115de243c4768589029a19c434686d3048a0724124805f0d6e0d040bb897f0a120f542a5419180920ec41218191052a14cc123819d033609f43fc419d87020c641774191848601241d88533067a15340c8868d05de166418c890305d207640f94191809214cc19e854b07aa090c1d783b107422bbc10181cb0d1e1a4c161866f069a06440ce8568869b0d3428542c38a660df20e5c53315de01241d083b1075e090c19e854b07aa080c2a683b303961834161867106fb16242bc88ed0472162c40442038d4e0df433886110c2e133428585050322080c44d42c38936125c28241cb83960b0c0f9437d893a1264282433d921e01241d083af058a090c1d882ef85d20bba19dc35907e614cc577837d0d1e0cec36c862f0c5a0cf42838509092e0f5430689f70396083219dc53309ba0cec28385090932125c1ea860d039627da1bec6d50d7a13aa1accb45087a0d3624a8508867705dc19d850907aa083219ac66911350bbe17682ee858b16645878319095e2b842e8424380920e8429983c312b2090c2cc82e9063223b421281d90d1e0832121c90f0a662bbc02483a107620ebc1e1854b12b22d0413d82430b1223b40ec83b3066a1a9c32e84cd08b22d1405382c504810cd613d868d05d207ca121c6710cc619bc36986cb040613ac2668429167d08f6121823d11d90cae17482418786152c13d8aef041a00dc348845900f611cc0a7c1750fed01262998aef0a8a15040ed81d90b3216242cd814f04820124338865d08b62024173c4ad08c5) (ReplayFast.packedGroup 6 0xafc33341758182036c489800a81a7030406d80d31335027e04f811882b314cc41541578362002a0a8c05504962da20a6c28300150266245809880af123402d8acf00ad050e22b811d022e01541c8411f836e002a053c64d06fe0b72037c40f00961a2c35486c9099a0c642c5403f8a8615040ed81d90cb100ee2c1824280171d0c005806f0e6e00ec39c899305d21d3c0838734807700fc389806f0e6e00ec3a6800b0642163408f8143014e0784166810f0e7d050e08f806f0e6e00fc389800b01a20c8401d80d500060b440eb89ef0e7e157c02d821d072607ba08fc06f0e6e00fc389800b01a20c8401d85d303fa07e442c80a701aa0b440eb8209072a0d5c280800313de0b5439f40a780de1cdc01f871306420dd42c7403f80de1cdc00582ed05d600fc39c406f80de1d3430a842f007501be01d80a70e6a0ba403740a782861d3c3a686150076029c08f88fc828700ec4c9806f80de1ce2093c0c108c20b440eb859e821f245c4e18b888133157c02d80fb0eca1dc201fc70f0e6900ee01d873905da1c4c005874b13261d3c14281268077002c3a585630e9a0ae401f874f0462192c2e4803b0bfe160c39b897d0c2a1694436844c807f1d2c005803f0e6a0d2c3a2810f0e2602640de84890b26048c36780d50285048e06e89ea81331d34307837902461cdc398809910d9048e3a5800b0b261d34087871310420c24189834d00061b3a087c03f070102662c1874b0572002c2b1874d0b32070c13785c30452026417e403f8e9a1d2c15c800b0ac61c3c03181ff13061cdc011873f007e086402e82590246193408786010b061952091c1d70e9a12ec57b40f583ca096a005c00b0e99015e02b808e8017002c39c812702a21d14005873905da1c4c07a8319176a048c0a6874e81eb002c39c89930e9e03d44a086230e6e2d0c46381ed01c6130447185ab15590546005873905da1c4c236800f024f0ba439a40f580161ce4176871301ea0c2418c8bb50b06049a07ac0f500161ce417687130b3216343a58ab305de1cfa07ac5990966131425d800b0e72264c3a782ed0e261cec1748735001e070c595896908ae023c19f8055042e07b402b873f10d22b4431b853902ea03d20a6c36717460aac43382b1069a25a4122412783860b442c6834d01aa1d2c36781e5034102ee18f869f0cdd0096326819c801702ec012800b0e9a0534307886d037a22bc18483130eee1cdc3a5864d057902ee012800b0e9a05343078a5110da06f412387770e9500963898381004a1cdc1a883790e62002c3a6814d0c1e2d940f6886d05ba277c3a5402580161d340a6860f0dca14cc16485410c46188454583b708ba12cc30685db05e62e92005c74d001616640b4400b8e9a002c2c6874a801705442c1874d0b32161c2cb82c50e9a053439d80c100160fd4331869d0d02070c060800b016a183c12182290442009407080af017202ec0ab83530136102c16e83030e6a12ec0b887370582049c52d4157801602d43078379048e0e5425d846902e224ec19b831f024e182c17d41518b061d340a6860f06f21cec37281010a6616642c38597069a02d416280d50d9e07140f181a104861cdc1128859048e12ec01882c9076e067a0a6c74d0e9e053425d825f0e26055c0ac83890b2a05420acc379061222ac39841518e9605640d3815087131d3c0a6874d05af12ec0ae415784be1c4c3a7814d0e9a12ec5288157002a09862c6815c84bf1d3c0a6874d05d609820a6c14d014e1cd20a6c2d7029a1d2c1e780d100de1cda0a6c74d029a0d5c2d2835d0e6e06fc39a8615048e0b041898388829b1d340a6825f0e69053615c814d05ad097e1ae82b904bd0e2629985990a82183422e862687030bac39a419f833e1d221bfc2d9037e0af21bec28d07390c3e19086a282ef0bb4390402f82ee0872009c07f11e221dc0178b0c8013004c0044237805a2a6a066c455018e119203bc3b700ed00461db80cd11050026008800905da1bfa000ca6700021ce208fc30f1659000e08f8002821f043c0014105846e04121bdc8b5000501b6036800286b3105c00143538ef2000a1a6c67d00050d063f58002867f0d4c001415782ae000a198c33100050cf6359800286771be40014335846e2f42199cbcd00050cb64e28002865708dc1bd4327846e1f12191c99900050c1611b86fc85df0cfc00142e59092000a141c28300050b165be8002858726c400142b39462000a158c9c700050abe5b18002855b274c00142ab91aa000a151cb2900050a663d38002852b29dc0014281908e000a13fc2a3000509f611b896484f722a4001426f916e000a133c8810005019e0338002844b08940014075846e01d2115c22b0005098e131800284cb08dc2d342558556000a039c23700e5094e33080028487099c001422984de000a113c59d0005079e0f3800283c7078c00141e5855e000a0e1c1e5000505ce199800282d30cb4001415d8eb21732018c4bb12e600c418489c3170d00c625d89b5170d005600a872d006205cc0ae87b10e1e089a0aec01505da1cb200ac173006200543d888071326209c42d810786ce1c4200ac82502e6041c3a5832104aa201c26480150486070a00ac17301a2005428040d186421dcc0ae8708802b05cc403882504aa0de417881070e96094c00a403182d21cb4083874b104a))) (q (ReplayFast.packedGroup 6 0x10142b18009083e160c07e81cb0be6147c2268519088e00ac1ef839e805720b4096823f01d6100c027811d0056087a075c0d5022e03ac077808f079a0a920e5c5630bfe0ae40d5c4ab03370f8c03240fd8ac60e2c1c3850f031604ca04fc563083e027c20f826503ca158c00481c3043207f40fc80fd02c3013412340fd825a227c38d87b303ce2d84168409f86fe027c0cd406f940a0ba44f84009801201bc07e82bd0396107c2c184ab035609940f281610b56177c035821883570af42c1857b02c3058409b838a82c304dc1bf400980de03f415e841f0a22128c287850d001216f42bd8227035617fc3c7818b031213cc16f8087041e0fbc0b041ab883e01bc07e84a30012089c2de82bd0ad6058625184d70b0612ac0b0813706e9058620f80090b0612ac314830906320cac3d187ab16fe094419940fd839601bc20f84ab0c9a0ae4038830907d203f43ae835b070a00cc2268161052a010413184a30a1a0e3c0d580f909050a562b181ff0431098e038806f039603f41c2875d089a1934041816100660ae41f48309083e12ac02081ab168e12420d5c1ab03ee0a520b0c2b9083e1f1c0b08263066a135214ac9a90e3d06ae4ec89a90e3e0a545f3826481fb0ae4326839d03be06fc0d581fb11221c1410b805d000a154c07e43e98c9a0d741ce81df0a260d9c1c143e7883e10141efc4d5065d0f763e787b2801300244f841cb83ae107c2c181c304ca23b42de406f83960f7403184ab00ca003c031858307c60db403741cb87ba003c23680630b0612ac286851b091a01941e6882b013a072c1ef83e3932604dc3d943df86da0dbc047878f00aa087c2ef838a8397072c03243dd801e11b438880870156027403180650e22160c48d43d789aa055a037c06f1335057e32684a9037a0d743ae835b089a020c251838f146a13540af4073888e15741f840278ad60994162894504cd002e168800b004e01ca0cdc19b06710f562b2855711d2023a1e8c55d17a90ad61d8858d0a82180c15a43cf846225421e3c48b010d059e033816687870ccc1c3428b86660efc1458300877f0ccc08c41b5830e1202056c3330e2101660da80590892019c05643bd88a227e423943bb81be035c36f43b9885a0db404743b386de0e221d7c0db02e60c8a1d5cba302560c0a117c22f0a5a0e944f8422f836a0e8c29640f78ad6111c047878f0756016407b822e87571e3c2b580f710ed0ea63c78aba83830d9c1c3416391d2224a0a0c141038103860a080e080eb050403a413b828204ea09ec1410279002e0b1800a82cf059c005416582ca002a0b9c173001506960d2800a836b06d400543a589a2002a1d1c4cf0015068e0d1800a80cf019c005416182c2002a06cc0d90015037e06f800a82bf057c00541b38366002a0d6c1ad001506be0d7800a864b0c94005432f865e002a06bc0d70015036e06d800a825704ac00541298252002a098c131001504be097800a874318ac280439b8c56193a1b9c62b06e50dde3158376872718ac27e40858c5602121c8c62b0b9d0e3e31584fe8233191c08c438b8c7e04621c4c64302310e1e32081188707191408c438189ea04621bdc3cf02310da61b4811886d70dac08c436186c204621afc35f02310db61b6811886df0dbc08c435786ae04621aec35d02310d9e2e3811886a716fc08c4231846204621a6c63902310d0631e811886670d9c08c42bb8c960462064c6090191004e15d801285930e1c1644203898a080a173c0631795052e246814a82a7114c173403386ba054a00bc01700650ca60e1834084370ae410d42e5891a110a157c74106a50a8e15d88f0850f05a41a6412d85da04b2032c0650f51079e3d48309050e002c0f38172850f13244d441e7861222ba0f1c7ab0de615c43d141b78f0a1e1c3b64143850e002a092c5ab13a20462083c4ef023103de2228b1880fb01f408c40dd8b5a16cc4f640938652002a037c0c1028501963fc8093002a227c08c885d00ca1ef406e803710120c642cc8b9d120607ac55b81b7003a01ba06ec093002a227c08c86490019024e44f811900ca003440485d306f214bc174877b05da1c94049800b001e0c643de88fd0c0618543c881b716861fa408340939656115c4bb8055132e2e3c06d82d106521e1c3c8407d824a024a032c2ed0e4a227c08c82af01ee019400a87f903ca14cc00781e30dce013c0f3821706f607b443487d880cb0bb439282af01ee227c08c83790ba60ba43bd81e30dce003406e852f12ee019403e82a283c7078c0fb8b5b167a0cfa07bc7f906f20b9444f8119001e2b6c58d80ed03da00341718b410fb214bc07b42e5913e0464174877b001e2b6c360897703da1e4400686491012297430a894d1682002c17287d8855f0bb4392889f02321fe40ff897715b601fc02a82af06661b9a1bfc64902310dd6278811884bf0ae4326825e869703544d5401b895a006a1a0c16904aa025217ec34104aa16840d042f38aca0a341e842c98eba0e0c2268600814f0c8405342bf84ce09544838094857b2dbc3d9418589da0612158c94700990a960fe83d0850b076c3864283891213cc47c426f8b82160212fc1bd073d09661da83b70bb5091629a85890a85087615283948413010424241b7896e162c2cc81eb178e188c26581db0c061a2c2a041b1855208d20cfc4bd033b) (q (ReplayFast.packedGroup 6 0x1cc409cc8b90361036610182270f6203641ba82630356050c07b808f089a08ba07bc36f137d036604f8065044e1ec40fd87b30b32080c3d581590ad6111c09c81a50f1e0ea4382825b06a60d9c11880f701b106960d283810819089e3d9809f040607ec113825186ea06a43c38788844f1ecc34a8707064e1cc419983c304fa0c02101c09f01f903161018599018a29d45528bdb0c420edc0ec86130e9104e60fd83a3074a04e44f883530bed027e3d9806503f6027c1bf8015056a1e8c2cc82a504fd027e0fd859900ca027c0078159091a016c13f8baf04ca2e443d882270e09056623687a3079a0ad41d887b102b2150204fc065013e09fc12882650f6202ae22380ab010e089c1ea83a884a30dd417282a900df0dd403782510711027e03281fb0f46027c0e0c4c916061814419409f80ca1e8c15a87b103f6166404f83cd1236158c1188338813f036c0ab80650f460ad43d881fb0b320dd424488510a560704255832b013d0aa61ba806f07120a445a78371030e11d20fdc2a90f6506ae0fd81aa85530a640e182a90f620dfc16680fd05be1e8c22380f50e0a00141c0836f05c605ec29642df80ca070c26482b0859b0aa43d8887f00ca0a640e184c904d20ace3d182b18762260455942a980ca099414c42a58992057214dc1ff079d0a660328001838605cc00082d0851f08c419d428d876229d452c84c5003100061dd8001029a1e2213fc15701b60b52083c0050566041c293426589920982131c35300dd089e044822683bb12341fc40bb817618a200cc3b11712151c2a08a63003214dc32d868503b905e603e8179011d02ee557862117b60ed4309861501750946148836b011d07061b481c0848f0aec1e880fe809b0d44058804d0501085610a824186ba0ac211bc0050a4d089e1c0814a842b0d7409942138b06094a107c2a917d105b6160805b15e20b3412b838d03da05b408a80e312de0b6c1a189f884170ae4005420785760cbc0d78399073e0d84154404d86c601320fac5b1029d079e0d9839483c70d7438841cb927a04ac04741c98532068c0d9827f048106de0d9808e836b06fc54341b186660b8a085c2e314020dbc08589bb077106b6085899683570db417041a981260ccc1df8301060a0b820c4c33316f105e61b583aa82670e7412b8381071101ee0b8807a81ff00ac09940fb902606f4031848d00b611d407180ff12de06241e085290a560fb421a837b0abe16c40bc40f3891206f402d847501f603cc12b80b303ea023c224865700ea10742108b070a5103c60d483790f9a1c2c039805b0356202407882e3118a0452078c00f01c603c4471870509c2136421c80148217042c0d6840a83570a4c14d8269104906a601b87e28337036c168415f84fa046209cc0050b4504ce11882bb070d046e1ae837b073904463b18784820b0bac3c240e982722162041c1e109c901b6002821b0fc612ac036848910121c8c409406d800a086c0368111023501b60de864d05720e74036818b036901b603181bd0c9a0ae41ce8005043601b4287844d011e0a442fc80e90ac501b60d882a9037a193400280830bfa0dd4148808f06ee0414036411b837a1934154839d0266111408d815f0f0904ce00280830bfa128c1c7834082370aa432681bd073a1134047829100560b643cd861b05820a3440983cd12a202dc4044111837a193415c839d000a086c3f1818b030e045c0608809090203ae48a881280df0dd41c5402782d201c2004c0d90431001620f8009000a177c2f0857b0bca178c06c8219043e0a3c132816101fa115c01380db0222072426a4027800a177c2f2841f0af6036410c828f001209940b080730b0612ac16883090c510016002864d01d60dfa002c41f000a009c0378265049103ae2c181aa81b309940e1406f800a002420f85830956066c03784a30715009e0028009083e03f432682b901b2013428f85ff004e0994146833081b3099412340058012107c202800501fa193415c84d50017047c197839e800b107c20283d7083e101400285eb0016160c06c80eb09aa036c08e821505a1036620f84050012002c18485830956027e3148073934e1eca015c36106be023a002c405083e0014005c3df04bd00162c184ab000a066c1bf40058012089c20f8005013e10140158583095601cc06c850f089a146408d840301aa267408b84d51346002c04980650336078c17481b68237078408d82d10716227c0f387b28237135406d40d980e600142be85830bfe1e3c06c80eb8a1a06ac1c540d98106062408b811b01aa083c10981d50805027e2b5802301fa027c00340238ad6111c3268872800f123402d82d5046e1712002c0070bd600142028009083e160c01180fd009e03ac099850d091206ac26a838301b204540c380fe8267048c07e40eb87ae03f2011c0070bda17ac202841f0046135408f402387ce0e7a003c00700560024075864d057217fc011851f06fa081a075c4050012107c2c180fd009e03ac28e85190a1a146c0d585ff070613543c780d9030e045207ec12d07fe1c6a075c12d01d60dfc0918073835201ca075c23f0246027e0d4852100e7147c099402b8012158c04f80eb0c9a17bc2f8837f0a361484096823f00e600ac07e80550416087a039c05b05aa08dc03940fd825a08fc416802b0806015412540eb813e) (ReplayFast.packedGroup 6 0x1c0078057002a01cc04385990579021e18b8b31057901ce02f800700ae00dc03984c70e2206ac1b7810c80e7019402b800f00be194c0e08072806f00dc04e865280bf017c0078057000e019418b8197097a257c19b8507024a0f6a02fc00700ae017c0038057001e00542b5819700b6019405d859b0b32162404384c700e502ee02d80150ad6065c25e80bb098e2ddc0394087897a14cc5778a4b0a16117c21a83ad010d02ee53a83ad0a1610d404340ad830e05f408a408787e20f1c1f5406f91b200ba007c057000e02cc007805f81762dba007c0c5000e015c03780150166036c03282e90f0a003c056846d00be0c243f1805b0ad6131c078808703d211bc0d68888818b001c02b80b30177019425d81ea8167001c02b80650f66166416b406f80ae001c03780b316de164418c8065097618a2059c06f000e015c3d9871b0f3e1bcc03284bb018902ae2af83ca80df001c02b806f01b6174c29785910156243c1ed87e30b560ba43c283c3058e02cc07888e08167075c23788ed03fe2b6a056c0db05a211bc076810a815701942c882d680df01bc3d940198762054c53a84b90031011e1d8843b02a624d41ec8047079219e435787a5039d027e10680e50789024e0b784e111c501d61da8a7480af015c17680750e5e015c00380650386056425e8093002a0bbc3f183b1123a003c4d3409380ca001c03a872f00ae070c0ac84bd032e1f3438585d30a5e2a14432850b0fc6135c1748785001e238441784e101ba0ecc035833f016501d602b800700ea005403281c303ca024c04f80fd0e421c142b5836f0106087c171805315f5027e1778653013a0d62049c1c309760ac203ac00700df163402cc2d700c9015e3d9800700ae001c03284bb00b2005414c8bd9062a1e240e1812d066606c4155818105621c143d14059897609942c6879f0175015e38d80650f6612ec009801500ab070c17782b2802712ec1304007800e0dec10a800700ae1e14009876306f606f40994013800e015c3c2837b06ae00ac3cd81b50582004c3b1878500aa12243d0401386f600ac0da816901260d8412b8785037e0bac397805500b205443f18809002601bc03a844d002901d6409870b0b2215c41c5891703ae085c2aa821e80df06fc32b852d05ce108403a4013902620240b4836104ae00ac0df870b06f60d0428a80c70bfa00542c8801280af001c02b82410236095415c80ad0029015e04f800706f601bc00a82b903be08d41ce8057023e02ac07a82eb019e1dd207ac721019f070400640ab86f60cc2037c09f000e0dec03780ab066202b40de831d11fa185454082eb0e3102b604f800706f60e74149825707020e0c2d5814e81570dec09a406f86f602ac12b838100dd02ae08f839c813f001c1bd809f015a02aa063c25712f20b9c2118074815b1664152800c8157001c015837b02d206d204fc00701270dec1b08257001501be1bd838880af0d9c0114049827e168411440138762114448a82a114aa1bc2003c09f00ca0bb402480070e5e033c0bb801306ea121c07e8b4d01ee23ec382801500ae0bb439781a90f0e1c62009c09f000e019402482ed0e5e033c0bb83190b3203f40d5806f002a0dfc2238093010e057400984ab09920694047409383fe08c459e83a880df23f413286150e320ccc0498138800f0124032800708da003c039800708da003c2448375013e033c055801506fe194c03782a7029502ae04f80cf000e11b4007865304fe015e2648bde800f027c003881300e606ac02f80570fc5017e1e983b1079a017c0ff882b08620b3c00a4007813e0c6405580cf0356115c056801506fe031c00381dc818f0f3404e829a815b06ac47e80570c2a0274056878c8157031c00a837f0156194c067c3b11739031e132815701b60b54329870713de0ba43b681d701260b4204ac23104b9016602d848d152a11d2024c09f00ca0bb4024837500b21cbc07e8095002a0dfc0e180f70356222c0478177089a0ac425584c9028614b204ac059013e0194176804901fa174c0e180f703560cfc04780c702e6050c03383230452025406f80d70b4215f437f8995029a0e9409f8166818f0bb407a872e80b3027c024846d001e01cc024806500b20dfc0a2801480df111c11b825a80b3019402c8a37075d0166236800f05d21dd41ba82e500de11b400782a88093019417680c706fe0054024872f0e3a1634146894102ee1c64067833301ea0eac0bc833f00b101260c8800f08a22c8c0a287cd075e06ac0c48a55009106460398145875e03d618d84c915a5031e03282ed018e1cbc3708191019e03d400a81e503860d642b881770e0a15ac2238b3d0bfe041e2d5806a81eb0bb42c689410e320ccc1e183890b56135c035898d11c5033e17683fe818f01940fd800f01ea1c2c1d780c7002a041c3f1857106b1031e0c487cd0e16003c2288a550356012602b87e30762199c02489150542118c2c288350e22031c06781450e921e6c19b84e7038e00a202bc45700ae003a0c4c309061a070c0c4879a81eb0ebc18d84c915662b4c00a87ef01ea027414741fb83f601ca083c1e5091a111c083825a83f70ebc18d84c91566099400a82ef0ca505e65d1817882b305cc0cd409f83f6027c3d9859900ca036618e8306813f027c10181fb0f6603641bf801504a21ecc38383270666)))) (q (q (ReplayFast.packedGroup 6 0xf624481850a56048c279871f027a035449440138c9a0c3c3cd80630f0a0b0400980b71025004e03680250fc6193415c8235037a12240c2853109f214ac2268a4109e6023c48d858304dd003e00a800f00ae20240078007131e003c03480cb122600f417580130fc6260c3c2401380d2003c1758193097a032c4cd8913020200f40098a4b142a134c28384d700d6124c020806f88fa1f6a035c78500d6154c409406b800e0244474877f0b6e01aa034c00f000e263c397803d001e001c15c806300d2205c38587cd0f0a067c07387e3102615ac02d848b11820d2c3b8406980c60ae4003870b0f9a1e140cf80e70fc6204c02d826909160b2c505403d800e227c1ee800e806f0bcc1b9400f80e601bc1978037001e01d44a988430ac60cbc1688379171e0bac03486e3130600f42b3407580de01cc1978379006e003c06b80df0dce1e1c3c8878105d601a2039c06f006e003c197807305a2075c0038725171e06bc0318095124e039c40080ef171a02fc16c81291086170c1bb407381b61c92037c065006f001c007860f082900462c986fe801f2024008802f001e0cbc01b82eb0f0a0b444c1846f0dc620ac01ec0f907990046017800f0b260182007c02f065e00f44a9803d006e00bc197801105d61e14168846f065e003c3cd812f11fd003e0038895048a27ec3e6853315de004c30d800f015e1f343a48259044611440f6891f102500f63e68533006e2bbc01780c100c2285401e82eb0f0a109c3f1891b15921154142403d80c227ec04340378e5e00bc003832f01b60b440d780630f0a039c01b8813124e11bc07780bf022e060c098848b0726082201bc2d11026249c23780ef017e2e342e18183011d00be003889f0f6500ae2db8578802712e42cd8074801f136c256807a800f004c007802f006e001c01e802b002a099426182eb0ef6027c04d8790807b001c0078037002600bc01e80150b1a0b5c16280d701be1b9c03e82eb05fd00f615d8072802700dc003806f005e003c01580150b1a02742618013013605a401e80770f2100ae15d802a80df001c01b802f001e01bc00a858d05ae02861d78724813f0d7412a80b1117e1c3c47f839502f60a2c25380bd027501be52882bb016a01ba04dc31515a500f63c88357050100de017800f02d2001c12a82c503860304404803d0e5e027c01582bb14e21f8c175878506ba109c0f182f9050206ac171887d0e3e05ec1d680530586050442980a9006d00ae0e1825502d20cc41cf835700560abc04d80a1065215f415f409f807a1cbc017800f058a0184082807d86ba1ae201ec007005e003c16288090182070c12a87cd0e160ebc1438003097a1c7c0e2803d0576244c41287e300fa21f41db83b50192119201ec25502d20cc401e839e80fb157c578407780fa216201ec1b9005500de5f18118805f027c007802f000e00dc02b81e3022100de04f800f005e001c01e801517da00da02fc05b0abe01dc08e40379012078c3c287cd0e16164425e819d14ea03343f183ad076e0ed404686ef1026034c4cd803706ae0814190830305a2044c0f0815e806f1f8c02d855f0e160c443cd803703ae05b4168403d801e00bc15d82310ac60ae401e85ff01fe02a4052879500bd027e007802f03c6001c03982bb002a164405d82ff013e1d8a05dc00f00e60aec00a8591065e066c05d8007001e0b5c0eb81af065e2e3c0f7839512060d5c1aa40bb801e018c17f832f0336075c06d81af00e60aec00a802f08de07bc404839513de0cdc1ab802b069a1f8c3cd83e5171a1a0c16080e303da0b6a059c21d072a0adc0e5409580c61dea03bcacb04ae03a202fc02f001e001c15d856304620ae404a8155048e17e41ce844f066a0d845c683e5071611e427d402f805e003c0038077002a017c02b80178e161cbc3e6801714e2202202fc007001e00bc03b80150b22024c3c380b305ae0bfc02f87908167001c04fc2eb013b0b5c3924093865e164439788ed03ae0b440308809021e021e3f18427020901de15d807300ee015c04980870f09024e15c805705760d7417181ab073a05ec047809d0546160c049409d8fc629c4006409384661c12043c2eb00ef0aec03980570e5d01ce1978073056e095c01581a3073101ce197806f872e0e7c0d9802a80bf0c941ab836311fe04ac0e5825703cd00fe25e80cb019a05aa017c00f000e00fc00a8591005e23b40eb891b00be012e197819a805f001c01f80150b2200bc3f180570096003a01fc00f005e001c103803f00ae1c2c3e6819f101100fe02b87e2807b00f41cb81a7073100f61b0820f005500be1e9800f000e018c01f802f002a00f402fc057101100f62c88533097a23b402b81d903b61c2c3e6878514ea07c406683b5011a19743568665031e024c26e83c5007900be007805b00c60ae415d856b04d200bc0eb8367162a17e201fc05b00c606bc01f80150b22012e1978233033500fe15c82bb0ad601bc1ce4037818212f40498543006e20bc1d340178a6616440c988ed03b2076c2a0883104d6017c01f804b002e030c35281030ce619dc175809e80bf01dc501400f801e02ca02bc599063a2cc201bc18d032a052408a824f049a038c13883bc801f003c02b800700be01cc176803703a21cba01bc317032e00dc17480870eea2a140e88808810f1c4419b895e80e7) (q (ReplayFast.packedGroup 6 0x1343cd82f50115008600b800504920054132801f800a05a412481bd000e018c16281c305022be4573801f0fc611d40c382fd06ed007e00281c302d206f414082c515f22b9c19b82550f9a1c2c03180070492005401485830342090c3cd837703a608ac4fe82830722156a00ccb53000d005e00b8065000e227c0028019002a1ecc264805480330194003889f04ca1eca00bc007113e1ecc0328007113e001426481c301fa0994158801510fe1e8c09b84470ad6160c2fd81070431004600a80050016019405a8007001e183c08082870006028437384c30c4a0c5409b87910b060682005c005002e003c25d800b12220304162400b800e003c00b80190976183c00a80050022002c37b87b70eea124c1ac804110da161c2cb807b09ae137c037400b800a02d425d856b003e00844c18169058a070c13d859301822b1402986eb03fa02e44cd800b0ef9008625d80070c1e14cc43685830b0e165c5778a4b00f623d449685ab0b7217ec4fa84350331007e2b580b50e2e070c13d808316ce1c1402980890ff61bfa008c01105d61c82008c01505d615ac00380e705a6001405a872702d20b140e1827b00422b1400f801103fa02e4005401f800e183c0028559007621b200cc017001e005400c801f076200c200fc005016a12ec003860f03860a1c001804b0d7621b43128583062a06843c64019800a0bba00bc00f0976005400281c3056200140e18007113e21fc00b823f073612ec30787a305d61dbc1ac870500b21894044858306120424121857f0109005e25d800500a9003e4048007113e001443f801707a600643d9872f001e29c40b482c50386160c03080df0452090c0e9806700ba099a00cc0050f6605d41624017800a21fc00a80170f661cbc3f1856b02d20b140e1827b00422d9c175878501061d7417c871e802f0bbc3f1400f800a011400c400b911625240bf818b072900261b188bf050205ec0db400580560024003800b0c1e00142e98591005a1c1c09b88fd0956005c184831d021e047c3c8870f0ef6028c06d804b004a0592004c0090056007c3ec8725001e056c1164025825e2e3a007c01f000e00142e98591001600b4007401f800e00142e98591001600b4307801f0e42036447e832f023e0c4c019878d0e1e0bac3ba401f801600bc184831d023e00cc0ad82ff05d6002c0038005005e0c2418e8313023e00cc2c88137024e007c30786e10e32009439380b3066e0b6413a8635012213da012c0070016183c0124033800e002c307800513aa0cdc1ca829303e900260158007000a174c2c8800b005a06f40318009005e0c2418e83130336205c06d878d03c2034435d812f02ca02fc49e851b01de0542004c009001500be00388af001500b6307886d07420032015c02b0016001415a8064805700b4003802b0016183c002859100ca227c06c87a3026e23f42558309065600bc07e87110dc607fc1b183650156050c5038aed02c900be003800b0c1e001447e823d03e900b6015800700160014032889f0f46099413f402b800e002c30780050b2221b4032400b801600142c8802f0e161f344048667065e043a014c9170cce075c025401f800a00a40034017800a001c2c882108017005c017800b0fc61e140ad800f0a66001c00285b10b2223b40ec89df0a8217642eb829703e60ed414e86b4802f20243f1802f001600143b185910ba606f413f848d00b6048c16a824b01822be423780f31026119c4cd83ad095603ea005c007113e001400587b30fc61e140ad8063002e024a005c02f0fc61d8c00380e7102600142e983a1003e0344005879a805316d414b400f800e00142c885b10a6623b42ec800f0bad009624385e8803f1bbc2458099005a017a005c007068a002a007c54103b60a74220400b800a27f40034005802a001400387cf001e002c009c64d0415002e032801f0016004c002859905da1e8c48b812d03ae07fc59e878f0529004e00285990025007e0328005000e183c2cc8be5003e001c2b5802500521c440ff84c7167a058c1f08036805304b40054025801e002c00f802b00520092015c2ed074a0e8c4f885bd025900a6007801f0b86050a012c00f000a001c005801f088e14a426b812d0e220cdc4ab401f8016001c17686f30f3e001430785990a6622bc47680d9026e0c24195823903ae07640ed84b3098a00ac3a480510ede1c1416883650d720eea005c005000e007c007864d05721f3c005401f800e08fc00f8065000a001c3078599113e1e8c58183b10a8e239c0eb83090335007e00380050c1e1664007827f063a2ccc032401380ca001c44f891b0f45002600387cf04fd001600a8809001e001c44f87b30c9a0ae40098101003e158c01282eb0f0a01c438881ff0b7a1b8c14a838505920024237800509f203e42484025814e0ae432684470376008c10d8983073a00142b2852d03160dda00fc00f000e227c3d9864d0572002c00980cb014e1e6c18887cd0e160bac3c280250fc6007c014855301d500a61d8808103be0cdc2998541112a166c2c481d904760484014402580e2193415c800b019615ac01981df073a2264447818d01c6010c08140139012001c007889f0f661cbc003864d061e1e6c30d81bd04be01b415c8063065e009411a80130ac6164c01e83cd05e60ddc0c3818315f202b402780bf0e3d) (ReplayFast.packedGroup 4 0x1c44f8005002a00043d940158006005c0098014802f000c00283af0006047c0028007002e183c00f858d0ba6227c09b88fd095612cc2628019063e0bc4010c00502e6095416281c30502035c3ae835b00ce01240b3401f8ba600140b9800705fe0bac12a82c503860e5406b80df066e1bfc0138ae706ee01fc00e8267043201744ea855e803b001c0f689df03f100660228005000e1a6434d86870cc614d450b8a630b5e15e400e8096802f0014001811f02e6007c397825500260b140e18395002a030403082eb0f0a0094573814d0eba07dc3f18067065a084c5c440038032202400b8005001a05a4326880700421c940de8003102e0a0437383370045009e002816905f9008e003860f000a23f44ea8315067a1e42010c0191012005c006864d100e001c307800505d61dec026830b0f21006600b800502d200a426480210032008a010c02909920084002802700561c82013c0290992005c00282eb04ca005401387750057070c1584029802e0014010872f05d600ac01487e3004b001401280068053008439780cb076200a4235402b802a009c3c2402980421cbc17580cb002e00140b480070e161f343c28255038601c402680150f36186c33385830486022c5648221066e182c17d814705ed008e00a82dd02c20a4401140258f0a))) (q (q (ReplayFast.packedGroup 3 0x1bda00bc01505a6004c0038001113e006c00b84bd0326032c501887d011a24dc418860b076e05c400c8a390c660d3c13c827304ee284c2ec803f0a7e073200cc00700020d241a3801b113e001414f8a130d6d005e0028a51002a174c00080070742072200ac01300060412009c0030e5e000c003889f0f66174c0008007000600141d0825502d20b140e18331073e2be40dc8289003a0752005c75d0fe208041704003800e183c000842f001500060008003000a02840008065000a0954001811f14a20e7c326880909c6001c175877b0026008425581368027001400080650006004c16280d701be009c37340018006) (ReplayFast.packedGroup 2 0xc0328013001e04040028a510002001c0e483a1000a29440e4800904aa000c16281c301be035c37381f701061a5400582ad03aa08942f5806704a5002652883510011004e17f82eb001f001405080038002000c00780070006227c3e687b3002a004c0038001002e00d401c8079164609b455386db008e)) (q (ReplayFast.packedGroup 1 0x41d085d3002100160018065000a05a400680010016001c00488090742130c05a8323026e26a42c1831505861e4407083510fa5002e00186d68013) (ReplayFast.packedGroup 0 0x14001800d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292490 : (runProg 6 (evenMask 217) (s2292490,get4 s2292490 0) p2292490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h44 h50 h52 h58 h59 h60 h64 h84 h90 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292490 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4132 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z954,(R u101 Z1898 101),Z2911⟩,⟨(R u71 Z321 71),(R u71 Z1161 71),(R (R Z2219 u105 105) u123 123),Z3446⟩,⟨Z546,(R (R Z1495 u89 89) u125 125),Z2435,Z3923⟩,⟨(R u71 Z742 71),(R (R Z1630 u64 64) u160 160),(R (R Z2748 u113 113) u125 125),Z4045⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4160 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1023,(R u101 Z1940 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z365 71),(R u84 Z1209 84),(R Z2299 u173 173),Z3610⟩,⟨Z605,(R u90 Z1527 90),Z2477,Z3948⟩,⟨Z785,(R u37 (R u1 Z1666 1) 37),(R (R Z2800 u114 114) u126 126),Z4066⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1089,Z2033,(R (R Z3259 u123 123) u125 125)⟩,⟨Z440,(R u57 Z1248 57),Z2344,Z3691⟩,⟨Z652,Z1563,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3970⟩,⟨Z806,Z1765,Z2836,Z4087⟩⟩,⟨⟨Z264,Z1121,Z2135,Z3322⟩,⟨(R Z488 u106 106),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2389,Z3895⟩,⟨Z698,Z1589,(R Z2645 u123 123),Z4009⟩,⟨(R u90 (R u84 Z892 84) 90),Z1853,Z2887,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4138 u106 106) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z997 84),(R u37 Z1906 37),(R u57 Z2926 57)⟩,⟨(R u71 Z330 71),(R u71 Z1169 71),Z2256,Z3495⟩,⟨Z577,Z1500,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3932⟩,⟨(R u71 Z749 71),Z1641,(R u50 Z2760 50),Z4050⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4167 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1054,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z369 71),Z1217,(R (R Z2325 u105 105) u125 125),Z3635⟩,⟨Z626,(R u90 Z1532 90),Z2483,Z3953⟩,⟨Z791,(R u101 (R u65 Z1692 65) 101),(R (R Z2805 u114 114) u126 126),(R Z4070 u106 106)⟩⟩,⟨⟨(R Z162 u20 20),(R Z1097 u150 150),Z2055,Z3298⟩,⟨Z451,(R u57 Z1254 57),Z2348,Z3745⟩,⟨Z663,Z1569,Z2594,Z3975⟩,⟨(R u1 Z823 1),Z1791,Z2843,Z4094⟩⟩,⟨⟨Z288,Z1125,(R (R Z2142 u58 58) u170 170),Z3328⟩,⟨Z514,(R u60 (R u28 Z1401 28) 60),Z2406,Z3901⟩,⟨Z703,Z1594,(R u84 Z2683 84),(R Z4015 u126 126)⟩,⟨(R u90 (R u84 Z904 84) 90),Z1866,Z2894,(R Z4115 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4143,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1003 84),(R u37 Z1911 37),(R u57 Z3110 57)⟩,⟨Z334,(R u71 Z1175 71),(R (R Z2273 u106 106) u124 124),Z3505⟩,⟨Z587,Z1508,Z2464,Z3938⟩,⟨Z768,Z1648,(R u50 Z2766 50),(R Z4056 u106 106)⟩⟩,⟨⟨Z87,(R Z1072 u69 69),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z389 1),Z1222,Z2333,Z3651⟩,⟨Z632,Z1540,Z2487,Z3959⟩,⟨Z797,(R u50 Z1726 50),Z2811,Z4075⟩⟩,⟨⟨Z182,Z1103,(R u57 Z2067 57),(R (R Z3311 u124 124) u126 126)⟩,⟨(R Z461 u26 26),(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2370,Z3757⟩,⟨Z679,Z1580,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4000⟩,⟨(R u65 Z843 65),Z1817,Z2858,Z4101⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1132 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3384⟩,⟨Z525,Z1447,Z2414,Z3908⟩,⟨(R u7 Z713 7),Z1600,(R u37 Z2703 37),Z4036⟩,⟨Z935,Z1870,Z2900,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4149,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1936 101),(R u57 Z3117 57)⟩,⟨(R u71 Z361 71),Z1196,(R u37 Z2284 37),Z3601⟩,⟨(R Z596 u92 92),Z1515,Z2472,Z3944⟩,⟨Z776,(R Z1655 u92 92),(R u50 Z2771 50),Z4061⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1081,Z2025,Z3246⟩,⟨(R u65 Z415 65),(R u84 Z1226 84),Z2340,Z3666⟩,⟨Z644,Z1557,(R u57 Z2499 57),Z3965⟩,⟨Z801,Z1734,Z2824,Z4080⟩⟩,⟨⟨(R u84 Z186 84),Z1111,(R u57 Z2080 57),Z3317⟩,⟨Z477,Z1352,Z2383,Z3824⟩,⟨Z691,Z1584,(R (R Z2641 u113 113) u123 123),Z4004⟩,⟨(R u50 Z871 50),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4105 u106 106)⟩⟩,⟨⟨(R u7 Z311 7),(R u7 Z1146 7),Z2203,Z3390⟩,⟨Z535,(R Z1471 u157 157),Z2424,Z3916⟩,⟨(R u71 Z733 71),Z1606,(R Z2722 u181 181),Z4040⟩,⟨(R u84 Z947 84),(R u101 Z1891 101),Z2907,(R Z4128 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4133 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,Z958,(R u101 Z1899 101),(R u57 Z2923 57)⟩,⟨(R u71 Z322 71),(R u71 Z1163 71),(R (R Z2220 u105 105) u123 123),Z3469⟩,⟨(R (R Z568 u44 44) u140 140),(R (R Z1496 u89 89) u125 125),Z2450,Z3924⟩,⟨(R u71 Z745 71),Z1634,Z2753,Z4046⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4161,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1028,(R u101 Z1941 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z366 71),Z1210,(R u101 Z2304 101),Z3613⟩,⟨Z609,Z1528,Z2478,Z3950⟩,⟨Z787,(R u37 (R u1 Z1672 1) 37),(R (R Z2801 u114 114) u126 126),Z4067⟩⟩,⟨⟨Z141,Z1091,Z2034,(R (R Z3260 u123 123) u125 125)⟩,⟨Z441,(R u57 Z1250 57),Z2345,Z3694⟩,⟨Z653,Z1564,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R Z3971 u106 106)⟩,⟨Z808,Z1773,Z2837,Z4088⟩⟩,⟨⟨Z284,Z1122,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3324⟩,⟨Z493,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2392,Z3896⟩,⟨Z699,Z1590,(R (R Z2646 u113 113) u123 123),Z4010⟩,⟨(R u90 Z895 90),Z1858,Z2888,(R Z4112 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4139 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z999 84),(R u37 Z1907 37),(R u57 Z2928 57)⟩,⟨(R u71 Z331 71),(R u71 Z1171 71),Z2258,Z3498⟩,⟨Z579,Z1502,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3935 u126 126)⟩,⟨(R u71 Z751 71),Z1642,Z2762,Z4052⟩⟩,⟨⟨(R u65 Z69 65),Z1056,(R u37 (R u7 Z1974 7) 37),Z3211⟩,⟨(R u71 Z370 71),(R u84 Z1219 84),Z2329,Z3642⟩,⟨Z628,Z1534,Z2484,Z3955⟩,⟨Z794,(R u101 (R u65 Z1698 65) 101),Z2806,Z4071⟩⟩,⟨⟨(R Z164 u20 20),(R Z1100 u150 150),Z2056,Z3299⟩,⟨Z453,(R u90 Z1331 90),Z2349,Z3746⟩,⟨(R Z673 u142 142),Z1571,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3976⟩,⟨(R u1 Z825 1),Z1799,Z2850,Z4096⟩⟩,⟨⟨Z289,Z1126,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3352⟩,⟨Z520,(R u60 (R u28 Z1404 28) 60),Z2408,Z3902⟩,⟨Z704,Z1595,(R u84 Z2692 84),Z4016⟩,⟨(R u90 Z907 90),Z1867,Z2896,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4145 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1008 84),(R u101 Z1932 101),(R u57 Z3111 57)⟩,⟨(R u7 Z341 7),Z1182,(R (R Z2275 u106 106) u124 124),Z3506⟩,⟨Z590,Z1509,Z2465,Z3939⟩,⟨Z771,Z1652,Z2767,Z4057⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1073 u69 69),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z392 1),Z1223,Z2335,Z3661⟩,⟨Z635,(R u90 Z1543 90),(R u57 (R u50 Z2490 50) 57),Z3961⟩,⟨Z798,(R u50 Z1728 50),Z2813,(R Z4077 u126 126)⟩⟩,⟨⟨(R u84 Z183 84),Z1106,(R u57 Z2070 57),(R (R Z3312 u124 124) u126 126)⟩,⟨Z467,Z1341,(R (R Z2376 u106 106) u126 126),Z3820⟩,⟨Z683,Z1581,(R (R Z2620 u59 59) u179 179),Z4001⟩,⟨(R u65 Z849 65),Z1818,Z2859,Z4102⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1137 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3385⟩,⟨Z526,Z1448,Z2415,Z3909⟩,⟨(R u7 Z714 7),Z1603,(R u37 Z2712 37),Z4037⟩,⟨(R Z938 u20 20),(R u37 Z1885 37),Z2901,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4151 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1937 101),(R u57 Z3118 57)⟩,⟨(R u71 Z362 71),Z1197,(R u37 Z2287 37),Z3602⟩,⟨(R Z597 u92 92),Z1516,Z2473,Z3945⟩,⟨Z777,Z1656,(R u50 Z2772 50),(R Z4063 u126 126)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1083,Z2028,Z3247⟩,⟨(R u65 Z418 65),(R u84 Z1227 84),Z2341,Z3668⟩,⟨(R Z647 u69 69),Z1559,(R u57 Z2503 57),Z3966⟩,⟨Z802,(R (R Z1759 u106 106) u114 114),Z2830,Z4084⟩⟩,⟨⟨(R u84 Z187 84),Z1112,(R u57 Z2083 57),Z3318⟩,⟨(R u90 Z478 90),(R (R Z1367 u59 59) u155 155),Z2385,Z3854⟩,⟨Z695,Z1585,(R (R Z2642 u113 113) u123 123),Z4005⟩,⟨(R u50 Z883 50),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4106⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u7 Z1148 7),Z2214,Z3413⟩,⟨Z538,(R Z1473 u157 157),Z2430,Z3920⟩,⟨(R u71 Z736 71),(R u28 Z1607 28),(R u101 Z2729 101),(R Z4041 u106 106)⟩,⟨(R u84 Z948 84),(R u101 Z1892 101),Z2908,(R Z4129 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4135 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,Z961,(R u101 Z1901 101),(R u57 Z2924 57)⟩,⟨(R u71 Z327 71),(R u71 Z1165 71),(R (R Z2222 u105 105) u123 123),Z3488⟩,⟨Z574,(R (R Z1498 u89 89) u125 125),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3926⟩,⟨(R u71 Z746 71),Z1635,(R u50 Z2754 50),(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4163 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1050,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z367 71),(R u84 Z1213 84),(R u101 Z2311 101),Z3632⟩,⟨(R Z620 u5 5),Z1529,Z2479,(R Z3951 u106 106)⟩,⟨Z788,(R u37 (R u1 Z1677 1) 37),(R Z2803 u126 126),Z4068⟩⟩,⟨⟨Z156,Z1094,Z2051,(R Z3262 u123 123)⟩,⟨Z444,(R u57 Z1251 57),Z2346,Z3696⟩,⟨Z659,Z1566,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3972⟩,⟨Z811,Z1787,Z2839,Z4089⟩⟩,⟨⟨Z285,Z1123,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3325⟩,⟨Z497,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2394,Z3897⟩,⟨Z701,Z1591,Z2679,Z4012⟩,⟨(R u90 (R u84 Z901 84) 90),Z1861,Z2889,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4140,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1000 84),(R u37 Z1908 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 Z332 71),(R u71 Z1172 71),Z2267,Z3500⟩,⟨Z581,Z1503,Z2462,(R Z3936 u126 126)⟩,⟨Z758,Z1646,(R u50 Z2764 50),Z4053⟩⟩,⟨⟨(R u65 Z70 65),Z1058,(R u101 (R u71 Z1988 71) 101),Z3226⟩,⟨Z386,(R u84 Z1220 84),Z2330,Z3644⟩,⟨Z629,(R u90 Z1537 90),Z2485,Z3956⟩,⟨Z795,Z1712,Z2807,Z4072⟩⟩,⟨⟨(R u84 Z179 84),(R Z1101 u150 150),Z2057,Z3300⟩,⟨Z455,(R u122 (R u90 Z1333 90) 122),Z2354,Z3752⟩,⟨(R Z676 u142 142),Z1572,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3978 u126 126)⟩,⟨(R Z833 u145 145),Z1813,Z2855,(R Z4099 u126 126)⟩⟩,⟨⟨Z290,Z1127,Z2170,Z3357⟩,⟨Z522,(R u60 (R u28 Z1413 28) 60),Z2409,Z3905⟩,⟨Z705,Z1597,(R (R Z2694 u114 114) u124 124),Z4034⟩,⟨Z917,Z1868,Z2898,Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4146,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1012 84),(R u101 Z1934 101),(R u57 Z3112 57)⟩,⟨(R u7 Z343 7),Z1184,(R u37 Z2278 37),Z3545⟩,⟨(R Z593 u92 92),Z1510,Z2466,Z3941⟩,⟨Z773,(R Z1653 u92 92),Z2768,Z4058⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1075 u69 69),Z2011,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z395 1),Z1224,Z2336,Z3663⟩,⟨Z637,(R Z1550 u126 126),(R u57 (R u50 Z2493 50) 57),Z3963⟩,⟨Z799,(R u50 Z1729 50),Z2815,Z4078⟩⟩,⟨⟨(R u84 Z184 84),Z1108,(R u57 Z2074 57),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u90 Z469 90),(R u28 Z1342 28),(R (R Z2380 u106 106) u126 126),Z3821⟩,⟨Z685,Z1582,Z2627,Z4002⟩,⟨(R (R Z859 u89 89) u113 113),Z1819,Z2862,Z4103⟩⟩,⟨⟨(R Z298 u69 69),(R u7 Z1139 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3386⟩,⟨Z529,(R Z1468 u157 157),Z2418,Z3910⟩,⟨(R u7 Z723 7),Z1604,(R u37 Z2714 37),Z4038⟩,⟨(R u84 Z944 84),(R u37 (R Z1888 u5 5) 37),Z2902,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4152,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1938 101),(R u57 Z3124 57)⟩,⟨(R u71 Z363 71),Z1198,(R u37 Z2290 37),Z3603⟩,⟨(R Z598 u92 92),Z1520,Z2474,Z3946⟩,⟨Z778,(R Z1657 u92 92),Z2783,Z4064⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1087,Z2029,Z3257⟩,⟨(R u65 Z424 65),Z1228,Z2342,Z3670⟩,⟨(R Z649 u69 69),Z1560,(R u50 Z2547 50),Z3967⟩,⟨Z803,(R (R Z1762 u106 106) u114 114),Z2833,(R Z4085 u106 106)⟩⟩,⟨⟨Z189,Z1119,Z2122,Z3319⟩,⟨(R u90 Z480 90),Z1384,Z2386,Z3866⟩,⟨Z696,Z1586,(R Z2643 u113 113),Z4007⟩,⟨(R (R Z885 u20 20) u26 26),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4107⟩⟩,⟨⟨(R u71 Z319 71),(R u7 Z1149 7),(R (R Z2217 u105 105) u123 123),Z3424⟩,⟨Z541,Z1481,Z2432,(R Z3921 u106 106)⟩,⟨(R u71 Z739 71),Z1609,(R u101 Z2736 101),Z4042⟩,⟨(R u84 Z950 84),(R u101 Z1895 101),Z2909,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4136 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57)⟩,⟨(R u71 Z328 71),(R u71 Z1167 71),Z2254,Z3491⟩,⟨Z576,(R (R Z1499 u89 89) u125 125),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3930⟩,⟨(R u71 Z748 71),Z1636,(R u50 Z2758 50),Z4049⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4164,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1051,(R u37 (R u7 Z1971 7) 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u71 Z368 71),(R u84 Z1215 84),(R u101 Z2317 101),Z3633⟩,⟨(R Z621 u5 5),(R u90 Z1531 90),Z2482,Z3952⟩,⟨Z790,(R u37 (R u1 Z1678 1) 37),(R (R Z2804 u114 114) u126 126),Z4069⟩⟩,⟨⟨Z159,Z1095,Z2054,(R (R Z3263 u123 123) u125 125)⟩,⟨Z447,(R u57 Z1253 57),Z2347,Z3743⟩,⟨Z662,Z1568,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3973⟩,⟨(R u1 Z817 1),Z1788,Z2841,Z4090⟩⟩,⟨⟨Z287,Z1124,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3327⟩,⟨Z509,(R (R Z1392 u92 92) u123 123),Z2401,Z3898⟩,⟨Z702,Z1592,(R u84 Z2680 84),Z4013⟩,⟨(R u84 Z902 84),Z1865,Z2890,(R Z4114 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1002 84),(R u37 Z1910 37),(R u57 Z3106 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1174 71),(R (R Z2270 u106 106) u124 124),Z3501⟩,⟨Z583,Z1504,Z2463,Z3937⟩,⟨Z762,Z1647,(R u50 Z2765 50),Z4055⟩⟩,⟨⟨(R u65 Z71 65),Z1060,(R u101 (R u71 Z1997 71) 101),Z3231⟩,⟨Z387,(R u84 Z1221 84),Z2332,Z3645⟩,⟨Z631,(R u90 Z1538 90),Z2486,(R Z3958 u126 126)⟩,⟨Z796,(R u50 Z1724 50),Z2808,Z4074⟩⟩,⟨⟨(R u84 Z181 84),(R Z1102 u150 150),Z2059,Z3310⟩,⟨Z458,(R u122 (R u90 Z1334 90) 122),Z2359,Z3756⟩,⟨(R Z678 u142 142),Z1574,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3979⟩,⟨(R u65 Z840 65),Z1814,Z2856,(R Z4100 u126 126)⟩⟩,⟨⟨Z293,Z1128,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3382⟩,⟨Z523,(R u28 (R (R Z1415 u20 20) u26 26) 28),Z2411,Z3906⟩,⟨(R u7 Z710 7),Z1598,Z2700,Z4035⟩,⟨Z932,Z1869,Z2899,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4148,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1935 101),(R u57 Z3116 57)⟩,⟨(R Z360 u136 136),Z1186,(R u37 Z2281 37),Z3583⟩,⟨(R Z595 u92 92),Z1514,Z2467,Z3943⟩,⟨Z774,(R Z1654 u92 92),(R u50 Z2770 50),Z4060⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1076,Z2022,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z396 1),(R u84 Z1225 84),Z2339,Z3665⟩,⟨Z641,Z1553,(R u57 (R u50 Z2497 50) 57),Z3964⟩,⟨Z800,(R u50 Z1732 50),Z2817,Z4079⟩⟩,⟨⟨Z185,Z1109,(R u57 Z2076 57),(R (R Z3316 u124 124) u126 126)⟩,⟨(R u90 Z472 90),(R u28 Z1347 28),Z2382,Z3823⟩,⟨Z689,Z1583,Z2639,Z4003⟩,⟨Z864,Z1822,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4104⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1143 7),Z2201,Z3388⟩,⟨Z531,(R Z1469 u157 157),Z2421,Z3915⟩,⟨(R u7 Z725 7),Z1605,(R u37 Z2716 37),Z4039⟩,⟨(R u84 Z945 84),(R u101 Z1889 101),Z2906,Z4125⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4158,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1939 101),Z3178⟩,⟨(R u71 Z364 71),(R Z1203 u20 20),(R u37 Z2291 37),Z3604⟩,⟨Z600,(R Z1521 u26 26),Z2476,Z3947⟩,⟨Z779,(R Z1658 u92 92),Z2795,Z4065⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1088,Z2031,(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R Z436 u89 89) u105 105),Z1232,Z2343,Z3689⟩,⟨(R Z651 u69 69),Z1562,(R u50 Z2560 50),Z3968⟩,⟨Z804,(R (R Z1763 u106 106) u114 114),Z2834,(R Z4086 u106 106)⟩⟩,⟨⟨Z261,Z1120,Z2126,Z3321⟩,⟨(R u90 Z483 90),(R (R Z1388 u89 89) u92 92),Z2388,Z3868⟩,⟨Z697,Z1588,(R (R Z2644 u113 113) u123 123),(R Z4008 u106 106)⟩,⟨(R u84 Z891 84),Z1852,Z2886,Z4109⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1158 71),(R Z2218 u105 105),Z3443⟩,⟨Z545,Z1487,Z2434,(R Z3922 u106 106)⟩,⟨(R u71 Z740 71),(R u28 Z1611 28),(R u101 Z2742 101),Z4043⟩,⟨(R u84 Z952 84),(R u101 Z1896 101),Z2910,Z4131⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292490 ok2292490)
