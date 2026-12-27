import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2401384 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 131951865233436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15637733541) (lf 9076798001593970114710) (lf 974935)) (node (node (lf 927837191354318982) (lf 15436636262) (lf 927837191354318982) (lf 927837191354318982)) (lf 1499191) (lf 9298167940976811344028) (lf 3252619)) (node (lf 100615985504407) (lf 1614019) (lf 1062977070778040484) (lf 3342663)) (node (lf 18144022470681) (lf 15906611405) (lf 132507057823949) (lf 3441021))) (node (node (node (lf 4630814725) (lf 139649520484396) (lf 4630814725) (lf 4630814725)) (lf 59926403964965) (lf 123709622509721) (lf 8523849851)) (node (node (lf 10134659219) (lf 15436734566) (lf 10134659219) (lf 10134659219)) (lf 3825655861) (lf 140202699579551) (lf 3260687)) (node (lf 84628054252200188107194376) (lf 125908377247941) (lf 8781695141208057757862) (lf 3473751)) (node (lf 8264866511433774596240) (lf 16175079633) (lf 110620845065368920025317422) (lf 647175))) (node (node (node (lf 1237127) (lf 13087719478) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 14832853147) (lf 2072701)) (node (node (lf 46732801187861) (lf 126458199326806) (lf 46732801187861) (lf 46732801187861)) (lf 2072757) (lf 1013431976714764496) (lf 3326235)) (node (lf 10404368998033204142098) (lf 15637979273) (lf 16175145189) (lf 3424613)) (node (lf 29140078338053) (lf 14430134419) (lf 7584161841) (lf 16912539772))) (node (node (node (lf 24740957888517) (lf 123157785346106) (lf 24740957888517) (lf 24740957888517)) (lf 12282388643) (lf 123709890978005) (lf 1148555360443678910)) (node (node (lf 117110136283269) (lf 138554572243056) (lf 117110136283269) (lf 117110136283269)) (lf 12819292319) (lf 15772442787) (lf 3408183)) (node (lf 1302559) (lf 1925325) (lf 62129722712109) (lf 3359091)) (node (lf 1368103) (lf 972894631594852500) (lf 679987) (lf 131951596797976)))) (node (node (node (node (lf 1597573) (lf 100067101294636) (lf 1597573) (lf 1597573)) (lf 127554490237064) (lf 48934106603545) (lf 7986798647)) (node (node (lf 5435957257) (lf 16913031292) (lf 5435957257) (lf 5435957257)) (lf 93696104703966975552176150) (lf 1826911) (lf 3350935)) (node (lf 118208171532435) (lf 1613893) (lf 1892455) (lf 3260747)) (node (lf 10805829789) (lf 663631) (lf 132507057627309) (lf 3441023))) (node (node (node (lf 10000375941) (lf 13087703092) (lf 10000375941) (lf 10000375941)) (lf 11611185293) (lf 14564368537) (lf 8523833435)) (node (node (lf 10403111059) (lf 16913129596) (lf 10403111059) (lf 10403111059)) (lf 11585104751532957909034) (lf 1843297) (lf 3178773)) (node (lf 119307817394327) (lf 1630279) (lf 1908841) (lf 3277149)) (node (lf 6644129827) (lf 8855446076609906966672) (lf 140203907735783) (lf 14228185172))) (node (node (node (lf 13745036271621) (lf 117659958689846) (lf 13745036271621) (lf 13745036271621)) (lf 3959857203) (lf 1810525) (lf 16980599021)) (node (node (lf 99516071190675) (lf 125359358771296) (lf 99516071190675) (lf 99516071190675)) (lf 1135009372759752860) (lf 1013431976446263456) (lf 3162407)) (node (lf 837756402579759250) (lf 972891882010476680) (lf 7315742763) (lf 3359079)) (node (lf 11611185315) (lf 12544200349672429731908) (lf 1085498367919587536) (lf 94568200896536))) (node (node (node (lf 918828891648401540) (lf 138550948364346) (lf 918828891648401540) (lf 918828891648401540)) (lf 6863008549520194945170) (lf 121510733455517) (lf 1040509)) (node (lf 7822230220957683957892) (lf 105015911309487) (lf 59930430971973) (lf 3359035)) (node (lf 6375596059) (lf 1925315) (lf 62129722662957) (lf 3252619)) (node (lf 10846928735012479320070) (lf 52232641470487) (lf 2023635) (lf 98966515908636)))) (node (node (node (node (lf 1597587) (lf 13892943916) (lf 1597587) (lf 1597587)) (lf 58827026571307) (lf 6510288981) (lf 17114783927)) (node (node (lf 14026940553) (lf 14228774996) (lf 14026940553) (lf 14026940553)) (lf 135802505322647) (lf 123710025195735) (lf 3514795)) (node (lf 7895918115861830975622) (lf 11953868503918561476612) (lf 56631493189671) (lf 3375445)) (node (lf 10805813401) (lf 1712335) (lf 9298240007368016167084) (lf 10469212167))) (node (node (node (lf 13221666949) (lf 117659824472116) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 6376104027) (lf 17114833147)) (node (node (lf 46730922074131) (lf 123159530176596) (lf 46730922074131) (lf 46730922074131)) (lf 9224227823600260169882) (lf 123710025212113) (lf 3375385)) (node (lf 972865490711134356) (lf 8486466157489704943750) (lf 7584161893) (lf 3293535)) (node (lf 15235063971) (lf 5704933395) (lf 140203773485231) (lf 15033491552))) (node (node (node (lf 10268778629) (lf 131953610063926) (lf 10268778629) (lf 10268778629)) (lf 3691405347) (lf 68725718605853) (lf 8523604031)) (node (node (lf 117110136283283) (lf 139653010145376) (lf 117110136283283) (lf 117110136283283)) (lf 69823216705591) (lf 7181492323) (lf 3457325)) (node (lf 10478164982626875818004) (lf 1044953874766004360) (lf 15906726115) (lf 3506535)) (node (lf 12148121765) (lf 121510599237843) (lf 132506990739664) (lf 13087473688))) (node (node (node (lf 647215) (lf 14228676692) (lf 647215) (lf 647215)) (lf 11363446580124630417428) (lf 139103322218701) (lf 1024113)) (node (lf 47830433718291) (lf 140200551833759) (lf 13134568224772871192612) (lf 3350935)) (node (lf 14966595743) (lf 6241755205) (lf 68726792233005) (lf 3449251)) (node (lf 15503515811) (lf 103367511432038939215052822) (lf 2056371) (lf 13087506460)))) (node (node (node (node (lf 2483101701) (lf 125355869110316) (lf 2483101701) (lf 2483101701)) (lf 837765199746654370) (lf 123709622509781) (lf 1144050110474928310)) (node (node (lf 1543675923) (lf 15034081376) (lf 1543675923) (lf 1543675923)) (lf 1107986125593821334) (lf 123710025162911) (lf 3211529)) (node (lf 84628054144109948558278664) (lf 13758931077) (lf 108203214782563847118569510) (lf 3490133)) (node (lf 10805780625) (lf 1712209) (lf 9298240007367613317292) (lf 12080701492))) (node (node (node (lf 188423) (lf 131953475846196) (lf 188423) (lf 188423)) (lf 12819226795) (lf 104576584825608357357961242) (lf 17114816747)) (node (node (lf 29138736029701) (lf 138552693194836) (lf 29138736029701) (lf 29138736029701)) (lf 2072763) (lf 123709890961617) (lf 3522841)) (node (lf 1269787) (lf 14564335815) (lf 16175145191) (lf 3514795)) (node (lf 1351717) (lf 14430150867) (lf 9372026984762365821102) (lf 15436144742))) (node (node (node (lf 1187977) (lf 12482895930) (lf 1187977) (lf 1187977)) (lf 12282405043) (lf 51132995575837) (lf 140204310388927)) (node (node (lf 117108257235077) (lf 139653278580836) (lf 117108257235077) (lf 117108257235077)) (lf 12819325103) (lf 15772459235) (lf 3473717)) (node (lf 121506572181645) (lf 12175328519692063703106) (lf 16846282987) (lf 3244399)) (node (lf 15369412773) (lf 121510599237829) (lf 1007699) (lf 117657945423896))) (node (node (node (lf 1433745) (lf 15033983072) (lf 1433745) (lf 1433745)) (lf 12148170901) (lf 121510330736797) (lf 3162371)) (node (lf 84023517438318590189256710) (lf 565315) (lf 130307766132933) (lf 3227973)) (node (lf 14966579351) (lf 15906513101) (lf 139104127639781) (lf 3219847)) (node (lf 127005875298467) (lf 8191327264458147414166) (lf 1126035161941164210) (lf 117658213859356))))) (node (node (node (node (node (lf 1106053) (lf 138548935098396) (lf 1106053) (lf 1106053)) (lf 11141415048) (lf 1777753) (lf 974903)) (node (node (lf 1187857) (lf 16107044931) (lf 1187857) (lf 1187857)) (lf 34638307581975) (lf 9298167940976811278492) (lf 3285391)) (node (lf 118208171548823) (lf 1630403) (lf 1044961022799544484) (lf 3162443)) (node (lf 18143888220177) (lf 14832738445) (lf 132507057823917) (lf 3539325))) (node (node (node (lf 10000343173) (lf 100067638165556) (lf 10000343173) (lf 10000343173)) (lf 11068532859376786292772) (lf 14564384921) (lf 8389615707)) (node (node (lf 10403094675) (lf 16107044943) (lf 10403094675) (lf 10403094675)) (lf 3825655833) (lf 8265145767599913156766) (lf 3326223)) (node (lf 88520954929301) (lf 117111747289221) (lf 9076843046387410583718) (lf 3490135)) (node (lf 1335331) (lf 15101206673) (lf 132507192090855) (lf 1105999))) (node (node (node (lf 1368199) (lf 12214460470) (lf 1368199) (lf 1368199)) (lf 1071961176664260774) (lf 14967070931) (lf 8389615709)) (node (node (lf 46732801122309) (lf 131955757547606) (lf 46732801122309) (lf 46732801122309)) (lf 1417373) (lf 8302034753247350751392) (lf 3490077)) (node (lf 10404369013426501148690) (lf 14564335753) (lf 1908965) (lf 3457381)) (node (lf 55528894341157) (lf 14698569875) (lf 132507192107241) (lf 17046683655))) (node (node (node (lf 42334217805837) (lf 125356808634426) (lf 42334217805837) (lf 42334217805837)) (lf 12282388627) (lf 139103322218715) (lf 1148555360443547838)) (node (node (lf 6641530511650192507012) (lf 139654083887216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 17114325175) (lf 8634112179769926238370) (lf 3424567)) (node (lf 2214846491) (lf 1794255) (lf 59930565189677) (lf 3424627)) (node (lf 30239724199971) (lf 990909030104334484) (lf 13651140118577370775602) (lf 138548666662936)))) (node (node (node (node (lf 1204359) (lf 102266124582956) (lf 1204359) (lf 1204359)) (lf 15570616456) (lf 6510288983) (lf 7986667575)) (node (node (lf 9731940489) (lf 17046683715) (lf 9731940489) (lf 9731940489)) (lf 105015642841255) (lf 105784551419033653416149022) (lf 3416479)) (node (lf 118209782145171) (lf 55531042086981) (lf 57731273482311) (lf 3342667)) (node (lf 10805829785) (lf 647239) (lf 139104127590605) (lf 3277185))) (node (node (node (lf 11074117765) (lf 12080242740) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 15101272217) (lf 8523833403)) (node (node (lf 12013723795) (lf 17046683727) (lf 12013723795) (lf 12013723795)) (lf 11585104751532957909018) (lf 53332690051105) (lf 3162391)) (node (lf 119307280490633) (lf 12027664488512300269574) (lf 62129454243941) (lf 3211615)) (node (lf 11208532131) (lf 1728595) (lf 132507192058031) (lf 14362001415))) (node (node (node (lf 1188959098322862084) (lf 123157516910646) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3557187619) (lf 53332555817045) (lf 16980484317)) (node (node (lf 117108257235091) (lf 126458870415456) (lf 117108257235091) (lf 117108257235091)) (lf 1564735) (lf 1013430876934635680) (lf 3211559)) (node (lf 981886983952621714) (lf 1044949476048404616) (lf 7181459499) (lf 3408231)) (node (lf 12148056227) (lf 12544200349672429731860) (lf 132507124990184) (lf 98966247473176))) (node (node (node (lf 918828892453707908) (lf 139650460008506) (lf 918828892453707908) (lf 918828892453707908)) (lf 1482805) (lf 123709890928845) (lf 8523849841)) (node (lf 1237015) (lf 140200551866551) (lf 13134568226422340206660) (lf 3391803)) (node (lf 4228112407) (lf 1925339) (lf 68727060930605) (lf 3375481)) (node (lf 10847144907794593103878) (lf 103367511432038939215151174) (lf 2023603) (lf 100066027552796)))) (node (node (node (node (lf 1597603) (lf 116559775957036) (lf 1597603) (lf 1597603)) (lf 32438613270563) (lf 53332287332377) (lf 16577781975)) (node (node (lf 14027071633) (lf 14362001487) (lf 14027071633) (lf 14027071633)) (lf 855784546461073558) (lf 140202833862875) (lf 3547567)) (node (lf 7896026205551489900678) (lf 11953940561512599404548) (lf 108203214782563847118798918) (lf 3391829)) (node (lf 123705863938201) (lf 1695943) (lf 8855504637150434525356) (lf 10470088732))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (lf 3154468903) (lf 6241869851) (lf 16980599019)) (node (node (lf 46732801122323) (lf 125358553464916) (lf 46732801122323) (lf 46732801122323)) (lf 1532085) (lf 123710025212065) (lf 3408153)) (node (lf 972861642219094152) (lf 14027382981) (lf 132506789404901) (lf 3318163)) (node (lf 11476983971) (lf 6107619411) (lf 140203773452463) (lf 15301640199))) (node (node (node (lf 1122437) (lf 138550679928886) (lf 1122437) (lf 1122437)) (lf 3691405331) (lf 68725987057749) (lf 115457101795695841518534718)) (node (node (lf 86321931657349) (lf 126459138850916) (lf 86321931657349) (lf 86321931657349)) (lf 69823216672815) (lf 6913024035) (lf 3375413)) (node (lf 10478164982626875768844) (lf 647245) (lf 16846266603) (lf 3539303)) (node (lf 11611185285) (lf 119311307530437) (lf 974947) (lf 10201194520))) (node (node (node (lf 9961593105864873607174) (lf 14362001475) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1387137825643986964) (lf 123709890863261) (lf 1024097)) (node (lf 30238650343447) (lf 9371806279240076607646) (lf 13134568226422339960868) (lf 3547567)) (node (lf 10671579287) (lf 7315497029) (lf 132507057873125) (lf 3506553)) (node (lf 12282355879) (lf 103367511432038389123694614) (lf 1859795) (lf 10469629980)))) (node (node (node (node (lf 4630585349) (lf 126455380754476) (lf 4630585349) (lf 4630585349)) (lf 1053937981860438178) (lf 14564384981) (lf 860249)) (node (node (lf 1812111379) (lf 15301640271) (lf 1812111379) (lf 1812111379)) (lf 1107989974220062870) (lf 140202833862815) (lf 3162383)) (node (lf 84628054252200188107210772) (lf 15369674949) (lf 131407143297191) (lf 3539285)) (node (lf 123705863905425) (lf 15101206733) (lf 1957999) (lf 12214919222))) (node (node (node (lf 319495) (lf 138550545711156) (lf 319495) (lf 319495)) (lf 16040452267) (lf 14967087323) (lf 17114816731)) (node (node (lf 46730922074117) (lf 139652204838996) (lf 46730922074117) (lf 46730922074117)) (lf 16980074669) (lf 123709890961569) (lf 3195163)) (node (lf 32437673631771) (lf 15638077637) (lf 16175145191) (lf 3228003)) (node (lf 29140078338083) (lf 14698586323) (lf 9372022478413690945710) (lf 16107044871))) (node (node (node (lf 1253513) (lf 13893058618) (lf 1253513) (lf 1253513)) (lf 12148170915) (lf 68725718556701) (lf 140204310257855)) (node (node (lf 117110136316053) (lf 131956831289446) (lf 117110136316053) (lf 117110136316053)) (lf 12819325087) (lf 15369789603) (lf 3506485)) (node (lf 14832345237) (lf 1695949) (lf 16040943787) (lf 3285391)) (node (lf 15369281669) (lf 121510330671253) (lf 1007667) (lf 123155503644696))) (node (node (node (lf 1302663) (lf 15301640259) (lf 1302663) (lf 1302663)) (lf 99517816152213) (lf 139103053717661) (lf 3187075)) (node (lf 84023517546408279781031942) (lf 581699) (lf 130307766132901) (lf 3211591)) (node (lf 14966841503) (lf 14832738501) (lf 130307900350637) (lf 3375485)) (node (lf 127005875364007) (lf 9076798002144061571222) (lf 2023543) (lf 123155772080156))))) (node (node (node (node (node (lf 1204357) (lf 139648446742556) (lf 1204357) (lf 1204357)) (lf 15570616484) (lf 53332287348821) (lf 8523800631)) (node (node (lf 1140957193) (lf 16107724912) (lf 1140957193) (lf 1140957193)) (lf 93696104730989123407855654) (lf 9298154428528259072156) (lf 3318163)) (node (lf 118209782161559) (lf 1728707) (lf 1062975421309026468) (lf 3195211)) (node (lf 53328528777241) (lf 15906480269) (lf 139104396091597) (lf 3359103))) (node (node (node (lf 11074084997) (lf 102266661453876) (lf 11074084997) (lf 11074084997)) (lf 11068532857727317475340) (lf 15101272277) (lf 8389615675)) (node (node (lf 12013707411) (lf 16107823216) (lf 12013707411) (lf 12013707411)) (lf 3825639449) (lf 9371954918371161129118) (lf 3358995)) (node (lf 119307280507029) (lf 125908377182341) (lf 9076870068535266164902) (lf 3539287)) (node (lf 2617548835) (lf 16174948497) (lf 140203907735787) (lf 1695879))) (node (node (node (lf 1630343) (lf 13893025846) (lf 1630343) (lf 1630343)) (lf 1466419) (lf 16846151899) (lf 1711436586065690716)) (node (node (lf 83418980732527781374738436) (lf 138552827412566) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 2072749) (lf 1013431976714764448) (lf 3522845)) (node (lf 120407060603027) (lf 15638077577) (lf 1974505) (lf 3506533)) (node (lf 55528357404677) (lf 1744981) (lf 132507192107217) (lf 17046757502))) (node (node (node (lf 112711552966797) (lf 126456320278586) (lf 112711552966797) (lf 112711552966797)) (lf 12550824099) (lf 123709890977949) (lf 1148555359906676926)) (node (node (lf 7822122132367603810436) (lf 139654889193596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 17114325167) (lf 1876069) (lf 3506487)) (node (lf 4228128799) (lf 1925327) (lf 68726792478765) (lf 3506547)) (node (lf 56628540137507) (lf 990910679573102740) (lf 2056439) (lf 139648178307096)))) (node (node (node (node (lf 1335431) (lf 13087637548) (lf 1335431) (lf 1335431)) (lf 15570600072) (lf 53332287348761) (lf 17114783975)) (node (node (lf 14026940557) (lf 17047249022) (lf 14026940557) (lf 14026940557)) (lf 105015642742935) (lf 105785658228184424664121374) (lf 3449251)) (node (lf 118209782210711) (lf 46734412128261) (lf 61029942616103) (lf 3195219)) (node (lf 123705863954585) (lf 778319) (lf 139104127590573) (lf 3342721))) (node (node (node (lf 13221601413) (lf 13893009460) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 1008925627905638552) (lf 8255266875)) (node (node (lf 1220629) (lf 17047347326) (lf 1220629) (lf 1220629)) (lf 11585104749883086422042) (lf 6510338081) (lf 3293463)) (node (lf 720660063086346376) (lf 12027736546106338197510) (lf 7047274597) (lf 3244383)) (node (lf 11476967587) (lf 5839167571) (lf 140203907735727) (lf 14362402902))) (node (node (node (lf 9731907717) (lf 125356540198966) (lf 9731907717) (lf 9731907717)) (lf 3557187603) (lf 68725718605909) (lf 139105000063196)) (node (node (lf 99516339626131) (lf 131956428636256) (lf 99516339626131) (lf 99516339626131)) (lf 34638576148527) (lf 1859683) (lf 3227943)) (node (lf 1286173) (lf 1044953874094915720) (lf 109412288176133265261609002) (lf 3424615)) (node (lf 15369281699) (lf 12544182333624451366932) (lf 132507124990160) (lf 100065759117336))) (node (node (node (lf 647185) (lf 647235) (lf 647185) (lf 647185)) (lf 1387139475112869924) (lf 139103322218709) (lf 1040497)) (node (lf 17044108140563) (lf 140200551866543) (lf 13134568226422340206628) (lf 3440955)) (node (lf 6375858207) (lf 1053962173398220994) (lf 68726792429613) (lf 3408249)) (node (lf 11745419427) (lf 103367511432038939215151126) (lf 2056419) (lf 102265050841116)))) (node (node (node (node (lf 873787397950718084) (lf 117659287601196) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831877675) (lf 5973385241) (lf 16577781943)) (node (node (lf 936836693155217544) (lf 14362992726) (lf 936836693155217544) (lf 936836693155217544)) (lf 1107989974220161190) (lf 123710025195679) (lf 3383707)) (node (lf 7896026205551422750854) (lf 14295867589) (lf 108203214782563847118798886) (lf 3424597)) (node (lf 10805813393) (lf 1827023) (lf 9298240007368015970476) (lf 11543830572))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 6376087579) (lf 16980599003)) (node (node (lf 29139004497941) (lf 126458065109076) (lf 29139004497941) (lf 29139004497941)) (lf 1532077) (lf 123710025179297) (lf 3473689)) (node (lf 972865490711134344) (lf 14564253893) (lf 15638257893) (lf 3408225)) (node (lf 12013854883) (lf 5839151123) (lf 9372026984762366017742) (lf 15301927012))) (node (node (node (lf 10268844169) (lf 139650191573046) (lf 10268844169) (lf 10268844169)) (lf 3959840803) (lf 53332555767837) (lf 140204578824415)) (node (node (lf 99516339658901) (lf 131956697071716) (lf 99516339658901) (lf 99516339658901)) (lf 11732696719070832476190) (lf 106993846205060452603936802) (lf 3391797)) (node (lf 10805813397) (lf 745551) (lf 15906726059) (lf 3441003)) (node (lf 15369347237) (lf 121510330785989) (lf 974931) (lf 13892780056))) (node (node (node (lf 1187975) (lf 14362894422) (lf 1187975) (lf 1187975)) (lf 1387139475112755220) (lf 139103322218653) (lf 925793)) (node (lf 47832447000599) (lf 1564833) (lf 130307497681061) (lf 3178821)) (node (lf 12819095707) (lf 14027432133) (lf 139104396091627) (lf 3539321)) (node (lf 15503581351) (lf 122610110881991) (lf 1859763) (lf 13892812828)))) (node (node (node (node (lf 2483200005) (lf 131952938975276) (lf 2483200005) (lf 2483200005)) (lf 1053944579064422562) (lf 119311441764505) (lf 1693418338057388088)) (node (node (lf 1812127763) (lf 15302516836) (lf 1812127763) (lf 1812127763)) (lf 9076653868811560468630) (lf 140202699612375) (lf 3211535)) (node (lf 84628054252196339615170568) (lf 14295801989) (lf 9076870068535266394310) (lf 3359063)) (node (lf 15100813465) (lf 16174948557) (lf 62129856929895) (lf 12483354682))) (node (node (node (lf 581639) (lf 139650057355316) (lf 581639) (lf 581639)) (lf 12819226791) (lf 14832853203) (lf 17114816699)) (node (node (lf 46732801155093) (lf 123159664394326) (lf 46732801155093) (lf 46732801155093)) (lf 1482925) (lf 123709890896033) (lf 3244315)) (node (lf 32437539397651) (lf 14027366537) (lf 1908967) (lf 3375461)) (node (lf 55528357404707) (lf 14295916691) (lf 1974385) (lf 16107233392))) (node (node (node (lf 1155085) (lf 116560715481146) (lf 1155085) (lf 1155085)) (lf 12148170899) (lf 68725718491165) (lf 140203773386943)) (node (node (lf 99516339626117) (lf 138553901154406) (lf 99516339626117) (lf 99516339626117)) (lf 17114325179) (lf 15772475619) (lf 3522869)) (node (lf 14832345229) (lf 1679555) (lf 9224444023324234498218) (lf 3342703)) (node (lf 125906229436549) (lf 990910679573217476) (lf 811091) (lf 125354526933016))) (node (node (node (lf 1433735) (lf 15302418532) (lf 1433735) (lf 1433735)) (lf 12148056213) (lf 9298167940976811344076) (lf 3195139)) (node (lf 100615582834835) (lf 680003) (lf 130307497435301) (lf 3227975)) (node (lf 8191210140627843104918) (lf 15906480325) (lf 139104127639725) (lf 3391869)) (node (lf 8486322024707295297670) (lf 9076770979996205891734) (lf 1040503) (lf 125354795368476))))) (node (node (node (node (node (lf 1335429) (lf 98967589650476) (lf 1335429) (lf 1335429)) (lf 127554490237064) (lf 5973401685) (lf 7986798679)) (node (node (lf 2214731785) (lf 16912449603) (lf 2214731785) (lf 2214731785)) (lf 93696104730989123407855638) (lf 9298167940976408625308) (lf 3326211)) (node (lf 100615985488019) (lf 1859779) (lf 1062977070777794724) (lf 3244363)) (node (lf 10625756950164884652048) (lf 8707854109071898083468) (lf 139104396091565) (lf 3383707))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 11068532859376786243596) (lf 123709622493337) (lf 8523833451)) (node (node (lf 14161191059) (lf 16912449615) (lf 14161191059) (lf 14161191059)) (lf 1531963) (lf 9371950412022486253726) (lf 3490067)) (node (lf 88520954929289) (lf 8412670172895966150788) (lf 9076870067985174806694) (lf 3359067)) (node (lf 2886000675) (lf 132506252353681) (lf 132507192090799) (lf 14227767303))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 9224371956933029675162) (lf 139105067180253)) (node (node (lf 86321931657363) (lf 139652339056726) (lf 86321931657363) (lf 86321931657363)) (lf 2072733) (lf 1013431976714698912) (lf 3178785)) (node (lf 120409073868947) (lf 1044953874766020804) (lf 1925227) (lf 3539301)) (node (lf 55528894275589) (lf 51132995625029) (lf 132507057856721) (lf 85772107743256))) (node (node (node (lf 774704907479523460) (lf 131953878499386) (lf 774704907479523460) (lf 774704907479523460)) (lf 12550824083) (lf 139103053766869) (lf 1148553160883421374)) (node (lf 7822230218758660702340) (lf 17114325151) (lf 57731139264581) (lf 3522871)) (node (lf 2080595991) (lf 1794243) (lf 68727060930661) (lf 3539315)) (node (lf 56628540203047) (lf 1761367) (lf 2023651) (lf 94568469331996)))) (node (node (node (node (lf 1335443) (lf 11543371820) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 5973401625) (lf 17114783959)) (node (node (lf 10805715081) (lf 14227767375) (lf 10805715081) (lf 10805715081)) (lf 135802505322663) (lf 105785658223678075989245982) (lf 3482023)) (node (lf 6715326495144419672198) (lf 55531042021381) (lf 57731273252903) (lf 3342675)) (node (lf 15100813471) (lf 909391) (lf 139104127393965) (lf 10201653272))) (node (node (node (lf 11074183301) (lf 116560312827956) (lf 11074183301) (lf 11074183301)) (lf 1062944631225090188) (lf 1794139) (lf 8255135803)) (node (node (lf 29138736029715) (lf 117661971955796) (lf 29138736029715) (lf 29138736029715)) (lf 12819325099) (lf 106389051217826615441096736) (lf 3326231)) (node (lf 7969714099905612644488) (lf 15503909063) (lf 7584161895) (lf 3277151)) (node (lf 12013838499) (lf 6107603027) (lf 140203773485287) (lf 15033171975))) (node (node (node (lf 10268778629) (lf 126456051843126) (lf 10268778629) (lf 10268778629)) (lf 3959873587) (lf 51133398294557) (lf 2089087)) (node (node (lf 117108525670547) (lf 138553498501216) (lf 117108525670547) (lf 117108525670547)) (lf 34638576148511) (lf 6913040483) (lf 3309863)) (node (lf 51129237069845) (lf 1044953874766020744) (lf 16040960235) (lf 3457383)) (node (lf 125906229436579) (lf 12544200349672429617172) (lf 132507124957392) (lf 102264782405656))) (node (node (node (lf 647199) (lf 1597519) (lf 647199) (lf 647199)) (lf 1387139475112869908) (lf 123709890928797) (lf 1040481)) (node (lf 30238247673875) (lf 140200551833775) (lf 13134550210374361710628) (lf 3277119)) (node (lf 10805829783) (lf 1679437) (lf 59930162339885) (lf 3424633)) (node (lf 12282290339) (lf 103367511405016791359471638) (lf 2056403) (lf 10469531676)))) (node (node (node (node (lf 1089541) (lf 123156845821996) (lf 1089541) (lf 1089541)) (lf 129204361715875) (lf 6510288921) (lf 16577650871)) (node (node (lf 1204243) (lf 15033172047) (lf 1204243) (lf 1204243)) (lf 1107989974220161174) (lf 140202833862871) (lf 3178761)) (node (lf 1253401) (lf 15369609413) (lf 108203214755541699262988326) (lf 3473749)) (node (lf 15100813469) (lf 1958095) (lf 9298226494919463764140) (lf 12080021511))) (node (node (node (lf 73735) (lf 126455917625396) (lf 73735) (lf 73735)) (lf 11745452199) (lf 6107586587) (lf 16980598971)) (node (node (lf 46731190542357) (lf 131955623329876) (lf 46731190542357) (lf 46731190542357)) (lf 1532061) (lf 123710025113761) (lf 3490073)) (node (lf 972865490711117960) (lf 13356277897) (lf 15638257893) (lf 3490145)) (node (lf 8338730055520019054755) (lf 102157552558725185994768402) (lf 8855513644349823500462) (lf 15435874311))) (node (node (node (lf 10268844169) (lf 13087752250) (lf 10268844169) (lf 10268844169)) (lf 3959840787) (lf 68725718556749) (lf 140204578693311)) (node (node (lf 99516071190661) (lf 138553766936676) (lf 99516071190661) (lf 99516071190661)) (lf 12819325111) (lf 15504023779) (lf 3424565)) (node (lf 10537312397) (lf 876623) (lf 16040943843) (lf 3211631)) (node (lf 12148056197) (lf 121510330785941) (lf 974899) (lf 116558433779736))) (node (node (node (lf 1302673) (lf 15033172035) (lf 1302673) (lf 1302673)) (lf 12148170917) (lf 139103053717709) (lf 1729451534465237088)) (node (lf 47832447049751) (lf 1556640) (lf 125909316706469) (lf 3195205)) (node (lf 12819095703) (lf 14832771277) (lf 132507057873069) (lf 3187075)) (node (lf 15503646887) (lf 9076798002144061571270) (lf 1728691) (lf 116558702215196)))) (node (node (node (node (lf 4630683653) (lf 138550008840236) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 15101272279) (lf 2056315)) (node (node (lf 82814444134824463330082835) (lf 15435874383) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 31339772813337) (lf 140202699612319) (lf 3244303)) (node (lf 84628054252200188107210760) (lf 15369543813) (lf 9076870068535266394278) (lf 3408215)) (node (lf 15100813457) (lf 132506252353741) (lf 61030076833839) (lf 1597575))) (node (node (node (lf 1122439) (lf 102266795671606) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 16846135515) (lf 16846250171)) (node (node (lf 29139004465157) (lf 125358687682646) (lf 29139004465157) (lf 29139004465157)) (lf 1482909) (lf 123709622460577) (lf 3277083)) (node (lf 50031738724379) (lf 14564237449) (lf 16175145189) (lf 3391845)) (node (lf 55528894275619) (lf 14698602707) (lf 7584194665) (lf 16912449543))) (node (node (node (lf 24740957921293) (lf 117660227125306) (lf 24740957921293) (lf 24740957921293)) (lf 12550856883) (lf 105181121531399715726917660) (lf 1148555360443678942)) (node (node (lf 117108525670533) (lf 139653412798566) (lf 117108525670533) (lf 117108525670533)) (lf 12819292335) (lf 15504007331) (lf 3359031)) (node (lf 8117288054694580748428) (lf 1794253) (lf 1941613) (lf 3482023)) (node (lf 8412526040113556504708) (lf 990910679573217428) (lf 811059) (lf 126454038577176))) (node (node (node (lf 1433759) (lf 15435874371) (lf 1433759) (lf 1433759)) (lf 99517749035156) (lf 8265136760400524181660) (lf 3227907)) (node (lf 118207768879251) (lf 811075) (lf 1062977070778040516) (lf 3260743)) (node (lf 1318945) (lf 13758931085) (lf 139104396091621) (lf 3416479)) (node (lf 11208532105) (lf 9076798002144061472918) (lf 974951) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p2401384 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25242bf87c70c9a174448c82b905820ddc1d287f70fda1fa41b68081017a092421d82e704de198c36d85e70c1e1a4427f87f90e320c244d1490d8a522764330860d0ffe14b448687fc93b314a43fa879305ca0b9c0408931874a173a347c2e30cc105d60ba85fb0bfa17fc30188050ffe1fac34787fb0ce619d4401880105c6240e31889d88d1f05d430187eb0c021fe42ff87ff0bfa20142fd8a01092e20042d482e30ccd05d63fa87f10c3a100c0ba88050cde19b433487fb1002200c3478a2d0f8e105420787f70ff211b41dc849107ba240c18a8930945b0e8420187f50fe20674265890f0aea289e2a285d0926318cc1b6468f88061a3c3fb846d07421302347c403082a28a43e341758c3a100c3fa87f102ea1fe4205840f080e1fec3e387f712621a3c513846d100619c44008a29874206742644a27833a1312498c5ef11ea11ac3a1c31507b91a3e30e81750ff2102c3fd849b0926101c3fb840f0f8e100c3fa87f10f2624c4400867110060674162846d0fce132c326896507360e8c2af82b905821ff41b680810fda1fa42a782e50492070c330826d0c1a1b643ff868f0e862882498c49b0fea1fc41d0819d099611ac49885a50b9a1fd43c98577144e020417282f6944f1fd43f8879300ae173c04a853900d60cc40168348920711b43268575144d05d620187f50fe21e4c30789030ff6104433a8673082e1fdc40088030f8e0ee431881750942127451485750b4a198417285cd14570e940404a2992320db44f083dc82eb18c41dc860f0fea1fc41fd865f0cc603fc2d282dd02ea2464223864d144f16141b649038c1e100c3fa8793092e240c4008671100618c432f866304820b9c040819f14470e8c264490388061fd43f88793144623d432f86630b5a0b9c4818080944b0e9c2644a2388060e7c26484c1033a11ac3e384150fed280633688050bf6180430187f90fd6125c33888030e070b8c500467b8cf61c0c1ac4a21899e13b250fc53d066105d60ba8148943b0cbc4e985f30a45286e1d683ec943318ac1544a17924609b250ac5ad0b9d284e11f820a94231e0438ac7710e29283e30282d1050d283611e820a94170c6c27f4a09865e1002503c4db0a01281638283588d871a443614a038c220a5a500c6310cc527fe24b860f0cc527f62f783fa936f0b644db49fb8be60f7a4fcc673100527de1cd84ca93eb18cc31a836c93e70e8421584ca91f70b9447d49f1841606ac10649ef85ae0a5a4f6c1f3010127ae4aa83cc93d3255413949e789ae13fa4f2c57f0a01278e2c385d093c30df41bd864c93bf07dc10449dd8b5a02024edc57f13ad27662d4866093af18c432646ff8eb61bfa4eac63d0561274e197861307f927461de83e0939f10ec32649cd8cda1f924e5c6710fc1272618d8502938f07bc1308298938b258413849c3848e0a8413849c1899e14b427749bf85c6184433049bd85c20bda4ddc01506020c0c1a649b9924613ba4dbc2db010126d60f989af935e0b7c4d9c5eb053526c60f78261052526be16f8292935b07cc10546c58d261b1247ec67311711b463af86d08e7f23f439f49ab8efe1cfa4d4c6731075269e106820b0356077a356c3bb07bd1a1634286ac934b067409749858be6136c4c283e09347101c1d683cc9343160c4cfc3a10ba1267630783fa9337116c3224999865e148a4cbc45508220f3a4cac37d0ba11aee3bc86ba9327074410149918852032c099498f92221db2438c871002926361d0834e931717cc1ee49898f52224404049878742132a4c2c0cb00291d063b887409307215c3ce8014930310ac4bfc19d026925f60ce84ca92f7150c0ec820892cb18c4249864d0af22592355c7770d5525e636f87870d611a7603983590d3a1de4382497786d6120a4bac1790cc525ce14a829902ee04424b8c5f307a6140a4b7c46f07bd25b623683de8e6f1ce439b496b87720ff23a6c7710e991b9e34986e68f0b1e1c3c2476f8ee21dba4b4c4d70a6e147a4b3c3b907f525962c5836c92c711cc232836c92c31a4c36e495f87720fda4aec2890a1e0fba4adc11d12b31b544abc77f0d65255649a86da92a7032c1de83de92a3066c04049499292253e1718900929b1d842f1494992920bda4a5c18b05ed1a8e039804b0d361ddc34b468980e61a243514949831606640404947838609b24a2c1b303f9250e0f082049283063c49fc19f010124f636e861d0d261dd2480c2e701020154480493b85c6198a49cc2490c8a09bc49bc68d0f0124d6348871892670924137493188c211ac1b6477d8efe1df2497c3a7098d24b6494876a92571cf43a4c7870e9124a63c386de924f150410680910ba1249600080730cfa1de434e4681800219fe340867e92471b64490c75f0e85247e30e876d0d161b54137491d877e100248dc24704dd2466233847706d9245e0758286922b0ddc2e84913804e0832488c77f0e25243e231847106d924362bf85ca921700041ac867f0ed21c1a484c0ad04fd241e236864c920b0dac2424903874e067c2644901841608340d581fc8d1b1a3436b48ff874e173a343c0010d121a1a47ec77f0ed923ee173808091f31db447bc77f0da923d631c863b06d923ce29d88f183ee082a1b4c369002923be20584170fb123b6457840b116123ae18d83dc91d3239c469852f11a9239e298852d11b5) (q (ReplayFast.packedGroup 6 0x179454fc5850c992a5e31286450ce2157c54b4a9d875a2a6e137895507952a6605a8a928e171c2c1ac4a978ba2238a54ac413017a2a4e090895904dd2a461238288951f17a41ee4a8d816a09ba545c467088d2a26237842507c92a1e13f85f707c12a1615280bd02412a0e2f282949503016c1a64a7d89a2134c4854a7b8bb20f2a539c24704d9284607980ef124927d6123827092e717841e549198c8a28441e5470981ea182c14346b983de25ca31bc6310c8e22ec38486310c6e2344323842511751a4e34986b88d17256409046378c6229f431888ad111a191c45d89f5062a18c454088d9115a18cc4468647117624644fa85ef07c602b431b85290a62243c471463794e618c453d87e5054a105c31b886b049209bc36a868b0d660484023876d0c3a19d42ff860311c6237c4798854950318c453d87e5082e22b4319888d0c8e22ec48c89f50c6e21ac2f785ed0b160c8427f83e30a0a14a40dc827d107a09241528a4f0cea17fc471853311bd29fe267851294fb0b0441e4a738c6229cc3f28a7b8c62191c45d84290e1129e6491827294ef0b2c17b4a4f949e1872539c6310c66223445689f50c8e22ec48c8a7711a205fc2128a7294ef061434a4a758cea238a539c5ef09960dd41ee4a71820a04ca537c8e30cea2342536c601075a263e30e898f0795191e160864694d7180c42a4a698e0e0d624abc9570e25299e08283fc895712ac08d4a6583aa1402531c309079d29862ff88de8c8f0b1c3234a5f8a6e140252dc10b05311a4605e83cc8c8f18c441e869111be18c432388c70a7a0cbc318888d115a27d431985ed0bca148c28e823f0b72243e2c28761873a1742348c631107a18dc43588050182092432388c714b609bc36a868b0eda223445689f50bda17fc34887e5082a1874294852f0a5a238c46c85850ec11a46318883d0c8e231c52d863710d62014060824904de1b6c3488719111a22b44fa86330846016c48788d10cea265c4718309073a15141a8490f911a22b44874a5d820a0a5a52dc631115a1f142f885e505420a9442a87e5020a26d414b82e10102066402a842302691d8618b84fe8c8f18c432380c10d2b0b1c40246478c6218dc435888d115a27d4203860104921a542c286470b16163c47188d9104214c40e182730daa1a2c3b6861d0cea0a9446887610fc9296609382028d2b18c431b886b049218cc44688ad13ea1a5415287e5121e234433a88e3073a289a487c90f0ec306743a1c42b13ed1a561d684070c02187c2f6826f0da61b5436d86950d161a443b0876d0e32178c30e89a309ce14a418484ff11b11c26318888d115a27d431985ef0e851a0e0f78294846f0d643418708843b17bc18a841b07b906ce11b81b304391ade39c86b694af17b426c890f0c99295618f850292a306344a84a5389ae184c19785350a4529460ba8a4f91f209b2520c4671481293605e827494971e1c38e4a4983320bda377c6a10eb61bba354c1db0411031600080c50cf21ddc3544a4786420f72520c3bb07c528fe26b831b147b14d42814a3b83b60c94281493f8c6a1932486c4970cbd23fe334880282eb24343fd81750a521fd43f88793127e107c47f88030ce219a44008805074225943ff83310a5a1ff450a89a10ba2160451c8081033e016404a834b063e01aa51cc18f05ce0bda4b2c5a90b9d23fe0ba890d0ff624fc20f85290fea1fc43c988ff147e0ce419a833109ba28ec51e88010a621ff42bc84fe91ff05d448687fb127e14a43fa87f1121e23fc402866d100225943fe857f0c9a17b431a84ff062e0db24b2c3a10fe21fd448785290f2614b43ff89e30b9e17442d5858506da25944a084c692cb1fd43c98495096a020402c809500d600b4015834b0a36081a47fc175121a1fec29487f50f2618c44b287fd0a6214b440087ff074228542d4860d11fe198432f817b010125963188175121a1fec3fa87f10f2619344b2857f100214bc3ff8a390cbe198c2d982e705ea02041d184c6927f05d448687fb0a521fd43f8893f100214c429787fd0ffe28e4338866d100620143188a43121e25945204a438c62135c2d785790a3e19842ae850103e207d416e81d5043124fe5218175121a1fec1d085290fea1fc43c985cf0ba2153c49f87ff066214b43fe85810afe0db440184910cd213244028a45831e067c4ee4a4382ea24343fd85290fea1fc43c98a3f14861ffc297852d10021ff41d08347069e0c5c02c836d0b9e17442bf88030cd220142d684930102063c2644a43947e05d448687fb0a52290c1d085cf127f1fd43f887930b5616a440286691006243c26084cb02e224fa521c90d0ff605d429487f50fe2200429887fd09ae28e428e8523047e16e43388803121e25943188a41898a0bd43314a3f82ea24343fd8529147e0e8440085310a5e1ff43ff84d71476147451cc60d147128fe0ba8529147e1ffc297852d10021ff42b985d0947f05d429484dd1476147430688050cda19a44008803147b15d42e44a3b8b4616bc4008a398cda201251bc3bf07ed28d608080809467124c32f4a3187760f72517c573145b136427f490d8cea24344004a0181b20f824ecc051063a0d32486c90d13f125262f68660921b243431889488e8724643a1490d82ea24344a4c66f1009243629487f50fe21e4c48685a90b5a16943ff852d0ffa) (ReplayFast.packedGroup 6 0x1e3c56e836495cf0e845328ae695670e84574857b048e0a842248ab310fa1ed444e8a6508e622fc1d689630ffa2bd60608a9a95670e8457484490e322bcc559879f12c61e4a579c545157d2ace224871915660b0c3f84af180b20252559ca6508921c641d0847315662bc405e8aeb08761194264842b0f8d2bae1d08ae495d316942bb85cc95670e842a28aeb0ff11c66060871888e7107c2394719848e0a84301826f0daa1b5c36d877f0ee21ce43b687810e3218741e583cf0bb213a43224a658966067c4a088fb0b5a199247ac6690ce219cc224864111c6233445288850f7a2ba447a8af11186107c23984bd156523d63388af28af719a4338867308920f1432089a111c6233445288850f7a2ba457a84bd097212c41bb83a314ca11cc47a88fb0abe15ec46186630cca0db41d685eb0c1a110423285b7100208ec06082b1123218944334af58c820f143398669134219c455988c311c62334574844915e22bce06082c310012bc61d6824705422a6a559c6710f7a22144528673119a19a447182470542112424b841f08e606743f080bd156609ba574c7bd110a22941e28403080e105446187e115ba11ca4fec60f092e107c4fe866294cb1ef444288a509620ddc1d188f511f6198c2f3854314c9268629f89a115b30b0c24049178596245a23ec0ff07f5057623e815d15d22b62577c3ad07952bb62cd85ce95d7119457049ed852e0a5408089ec95d319cc33488d1115a22343f2819d08560e84573c4c908762b962a28ae095c707cc14a4ae18b9e17441c0854f06d92b7e16b82c895bb06440ce848095b700bc0744ad982ba2b5e3388ad58cd2238a569c43d08760fda530c5fd14c12b461bd8377068d2b3e02d8136959b0b8416f808088e7183c24b84c906ee0e8c47a847295970adc3f54ac389621732560c5ef0cbd1aa61808303068d0576354847d043e1904135815d0c22272c3e887d505c628e45648662939706744a2c2e305ed156630886650cc60e5c2f88559052a07dc2db471d85de0bc4040421b820a04d20aec21b0d5211f40ae89cb043e190413584b9097a1c7402a8a49026e0b740ad82c88e3b12f41c88ac288e723ec331415d843611f44e5821b0d52087c0ae43658806101c2648395092e126c3d6808082bb1904135819d05ee0b74164815d0cce2b0c33888a484371aa423e821f0c8209ac1d0821b033a0bdc16e82c908e605743338ac3072e0d942e68ac10b2d199e02a809484370e8422486410fa21e3c3ea87cd0c060a841238acd04360b7417287cf128218942648403159617442e7855f07021694322836d0f06119437987c70dba030438e421b8f9a091c15086030faa1e3c3e8821f04d6199c03c819f0cca13242d485a508062b2c2e8838111ea0db42cb866308ca11042f582c90562016410d8945039a081a566c7d50fa2125c21d87d9080e2b2c2e885cf070216941b64acb8a52150452781c30fb9199e3338a3989660bda333ca390ccb199c2f28664947316b451c8080959318f447a847305912b0e17b82dd05ca0b9c164808102b62b0a482c36112092b1e2a08ac58ae6136428046a98ce61aa2560c15b02ba2b04561c041007e04b2560c541157e0bdc17382e305ca0204480805509ae2a9409b833901292afe1cb83910b9d2ade16e82f6922b0eb41f7456b8ada15ac46a46ed804e080a371c1f50b66147a354c47d0d521f6a36fc53f09fd1aa632083c50902064444c87b108921aa442586030542091c48a82cb05ba0b9417388610102189402a815b025a03ac14386e30dbe1dc43c386ed0f021b4c1548645044229ca48ac641078a1204383c19105ed121e33888cc8903121c1af84808d530b8c52486a903e6252c04046a98c220a5414d85f1020a0404331843b094515c602986a888fb045c20a80bd054a15c422486f90ce619c4466866911a211f41378275126609142ed85e1048e06e40e188611232212c46482d70c7a157c3088663124e0a5c17b82b702f2068223ec4490cd2234444c87b110f20f1432086d50dae1b6c3bf87710e721db43c087190c3a0f2c29485d9075a191445e855f0c1e11f455d837711ea198c17282e7145511f624e891508f91be62eb85d5153515c615280bd082a112438e86d50dae1b6c3bf87710e721acc3b687810e320f3c1e583ab0baa17641d683af0c3a191433886690a52157c2b685710aca1be4471870709621742383c415089202f436d87390e320f2c1d688c707422aca37cc529054a02f420a82f9156e2af445188c306b2183c38387690df20c4c00d841f023a03ac1fd4ab3854a1b543bf876d082a02f436d87390e320f2c2ea861d0a52107c5594abd87422aee29485d0956f12c424b85d111851c76224826f04ea24cc12285d70bb6178412381b9038624641e5855f0ad61c4438987870efe1c743b6861d0cd214a455b886710a2238c16b863d0c22198c14b8489092e03ac50d88c2956f17441c883a7097a0e7c2588ab70f8a21ac4db82f6956f2ad455b865f0cc616b416e82e715731e740404ab78bce1844280884c956b18f442b88f4956713240bf80bd0daa1b6c3bf87390d661c6454283cf008e0c241a84ab189ae13642dd455b8ab6086a557c05904152ab612482728cf31ddc33c800095571da437c4aa983ee2a9e02d820a954b18342d4851c9547183426f85f89543))) (q (q (ReplayFast.packedGroup 6 0xfba302c6050509275630685af0a39253e2f783de911b0e9c2654889874e1742442c767081e1d7a440c7e5082e234243ec771082e1d9a43cc8ef117a103c3ed4875848e1e94137887191ee1b82437c4d90bf1210612f82eb13a920a6133826506cd203602b83a501291fc6125824d0d011f461c0837d07c51ea62fb83e28f4b091c143479f848e0a12290c5210bce14920a3c14706cd1e4e00887788f0f0b944a743ff90b60ffa3bfc53714851d76305875c802b1ef400a47718f621dc23b4c7c10ed11d9e3c787668ecb1e6c3b247638f321d8a3bcc7a910e11d7e3d6875e8eab1ee43aa474f8f261d3a39dc7b50e751ce63e287388e671e5439947778c6a2882378c393141d0db63d2836c86631e8c3784303808a0c0a196c39306610bee1c582fa86570e2c19542fb85f60cb2195c2fb06550db63cf836c8027004c1b6400980120db2008c01106d9005644280148ee321e400a4769911200523b3c7d100291d9642080148ec720a400a475f90ea00523aac88100291d3e3f880148e7721f400a4739911a0052399c80d00291bc6437801486cf0d9c00a430386060052182c30500290d761ae801486030c0400a4307860e0052360c6f10d811cc6399873089ab1da426a46cd8ed21b3237ec7690df91a963bc86a48e4f1de450240018ef2000237bc7790ded1b263bb86c88d4f1dc435346eb8efe1baa34fc7390d3d1c8e39c87228e1f1d7c3a744398f0e10e204fc787013d178e3b285e28e1b1d9c2f146a78ec6178a2a6c7550a99135639d84d488731c9c21c43b78e1e0eda352c70d076d027e352809e8d3f1a9c04f40738d3e01ca354cabf0d51284601c8a10948718345214359871e0d6253ec2ff14f929b62038a6c930b0c1c4c246a3806e1a8a3aec4090eb92a1620a8a8494af0c1c52b4a1d8c262872559c545155d1b8e30686e2951706744f9457b90b615ea510c3bb1515276621489d8943f14b45104a0f8606287a4bdc24f141d07a602d897a807700ec0f441eb807607aa1dbc2fd076d135617f84d486270be418945a1871e1682247c38d091d122e1c6848a891b0e34246431185f20c42025c03700950cb601e832c865700f419540fb807203ea07cc03901f12ac61cb8ab087530e441d441118082044208ac0410229043e020810e8227010408945b7872e16da0fec04303f923b655988ec894b0e5425245b5872e16d22dcc3970b71138e18384e2894f0e5425344a3872a128a198c303066116ee1cb85ba8ab708ec2ad4b0187460202570c4cf0a292b7e24b84c49503184c197851c8ebb0eb407a83ec8d5f0cbc54046a18d4201ca33ec6af0de21d72000c67d00012b762a085ca95930134101494d85561b4c374c7870dd11d5e2ef84ec8e0b042c14b46bd892e0e8420f84c08cff1e1c4a6448581d6078414443658282000433f86bc86b30d642d087050ef21d5a1adc04f026905760ae836506b612124b1c0550cce04dc1c186d7805201aa242c9630fce0304408880d08920f14320826b15921f2436b8415054a1be433486dd0c3a208433885290c222074379848506ee2b82564cadd15be0bda4b1cb0910222034320826b0cd219cc4108671102e1844564881d1602258a584c2e315f10d6e1b282c306b52c1e20384150fb1241630b810d052d1b562f8866286b719041e2835b0902112448286d70cd22c2425986d50c22198c2f88b07052a07cc4a046d582fe1f143f28941082a02f415289b50daa03ac3bf86b302352c2648286d705ed1c4e36e861c8de710fc21d86628dab1b5438946dd8eea1db4379877f0dba1c4e389897392e609ba583c04100861f14308829c8ab3156433181f3152f17c414a46d78c820f141ad848108920b5c171866915ae1f143f2886b159a105405e82a5074e1be449986d50dae1dfc3b8876d0f0218742948a96920b19041e28add05ee09ac1e2864115ba2c141ad890515992c160058041000600fc074812c920b0b8c32083c515ba0d6c482848115ae015416f82e3074e23cc33385bb045a1732581c5ad0b992ae642d8ab8960316943304aff86ee0e042e64afd8b06141a57dc3a70b992be6334882095d701540964ae78a821742572c2dd0cc92a960f0820a8d8f16a42e5469b80e61a6c3bb86c690af160c0ea85068eb716bc33046ef872a0e442644473808200fc4c043ff8f3a215c239885e87f30fe42f483fe86c7184c19783fe86b70d6c1b1848485ab0b5437780728d431d6c35049498b5225245524a6b8bfa29aa56cc411082a1f6a559c411080e22f24d0c32906952406300860310911aa63548ae091eb0a8415287cc864f0c04193457b90ae258c3f6436582ba11241e286410ce619c433483651012214442a88410f36211442589a114ca0e84574884d08e6258c42487eb0c020eb420380c107961c4c3bf876d0af61c6629c89648af721143cd884f0a5a187415282f70f9a151450a890086cb19a4338867302ba1124150824706ca208440687951022205c40e8a6508e620541d684070af62bd43f3457b87421194408880d15c90d961e2864111ea2b642bd866908920e84579836511b22acc2328ae7100a100c38c4ae78cd2112421d8465099220140ce8719082a1f92559c88d15d50d963208af307422acc201840706ca2b9a57bc14d09092b9e1d08a6515ce132424b887486cb10541e2807500fa) (ReplayFast.packedGroup 6 0x290c4a081c308c62a2c5ac84cb16661f3c42f84250912125405a885d010209d41d680590da60254525806b005a1a7a5fccbeb0eea258442d879d17f214a4296853110ca219c1d089e31796267c40585a30b5616140e18a43128209d423184cb0182109442e4bf997fa2fe43e74bfd8eda26ac3ba8961058a202c0e1826d04ea177c05680c109da21742af842708da253c3264bf9816a2fe45fdc1c3058a202a5fcc77512c209d25a6c6010c0617f442f883f10d618dc5a64a358c2a28d25fbc5a5137d240e318860d12060b9451543118cf21bd41884bf58e7e13b25a5c5b305ca19821ffc85f07fe2d2a5f9c10102692fc609b816f026513be27784ed06e60c425f7c46d17db0f7c1ee80ad061226e413a4beb8af621a25f4c4970c1e0fda5f3c1f70c2a0a525f2c60d12052f8e13685df09dd2f860e18a4e97bf14cc4f34bdb832a2f6a540c5a309ba2a025eec5a309ba147a5edc18901012ad63068ab511f619825e5c3a10b9d28ae38c8bcb14552e7621d86f3173a197a5e5c5a90c1a197c0bd86608af719cc430867110ce19a4435857b1796157c42d879d16070bdc522ca45128212dc5814bcb8abe216c3ce82e511f625041d388890b9a169432e892f17b621740ae88250a82218c15e8bca97b7216c235846114852f460f98b7a8af71e7442d867310c219c4433866910d615ec42e842507422f44265894117b316b45ebc5450b9d2f5650f8bd38e7e18725e8c67110ce19cc43083a10af621742128461179b1514354457b979a19a4435867110ce19cc430885b0f3a15ec24d8493092e0e8438c85cf0ba20cb42d285ad148602041be8bcf80b20d2a2bdcbcd0cd221ac33888670ce6218442d879d0742173c2e885a50b5a250459984c908920ffc1c0857b080610ac1d68ab50f9e02dc5b089190e22176c4948a4b148a0b8c32c883f0546283a5e6c6710a8a219a522c2f7148a19925e5c56d10152f26165817f05ed256e20480f5048e02f44ad8b0e8d6b248435a4bc78e5612325e2c30907b92f0e24b83f707f217bc1e0810f02ee198a5e0c0b1017600025dfc1c310152ef626b84db03f91d5e3ab826c8dab05bc0b886d49777008c01782089773011c1054bb7815a0f7a5dac30909d51b5636a8296976702b41f04bb187fa0fdc0bc80a1021d2ebe1bd8326975b04dc050811487d70eb41f54bab81d604d25d4c449174f0ee41ee4ba589ba17e25d1c46707bd280618e8a00974317742784b838b4a2e0c3264b9f848e02f42558b0e973b0b942db4979851225e408e4b9b875a0f2c1f589110e3d2e6649a86e4972f09042db4b95817a21d25c9c1c304e92e4633f86d2971f0c940178506971b0fb458e811a9717096c35c4b8390b6119c5c14b89830a046a5bfc27f150e097412d8b7e970f135c2914b858c6e2cf25c1c477148527962a089e4970310a41f04b7f864a0c02353c6a70f0108f611e823f0cc12df62ea83ad0762145c00086fb065527ae00c801b13d52d9e3848b670eb92dee12c829493df097c4f749eb93d609c25bcc16f021d2dde1d0835096eb11ac1cf84ca96df04145b7898096031314265849b16012dce2308493098928d65668295052e07ec51a4b7184c2098c1804b6f833a015c56682f684a30944129800096db16b424b894109912dae18d850316d317cc1f046c18b6219822a4c2ab013a0aa4155854902821b043854b678e461b925b2c7e90586201a5b1c10b0782274a5b0c40915dd0b3e16782cd00e52d7e1e1825d0bf12d763c08715079d2d4e44b8b5296b723444638b598742107c2654b57865e22f25a1c24f01e62d0a5aac5a50c72197a5a5c49716952d4e3d788770d39280e1718a0296a30afc15e87e681bb059c15540cd8ff6033406e8770969f00dc34d869c8f67226c43d87b30d392d3617189fe9697107c2624b49877e17e2504c61314112d1e2ce8512968b136c2824b43859e0a1a5a0c61104b20b8c14b4b3f9152004c00480110ed11e4e4488792957f18d431987d500122afa59ec57f0c992c4e59c8b129677161c2c78b36967315fc2c58b37914a004c004801100292c4e46a889d0b0a004c0048b128b1b161c2c64b358c02286a599c3a1098d2cc640e857f10312cbe400857f0ff92cb61248b0e9657180c4114abf8faa18cc31a8abe88bf0dc422f458d8b1a2352594caab06252c9e18283070bf11ca6393837187960dc41e6445f846e1ca422f4b2580021b2a21cc3af027e113c2188438964710c4245469b85fa0be41e64431875e10c41e541878d36061a225c3af08960f2a36fc3170dbd268618b853509fd1e4e0048792855b04f4156469f93420faa076c0bd0492084c107821514d21c2c3408689076204f4076869e944300245104037807200dc08e4b1b96360ff2588c82d16212c86075811c963f153c2db4765908a004c00480110ec92c7652586b09637043425283f68827104c05b845507952c660ee8a548dfb01cc37e82fa895703d41d684130da61b6c52586b7126a1d7425583ca962f06c42fc4a438012290a04fc3b101de027a58ac811103a1614584c00916112c4e008873a9623004c00880090ec52c3e05e826e961b096c3b44b0b81d625ea584c01100261cca55fc01300221d9a521c0130022260a510c01300221d3a3c9c0130f25283e384875d059612243314925841e2492502c6e50e46)) (q (ReplayFast.packedGroup 6 0x228442288950cca31c455c85ed051a149a5e1c60f17852bce1ca839715e51bbe0ce86ee98ef24f40584af385c61992452caf3114931d62a08c7383b20812638c6111811315e62b86d898df18346044c6d832e11d42634c6b8cda22b2634cc0b142f070c50b416b82d6046a633c959023519e633c869698cb091c384460585a218124bbc36112ed318e4ac827498c302f41e54c5f8ce6214a62ec5f11819316e31e8c0c98b3173c1bc85ca973f0f8c29f8b9e98af248450f4c558ae616942e649658a6625924e2c9c50ee9314e2b98504926f189455689370c89314630784a2989f15d43b2447d878211f2626c5810ae62cfa611c4970842131260ec5ad0b95303e2c48577167d301e22a80c1075a101454d4b9f8be613fa5cec63716fb119c32642fd85fa2df25b6c39716d927ae31d89ea972b0a7c5ca4b1b853e2e7a178c00d1635094e30882f081630a94129409f8162027a4b6c3b912d9166602180450a4116462c883610b312e2e3088c0e96fb17745be4b019812301a4f5c36b173918be06189ea88731bbc58043118c5e10e2083c00b020d0be617c83109637003c5c54a8d8c2e2c6a510c53714411ae600686b892b70a844ee46d5853e256a178c2f10da92526306894884a70924546409f84a6027a0b9c54302e52f7e2a18c1c96cb1844611490d8c1e2432533c61714cd268626b89a08dbf160436f4b35880e2cd258acb311629296e30b8a5a950314e45404b3b8afe2f7a59ccb5116c92cc62be8b3a961315e459c458d8b1a2cc24eac4dd13a920464088b088de30114378432d808a0cb2621c8ad0012310a625c5e50bce2cf42bf844914c613fa5a3c3af07621a1c380870b06562d1a60fc45b183d1c3638486e70e19312618d83e0881b03d42068b88988f01dc02a811502693116230846b0025310e456801300221ce2620c5e70a0130fe16b825f052930462af8bb4933318540fb853d182226622b8c5430ae130462fa85e703ee14f46084c3d8a8613fa61dc31b145b150c5164b878a6e2e1a482cacd120a0202174c25f03e60ba414a4c0b838615a4605404d809a083261cc2a50546208a61bc023041930d626f81f10a3d1ae600786b89867197417b42eb8c7a0bac330459d8b3a08542a6499393261e62618c3ad08b602dc48c4c1986c23062617c5930c9929e62b481c314f2302a616c263022130ae330865f02f6128a614c3bd184e17dc13f4c278396075c1824c258082010c14c4c2383e60bbc14a4c21840a009410545578aae17e235cc2610d711a0e1308682983f189448c417380a60c7c1a540a9815205ca608cc11052a082c02c8acc983b014c60dc1db041930661b5847e982f0df41934c15865e0d32609c3df07ba03441804c11807e010c1054c0f85c60a5417b81f317b5303617285ad0cc1302e267852b09d9041e1318acd020e0202604c397072a197a603c08111f60bdc0b88662980b153c2dd4107820e0a5a601c05b0419300602c820c97ff1a8435f869d028218b4155417382e604424b6c41912d92ff6249863b0cc52fee013832697f3116c5b04bf584c20c0a5f7c0c1016a1f5a52dc26314b5288626b81db039a0c0c29149b38fea2882149c9b305252efe33a8b838cda23425a4c2490c4a253413645258c2614f41978524958318ec3078b4895730e4c1ca83970c1e2b04200491d86ce1d7c18180410c1e24724c3c013130d028e1e180a3088d290e008800901c527761238603149d261e008800906da09a4593485d8c620e5c1ca83910fea229441688450cbe131c306860f089211b4450889511220a84297879d818229b234fc425130d1a3e2eb85df17ea18721ffc85b0f3a0ffc4308a4310d219d4337863710ce21ac347841708161f3c42f85450d3e1e1c524894b0c1e19842d68ab88d1f290c43483ff10c219bc31b867510ce21ac3478bbf10ca17fc296861d0eda2e0c42e80c108aa1b72347c85b0f3a0a84152883f0f9e0b8c30889450d1e06644ee4b83948621a41ff88610cea219c162880b038619bc435863711ee26ac5f78a1f107e157c3088b830d1d2fbe12382a1148621a45fd826c97d702441054be18b0a17425dfc3ff10c219d4433866f10d6216c3ce853b0d3d2dbe30182a1048e2f825a6c0fd13212ad60828617083a25aa14dc1f70c2a23cc559805b159a0bdc14d816f0341290e1ff867310c127764a589dc8d3f1b1c38c85a906f20e9455a43ff97d60ffc15287cf054220fc0a6826b0856067442d879d05ee2b3402a8137026a0a340508203005e03a423683a309950ffe5f58b4d17f21a7c30e840310b61e741ff8865099e290c3e7819d058a0bdc40582cb03862efc42e80c1080e217c02d8b6f026a20fc0758874977f100c2368bef098a0ee41dd817b094e0b946004a4397d62d345fc869f0c3a100c20a840f10ba217c1dc82c5177e2fba1ffcb4d0c3a216c3ce8bff07fe25040ce81f50f9e1054207885d10be14f4483832f0c2617b429143ff90b60ffc33688670a76172c2e885a3073e290c2318bfc87ff21ac31b890710ba101c1ff4bff969a18745ff88670cda21ac31b8b4b0c9630063ce885b1282100c5804b4b8c1a2d2a5ffc85b0f3a14ec2c285751486118c5fe89410b562f2a5fec403130d1a7e5f58b4d029a216c3ce85290a5a14c430d886510ce0e844cf8bcb13c616142ba85ab1016) (ReplayFast.packedGroup 6 0x7dc2b88396998f11dc64f4cc5917a19cc4624cc38fb6330633987e2997f00c42814c7b8c0231ec33a88bc98db1f343ed8c6d195319d43f04c9f8012004c6544a5b8c7218ec00949af8c0217f418c8a6b0fca1f14463810514b632c40fd89ae94b717f418c87e50c02231c53581050f8a17ec0fb8cb514b60a64454826100aa2bac64f8738997b0a4c2f88663047a1284524808099770e9438c4a518c7629423adc6390eb532e62508080996f041465ac1f7052532ce02a8134996306640c58080995f128c3324cad8c76127432f4cab862e140a654c0110ecd040e09881370206328a653c0090022004c39d46578be217bc14b865707f532960fb8c25010217d42d986f0912b225451141f983f2148a612cc250e3a2272651c057010132860fb8b630531327e017820286330a9418c4a51893a198a18cc5fb063217fc3018ca3193e25d4427849705c6198c34185f114a2328264fc3191946045c2fd8c9f092e2a5c6404c9f8bf6327c4804ca38c0217f45358a610722231a650cb651122251264fc1f705c62a5c1498295093630b264ec8a50cc9323e20c819708de2b7a54bc1f705c62a5c3314c81883e3202378c5270de2147a37cc461191d148629d85a90a41175e023820288a716bc26e852686330c642ff85d7116a232c05e84150df2114c22a88dd19370b1c3ff4a518016000c3aa45d78c0618042eb88bd0722212a2ebc6030632105c2eb8847017a1be422984550d2b214c16387ea8baf105c18c86950bf607dc17182950be231b42eb8a51017a1be42298c9694a30e4c45c45d78bf607dc34a82e3052a17c4149804101d6105c2eb8b4b0cc605e4163808105ee05fc0478203037209b452886db016a1adc08d4c7d8cea21421c9c671116d0c6634a83190bfe232c64d88d318fa180c2ff884f0bf60b8c341841712ea175c31882c7058a1ffc40d80b5030a070c1378a930db61b6435b8921023603ac4da8293052e010c1318b010eaa0bdc0418093002e011c1e2841b063a012c1a886990a521bdc1c94c9b863217fc46584170c06213c34a8c7d0bf60b8c34189750bae18c41638c450cc61ffc24e80b5030a09bc36d86b7023603ac14b85f504c61d5419281db001232662bc850492eb17fc30088c086331a542fd89750c06326418c884a993319cc30189750d2a09ac2fd8c9910a618c433a88510a7616a45f286c718b215d432f82dd093a261a64cc5fb0d2a0c644ba4c978cea23825b1c5f503ee148c6108bf492eb1a5408b85fb120207dc1718295052617c4131897502212bce31c886e863307dc1dc841b16c60cbc29e852515e60fdc29189d5093a19542fa84df164e0c64004433587be0cd41f14c958a6e135c51d83970bf12e1e23b8c7e872f07dc5fa8b86872b0f141ca8396953307cc0404a6f8642140a34ac5fd11a21a54440c67311c91a562fe8a6114d607dc08b888111a229bc29d820b008e2a6434a4a6f8bfa29ba649c47708ce310a648c3c10bf12fd61318bf4991f11ac20c8a2b00120044181895e991b27bc1f04c8b80220052644c4031535321e0af82b702953216235842513ed320e20f84c899030cbc5e14c1588e230523afc0090022004c3af4c7f80220024009877098fb237433988ca98f718044808c6d11850c86192832118f30db4637c01100260c02636c5a9137d31ae008801300121d52622c477182b162c4eb4c09874a1aa25edc49707721064236896d133a216c26280a102aa038a5c5c0a101c52c0e18e83e495e7010402283fc95cb1c74331866109422b362d680809573010455c4a998bae2a6255cc0430525299645884750fed295e46884751009291626b81d50a05290e318865e946b16a428f46078c12181c424499988de174e1dc85d287230e444cc4a2b872231124f7c3911485261e1c88986820f0e440834905872224124f6c39117150a6e1c8829a936f0e445814951872229124a0c3911455240e1c88bda91f70e4448148ad872228d2004c391001100461c8801080270e4400948a987222b3238ec3910e3922961c888fa91430e44532489d872227b244cc39114ad22561c8895091230e444a0485d872226da3c3c3910f0d02061c880808633014c18c8c1486470c8c1f2482d8a6e20b242dc3dd00620f7a422c92109d520b651082048fab002c00180e2888b11142fc45d3883623aa277c0eb13dd11ee18d83e4872f22e4401847908d22cfa1cac47b08ce11dc4d943938ba613ba1c8cab9114a320c45283910a5e14c4450889d072618346354391905a22441cb88a507221f5420a861d0cda0a8c4568af310890e4663f88a9114a16f41c883950cda22b45798c6d033a320442e482d905a31fc45488a507220e5423684c70cda22b417a8c788ddf0c241a54397990e31f445682e3108a1dac49482cb18fe22a41cb839515ca216c12786311812183c44a87f50faa229463788a10a5e1bbc416c8990cea22923fac2a30e111bbe63f88a9072a0e4463687f519021bbc63d882d084e11241508c84990f229463c8c6a990b1e744484c838cea2262640cc7f058222a263ec66d11490e4e1c9839718f931fe33888a498fb135c29b851c98f70e441ca819d098d29ce1508a72972b03d45ca4c79872a0e5c3324c71877a0c1254cc1851531297630b8a5c8c0b093c3024ab987260e541cb85fb0bfa17fc3018601115a)))) (q (q (ReplayFast.packedGroup 6 0x11b4212890711d60f942bc858b077627ba157c0b7081908e615782390431358620b861c946b14ec3068a349abf0d7c1b585929abb0d7c1b585969ab717a46acc46d07b933862a08ce080530014014811515d5355e0ee81cf06091cee3aa852d0e752c5e52d8b169aab05bc0884ba58c722e926a9c63b088d35460ec8541041921ce4a2819f112221cc2f88b649a9f06ac0d782949083125c3078b550df21af22adc6110c7a156c4204d4d8b0217426a5c1f717ce17d4291470584c61c12633cc67123534461908d109a930ddc3544d47816a348a6a2c1cd0409350e1c085949a830c8427f4d3f8cba24ba691cd2312350a7630881f305de0a7269ec24f0fe934ee30e892d0fe92cc60f881b6962b2cc458a8575103934e61df849d07f534de22184a68ddf0ca4377416982d223024abc95708192fe605b8bf89a6b0e945134a638892298a38ec61101021c742d9866090e7184438e88729a67143c30e4cf18b0a33c2698cc150af2261a641c5290c3920fe1238249107d2f0663f857511992e465848b130aea2352594c62517211ca624f866285ff2ca439641a98742125c6414169906e28f442740398c16189420483ad07ce03d4127828716ce1c3437086e5071a0bfc37589110e460aa41558039086a05a42a581a9091a1cac5e087289a5f092454d458f88e2163c4eb4d2d93c2162c4f34d2b83861a3e3478a4e94c30db45304d29875e0f2a530c01114c1349e22a8150963b0e34566416b88120f9c01c8b1d006d05960b2816a8f57224c3d54d25817a33f42048d2381ea319a690c6d314961d725c6c0f51719322e31c863b0012296c645495792ae2d82566c38b07d6224a439c6630cc2126c56647ab90e61eac34e455b8ab61982186c6110d0502ee05d830c84ab12243ae421384aa084c50c4b9184922e444994d1f8c6a118c59e40c38186070413a47f18d021fc40dd826c90df0c5c4374d1d88c61aa268dc00b00061d9a508c285050e079c0f28a109a3309f467a4d178636150c0ec850316d6179c2f684db1129345605a891a98f3216c1ee831518f1344e057809d023533262f786330c6a3322345c68b04e921be2c085068c7f18fc4374d118b0213fa687c0e101a21dc2686c0b510e9342e42d8c129a130384068801499a30c6c2a189c919a22daa683c54513e12c0e06c8b029a0b0c9406c83e499f300cc1804ce78c661932664c32107b9313e2c28c4e9943036400a4c2583ae339a593c05b08562632530c00900262c9a342c6cf0d0a03e2310c24f0c5633e4302430d861a0f3a2cec3ad0c4114de30a85368ac315842ce4405880a29825a3c61118491abe29e86ae8c4317545a3445f8c42117a386c60b0e1932563078cc8986f185464a4ae58c222b9229bc53719411676316859c972b076c61b4875863221d2527c319149d17ee30885fa96c717ac5b146578c22195a357c4230d5d28f63058b949447066c51146fd89ae28f201ec03d0df928062148a0096a701645a943978bd60e5a522c53714892bae0cc8aea8f4b0c643d2479f86321e7a085c617021533562548cd4970f11b45c34cad8c1e32b23adc60d0eb5114e306845283f318540fc4c0f8b0e303a626c57f18992aa62948aa911d1340e02a8202816702cc680c24d04dd18a6020810d0101094612882868c4f03ac48a445f8c4e18a42ec845e99ff15442714cfd848e2c3a67dc58b102133e615481eb834e07aa67bc5cf0ba215d42dd4cf58a8a33cc0f9820499e71514600808099e311c43264cef80aa04da676c05b03ee14f41054ceb8a8215fc44c84fe944710ac5114ce98abe287a673c1cb0ed126362a2898c99cb15fc44c89e487630eb420383ca828710dc1d8814299c707440e581d70e65281e0e78a0699c3160c2e8410b8782042c1fd4cdf922a2c7408e445f88be29ea66ec1d70396005266dc047040d33662ba8c9e99af1bdc1894cd5882e2b643eb4cd38192035c39c4cd181b22612667c52913e133360f8830299970974064827e9933136464c4ba387762e8a1dbc687076d2e863a0871517420f2253fc52d14fd06960d281ea998b15d43c94cbd839e07743aa4b8788ce2e1a65bc0c1123532965df88cc9443264406c830293bf07dc30a85371442277a651c05b18fb0c6c2a1834c96a715141d2834e88bb11745a94373863614fc1a342f986e60be2533c5f717ea299a63dc1f304051b2e0e581d70ee100ee00086cb007531b62948aa495332ae454c829292e723dc488897298bf11543ce4aef807e328a54bc5851621298622a80c115dd28de1ff88628dfb0e2c37e4039807200f448a87aa92ab031c06987688a93255413a40dd81ba15224d7c633174907e626f81f892030094019834a912b03440708b268bf7125c082842107f617bc1fc8045148627fc12088950e390c6648089750bfe180c42783190fbe041453085fb05c60a5c55c8cbc9203180c18c85fb135e2a5c4808a370f992a5e2fd89af18be31b424b8a9698db26bc30083190bf61f641718cb514922ae40808ca498bf180c63d884b18da317a63dcc6d135e0c6463d8cb7198531ee6368601198931b64d786030bf631b4480884b18f631f2664ca49197332e43314c7b8b5214ec62c8cad189e172a51bc423065e016c29e86af13aa0d3c1ba8765093a28da636c9af0c62180c18c8c6d18f632de1718cb6872f) (q (ReplayFast.packedGroup 6 0x9dc46f819d08562a2c5b6849b05ee0b94452865d15de203457f86d7026d09de160866911b908e61608c6e80730b0446e8673058223745ed88cb0f06234c15988650582237431282bf0ffe1ee411c88b5082a09dc60982c111ba0acc43288cb0f06234c11c88b50c9e321442782a30f7222841658039129e2302450c2bf0ffe0b0446e82b310ca18943c188d3047222d420a827709760bda13bc7b912a2228413b8b6d18662b0a5b6c4c9074e28ae45282f684ef1ee42af858118622e94460890d07422db211cc277047209f407080d10eaa136c4a883db18a628aa4a8c7b915e6254424989b70b0215cc6354951898a130433285c512a109de3dc827718272bcc60986650b5a315644882f6982712d417b4af38f720bd445289b9125e16042b9849318d509de2358461097231546354239857a1ee45bf8277197a073c0ee83bd18262bcc63b85e70bca15cc2d2855d158608e43324d3f88322f0a3c1c2c111ba1ee43c1866911be253e0d488a10d791e0e15e881b058223742b68c85109e0a8c30182b310ca189415f87ff065a230407a840f186222d44a787829a6f2f2408d47838f7210941d087830c8a1124334869f11be05fc448811b0b5a1adc5e5877319051e0e3c187810d261dbc08e861d008e14a41a7494f8c4a23042b6840f186222d412787b9015a10941d0894f08921914334877b11be24a445087f509920b2c51c494f8742109434f894f07be1304448818f0bd2303469b4d0d8c6a18cc6354d018cde237a678c67111b533b633a88da999b183c3304c85990a0b0446e4c8d8fa2165a642c7b90cd219cc33888df119621cc46d4af395e631de1ef83e108c20c82637c67311b92cc618a839d068e0cb45d3846b16612f6e33488de974b18ec31c8c6a93df0f745a28c99077627ba5cbc489007b00f41f846f9892e35b437c4b7988c23232598c66f11952ad63068ba495130c6c54440af815e340252fc05b0a7a0822510c4d714bd0dfe02d841d0c2e041455a89c7144204ca016c02d06fe0c9a0b2c0f5017a091c18c87110e3624a44b0869318ca0a24138811d0236059411a8019010e1a8a4fdc319049218ac33f49f78a762d8c5f343fd878203fc1fe49258c560aac50c813b027a24924dcc8a51a7e2bea21cc89108712116207861c8aaf18e42ab86608fab18e43318473096210e2360c12301422de22c7c83f04d9155618e831518dd11ce31c86c085d733442a18ca31476073418141ab987203d4686412f8c6e05543ea81ab0582109423689fb07be17a41de83e506360c7418a85f712de241c2a789f70cc2155409782e318720bac23987ca85d711cc47a412f884a11b41f2831b1746163c2af831d06120f7c1de85e90bee27ec4dc812f10722c5442281c30e8e25841368d63048e219c1758850825f10942368ba307ca0c6c4dc858f0abe0bd421283e509960e8c19e88a5008200343cc8795025e359469549b98f6a26e24fbc52911d22754666851e93730b9417a8438908b13cc27581b90386133c3998b31103506ae31b8907084a1f544b6846d13f60f7c2fb85e907ca0c6c31b831512de0554471831d077a1ce42be85550a9e208446c8309058220f416382b90386201443582490356237c267852b137202d43f2819d09960cf409b47d582aa11b42128637015a33c416087d511c620f448388450abe0ae41628d1910d620842a885790aaa153c12488d9038609cc36c88f712421db460588df0a6213cc1848d5b07ba2e9c2fb83bd13ee0a9415087e519da21524fbc8c711b214c441e83190c3a103c3f28b030e7206ae59881ab0de127be2c58d18908b11b421289e113ee0e6c1ee8ba7172d1f563ea846d084a241c0ce8c851a32153c239c425033a11b456f84c50936254c4df811509960e8c2398135114a0cf46ad86608fab11b40568425058e27bc5ed8d19108a0b9417a87d508712f6e1638bdb08da10944f089f70736356c1ee819f077a038c001802316020d245a5832c908b0ae41638bdb120e163c2a7875b137e19846ad8309108a1f243e587e10f9e1f743ef88f512eb302c4918d62908b25d42af8c39108a20dc41c8831106a133c295840f1aed21164ba855f107e31dc6bd8b15103609bc29584cf108a1b626bdc83f18ee070c4a386d91242239c2794c77917e1ff4431840f11d231da6bcc54f1a31163e236858f0afa3462695c5311a5535de30e873f09d535d62f984e118f133c62368425077623ac1b5835f02aa18dc48382c50b25055623684250c6e241c67885751a3205545d14d1986da004c004801106020c141ee4155815a109431b846d0742132c48385870abe130459e83bb09260f743e288d910420c240aa8855058220f40e1824704e61b6449084f109e6133c29488df0b9e16ac4484155884a11b41d084c109261f1426581711a32109423683bb0c6e241c2c383a10982124c59e87c510b6132c678857502aa109423683a1099613040b88d738a8a269c67a805b03be003c071496f974635c41ef415582aa25bc5d185f71ae317a45304d6f816a10326b6c49716a935ae04381869ad30b4443a4d6785961e7a4dcc9b904e51a9e35386449acb100c1ef83e507720ef418e888498e3135c51f88eb147607346384b97898205c469b4a4394862e5c5fe4cc788ce331a519c63b1465358e12489469487124c52149ef8636) (ReplayFast.packedGroup 6 0x13e64ad884e84ef03b402e88cb084e11b4664890704ee13e427d89ee885f0f9c19683c500ba232c076842b033a00e402d8543130226341a681370142236c018867101d20b1c46e43c38a82236a0d4c0ed00ba232c59381a906590c8e06c832284ef03b402e88cb084e34144a98754844f066c512416986d6290a0a3c2410b7503b6076805d1196051c46e846d044e236c0b4857f0a8209da0b4c16910ca03b43ef8039106e017446583c3032e1ffc058814711ba089c46d842f0c5611b416286d30f0a1ee4448818f063210941d08545166213045e5899f0912166c2a7823f0ca631ac61082d1174635cc427442f80ba04bc4654147807220dc3ef805d11960f0c0cb87ff016a05fc0768c130f7219c433488db11be21cc4208146878700e441b816910ca09240768c130fbe017446587b907862374338866911b6237c439884105ee213c46082cb03561fd43ff86e108de0b0c47b8af31036358c46943c381da0174465846d044e1a7c46d427799d62cf42e883751a19089e02e88cb044719b4097416982d2088c15c88dc844719a455b88de82d300e441b87df0f720adc3ff80b518260174465817f05722374338866911b6237c4398277028f213c460840f1a4503b645a81690fbe105401c8837017a304c02e88cb06321af40dc81d51036051c46d867111ba1964336861d149a237c16386470b7e170436d86d9182a1ffc49a86d10446089c02f806100c603b463584d90af219345318c3c81db00e441b889f10fe1edc21780ed15fd051e45a81690d7a076c0e6875503721f7c01c8837017a017446587b90a82239c46e815d0cd2237c444855f0ae6160463584930786354c0a3814510ca1ffc22d89369113222445289b691cf15fc4cf46bd82d2017446586bd19ca150446e8205041a07840238bdb0fbe105401c8837017a304c02e88cb06321ee4439884f048e33f436a89790da6230407589291ace27f235ec8db0ce223740b4866d0c8e237c3ef8415007220dc05e8c1300ba232c3dc8543180222944ff88c1075a1af42248a3915360ae4381883e8d7b017446587df11b619b416387ff11be305401c8837017a0ae44eb88650af202c463586db148624d42f389a30612140a32cc7df007220dc609877512c22cb457f4169807220dc35e88dd02ba239c40d8169037233c402e88cb0f720e842a285cf133e0814600854f0b1208fc0408c6b1122125459941698fbe1af446e8039106e304c0b4805d11961ee43388a4d11b61b6c1d085450d6e19642e748e78d7a237401c88370fbe234c6098169082a017446587b90ada070c695868f149a236c29486db0d6e2f2c32ccc6f0cd20bdc32c88de8d7b00e441b87df11a6304c0b4841500ba232c18c87b9058a206c0e18a4d0db623dc35b876d0c3a14a447383a1179631bc17b8659048233da0b4c6bd11ba1f7c02e88cb007220dc3dc8c53074215142e88c3313c6173c2c285750db631ac35b846318ba31bc17b8b59059605a2637c17f11222a140238a1298bb151402e88cb00721ee44398b6d0b7622a403f89ad0d0633d402981de98ab00e441b824915fd314e3ef8415007220dc609831911d218743ba896118651af667887df007220dc0ae805d11961ee41d085450cd2237c35e8873142a05a44488a7698671f7c609805d119600e441b87b919fa2cb4427886505ae0ba462a4c1b815a21d2609c7df00720a9441b421b80b6041410d89b519611c0e308870280bb01746764c0587b20f6c09b4be18322016c2118136825332c409489b4974b10a4651421b8846086a406c42919a10fd6124826c80bb00e441b83f5109e091c406889f0f720a8433988dd0cde237c31b8ba50fbe105c16382b9058a1ffc432881b016a061405881c31a46319c54986d9118203cc368860f181a089402e82f517c1089630788a51971017604183a51a6a2bc42af858500ba01ac1128017041e1a8a5f0c17f174a1f7c20b867311ba19bc31b88df07ea213c01c883705420c640ca80930ffe02d4691891b118223dc3078ccd0eda198c2d28d61093a14a45f08c6a974b19cc46e82c50a8a19cc46e82c70ffe19bc31b88df07ea213c01c88370542091c40684e50f721e1c17b8cb10b5a333419688c100b6301c4d389d911692bfe15c886487eb00e4254880d09ca2bfc33788df128a184417182530d061ee467a8c6f0a8a0b1c16286370342077c3318059074a00cc480835107ea0cb25b6c3a500f215142e78c051a692bfe57f82e31a012bfe3dc8d0115df25143088a49196231745a3480d91a620346378039106e1ee415082a5109e1f7c2a088a112a21d544f5c04f183525460f78d44914315fc07e89b519620bdc69a88a8901b20343ff82c718dd2036469853f007220dc3dc880d0fbe016c45082470492213c43289ad05ae32c417b48a18a7e20343ef805b04162f7c4f88755114207f450985cb0afe31ba450c05b007220dc3dc89ad01fa32c44c88135116a108c60388c0901b00e441b853f0f72105c05a8673030a23742bf82b90ba2172c69a8865073a09246868a93008e19bc50989f10416237c580861103f91f5629f8a0a813f04f404f4783874210941b946d781e6060408d427785ba18f44ff40398582237401c8cf08473125c30787b9033a288c61184c9114a27ac1bb87d518d500e611c88cb00721f7c15e82bf0f72))) (q (q (ReplayFast.packedGroup 6 0x1ce4229803900ea15f42bc879518d21ed2073c923181501d603a8ce700d101f603a80690c6601ee2ba864c80eb0034005800300ea1ec42368779089201a401a874f01f20114021804100f61ef4336873908a600e429782c10f32091c15084fb0f3a1eb424b827719120fe203dc2c1001a002c00180750f6211b43bc8449006a1d3c07c86030f3203a415084fb00f61e743d6842f1a361054389407b80ea1ec4162807a80eb01a4319836b006a03e403e8045001a000c020800b095219d43378c190f7a1ce42ba85a5058a0ae4160879504321e642ae85e709b230ac3da805d12d6070c201895a80d30034001800b00d2039c3b8867500ea1ef2073c46308e20db203ac0e700ea0db202ec00d0006002c294805c80eb0034005800300d201d43bc843b08c61dc4337873904ee104401a84490e9e03e41608799048e0a8457a40e780d20ddc1c08a2680eb119c0d440698006002c00680350e9e03e430180690f8a19b433787bd0f620b141608799054213ec073891b11ee1db40a5861d0a5201d43da857f1a3e22646a0414b80d21f1433687bd0cde1ec416080e7001a000c005840302962a2c442414b808a01044b583f9154212441b640e78006002c00680350e9e1e6427d80f90542180c3bc80e701d2246c4b087750c3a101c20a87ad085e1e3a073c2c5058201ee294807511ce1ed203ac529008600fc006800309ca077c103406980d21ef416086750f6200d403d800b13ae0ae40a4807505960bd40a5836d01ce0de432d84c682971e64001800b001a00d43a780f90502124c48e877703562c143c740e780d21ef4318807505ea0b143ca89d70abe0ae407c82c10f320a8433a87b105020db469883790f6a132c2018d2a80eb18c403487bd05821e6433a87b10006002c00680350e9e13ec07c82a112361b6449082c50f2a275c2af82b9050227fc03a860d17fa0db469883790f6a34ac201897d110901d63de807d007216dc60586650f6a124c60a836c80d3276c001800d05820b140ef8400806b0034001800b006a1dc433985be80bb1cec2d48598806b00d400184750f820034005846f0ef2057415f8798806b0adc0cb8069015a12a40a680f90c060a04022800d0006002c4c1824f058e1f0433486710e721ef415f87990542246c36986db12521adc03a8d1b01ce2d0c69f805d0f5a221416680f5006901d60cb89f280d3052c1b5836100f601d4001800b058601a4643414b8586052c2dfc2c70f81052e006800300160adc3ca86690ce21ce43de814b06da124c59945278c1a16a4519414b8ce21ef40068003001619a439c80f900f60d7c1cf814b0996057c20182bf070a1e6457387b50386256c29486c70e7500d63d18035023635ac08e444d889a34a227dc0ad00fa01ec03a803f0082030405a89890f1e109c4d244f9807e0104210897e885f00fc0208421134909de022804107560eb413b87ac8803010c01f820284ef183c20042398b52149a076c0ed1109088e105820309f6077a0d4c47706d903e607c87bd008600fc0b4c545041503e6336800d0006002c39c879b05c62ae2076c03f0082100c2058135033a1ec202ec9290e121eb464786690f8900e607c881b00720b1446e403981f2206c02e88cb007220dc3dc86690ce2237c46d80ed02ba22d4230846b18d616942bb8ac315f63272076c66911be1ee407688a5047103b607c881b0ce2236c33488df00ba232c076819d0f720e9c4978ae9092631ac2c489b905ed03e611188b501f223740b4805d119603b40ce8039106e1ee4334867102ba237c46d888d145505a6076805d0856232a07cc039106e03e411188b50182326a07cc05d119603b40ce81a901da01744658169151609dc46980f91182088c45a8039106e070c22483b10e36258462a827282d303e44608277044622d42038039106e234c0e1805d1196236c474866d11be05a42248a6d0542213c38182e3147105a602e88cb01da10ac46d866d11be06743dc8743085e10e40b482e508e631aa217c039106e184427c422380ba232c21785bf0446236a2dfc05d119611b454580ec885f03b402e88cb033a06a646e86690ce2237c0d488da81f3017446580ed033a108407c88b5085e03b402e88cb033a11b461188df0cda27cc46d40f981f208e602e88cb01da089e0ce82f681f3170446e8239044e16f4076805d119610841f3821f033a16fc244849901f20e9c265847512c503e61658039106e09dc46981c301da045c18c87b911522174040884f107e219411882a1138618ac36988750dd21e1415582a90ca602740b382150b4219f407c45bf80ba232c51480ec844f03b402e88cb08421ee446f8647092e27fc11388a4847303b402e88cb0842236c336823911bd09de13b88c10b7e22d432c88db0cda17ea32cc5bf116a017446585c111ba14fc47345fb8b822374076805d119610840ce8039106e1ee446f8647092e17ec4ff84c9109e0b2c45282a110ea02445d545c180ba232c076819d007220dc334815d1846237a2dfc0ed00ba232c210819d0b8210be46e86690ce2237c46d860f0df22b7a13bc42f116a170446e82770b7d1706076805d1196109c0ce846d1992241c2628b3d0b1615e446d8c6b0cda124c46f45bf81da01744658427033a19a433888df11b62dcc5ba8c6b0ae60f0e2d285ca84ef09dc46e86710785) (ReplayFast.packedGroup 6 0xa4a483c2b910c12416080808092071c6463f48fb85862072479c56b11e30b0447048e9843e164246fc3b907f217e2133c7a501d62baa132c26504ce005246ec47708ce2cda10dcad711c1000e001821a8253000c094480d80062032112c0030449236e0018aee9143000c45048d38006253a01cc0030071232e0018d568aab000c2aa4439800610e2460c00319f10bae00182ea90e7000c439471d80061c7245ac0031a2d22b60018cd09153000c67948a58006342a44fc00319e922760018c289133000c65841038006040a44ac003192922460018ae4911b000c44a48898006309a442c003120921fe0018b0090fb000c4f6429b80060a6a2d9c0030b65219600189028abb000c2ae485d80062dc229ec0030a79213e0018b7e9053000c414430180060c02183c003060d0d9e00183669083000c4dd436980060da2182c00306090d76001835c906f000c454482d8006229240dc00311391ffe00188908fbf000c42e47c5800626121b6c00306d9020600180808f8319cc47042278fc219cc11388cc8f7b030422d840715390d6e533810506b51ee6001849713fe288c45247b78632180c41c825910a11ed620a861c8f63106c1fb47ad816a2e223d1c003060a0c0c201887d17d222123cec545074a2f3a3cdc22304ee07dc0a547998912194a3b3c0030ece0c041828403082a21f46ac87788f2b16b417286648f1f116c060850904e61b6c34689350f02176e53d86448a13176c2f08918828f14240a347878a122db201ccc7100711dfe51080388eb72ad401c475594be00e23a7c9f700711d0e51a80388e7f142458f471d8e3a00e239dcd4b00711c6669680388dfb142467b46f9986a00e2378c50919fd1b8e5f380388da31bf401c46c793be00e235ec9af00711abe4b48038872f0e5c01c469f990200e233ecb630071196e65d80388cb332d401c46198eb600e230acc370071184e522803883f307e401c460d8d5e00e22fdc8f1007114de29b80388b831bc401c436386c600e22dfc82d00710e461c880388b77282401c45b792ca00e2292c525007116d65a5803885370a6c01c45b3928200e22d7c949007116ae4f380388b532a0401c45a397ba00e22cccbe5007115f659d80388abb23ec01c453d915a00e229dcb57007114e64d080388a6b1b1c01c453393aa00e2293c6e30071148e38c80388a432a8c01c451f947e00e228eca1d0071146e529803889f71dfc01c44f993a600e20fdc1fb007107d60fa803889c7146c01c41f183e200e2197c32f0071137e2d5803889bb16cc01c44d78b5e00e2229c5a3007110be26f803883ef07dc01c44018c1a00e21fcc61300710db62848786865b14f401c42778c2a00e211cc5350071088e29c8038843314242db41fd8a1207f20d4c51f0071052e291803881f3147401c40ed8a1216d203ec50911d101a62d4803880bb1424271404589ba00e2021c4d700710106284832c807f14242dd403591e600e2006c5330071002e2848618800703e400680030016180c03487c10cd219cc33887390f621ef402e8043089200fc020836d08d60ddc1c08779157600d453687ad09f2125c10c8277131d010603487c10ce21ef433987b1001a000c00586690e72169402083a10b9901060068003001601a43e086690e7218e433887bd0aee06a43ca403f8016010c224805d00d21f0433987b1001a000c334873908c210ec3bc891d04ee057420387990566260c312803514da24642af80ec806b01a43e086730f62000c005800d006a1d3c01f8041015a02dc3c7819d0259010e01f804300160034001805d008a1ccc11180f90c0601f430e877512c2264c02e80690f8219cc3d880030016003401a874f01f2091c27d826e80fb01f4076405d81f20a840a58798808b088c03487c10ce21ef40068003001619a439c80450086148402e422380d21f0433887bd0ce61ec4545821880bb01f401c80ed00ba01a43e086710f7a03e4021803f18ea1504103879903722772076c0690f8219c43de8673157a1ec202ec0690f8219c43de800d0006002c334873901f2180c3da805d0ada187439f80ec80fb01a43e086710f7a19cc3d8800d0006002c334873901f2180c2af82230f2a01f431d863906da0e7c2c087b500ba0fe411c803901da01d44d587990eda052c30e42398bca17b403487c10ce21ef40068003001619a439c8045008608e21fcc0690f8219cc3d8840312fa0862111c55f00d21f0433887bd0ce61ec40068003001619a439c8043007e15dc2c4858306da1ed42938039132601a43e086730f62000c005800d006a1d3c07c82a109f6246c36c892101d901f603e8043007e00340018222843301a43e086730f620034001800b0cd21ce407c8281008a100c5e1888480fb010c01f82030372052c006855f00d21f0433887bd0ce61ec4001800b0cd21ce4021803f03b21ed402e820b0b8614ec486803900fa287a0a5c0690f8219cc3d880f9007e01040a541a98006002c00680690f82157c33887bd0ce61ec4334873901f20114021803f0082114c2d28573007224343da805d00ea1e64076807d02970a8c3c7819d080209f409640ed808600fc50f81b9040501f63d680f90c060034001800b13561db4076861c80eb091c15089470386315a034c0030016003407c8045008601a41608799048e0a8403e87bd0cda)) (q (ReplayFast.packedGroup 6 0x14bc298861105c607dc39d88c90dc615c45fa432386461f6a1e9c94f04dd039e3ed80e70eea258429283238162241a073c3b90fb60a9418c80e7119a0b1c15c87fb10c202d405886d30db61d2435b8323080605dc1c885450c6615d461d898d1a6a172c46488910b36133c54683290a250c8e46683b90c3a14a401a852d11922e4420d8c3b02ed039e30b83e70fb60a9418c80e70c3a2efc294852f05c614ec39d40e787721f6c152840302ee0e443198bbf129e0b1c4df87fb0a9e02d461d826f01ce23220bbcb8718f103662dd88cf01b20a62092c31b0af9036606c81250aa904ce0cc8666824b036418488170c66049402283d1119a04cc42581f704ee30fc43082490646232455481c30ad213cc3a3896104e602b40bb867d0d7a098c42e88c10dd905de2fb83d302ee33bc29e432384ee07dc30a83bd0b7d04ce1e888cd061204cc46484fb170504ce12382a1038614c42b48a1709e5049606c81250b62212a092c32307b60f64319805b024a3014099889901fa07cc10b88c10405169e0208ba4824b016c602889905ea07cc092824311a2169c48143238c660d841918ce70a9e26fc5c145b18c66205c40d864d102e206c06c83d90b720b2c4c7412b91320bda092c07f0b62333465740d9902e04940958b8701b2212c49282cb12b6206c4c7c2470542016c61d88c9128e01d43698569125223343cf8545154926362968985987623224adcb87024a0f444668bbf09ae10043068c2a924b2e1c49283d1119a18645df43d184460f42492cb87024a036442584290b72206e2af857900ea23222dccb871876232403a8569119a15142e58c091296169c04043d18aea114c2e540d988520362148c213124903661e88b8707c2032c06c877109c209842fc85b905be20dc1488899196516e64d8812305ed0f462fb85e907a20f5c0bb813700aa20dc40d41778bd217dc44c819905be206a095c817024a04ac63f832302ee212c2f285e9077a10a458189850ee105de2f285e902ed0c8e5e0864c82ef0ef42f981770a622324175c42905d505de1de85f302ee100c1758b0311921dc42b485b900ea2efc26b86f882ef0c64150861d0eea2584123895b128e06e464c88c88257205c0928a9f0bca17a41de83b902560d742148322825723341b0812b119215a40bb85b91096261634182e3170516e603a832c82ef23342b48985131a212c08a807500fe05dc0bc86f90cc616e24c6c68305be20dc4f88899011602443334985938e212c15085691a5601d420186f900b6284c4a0c8990269179621483dc8257162c0e68b44824b0c642f785e50c662e1c63f83dd07c6100c09280ad019604ac06c835d138e212c150891b11ee1db4667861c920719b4466467d84ee09842fc45bb858a233a292c2c70ff5146e61d8b86877f18d45be429992820a944588415017a0c64467851b077e212c16387fb0572218405886db11ee1adc49a876d0f6a14a401a852d119215fc4a88bdf189634d43b8883704c62b8c083403583ee09dc33e80350532011c59043bf8b7a0a9405e8319120623444c287b5131a15fc2c285871782232440b852d038627d436989290f0a0c6415c88610c560b44302897b147a078407588bd0a4a0efc2cd87990b7526361528319017a10544c287b50a52240c46882470f5e21dc44b85cb0b360ae416282c710c233f440b87fb0c560b4436986db147a21d43748785126a03cc07782130552194c188821516461cb439586810e4e262622c80ba930b1dd44b0891a9207091c15280bd0632240c48d497f8a5214b429a49038c6223dc4c1876d117a1ed43078529181a0894481852d119215fc69a49038b7a01a429a8c59195a2f0228dc941054a22c418c88cf119a25fc4258247177e240c1658cfd147a1b4c47b88bd12521db414287b503c214bc298851b1191240e12382a5017a0c6448d863111ee260c3b688bd0f6a183c294852f0a62198c30c88c9093a240a4c1c0f5082a1b4c47b892914961db45078289122a1ed4287840092ff23344a088b1119e253c5df82e3054a105405e831905ee05fc58786db11ee1adc3b6811b0f6a03ac2978658929f09244834941919e1f6c4a088cd11620c6416382b90ff621840608249129e212c1508cb70da61b6447b892912421db4652863112ca0b1417b8817113216d42978c0b0c3a2324476805b0a86284c666496585420c641658875050a03ac0f082e5105a226402a81350416080c20185290372293a4a7c2b910c2092416387fb116203044a088cd12ca253c17b82e3177d253e18c8899136a07cc0758105024e080c45e81b9075a09cc3698a4b07da12243818bbe928325044a7884b12fe29244a582f7153202040938545135925fe41b80550f0e00d24bec83700aa083410589f1051a2bac01789a711421dc24b4c83705ed259600188ec929f0b1c3fd894111a222c41508cb70da624a415c88610c0a07840b4c05b02d125262948aa6928322c416387fb01820c6431888db10960a8412389410c1e303444c8895044a0b2c02a8875196e03ac36988f7026a24a43b68403050a31b430e4941916222f4476894091b70b8c46d4941875a193c060894111922e1415c84491a5e21824a0c9410a5a15724a0c0c1063218743ba8961058a2e4c40b49378bda18d431986df18fd24be2bc89d6923b20b4331490d8202) (ReplayFast.packedGroup 6 0x9ac320866911a20b8c308895117be1dc41318705052e21f4054855b0591007600e82cb0136027419085250a3622c41fe8049117a174c20d84788093007404d809d0642149420e87db01ea0b2c28d88b10a820a841238319112e21dc3d7853d0c3a058c36986db1252292c35b8289046a079428783ef07e20ecc1da816d091a1cb439786810d4202e4024811c82c71f6c150824702c514f63ed82a1048e1dd44b0816394e609bc0dc80ad016a2b140af87fb08d2058a20ec2cb0a3622c42d38541083a117228dc541017e19a4468853d0ae21f6c4a58a4901021e54628851a8ae30a841238319161e1b4c47b892914961db430e8571117a15f463f85810ec115c61d680f512b914f605f8247054219a446883190c7614f445e87bd0ff61c1c3ed8983161d149604d809d003a100c29288b111da2b642c7857100b615041a8839d18fe15cc516458f85960c5c2b88c7f0afb02fc33488d10b4a18e46664571859602fc33488d10a7b183c528453386f60ddc1a84525813a100c190809b0a82117443c85d308f3026c04e8541003a0b2c05f866911a2183c379851b0d523024112839d0c7231fa22ec31b00b622b45d281cd03b6010442083b901960f82219c17d11a10c8600e82cb01360c8404e43fd8cd202fa190c0bf06ca15040bec069029e186431d8478813b205c00e809b059602fc32088c90866088c33488d100d2186404e409b890e02fa04cc4db060d007615080bf102e026c00e81b90ce2233405f879f064210cc46481e10a82081200ec0bf102e026c3cf8321086623240f08671119a150433488d1154e1f6c63288bd003a157c2e585d11a6a16942d6839d044a18ec63f401d817e0c6440b8a73048e026c143879f03c20c843468781086623241fe866911a219c44668541154e1f6c63288bd0c1e1b6c49a80eb08ba22c405e85db013200742d68cad0a35007618c8817017e29cc123809b050e1e7c0f083210d1a1e0421988c907fa1b6c49a80eb0ce223342a0866911a22a9c3ed8c65117a117445880bd0bb60264321878f0ff61b4c3748865056e218400e82ab010204e4250817c8a3711cc2d6847998b231fa22ec60f0ba60ee420d844907f634e432284a11812187c6068080886715b403a43fd817e19c44668541017e0ff455388790c1e0d921fec0bf0ce22334075866911a2100c553887915b234e445885d307721aa460483fb073a20b42508c7f08e60202190c0bf0ce2078405f88cd06420d9633488d0864310043a185ed181a16ca04dc09b10c2091c40b86e111ee09b40dc8947119209bc06288cd0a82300c3ed8221816a0adc3fd416398fe0c842c08479173d057e18d8b6b12e20f8a0a7c40100d21982062c671017d026e05f8817048e1b8447b826f015a09b40dd81c10372251c46486e50d6e1df4375889710ee1ebc31282a90556088410a809b0c8a1a1c2248433029e1c2c1b2836f08ae059c0b188b1018a121c2a08ac518fe1ab4201811f008e083204cc0bf0cd2234416e88610c4a19c4466882d0542091c14088170596112400e86e111ee1bac2c7894704de0aac0dc88c9015a053c09c85410ff60654045c15f0116083200ec08310c202fc33888cd0cd2234432082a1048e0a0418c8817050e1e7c0f083fd003a03cc0b38cc3169206e4681401d817e2184312889710ee1ebc0398099003a10cc4a643fd83c202fc32081e7028310043a1822300d21abc022809d8a6a31642cb4099817e2184312889710ee1ebc35080730d7e007436986e905520aac10a809d08ba050200ec58f04de007404c87f087a7010c2fc432594760a6e12d825d0ee10a6619783fc81b3106c27c40bf919e02fc1608832809b013456481fd044502fe46782990b7603641af836b0c6a119c1dd829b05420a9442587db064a232405f85bd185d02fe40b81c308ce18d413587af10ee225c46688db0c9a0b1c4a782b911a2157c3fd886107a6287c39e87470dd2258413980ad017e2e8c09482f7059620dc041829087a7088c4be874e864b0c9459e88cc864b18542de85e5064a217433688d1137e2d9439f864c8537119c31a829b0c990c8e416872901010a6e1af8817053616f41b5859306460eec233831911d60c6c2018a410c3a02b43ba896107a50c8e1dd86350a5214bc0218a3b13920c6c0e68a410ee202942fc8401177d0a6e2338635063223343268b3d058e0ae42af88c910c2070c1248d630da61b6449486e90f0a248450f855d05362344425862b05a218141558a190272083c10a81eb0eee1b3424487590b42194a073c68f09e6100c5e240d98b76205c14c88cf01b2039c4258323119a2efc3ed82a5063218c416387fb016a246c36c88f712421db428d861d0a5214bc29888c90e3213ec63f451b8fb6100c43c840f077205dc28d8c0b1036261228dc32d0a7614ca191c84b048e1f6c15283c506320c8c16387fb016a246c36988f712521ba43a4876d0c3a100c43c840f0a8a0ee40bb83d110360ae461d85cb10c223242cd85a5099e144c46889fb06560b44315897b0df60aac077813f0d490c8e29483230c66243c63f43238646232429683d1170e2a7c63f43238a5216f45848b3d0b962e1c4c6845281cf1f6c15288170632039c43c82c70ff602d419186db11ee1adc3b6861d0a52149446680350a5a23245c889370a362cf2292c529177e))))) (q (q (q (ReplayFast.packedGroup 6 0x72436d8737045e00743698a4b0632045c2a0826b133e15fc2c088a702c6223c20a8b1d0cd2234c455422f871a0e2420b866f0ce622ac45389db08920b1c25781850fe507260e4801d0ce6229c15c82c710b202c43f941c9822e150413581c903a7058c18d8783084a11ac5d380408393150444780bd11ce229c334891b115606ce439884282c70c6c3c18425145e01041dc85d313322de2086c38b071e144a085c33906660f82062c249149d02fe18d84290f89028e007800701c5024602a8968803b02fc1b28091018a0072046c89903e629644da401d811a007442582a102c5024600e808d0fb60a940b1408d817e121c085801d011a0724048822b11b615145538535183a07f2048c10d10c202340dc801d03a220cc1fa88f70eda1b6449083190392074c3b880911192042c05187fb0a8a08bc0d9897f183a172c2e8861d010216941ce840310f2042463f860f1a7108be69a8ce90cb50236046807700f222a2046c10b003a023404888c9021a218405187fb057a20cc0d881b3803a15dc2c48c7f0c7620b40a784cf0a5a17fc2af80bf0c4a1f6c05886d90d1a23dc49087810eda13ac322899b0c3a0c2422488b1080621e4547816d981a0892046c01d021634d441682bd1066023430788bd0c22212c05187fb05ee05fc0d887db10f2351a0b1c2bd106502362a2810b021a007460e85cb0ba216940468141073a31fa048c10b021a00740ea85830a822bf46708c1d0b9631041ba85a518fe0504046c08d012208bc0d98206828318ec191410d856a0072066c3f9065e2ec2051c2c30039026e11f81fc809b010c3ea401d803a028c04d80bf0c8219a40a088d0803b0c9443080a3009a02b40b187db003a20cc0b688b1082a026c05f83b5109619a412788d10346088c06685350abe0a6c370810c876b028c0fb43b384ee30fa192c01d056620ca086c0bf0136028c11181630fb607840fb884b0c060a8c1428669059610ca051c04d015a058c3ed801d106605b44588415013602fc40b87af04fa0acc15f88610ff6189422d8325021a0a6c48c87810e96177438a8741079e028c464852d09da0c3c0de82fd0a8a250a051c0bf02da22c400e8833057e1fec22d81630fb6105402680ad064a04343c08715079e0c2415988610c4a30c445e8641090209f404d85411aa2140c5628507004617b42c080e518fe028c24e8364864b0074419804d04fa026c40b80bf0abe15b446485410a0231042f686690b96249c46885ad10fd0a6e3be891102fb116c2ed410d817e0afc3fd845b0219013600e8833013602fc19082bf0ff605f413f85eb0be20a6c12c866911a23034026887e82fb02fc00e883305662184312816d1162116c40b81630fb6105404d81b903b223242b6810d18621e043a08ba1143e0c24111853b0f3a19a4468882d0b5d05b600e883302da0afc3fd416d82da02fc40b856d1192157c04d801d10661504503832482db0074419809b02da05f40e784db0a7e27220bec17d0215068e0e581f1044608120bec8c902da068c40b80bf003a20cc1e2809b02c61f6c43b87af02fa072c15988610c4a0ecc2ff852d099e0ed40f081ef10960a8c127861d0ed61db4494867f13561df41448a1f0c8a03bc07a81c508a20eda1dac09b0a8a08121d9c42f03e21d0a190c25b039609fa0bec09b003a20cc0b6825b001e02fc0a681630c82100c43c83b90c1e05f419083dd0766120c1ce8381144e026a1d9c60f0de634e417182e7021d0c8630783b9001e0f6c18a8a5b181a17e41128d7500ee127469c893b021d05f612d83e1062a2c5c13f416d829a007441981630fb602fc3208d0f0cd223440b6840310f2103c6b283b90c1e25dc1f0831b063a155414d8ad31582017429d416d817e0074419866911a20c940b6876d0efa26ac4648d0f113a04340be84490a5a133c5da83e282db232405f866911a2026c0b187db0642212c30182a30c3a14a4296816c864300744198d0f013602fc32082590c220b8c190829516ca22743658201128a041c2ab8093191a1742192c09b003a20cc0ec8541064217d419243219a1e09fa0b1c0bf02c6121a14ec1f10ea9058e00e883302c6035c064877100b6341a0b1c817017e0a74464856d02c50a7600e883303b209fc14d804f041a02fc2a084868443150c52a4163803a20cc110810d089202fc15f87fb08b622c444e816307bd06660cc8cee84431e043a0810b017e19c4466817d143e07960dc81b18a8a300a0bec0bf0ce22334111816d82fa196c4164163817e0afc3fd845b085222c2086c0bf0c8a1894159886082170d9405f401d817e00741b24049865a016c2fd401d803a212c02480c5817e236c2434049803a212c40b80490136100c43c8ad91162031434687810db2248430b80bf021a23242e984490cd22344085855f0ae616043228c7f0c4a1bcc16e88608217100c56c88b110f20ee418d83e10ba6151430b87d50a0e30ec5c785f503621e8c050810b1a720a742508c7f01020164299410d817e15b40e18a1f013903163ed82a5018a233408688c90386358c13a822110c104362a283b90c2e0c6c2e983e1015a09bc4998275048a21840dc863f0a0e160463f843b07f6043444f4049817e121c3ed82a5003a212c05f8817009223242b681c30d1e02e6296809d83ee2acc41b874e8093150400e884b017e) (q (ReplayFast.packedGroup 6 0x133c08643898a66134c09785b111360e3c1c5857d099e144c3a88723045e22ac2dc87d301b606741c445b9871a0e2c20783f101d603d42dc457d87e6228c29984d3044615f43e9840f0b761dac30e82a3013a210a2ddc40f025e0e341c58a4b07e208bc07580f5115616e65a088428afb0e840ce857d08f116c609788a70a4a14cc0e9831b0a7e28bc2d781f9076a262c36f45af8876110c1ee44d386ae0d541a9807100de01b42fe860109a622aa2d3c1d9158916862b985a515b9163e097822e8a6704bc11788ab0a66074c2b883a1090211840fc85a517ad15f623086a88ae30e7c1da84808ab7199429ec3a7105914ee33488aa8a6704bc45385258ce2228a1f9c12f07e5146e11c80431415146630783b716a901ee0bb81c100f513b61d085d089a70edc3d544cb885e07c40b1412f825e0b0441544c98102131e26f85ce898b10ac0ce8478806b088c01a44c38c122842260c2d10c41059614f8164835709ac0d544bf853e348a25ec29f18cd12ee2b48d2a89730d7c68844b786322ca20bbc1d302ed00e611c8038896b0a7c6b744b3853e349214cc423053112c614f8c6489530a7c67e41c183a60702252c0791131128e2a08856893710a45814499864a2992216c4a90859068625481a0890712a4241447f895211fa1d4c4a90751125e25484a4892b12a4251401d89920072249c4c300391246263801c890f131400e44818982007223cc4cb0039066e0cd801c833f067c00e418d831a00720c7c18f003911d6248801c88cb119400e446388c60072230c461003911c625d801c833b067400e446f896a007220cc41900391086210801c883f107c00e442b88560072236c4bd003911ae25c801c88bb12fc00e43a7874e0072228c4b700390e8e1d1801c87430e8400e443989660072219c4b10039109e24c801c884b126c00e441d892a00721fec49300390ede24b801c873f0e7c00e43b588d600721cdc47100390dd61cd801c86cb11bc00e41938326007219cc47500390cc6213801c864b11b400e4197832e00720e9c425003906ce2c58538825f00ec09781b3003a074c0d9801d065a239c451866d115618dc2da84fb182a10e423181f980260044004833083a70e341c58319080610ac20f84250fa6224c44782a507d61c944b082b9165a2162097c12f003a00ec0d9c6751146157433788aa825f04bc1c681f90fa60a94192884303a6091c20f84251126223c5b382d103650c9601d809d06e9074e09781f90fa6074c01d832d10860c9433688a3074234742654325848e0a9401d832d0ffe065c0fa87f3016a05fc5dc8a9283f300ec196842b03f1074e097803b065a100c0e981f980b617ec0ce8843130204dc15c82a101d602b46b4885883a7100c3e98415081e223c449846d07f20cbc1dc896d12d6216c06680a103f20cc20e0c5ef0c6618d40bb416387f20cbc0a5412f915604bc318888f02c6105420387d30f72224a0b1c89b025e223c455863100760e3418c855d0b6a228c29881630fa60a943da876b14962b341c8869e82c71ffc097888f115618c41c6838b0856016c3dc8439026e224c22480ad173500ee01d88a3076a058a01dc03b0cea00720aac673114d00ee0aa84cf113609ac01d88a30a7e070444781d3039310a422e41c182aa133c44d8325115600ec45183b50bbe07241c68319161e105436988d314962b3201dc52f076a055426985df071e0e2c18c83b70fa60d943b587750e92258428c83fd067221b403887a104da02bc0e0803a87fb0edc3e983650eea25841da8155099e226c2ef891b161e02b405a888f15121fca1f9c671114d0ede1db8843033a14bc17b83fd01d60ed419288ab02aa17741c6838b06320b2c17287a50dc21b9449488f70e461dac1f9861d1126100c48d80ad02050ff61da8325115605542ef82f7105a2bac056826f10e225921dbc19d064a251445543b5864a22ac15282a10fa6210c46d88a30cea272c00e432586ea0c940b1c155099e058c44d4325845e0a8442182a50fa60554267889b099a0c941bac66d11450c964f28541114215fc0e688c109fd05561ba88a306320c9444d852d021a1d343c4838d071e055415282a10fa6210c46d88ab045e19bc15c801d10b2067431582f70596194a0aac155045e0ed4192889b0a5a0c64086875312c2358c0d9c2b910b10556192889b0a5a0c6408687490ed61874201837511461d2c4d5875312c222ac0aa88a70ce600740d9880f0ada070c27641b385861fcc0d9891b015a02d43e9819d0713066441682f682ab0c64192889b0a5a04343a4876b06ea228c30e88ab0712223c3a989610c6e055400e8d6108161f4c449860f181a22644a28843048e251c1dac2c5101d0e262088407003a234c449437586320c9444d852d021a1d2c4d58c0b0673203c33882c5114d0c9619288a3063214bc08687490ed60d943e9854306710d962978319054a35843da86710cda0074447812f114d0ce618c8325114614bc08687490ed61d4c4b0833910860a8412386750c3a0074201819d04de02b4567433992a227ac19880fd04c6280c33688aa864b15040b182a505421f4c42188db12a222ac4f58331114208be33488a682c715040b187d3045e0074339866f114e22ac1b6857f06470bdc2e585ad113108be0b181c98fa61504215805b16ee267c27e8c0282c7) (ReplayFast.packedGroup 6 0x15041608c7511ca16cc2af817c891b1be435986e103b200843f282b310d6093c15f8805016e15041608c7511ca07842d98d5108b618942af804712321754151812117920a121e4c0210fca0f1442a84e50582239453582a3091a1c7c359876d057e19cc30e880515ae14b41e486090f02231c38a8bf8891b215401087e5054629ac16088e50ce2238c252852d091a1ed2252c91109ca00843f283c5057e20145fc88c70ce61822246c2c111ca1234252855f0ace238c279c67309d9129633888e30a2a166c29985ce891b151456b43c988b613941e28855054629ac30e8ad70a5a182427688c70abe123431186448043008445d86a300b60f2420184110df2151439183a1094a00cc48944a5982e17421e4c3c90e2e248438e86f90c86129402d86a311b21c8c18484f30e4f157c27644f383ca13ca1e4c05b07920c2438e86430df21c8e2a2872187420d4238ec42b0c870b0444044a580b614a435188d90a5a190c4a481f119a62fc409b84a50101190e0fa820a87930f2415f88048793008445d83c9015a1c741e743c9804222ec32188c7075a0f2438ec45b0d8d168e11181f70b451c3e12d827e8043016c06d82c111ca10a401046a38582239435181d903611c2e56b88e48df3238c33886c785822392351c67111c5190e16088e500b6108c010c643026d007e010801f04e9031e06980c70e71196e26c82908a6f0c9432641fb88021c7404085f103f60a521c9c53701fa1b1a129c65b04a60e4a2dfc66d116d15f620f857c84a7094c35188bb0b7e1b2e0ec82f705ca0b9c45445bf84a60b0445c86a3117616fc2a08673031e02043ca8451142916fe0478d508b6714042e5823f156114d62da85b28a4f14d40348c590b9e165c1d3882d0c31094e32d864104a616fc15e82230cd222ec034853518b2165c2a885530a4e16ca213c18f084e00722bec3a1076e16a43ca810f0039094e38587d70d9615f4151884704b225145b282530582020445c8673033d15f62df857d0df20e822bec6cb0b7e151438587d7116614b42ff85d10b9e2f642af859b0a2a358430e8403081e22bc1db860f0afa16a40a086a88a2b14b426785ff0ed61db43a489ab0a2a287c0dc89428e171be42df86ff88560e840ce8479003a10ec5e646f98ce6196a379c08309851bb6243837700391b3e1cd864c8d9b19a445c46cb91761a8e334865a8b7f22dc16086a2898322dc33688ba886b093c31584c105561b3c21a8731091504fe09e813f0b7d1afe1db83f68d7b065c1db84908afb100c66a857c8d4b107c24046a38ce222e2350c18f033e020234fc47509011a760848b3c8d13161466246878a8a172a33ec3a1069d19ee1d3801c8cb70b0445c46438ce6067222ec3a708ba25a231fc6251271156e2e2855a89db151427646218c1e0edc331435b80b2081a082c40f115d015e082819d026a0d6c02b883714b918561d084c88c130e84111841f065e13241f98479069e2b445fd44c9833e063c26445fb958a29ba2f2c3bb08c223aa2efc31b0ba628bc2edc3b508c2310a269c3b907f20cbc3d8822309a5152612c82770bf1123605b80f50eba245436b848d05f61bfc39744ab876a11843b241878632092413786d312522d0c255870909661b541668087030d0a4627f8501061206e42a483ce807700ec1484165807605922dfc03b1215130e01d84c288bf00ec22f459d807616722ddc03b17fd037601d80dc85ab00ec16a42cf80760b3a0c3c03b030d16e601d869c8b6300ec5a7458f807619ea11bc03b046d14ee01d87268a4b00ec344451180761a82222c03b14d101ce01d8072888700ec53e438f80761a8a1c6c0bd138a1ed2097c19d090d0426084812f0bda0c5e18b8c3c821304bc08486370c6a18cc2f680110026230427f85410cda2cda1c5c66d10390e261518a6c821318dc31a86330bda13941c480110026002418081090a090e262f6858b062e14121abc7f7161e1f1a1aac47707c50d4e0a680e2845f19bc19241558cda1f82097c6370c6a18cc2728108821b19b431b41098cda2c4a038c3a3069101be221844480db292c4948603082a0eb407a867f07de1444144403b825e229c3398389007620ac1ab806d00e20d4c1aa806f0bfe0e2c1c68155111e0424449840707d61c84387810d0f6604bc11788ab114e07642a18c01105a19c445183a105ee2854087c18f0101042609788a7071e107c09788a70b520424416853a8213107c2d4812f114e07e42c788ab0c1e198c332810f0bde0fec08480810b5a14920fcc19d05ed043e2d8841f0b1e22ac33185ef0c7218ec1fd81f9021e0dd40c7801c8b63107c1c4803b1056096430b85a9110a20dc5e845a98746067c00e457d876e1202299c67307410fce197841f068d0e26097822f1156229c339867111460e84291431583b2332a0aac315025e055219bc31d0bd20ef41dd83050aaa114c37c410d8a5a043218ac12f114e0c54415803b07e6228c1d085230a750c562d8889b071214a41f9852d11460e8418a84530b9d0c561d085cf062a0e840e9853309be0cdc1a885550876110c68388a4866f074c2998059066e02042d7817103f20ed423c43158742074c2998b53068e0c542e784df08a6020420e81f889a70e840e98475065e16a42aa8346871314cc09788a707120e3e1db853a8713074c1c48892821b))) (q (q (ReplayFast.packedGroup 6 0xc3e4415b83a6056a145c5430419090e3c3883684530e9457841a18bee17a41de83b91aaa0a5a087c201021e0bda0a4c2c705ee05bc6aa81a1029211d42234201833e0bda0f7c47105ed06b642d8b8b07bd066e14982f71aaa05bc002800f03be227a0ccc2f7032e0b220adc545074213b42e783471aba153c2aa4159881215b46184157940605e43814133955e20da098c22b0ba104ae20280c113d104a62a288a9010204a44d340ed8a8a03b2094c3a51201049e19486268247066c02a8095026e1f140ac8478820319a441d40fd86e210c429d8bc681db016c215867c818f1e7401988a8812301540cd8134811b19d42154049808207da001c0030f06049c04840038006031c170808d02521ecc07e813301da0124017833a8093031c0b48129033202343d980fd01da230409980490082031c170834907520d7c2ac87a081db04cc09480490082031c1058101078a023400381ad035e07342a281230262066416f8b65048603b41b0832707520d22091c0c70416151409981290f66048c0954133811a04a40ce81370f6603f408083c50266072c56d819d026e0bdc41b815b0e9904ce0468129033a1ecc07e80490082230424983488253031c0b48129085604ae17b82e30f41031e0f988990e3a02343c4827d02560a3c14582d705c620dc01781f3113204d410081ef02020f1409989a702ae031c33487ae82af023413e8adb014e0b2408488a10bf21e8427a84d90c9a0e6c2318010826707cc44c808d058a08a433381330ce6117456b413391ca19bc336845d11c104ae0f9812a820304cc4d6889913e20a34080877904c603f409a8a0305ee22ec33688b70cde10840ab4101826626b4080808c851b27c44d6808d061a0406017878902020a32170c2e112190c361868331135a22644de8b4d06fe0cee1b3866f0ab21ce2186c9ad11321ecc5f9828d8102082c1468a48826701240468201000615143dc8133169a0c343e9833b0f411f5633688d48fa70124001804108520d240ce8493874625a219dc2e30c220a4c341810106ce1562186cb4d0852151404688c10676124c3d082e3061913061248a788927067460284788267012404680030a8a150c3dc88b70cea06743d8842b0982040442e833b005a0c9c099835f06f62d1c25384928983012404680030a8a1ee4020819d0f6210ac07e83490ef20e8c0d78b4709811ee60208033005e1ee445b86750fa3067436347b98852126c3dc819906920ddc1d445598c220b8c46d855905ee12540ce47c592c611e23dcc19d066204da3d9c9b512811e264da889902591c7614682f682af20dc04689b511321e0c096802f08ba199c11481570e391e0e04681ff00aa20dc149408d811a1e243c187b08e3b01ac1c1871c8f63016c21581348f070124046878305ee20dc3c387a08f131e240f98101051a292404047af858e25523c1c783168e0b8c52441319132066448281308f071e0c101808d05160bda3d5c03110b91e8e10d870b8cda1c2a3d0c6750cde238a3c4c2030f0702340484777854221d22e0c05300b6038a022c0450a9e237c2e0415f8a86057a0c6c19b031a02023b8c74b16d11d861de83048eb307340ed80148ea72e444eb4751874602023a7c19b074600723a6c3a308f11c4e18c82910a521c4a0d4c1e10a52166c28683f903510d8e0b1836303c203ac1ec451d8a5201f420f851c8e97032c65047438a52072403e473b87421242398c1d30e530e8423c471d86be0e7c248817b094d1c5e33487e28e2b132424846f986620c944a946c788562b3a351c19d01b60d72110c1db0441190e02185008767172c02d809b93e2026a1aec05b085204da068c0d101c20d7216ac1f707650a0e1418235016a246c36d86b70dae047425e808705a9175612e8c908353010c0d443d986322a4215dc0b5054a19cc47283d911b20aec152831908061b6c47b86b70eda187433a852d11c6027420d8855096a231a15dc0b104ea21ac0e182bb10410f6633988e502120a9405a8319080617543268c9307b2136464c84ff037214a449e82748bab19cc472857f14e9159e0e985db08f1129605e89c28347008441e417d8a862722010c2bf05822394159880510d619cc312867111c60af40d18020828f185c41b8ae311090086320817d04b200843f28545013a0e8427685cf0abe153c0a3803f00fe07cc44f829518ea09f42f486170b2e231c3e88c311175068e0be80210fca100c20a840f11760e844638427094a09f444f417d8d8e0af44108ad702fa157c2b688d903b231d42a085b282fb00840be88bb03462b5c25288550fca0a8c53586730baa1874294856708c2074c311c3a10d51159e44e85668bab05f445d82b310d6068c339889d0c4a1db43be86450892159e0e983de894b1f942018417094a0e84299c4611799068e56b817d1176068c28ac67303a5068e0be88bb01a2038439c81a314d6215401087e50546145413c80ad056621ac312824f057a208445a88d90a5a14cc30e88c70ed61dd407a89290d2634dc14345338ada14b4267861d0eda26ac3be84eb0c8a0c245d4451581a2038439c827d00421f942018417081e231c33888e30a8a0e84102842703da22a2252c403081e0f7c246c3b9118d0f261b2880482fb00843f2841510aa0f2401087e511b20afc40280b703b21234488877d0df2) (ReplayFast.packedGroup 6 0xcec18644978a5a14c42ae881c88bb20742a28c030f92105c207823d102908be334881f045e14a41aa845d103214c440e866f090b0c9430a873088bb0c6c2d5830d0cde0cea1aac52f0a5a2074233881882f30fe40bc422f8cd2207c1178669103e11743ba896106a9117601288090542180c336861d0cde207420181c10e620e8429b819d09022c543ab87c886ab19a440f802510120a8448d80ad06aa19bc336845c847b106c1d083b70a3215c411e848087170ee420c83de86ff1044062433b83a61792193c3a100390a2e02d828a8073074c01c43238a5a2f4c4e042e19616202a006c0430a0614140068594851b1a741c5423d88c22042062c0c5047a201c06087e7017a1f24056866910420a343b58929004a2024150870704cf0b2c133882c851b0094404823d100e0a843348821018a03043f380bd0f92190430186730c3a19c4294881d0e0e20b41b683a70b6e149a11ec0c50ce62d4405b87c9018a02b43e840c58ce608f406242558a86016c3d88485041108f657c80251012180c2be8815075a08f40bf86a1033a1e543e4848905462e3211ec57d102a0eb411e80251012095415082f705ba2ce460f880a84ab15f440a80251012180c14687c905c21874536876b0892292c12a873a85c314a41d084ed0a46173c2a7852d1032160440883fd0e7605743658806851b0bdc41683a70856048a11ec6710479092e1b68322847b19cc393881c818b19c440e4025851a031411e8025100e0964501866f1041009611e8025102a0314125833b0ce6207c337882114060b1c1228c070fcd08f60128815018a0dfc24b81b901d608f416bc80705820c9a11ec37f04960cec05e82750da61b6c52586b7166a12b408d402585ae0dfc24b86170e0a353c399802f004a0b843e4823d072118a608483d285c3108c538423d8bfe0b5c30b870506fe125c6a78733018a06e41258ce303b6201c40c833b0a5a18741c6876d0bc20924488841310160adc3f340c5818a0b8c410883707460b7c350823d083e16a423c843b0cda2f3440e40c5847a107c30b80c510420edc31086650b5217c432b82e10c510316126837f092e08f430b8d4f0e0a1ccc01288c1083e06e416082b9100e202c062866d0a521c8440e423d80061f241bf84970372092c40a8601075a1ebc3b682d70f8a09ac19d80bd149a18743e987f10da61b6c40582c9126a34bc3488449047a19b44fd881d09ce1a7440c423d8f8a09ac3d7876d05ae0dfc3e987f105922054300824b06761874294871f075a125c41086470c221c0c6a78489084a0fb41f580eb0652280c1498263047a1ccc04083a312011f163d782d70e3e092c40a880704b20b0440f86690ce2208440e8a0301d62cd42448795021d0b5e1bf82d68f5f205400187c906fe125c0dc891111ee092c3d7833b14991ebe125880716720b045fc881e818b0dfc19d80c486ff092c201841508220dfa24bc49705af0b2c17182d7106e208440582f50f5e18ac2fe824b06760924126866d0cde0b1c40e87e7074e030413786d311ee1e143b6861d0a5217442e7864b0b361e64248449784961f1440387f10fce030424b47f18fa60b1c40f87db8ce6066224bc7c5100e0c6419d87d31016092413788f70eda187436d89350da6292c3f382c9092e208431b87da892f187429484968fb714a412587030fb619d42028997103a2054184814f093a14b458a850710311f6e38184890a52092c31083fd102a0ec44d18b3508920c240758a030bea140c4eb88190a622c523e9c2b9103e19a43388673104220743088c5b021d1f1616087c5103d1ece12c86730f71092e12588070582207c3d987c584b219a433988210f732d9408747b384961ebe40382e30f1320843bcc6690e3b0b0440f424b84961de438e4783858e1f9a3bcc821026619b4121881c826707dc19681328e3b092c410826b10261c7440f8003058e0bdc0d0866f064a074c08781ad1369119e34e853f063611dc2338a2f10211d5e23a840f10291c761258af882f30ee420d81788d73065c1b28730892f081433781f3021d092e409824b103a125c35c86310cf91ae640e8671103e1c0c4df86750a6e0ff4186854f0b2519f6338881e892f204c12584968b33184417182e9021d125e40e82e3067619d433883b5103e18c438189e1188a14dc310842510320de415c85311016092424985f7077a125c23c819d0341125e19881111405124e18c83e307ba02b4201891e8497204c125881f092615644088673092e0ed41cf86550bde189c1be85988cab1e5435084908c4f19542e6459983a60f7224bc611181a092c24b881e8ab318e45fb44978ce61a841da87308927204c30882e30c76198c1fe8327049716f4171864f067618c43818599137e169412588190a5a124c27a8b9d093a127c2af88150816125c34744f5962a204423b864c892718c424985368997078457081f685f310645d3424d8cd2207a125c8210afe31145ce8810803f09b45f187570496093400f82f8892f06e444f449387fa2c52238c5ef07720ef42f48259111209fc06d86b911190d562f786330c6a15541aa881088bb0c940e985370d5a2c52218c32d09950ea626d817c86ff101c3e4805710290cee152828c82f30cbc27c817912bd0c9e339881e82f305e424b430d8af233ea170c23f05290a3e2338a30851b)) (q (ReplayFast.packedGroup 6 0x1f84139833911ea043432681fb0fba162c2bc8c9f040227321cbc133072d08061fe870283f705243f084e504e604343268339058a23d40fd82010b26153c4df89cc840309cc08682c70f8e278424541fb86720b1401281490fc223d415c87cf098219b43f2870305c6109410081fa891702b45f781d307c904360a4810d0fc10ce613981490fc20ce4086864c867309cc0a487e1058e0ae432487c70f9e09240aa87e509161f7419c877512c20fd413781b9015a057c5f7448b858a00942b184bb0b6a100c1aa433984e605543f28649063205243f0858b0af2327c1fe83390c3a100c24382f50c421a7c58387d686730ff429785b508021a84256814082ab05240aa42738c960ce43e3839b157e1cbc1628025064a2fbc3eb844902921f8415c87cf0492122c26487d907621c6c4b082730372070c3ee84d90a861402264c8f502921f844e683b70e05122e124826f0db624d41d887d906fe27321e1c3a1044613220a4c3c30fca1d5c16087cb058a009434e87dd03860ae43e783190292358c36986d90f0a248431583a10a8a13b42e7855f0b36287c264809d0922122c3e6414987861d5c34e82c10f9623d40a4877985ee090e121813282930ae43ab82c1058a063c0cf82f50ef22a642f885f704c6193454f814919b11de60cf82f50d42051c0f9819a8eaf1cbc3a8c57509d90f0e2a287510e5e15d41e1475193ae16142ba8c9f07fa19542c28575193e0ff42ad474783b232aa399c351083e0102397c4630736327a393c1dd04722952390c1d311d5160e2c1802483c70b340f1879e8e3b107c1db85a88bcb07841ad459f8bfe29fa2a6c3a10bc908462cf82110a9907562a181d518050f4e200863107a51c1e052826889ab03d4204811c891712241688652888b0eb407a8709081228121f4c3a109890d663c2844506b208dc26a86530e5e27ec1f4848a8d3f0eec475467d8026002400883028afb18ec1fe857c8cb703d405e840919bd10be2178306896b12d405a8c628caf0924603461583aa00922f4c9f103f915862688560872f0e5c37145e5831a0072199c24f05a2286210ec403082e103c4188415105e0874199883d064a0ee4336883900f70e8434f807a86670c945d3860f076e257c1998480843b1054417840f1062105c080883d06fe18e431d8b11076a08722e0c36106d624bc163847e8b6f15d454b458d88ee2a7a15ac2b5004915f62d4891c8ae315c433a8801180e22da2b8c67511850fce1d0822307e5158e1628c690049145628a86711005157615282a10f8e000c3f545158ffa1454293c7eb0a4e05d43ba89610a670b0416287e91ac60092293c2a10a45145628a852385821fa228ac0030f8e0a9427ac1750eea25846b18497858a0092249c0b1146d11ce05a8b9288cf0ad4162886888bb0ae4412430d8832257a170c5630ade14ea16bc1090c990a360e683a8849b19bc3f2412f91ea30e43e540c589121242026c65f0cc20b9c24a4025818a0934012880905ae201c150804d102604bc2038815051a117448d428d8da624a40268813025e104420a87c9033a0314012880905ae201c15082b905c21ec2097c0c5004a202416b8807054201344098603025e1394146881d061a119c36988f714961db430e852d0cde182427683a1102a2c54264846308f2124421584890eba1f22233c2d7100e009440482a1009a11cc409430d85ae201c01288090542013440986030a52124c30e428d8cda0312097c02510120b5c40382a1009a204c2498819018a009440482d7100e0a8402688130c061874294828d0cde19b416384490736118c2c687e71022030432d40c5804a202416b88070542091c02688130c0620840978815080e0eb4062881f0c8e119c3f380c1196e301c54d88f708921db430e849710321a7440e89d70a5e0c3420085b502820ff435084ad87461242233c04d102604bc40a8407018a0b1c40f412f90420134409812f103e191c23344938eea2584239ccb70f05119e097881f0c1e009440482d7100e0a8402688130c060dfc208845d123619d447b881d0eda1574606861d044a14b42c68d3488bb0b5c403804d102602b406080bd0fce2f843e4437f883e0edc31085a9105904be16b8807009a204c0ae80c506fe100c20a83b7025e1f2216bc04d10260b0440f80c506fe100c20a84070f9220543bc8821076e08f62d4882d03f108be33a858c82f310ac0ce8136809b08bc40e823d074205e402688070a66207439886a10f1220741d08bd8847b013416b4179809a201c28a871c819b0ee40668ba302f108be0268807058219f20adc31d01c20f82026c025101209ac150822f1042013440c815b058e18c411e881d0cea14c40e983250a6e157c6af83550b6a0b94267862100821174239859302ee15541ba83bd07ca17041a4445d8bd22a3c1ef8309015a13ac491891a86ab1a842438479084a1d4211ec22f1042056c31885bd047a2e7427a85a50d0d08f61178821009a20640ad855d099e0d542de802510120a8412386030abe2c5432583bb09260c242758747135625843b6826d0c3a06e422e415b845e2084026881f0ce619c440e815b0446149a0adc81f0ce619c440e822f104208f4026804102b5013618d8467103e19cc33881d30676207429f8a2f047a0e8440883730b02010402644678c62119c40e86750a6e) (ReplayFast.packedGroup 6 0x1cb43958681131214ea11ec8670076049c47182d1116e022c400819d05fe08f441c42ff824e0ce20c9c12708a222dc01d8867049e049c471862b05a2064c3f0819d0116200411ec0c104631ddc10cc0eb0f61064e1d684070c060a8c222806d0e1a1dac285861c824f219c01d824f050222dc0458801024e17c40c9821911c2189411e883904ba096c66e801505fe1884461823109610bfe41682e503fa2b2211ec08b10020a843de823c8433064c09385f10bd6219c01d824f0c0622dc0458801058220e406082a1196e1b4c36d88f71252292c49a876d06fe230c20383b1141e187422487e10a5a1d4c215857c8327049c2f885eb0bea00ec30188b710ce022c4008455082219cc47082c11072030415086dd0cae1874461852900fa14b414885c117221274656866304820862093c127032620e417ec2c10f81064e45b81270822022c40084550c9e219c01d860311061eec06082a1196e34bc32b86dd12e61b6c33983ab075e230c30e87350d8624d4470860f0a5201f429689970c8e0b1418485f9004a136c0c987e100b6108c1a6835107320bf40bf8137066a2e5418142fd82a60544257806300c204ec17f848e832703041508cb70db624d44cb86030822115436e861d0a5a1b0c4b986b30dc2093c0c28a8502a6006c02f80630626130c55582ce824f193c01d88b710ce022c40081270c8e064c3f0841505460b0441c8181047b0dfc4614181875a02dc1278281097e06ac36a818303020b34317838e832722dc32781270c8e00ec301808b100206741608839054232dc36988f71252292c3b6837f0f62230c0758407075a0f6469983ee824f219c01d824f050222dc045880111c21894093807d0326230c11887e1033a016c3d8842b066a08f4212811484630a8c5fc806d0e21064e1db841f06fe17b4645831706ea0e04240412791c2219c01d824f116e022c4008127107204cc150815d0f7a1f84461819d0842064a093c8b701162004470845b10ce189401d824f057a009409382fd0462230c258829b816e0e22118c8b70116200422d88670076180c31081f9021e0bdc64587e1046205fc1b78415016e0a8c3da876b0eea1db449486930d8a244414d8b4302a60c442b2805f0b610bf615e8025116e20b417e871d11850bf6045880108b6180c1d682fd11aa23cc26786a685fb076413f8203015a015453682a30fc1049e15e8025116e022c40088670c4a00ec12786030f76078409388d503b209fc05682fc896307e43f042fd8116200422d8543180220b417e88c3080e0eb41d88919126a157c28084cd0bc50bf61db8665047e043a093c45b099e15b4322877b0f021d2433f8741143e06f40e282fc8077022c4008867116e214400187e10076049c1bd8133107212c416088e10ce612b2258c08b1002219c00187e10266114619c883882670c64228412780061f8420a8867011620042fa85eb04b21edc41c80b108a21b4c294807d149607dc09983910526052c09388c28077214401d85f504c2098c1108014807722dc428808b1002000c3f080b7082a219c01d8455096223841608839054a09243378d2f0ae2238c1d5861705c62d940ab814907a512c642886730077219c045880100061f8405b841511061eec25688e3043618ac16282c1004a20e4152824901621b4c36d86e90d6e24d418884b1059620dc15482ab01060854107813b007626242d844b180061f84045880110ce12b410d82c1107202c436d86b711c617f42288529021e0bdc4d6817f008e2a12256c2e30f71114615280b111f21ed21bdc07d02661b8a09cc37b1185035620c899c8117114456b80d50fc205343dd808b116e105415f883906320a9405e82b711f6219c10f82c704922cb447086d311ee19cc0ae89290eda132430e88510a52061c46186bd03320b2c416828503c22faa045c08b056e219a045c2c711c212b406a87e1054e189447d821f057e20e418c82a5049219cc1b2848b1186103c264885101ea13dc165882d09621ddc3708929015a23dc375876b07ea0aac30e81b9027214a404544f7858e0a9c47088fb043e0afc3ed44c985c60662256c2c711c219cc0cb448b8832064e1db848681ab0354339845081ab07e40c980d51072000c4288247054202b4163826f11c21b4c494896515a9064e0c98451858e23820c9c67303261b1a161c2c30049085e12c8b64836f13840f68217036d07262a181c886f70fe414c832f00b60cb421889d91081087610e87ca86730b0410d4335826a028409b4273857a0092126c3a115cd02fe2f98a01017d0806129882e83f7036c54388cb07c1077e1da8c8a82db0c9434e85d3118501ee19283b900f504ae3508c0d0f2a1144313408f821a32a416387c705721f3c0ef87dd011e1f5c08682c1058a1f2c01282490182070c0958aad0fb21b64490809d143e157c3378d350fca18dc0b641df811e1f5c2bf8109058e1a74086853f03be0c7c1bd885d08fe10f42fc84f70ba20cf410641df8a7e0b043e5857f05721f3c12482c70f8e043427f85070bea06e409587d91a6a051a047c08f021a0c6c2a18ca90d3a28bc663408f821a09340868ca905c61a0c16282c10c6215646068545128a331c43f8c010342024c04781df005e00cc19a834a829318c4331866104321cfc1b0836b0aae193423f83b90929043616087cb0292)))) (q (q (q (ReplayFast.packedGroup 6 0x1f843a180ab058a0094318803b00f220e41508319002a019c433861d0806102c0e488c311aa0ee430781c31ac6133c2fc86d917da248446e89c109c20c243b840ab8fc20b14012803b00f220e415088670eea25841fa8d630372203446a404d80f220e415080670ce61e8447080c90fc2013406a877512c2246c05680aa81ab01e441c82a10632019c01d861d0806102c09c404d8c6216d444c803b0802019c29480d507720eec02684d711ba2cdc32689e106f2016c214835081ab00ec31880150a421d2c1ae40c980f220e4033803b0116200420b8185016a12fc25e88c301d60ee406c40ab80f220e443383f5037200ec00a8631058a00946b188d507a608e427d87190da225c41ea896e80f30bf403340158076032403c80ab002a1f8402d8990802b005442880c900f2097441c82a110ce022c40080ab014a1edc2fb80670076105c0c280b1016a12fc47b88c30eda036420d861d189201f2064c1af002a214412d88390542219c0458801036a1edc122806701921f8402d82028193105c0c280b1016a2a4c47b80470eda320c1044079802a019c17e8268802b1edc2fa806710ce022c400800304b2098413187e11072005420b8185054a02c405a82210db623dc3d086b70eda0b8c08d861d01d601f432c40678076019c4288079019217dc1308263002a0c740e983e08193019c42884ad00f200ec0e980d510720324294837b18922dac1de875881ab019c42884ad067101e60338851000600ec04581d300f217dc12c82630f56038c1ee802f00460c9410d8c7b013f0b8c087407980ce214401d84ad11c601e404f8d0910720324294837b0e4217cc51d87608193019c42880030fc2022c4008867016223dc3b686d912420a9447185fd0076187420788c301920e4204fc0030116064c051407980ce2144256803b064a086a033c03b10ce180c04f88390582238415e8625004a03542b5859101ae038468480db04f209f43f082a30cd2238c0e9806708920ed41eb864519161e04290837f0ede01f442288c280cf022c1aa807903da06dc0338203040a0d141a08481070e0ff459b40d78076027c41c80d704fe06e4190889d0582238415e802501aa15ac46a88670c4a074c45283e1089211842aa86450f021d0450f875b0435035e04f883900760c8444e825d002a074c0ad40d5813e20e401d80d703a6035206bc09f1072076401d83a91a1103560ec884e813f00ec04f80ad0116200405a87e1033a0d7204fc2a110ce093c13786d31252027c3f0819d01aa238c10c897a81ab0a8413786d3125225940fc409f90ce093c150808b100209bc369892904d6180c01d87bb1686027c47180d701aa230c3fa80f5097e0b2c144817f030603bc166852481df230c47b876d0c3a238c3698a4b0076219c380878d0cee1894077848907e2143c17d40ef8cca03bc0e9848681df1a343c0844908c20ed43228b370abe135c61d807c81ab0ee41db80d501d61ddc25e82cb02fe18840ef848a81af045c01d808b0806103c46183b9076e0dfc06a8c8b076a06b204fc867049e0a84045880104de1b6449086d31252180c140803b0c9e0b44302897b035603ac46184190772027c27c80c991860ee420c821b0c3605b419281c111aa19341ee84cf1821027e0f0864f04de23dc3b6861d0436147419285d28077219c045880111061eec45b803b0502180c12780ef019220e406082a104de1b4c36d89290dd2292c3c2893501ae03dc20a813316860c4404f813b027a18ac168860512f606ac0f080eb118610d428e81a90ca504f647087bb11c6191c33b84010b6a283c3c588c30a22020c112413b849e0b34142823306660aa433b85d90c5a1e2c1b88236813f0a8412780c104de1b4c49486031686027c36d89350d8611544cb8185152a054c00d8085071e012c0f1867881ef035c47080c9107222dc433803b049e0a840458801018209bc369892901de1f8407b866f0cae238c32388c30b6a259444a40f78fc2035c47080c9107222dc433803b049e0a840458801018209bc47b876d0db624d4369892901de180c441813b1186101c1d689a3062218741b880f711c6191c2da8965021d03de37489290c560b44302897b066627ec11981a701ee139c2a5835882771f8406b88e1019220e445b88670076093c150808b1002030413786d30dd224a407783e702b2238c31582d10c0a25ec19982ab046607ac09d813d0d09056631889650c41035e01d80c910720a84433808b1002093c45b86410f7a19cc0ae88c304360edc06b87e1033a049e210848681af032441c88b710ce00ec12782a101162004060826f0d1a1e04312845b0c8a157c36d893501de105409983cf0a520c2427485ab11a9032607788b710ce022c40080c90fc2105405b80d703b21dfc11c80430a06157c160830911c2189422d8b5d0c89035e06487e10116200445b80b7082a0bf4077886711aa0b04470862508b619a44718401057a00942b581591232230c1d5832f083e1afa064c2fd01de1f4406480d719ba0a7400a40ef824e238c33780ee832719a447840ef824e238c33488e101de0b0441c40ef916e049c47188670116200401d823d0fc20a8c20a866911c202dc0c982d10c56180c44187bb0eee04cc05880f301de1b4c36d82c512521ba43c28935004a1e7c19983110426143410a86531646) (ReplayFast.packedGroup 6 0x30c40286a30f8e0a8c3f58217013d030e47f855d0a4501b6196805b08620a64420401f803e200c338806d1002088c00f880301e220140348c590b9e030c4168673074d03c600f88fe8187053c30c863b136502ce184860c803f0ae4291812b0ffa04243f68249063209ac03683c50fde1e442ae849702ea03ec3ba87eb12c2007c136835704de02cc0618805037602b420085b509f608e434080f10e3203ac4c38aeb028104ae3f6855d09e903c603685b502ea1dac52589290f220a1c16582cf0cc6020c24482250255007e168806d0fde1e442ae801f0ed61dd449486e912c218141998213018602cc1078b2503d501b607888030cd203c440188050ce6050c0368b3882572cd43fc406d81e2200c338880102861fa40d187c7037e05d43b581b70fd60acc3f68625049e01b40b387f90ffa183c28c86cb05ea04aa0dbc1430fd203c40db880282570bdc087812b0f2a16041fe89b2837f050c3f480f110060a8c3f581b785c61eca0d1c0f1100619c440081f90a8a0db20b3c76d0efa26ac3b585ff0a5a133c2b684eb0cfe0f1c322414381e2200c0a187ed0ce619a440282dd03f20f142ae81750eea25841ab85990369050e2ae81750eea25843b5892901e2200c1e2824912660d5c33980ad033a19a440289450fd6099c0fc40f185721fb416087e90aba03ec07887ea81f709241e281750eea2584001835681e30b043f482b90fda03c412484e5078a0a8400f877512c20d5c13681b901f620045978541049616cc10240fb878a0ae43f682c10fd2092415080f1003e1dd44b083570ed609b40dc89290bfe19d40ce825481e30ae43fe852d0bfe1fb407887c70a460a94124838d0386125a078c7ed0006149a00fc2a102e90006000801f1101000600f88e5004220f4000817f01e221541d084ed0a8a173c2a78567117605742488b5b09120332078c00102fe1de2066cd210951021620f8426809306e4563401f80020b1c4028185003e23642bf824c803f007c45d8021107a0a9400082c7100a10540c2817f057221ac09984ed0a5a192c04e8b5b0302215200fc001058e20140c2817f064a1cc2000c1a3003e22041638805016a007c0e082a511161f0c06686d30db6012449486b70d8624d445d87ad150a349c209899708aa101468981670036054c042804b071e1a6434b86bb00021aac0a181e301f5033605882b910d5012631b82a506321b6c47b86b70eda187402488d9167a15fc61d8c9280930b1c40282bb016a0a9408b852d013a2154066840d118d007e00f88bb03820a9418c80f111b2012447b876d0c3a14b4304809d036e231a024c0bd009103c6078886b0a82007c45d80bd03820a941d084ed0b9e157c2bf857311ca05740df803f056e08fc402845b0f1e14240dc8cdb152506fe00f88bb078602745ad81b789662152078c01f117602f40e082a50f8609245968a930db61a3435b89350f02046c276855f0afe2394312863f02ba11344cd8457100a065c5ad83ad030e03c425b862f10aa110c04e40af873e3532032c82905610126152893303a221ac15b8804803f0f140e082a50632222c3e183a103aa23642a2804907ce134c29684cf0c3a1dac3ba876d0e9225844d580af003e06fc0e380010df60cac5768512809301941b581d307420704152831903be1dd40db869312c2231c0e082a5097e215413a81210372011c1a78049040d077e0ea88d90742187429683c30acd019603281d511b2074c1d081c1054a0c6402083470612155419181c3015613b2032c8c703a60704032855503be215425f80ad016a0cdc1e483de83bf09dc2d1406583aa23640e983a103820a941a8804700ca077c34581c3011602ac62141df815a02d41e483e480cb074c1d0835103aa23640e082a500ca114c2e44065808e09ac08b85db18860f741f28387077a02b401180e30d16070c03241d583a60e8429f831b06e60cec2ef8a2f188601042c085388383105c2078415118e22ec0e0853f0bbd07060e08417082a22ec20788c709a623641d08403084e1ae440281d10db224842a284ed0f0e173c2af8081047e287c0dc820483a32364152849317260ad20e0c417082a22ec0dbc0b50d7220120dac247159620fa0c3c0bd053e061a0d4c5e90415069e45f8b1b0fb9066e03b8d350f3a031c60b419980061f92018c3db00622eba0c9c603054634ea0b6c5f3014e32fc182402583aa0092098c1310049056e10f8d5e8253087c0944159843e0662091c21f0245055e2338024801b087c0064149843e066a09ec613004904ee10f8d428273087c6ae40f789460092077cc0f0049038610f89a680d7087c03540d9843e165206bc22d0049035610f859680cb019401240c9843e0b22055c5770049022e2c4802480f3161c01240678456009201dc1d10049005600a803b11c1005600a866911c60b74113801500ce0a94159883880cf00ec47080150ce62b5c334863d05660b74310883911861664207808b100202d400a82a70f76214448d81ab01ea013614186d312520f6201dc2b9002b022c033801500762144339866f11c2238c171861116ca055c0a486e2807701e441c82a106320054033803b10ce022c400804d0156105c0c28673016202d433784bf11c223dc47188c30eda18c41dc860f1ac217e403e84d911ba174a055c0670f82013403387a10076)) (q (ReplayFast.packedGroup 6 0x7c05185fd092e1a7400d882f116622bc42380e300ea2e4c36b84bf03561b4c0c1865105a6292c01e401b805a011c1d0801308c60b04005809f000201ec0aa82c7003e028c2fe84970d3a00ac00d8823109a02cc0dd852d0da60f0c5258491091210740c68b34803700dc2fe80f50dae046c0bf8183092212243ae87250e3e1b9c488869b1346006c025838f0d320b4c128402b8a8a0e842e7801308c60b04005809f000201ec0aa82c7003e028c24b869d06be20c442488bf16de32dc0e1807502261b6c36c83c3126a248424880f1083a13c4040830915e20d2c03584e300560d6a016c5450742173c00984630582002c04f800100f60554163801f014617f424b869d06be048408e817f0922122420e80e3031a20c442488bf16de01d4089808115e20164016806b069600ac2718206831b15141d680f51046213405981bb0da61b6c0898a4b126a02041f5869100b21bba071c8af01ea211a051c0b7016a20ba03dc01308c60fa2005c01308c60fa4005841900f5002e0e9800a80df0b4469e400b8026118c34e82c1013e0b1c1dd836b0d5a216c0d683a10e62028c0718481031e067c17a83c300ba02940378a990015050e231893e822714a429684c681db088c1d080ed00b6173c271820a820705bc360838b022501e60c684210205004e0a185bd0332004c0a185290909004e0a18529013e00042de81a307a213b42c28b130d12004c0048011060210bc181807907e61e6c1d080ed0ebe313c1a58155008e06dc1608762836f070c47a8247017a09c44ac84d48347050c2de81998a5a2e4427641438ea2050a0a7c0b70621050e276809f000216f42c280791626004c0048011028605543b38199029e068c62782c116de16da0d1c5850012004c0088303060e1e6a0ccc585054a068a0a7c5850012004c00881430ece16f458980790abe053c0e181a282871614009800900220c0c076409f8b7a027c276855f0b0a01e40cc82c102860edc1fe875f162616dc0db81bb07d204320ddc1c3081e0a9434741438332195429e8142836f18c42de8b130a5a14d20d1c2c11621066632584ec832f14b40a7c5ff17a9050e33285c513ad027e2d2857513ae027c23585cc813f16940a18665013e20b20a1c5750b4a275c2ba84330b9903fe1fe8669000103ee18c8b2a81e3177427383cc81cf23e45c940b381822e4a010c2c3003d00060a18021107a03ec150824701661f9400088e30a620c64073838d038603c2073c0e701e3125c05980f081cf02cc3f2800111c61c2c05987e50002238c0a18569004220f40e188bb0a6203fc07d82a1048e0c9425d8947081e1b6446389210772039a0a1c0ff01661f9400088e311b21c2c31b814f1176050c29b414f81661f9400088e30e162364010883d0c6e03fc07d82a1082a053c15c864d10d60b1c2bc858b0952007c62186d3026624a4294852f00860604463841f08ea0d8a0a7c0b30fca1054010883d017a0004471870b11b203fc07d82a10892118c1cd8c430af2136438940ff829e02ce07f88e501662b5a0bac31f0c19032e18d82eb01960ef45c040b381660674059854508560e8400e847908761aa207fc0b301f6008441e82a1048e03fc46c819d05ee125c16589470da624a410c87a481ff02cc07f85790b16310c19d80b300b6150c2158179172a016c010817502f20b1c0744175833a016c19a40ff81fe0b5a036c42307f201b207fc0b301f6008441e82a10892295c1928463073622ec62180c10af2136465b88bb01661b6c49a83b1118e150c1108501039a1ce407f819d0f6102ce07d8021107a0a8433988e50166236433a801502ea23dc37085410afe172c55381e1047e1e7c44c8a7682eb008441e82c7003e1a7407d82a1048e32dc13688bb03722b1c64940b382ea22ec208867311ca03ec010883d05420c64163801f0182115415c886b0cae231c65b86dd0db6187449a852d0166265a0bac67311ca125c3d0802109ca19cc47281750a5214b41e88c9300b6126c0704175804220f407d87a109ca2dbc20588c702cf016c2a283b9140203820a7c14f0fc903ee07d88550332053e00081418cea0052095c365003d03ee07d812b10d62154010883d0c6e0b1c001801f092e1f940008015054a02c436c88f712421db40a088bb064a14dc2af814311b2070c25d853101ce103c24641438af2162c19d8c428283215400187e5004220f41528001002a0c6420a87b5097614bc1cb88d882570ae407dc855000603c63f280010f45030e0e983c30e5101260cb801f803e200402485150fda19c415c8802813f067c33d401f813e1fb400f8805057223fa04fc0490ffa027c0ba877512c2030c00f86691009030e2998802803f030c3f682b9100619cc00f40c3803e01243fe809f02ea1dd44b080f11ac6030a078c01f092e27e200fc01f0fee03c41fe81d307422f645e6835481e3007c3fb87950d42074c193404981e20124401867109e62002078c0f10092200c33888010cd22014339801f0fee16044d9846107fa156c32a40f18092200c33888010cd216844024049803e1fdc04f81750eea258432080f110021a7416082b900920e52078c01f0fee19b433a880509323114497833b136501263f487ed0492012413640db863610a406d89d103f5027e04f855d01871fa416089f8813f15743f4801f0fee) (ReplayFast.packedGroup 6 0x31c096c3290296038e336822c818f02f41d680f50426245406387250c5e2584373831313ea0a2437a82350d920692062c31503da1da2033c249048e21a416a8852809b166c2cf403b89da007e0058381003e00d401d8b3e806b19a4026401f803e10ac21d83a1003b067400e401f88c2013400586cd0016007c3f1815d001e1f2a00fc04f00ce013422484150cd2007c05b83a1087a110421f843b0016170c004883b006a090426f823b01c6107c062817f025a1c6c1e583cf0bc20c241a88047152504b64b086930162046c43480eb056217ac1fd40e3816e010446283b114da1c6c296896111ae02c40b9806510d100d6033804d08921054334800b001220ec00f80b707420dac01f86a1018a23141d8871b02ca1a4c01a8852809b013c11e81370876081c00f8461087e002c00480690742019c2af8449025a0adc062801d0806056445782010f4e22e442387d717de083c07181ab0c7e01320acc44902b22314429883b0fc60eb40b28c6082b317fc2af844902ba20c441187cb01ea02dc14d8bf90e2224a452589150a1e14241444137809e00242a785c307420e040058b3f0d522c440e9815d0f2504b6350825702b102660aa8225000101be0aa8225061900ee2a7804e804f093c0c9400f8012013a006c22d04e100262a7800b070209cc06a81ad00de153c005838104e6035401d80090132007c007812d03ba00fc00680271aa101be2a7800b070209cc06a803b0012026400f800f025a001c09b400f801e0acc00583810a9e00ec0048099003e10f421f825304e603542248137039e010c15e8b5f07f201ba0e7c03f035b08fc63a41378a9e002c1c0827301aa06b411e806903fa31d2096c0e506ce073c387409995ee09f2004c54f00160e0413980d50b8611840048011013207642fd403b8702153c005803b0361019e1c0800b00ce013c2e1854f0b8a04dc01d8205047e0ab41068205001606c409686a104fa2bdc21d801d177a0cfc2814137809e153c2e18067001604bc0fc8055057e01a202ac241007e06a402a81148077076406a803a825b118425582a3193d045612d82570101013e2a281ee806310ac02d86c700621c8a002c005009e080c0178137025a108408a42bf8cd2097e42982a1107507be1d085ce80cf019c0fd82f7031e227a033c067035b090c17b8159821e10e411e826c80cf019c1c0800b035a03540ec84fd072e150400582bb03de0bdc0ac819f08da0d1c12f8147008106b6001838100160dac38b82a5035a2bdc13e8100835b002c0018717054a153c334800b107611c40e58bd70b8e11ac0d642bd8086152215dc83705be0e9c01f85ce856f087c1218274855b0354139406f8cd21f8c4298869118a02dc0378b9907610aa633488d681f308b42f6822b044e19f407c42a7853e08b431b806904e2096c12b829d01010a7e337800a853b088c49840d3844a055410c405180a2034c09b40958746025214cc26b01010a2e2a283a101020a2c02c81b70e650a2e2a281b70f390a1e11e8270829b053423f4285829a120a064c14d019103960a680e481d30534074406b829a01aa00fc465003d06260c4801e81a7034c00f40df81be007a0cac195003d06460c8801e85070adc00f427d857e007a067c0cf003d05160a2801e84f3193c179403f8c9e00fa13bc64f094d000632f800084eb198c00042718cc20002136c665000109ae212800084d3135c0004267893e0002130c2ed0001096e173800084af0b94000425585de0002128c49d00010936250800084971374000424585ba0002121c2e3000108f62d68000846f1694000406980d20002119c65d000108b62008000845718ec00042278c720002112c60f0001087e3088000843718f400042198836259a0c0c4090301085e2ee859c81fb1a6c07e40458aa601120d5c281035500de29780368327103c0c94215853e12d2109c60b0889031e18c865a80ef01dc0634211881230c20b2c40902c900a60018028841f0a7c68a41a388aa068a105c4d30c1108262688210840f10ac2a641fb85c6090a0f6c0430e4d07ae0ec828a80af10ac02b41e388561d3a0efc5410b4d027e272809e83ab14fc43741d18c2e1c120e3c5430e8d070618c807d0926103c152893c82a7002c00a40cb858220c205fc0bf019505461fe8000827f05440a98061027d06fe20e8080836f0e7c4ca41ad914a118431141a3816e06140a9419981d6306a0c6c33b03a60c6c1d0853f06e628bc33e84b90be600f20aac3b7000105262f88a82824f0b1c00f411d80062132082c66f0cd2002c46b407380e616e4340821504ae0ab2062c41f08ea0072059c3a50ba1027e5c88c4d11c101ee234801e807b0ed4523403989020dd468c8792806f14c401c88d6802711d4093400b8026118c1d0800b003711d4352400b8036002c276401b813e000403d8155058200dc61c400b8abe002c04f800100f60554016801b006f0e8403d801308c60b0424b869d013e151404e82430dfa07cc0a4402d882a041200dc01308c60b04005809f000201ec0aa82c7003e028c2fe84970d3a006c35886b30d6e292c47b87730c3a00ac016882317262132016c3a10026118c160800b013e000403d8155058e007c051869d123620d4418852d0eba0f0c062402b905e246c423401b8026118c160800b013e000403d8155058e))) (q (q (ReplayFast.packedGroup 6 0x2d425f84bd0cea22fc0758b91044a094410c4057805220d400087dd054a18dc00b808500ae213415c82b710c6092433a81271722301c0b3405780021f740148835002e0a9431b808506320a0425481a70cea23dc11288d517221db415382511ac209d4294811504ae01640d44055802e08bc0424001802e00a40428497000222cc09185bd17220eec0db40018052049c15c8835000620fc08e8637002e021418c84110182115460386750dba22fc46a8b910c3a0894153857504a214a413a80550001005e00588d50cda021432482b9024e125c0058029106a005c3ee8057116601f442682b701f2090c0aa88bf038204b203ec8630016056c014883500fa22fc1dc80990a9e05da03ec2a50632124c36989291686292c05a8249081e070407a8709097e08b416582cd03062e5c13a4057802e1f7415c8863010a1924093800b005220d4099807d00ae213407c8243025b092c08740578016049c00b87dd005220d415c8863026601f42948493054a1b4c4948085092e056c0c08179117e329c2a881a4802f02143258003033a005c45983310df2121c0aa8c470259005e001884d033a047401488350572218c12480850016125c0ad8649024e21ec1e280c102f232dc02b8ca70db6113c22c85470a9e24d42c780990dea22fc4d1805b0d8e10ac1898335002e03a20d2c41f02aa0d8a082c0bd0209059e12888be8027118c0ce801282cb045413a410582ca2d82042c029106a041415c80850c66049c29b831902ce1f7415284930cea19bc47b88d5046e1db42e585291ac1059e0148835020a0ae44318249010a18cc24b8537023a19d446a82a7034a06b40b388be836f1514500805b01c106b601488350816079452741a58a52000c0cac3b302d1050e11b85ca820b22cc042863306d60d8401488350572193443181270892053412480c10016235402b87dd054a04cc20a807d153619b41d68269013222fa02bc8b3005220d408e819d04de1b6c49a83b1117e015c42681f9059608c2042c0851166050c65384770c9a18dc3ea80851166050c65384770c9a041431b411d805220d4150811c82f30e6c014883505420dd426287dd030222fc0aa86a4810b02140b6c66f02d902160ca884d0286329c09386370c9a11241cd8377005220d40428411005220d4060831902f1065601488350286329c09380c1063205d431b864d08920e6c1bb82a1082205e636e86750c3a2aec46a4175820a1f520a1c1430cde050c0938b9d116611540148835018205d442682470c6a0c6420882a1180e1b7433a88bf0c3a235411282510a5209d4059811482eb18d40ba89cf056d05d63378142810b0a94042416d80161f520b1c2a3055d00a601482c111ad048e33a88d4805300a40ac408580061f72014c669010a1f7433981f904fa0674139811504b60e9c3338123084200a4035838507061734119849081a30a8c301840f01ea18744968288810b05643398085044619a4058c0690b9e31641d38086810b19cc13e82b304e6013c2a284ed010a153c4f881cb00b2081411f810f007e0452042c8630c4a19041d0804f0a8a13b42a7855f016204e465381b701a222cc1548211047a22fc042828a81a3074c06883e482b319c446a414b832a020202ec5f904e208dc02e413d84aa0a5209dc66f026f002c09ac66d002904b608a82f68217089c13a40f98486087c1384087845a01a408a80f9010d038e2fa8b190189031e0aa806f04da0ca42cd859f00d1031612e8b0c817f19c400a40b1803e23a2046c15504e9021e034827080db090c17b403780061f8c15280b10f5a13bc434401991ae150c00c803700b60e4c0f4883b04be19d405240378086150c0b188c50c0200dc3f1840f00da22e41cb8853054603d430e876b149604b448a406d881e147c0dc81d910760a940338a4e8033235c0218543006e07840f881f710a601b4462808d017e1f8c07a80c71172147c18d8a3b010e07640ff83510ec220ec08580ad003102fe04681f710a6180c0f881e10a8600dc05f805b018a22e441d825f080e18743b5892907b203ac052883b1172317c0c88134811b02340fb885303c200dc3f180f5018e22e433a81d2818f1f8c1518603018d01b646b803700da19d420f406d83ee214c03687e30546010c0f88137065e180c0f0808709f222e407580c78f6a1dac494828907b2093c41d8045856621a201bc5290a6214bc46b80430cea031c3f1804503c207c40fb885301c620ec01b8019118a0fe420f832f026e0fdc3368154826f0f041108304810f147c0ff8c7c80330a8c301840f003100de071883b018e1f8c33a80b5017a22e40958036803303d41ec86e50d6e1b8448888f7048e235c4bc89f5023606e400c80871392012c45c8699075a1a441b88cd681c714bc063804503e214c446b80430a5216f40ec81c703da190c3b4825d04e609fc06c816d0aa6038c2fc40c78a62235c29780c703d207c406240c78a62235c297805b072619d4294883b04be0292036c17500d9029602d839310a610ac0ce81790f620cd405680eb014a07841ec86e111ee246a052c755177607343b440458a5e14c446b80430a52058c46286750b7a1f8c639883b072e019c42980c71172146c18d828d1476074c01b813d0ed21d84624813b014a038c02240c7854a103c3008043075a02f40b283711346) (ReplayFast.packedGroup 6 0xa04151861d0eea1a4c02f825300ee157c039806d077a309203bc4170bfe14b4151861d0eea1a4c3398185032e06e4039c545041a011c0298121018a242202fc2a30bfe105c296861d0ed624a45a187730e6e1db448887750d8a1a4c22a80b7034601e41e78061032e06f402f406d8a8a172c2e8823d0352011c1a1833d1766048202ec2c1001b004c0028001001a26a42ff852d0ce61f8c1528d610eea25846b1886908e60a0a006c005028200040028013024e02243e58637001a30e410f824301f20adc03682f70d0608dc0b8808100e620bc2c681a100ba2c44131825106ce010403b407380260004002812701121f2c0068c39043e01b412182f70c6e0adc0b88081078a34d40cd85b704a20102006c001000a004c09380890f96061410e86370bfe14b46b0876b0eea1d24349800d043e090c07c82b705ee166c11b81710996034c149825101d62c4408d858d0145003600280130002049c04487cb043a208c006845d0abe17fc2968d610ee61cdc3b689110eea1a4c3b58929104e18dc5a18079105e16342a2807280f3061422a82af016e265c0a78121061e0b84014400d8002001400981270112117431b8001000a004c09380890f2e209c10e87cb0bfe14b46b084cf0eda26ac2758a1f037a07143b5892910462d0c02f882f0b1a0c243ba86930c6e1514039864b0aea16dc006828f015a106c206883080e7172c1df807880bf1db448887750d8a1dac374876f030a11540d180b70616053c09f8a7b00be082403940898bfe14b40448417054a02d4073861c811319d400a86370a5a001c3e68b6f00ea33542af858d077e15140a18c9e80f308dc588406d8c6e095c1434033873a2cfa009c00502820004002806d00b6000c267854502d2012c0d88013035227c40f0817f031606e411e8bd70b96316413683990abe1bc4244852d0bfe287c39e87450e921cdc28b832900660b040eb813901aa1254113807906d100ce02d800101c200cc4ec834d080612bc22a882f16de211a03cc2250ba901b602d800303220504025c54500260bda01cc0eb043100a634c872b0096123c04484ae804f093413a4013941a06a2006ca410f5235c41f14007843e023a002c001007218dc00580150582049c0028497057205b408b8569000e05fc350802905ea023400686070a5630e44ba8823043a20c4127861d032e03d4068877503720784349811e800f0bdc01c8007000a045c192806d02060b0461c80010572049c0b68497001600541658115009a05ac0454007807201b4002800105ee125c15c82c10596045409e8c39004d001601c810d000606740028331064a121c13581550221001601c810d033a0bdc01c8001021a06740018127058218dc12d8257018e03ec009822502aa108423e807901321bb40748b11000e00140fe826881f700e412d80fb0219031e12b825b021a0ae4160812702da067424b80030016005431b80fb002608940aa842100f2026437680ad018e261a07dc19d00060442069c295185a0a4a006c24b0019009e00580150ad205d407d802d0c3a1dd44b080d3004e2092069cd630376217a063c4c104d1022e25d80279046009c418404d8116000201cc0350002059c44387bf10a6180c0bb804d03f21f8c15180c710760acc434824f02b22314112815504ea09b430f822b044e2cfc01c836f01a622e417b86a1049608f40ba84cf002a18742b4876b032e1d2433f81bd038a085a0acc2a30c06103c07a815904da0bdc0bf86a1049608f411f8175002a18742b48775032e1a4c0dc811f8bae047a0acc40f09120bdc0ba817f087211bc30e876b0eea292c3498a1b07da046c45c83ab176d031e1518247128e0564369840f082a24a43a480c6809b05dc000816710a6180c1398021056a0bdc0ba825f107621a40ce87e3092604cc36988f711721d243b6861d081e01320bbc00102ce04540bb813d82aa04f20bbc11504b605d4429824510d2093c0cf82cb118a064c0bb4091884201e40cc809082f3067c42988c5035605de0888016818f22e446280c700de0054634832e82b32dbc25d8158809b2314037815506520cbc026826c82eb14c40ac408d844a02320acc1590029059e0b38671002a056c087416782ce04540cf80bf074e00ec248416d87fe20920b5c4030e99059e1198671009e0052069c419076a034a0adc23d009d00e659f841500720ed445c4039880600e20acc5290a5a02c209ec41f0b5104b6116822704d209c2081c41901a705540698103090d04a607e875c82470c6405e816b030d031e30180d3122e031a08ec1510921044602d842b175a1ec2043c21f010d02ae0e184a4811714c400a408783e604f200bc10d0fc5000600b8000810b086c130828680fb088c14e8c59010d00c601883e8800305d4000403580da00a61218003043e063c35081f3136a0a540a48263056e055408840018002235c03e802900aa13b402783a1006a153c11e80d50d420a2c135849080fb000446b802909da013c01a80ab011608f465386a102a21cea02bc04900d9015611180b0805300040ac88d6802f000433988d6800305b400b8029010a20d431b80010fba0a9420b805500ae213415c82b701f2218c0938249030a02d45498675008e23545c882a7047a094413380410251015e02b88b3002e00043ee8417005220d40428127030a)) (q (ReplayFast.packedGroup 6 0x1b4c37489290456094400681450596045403b84470f3e020c22481e7017616ea03dc031059604542f2879e80e717b40624045808a23f202ac5e70bda17d40448a60808b04f4339807d00420e5403d80dd0cea027a021c13d0062052c067820501a6300418381f30bce041a010c13d007604641f1809d0ec1004e3e687d9048e301a002c0210009003e115815103c60592002c005058201cc002800f0025005e08480910d9d004e09384970212010c19680f101ea1a8415c8013022a044403580590129004e116810904ea04b40a88986801f01cc09b800480130cd4074400580e6001400480f7065a010c02380b106fa01541398c0101f60362004c00500e6002409a4005808a0494039866910a6097c00788b9065a02940028017002a0f0c1d084ed003e035c248801b0912004a092c101107601cc02a80be81f704540964045808a02fc0ab40f98cd60052039c0730cde19cc0ab40f1845a092c07840f7808e03da078c1f501f1003e010813b02b203ec33a822d001e00ec098812501e2027c1dd8a41026600bc0d7827b04ca1c1a0acc00f0276055e002804511c104ee09d80e281f70c94098812103a603ec05cc0b91a31038e33480190cde053a00cc66d11c100060718000800b001400c40a5814a00020a9c1d5000100f601e8000829f0634000409f813e0002092c125000102be057800081b7036c000414b8c2a0002012c0250001051e3908000827f3124000413d851a000209cc1eb000104ce31480008263146c000410982120002090c33b0001047e0be80008237077c000411982be000208bc7130001044e148800082230884000410f93d60002081c1c9000103ee0d9800081f31abc00040f78efe0002021c043000103d638c800081e3147c00040ef88f60002076c0f70001039e63e800081c3174c00040df98ea000206ecc3b0001035e626800081ab310400040d393920002068c1730001033e5ef8000819b2e5400040c78d3a0002062c6df0001030e2b98000817315e400040b18a060002055c1cd000102760ed800081370c7c0004099800a0c4a049c581000102462c58000811f13fc000408b8a0a0002044c4d9000101fe2c1800080db150400040678afe0002023c1d9000100ee18d80008063150c0004021872e0002007c6710002005411c86690ce602c2002c4e5000301b40078021000a000401d86cd00760004002800b0b7d0006007827300ce00c400b80b7001e000403f808b008e0054044800b0742289c00f80ef003623140828a6d0172214a045c00f0062005c0008449008e005404483a1144e1514077815701ae04cc296811307861c5411481be80ff005c152807e8113054c41d4031800a19b4018801480ff125c41d403b808e00ea03ec0cf01be1da2018c19d006100ee0028669002a1bfc00587e3001601f4429800f04e620ec1d0803b03a613b405a801f01de11e4240817f08ea231420784be80fb003c1d081d30a8a13b4098801f01de227c20e848080f330040a3405d80a60d32007c00f008f19b4002400f80ce003a01dc04900f1003e00a805d0076094c036800b00ba00141d0804f09da003c0e981390a9e1cc42408555031e0be413b403b80da0174002803b00130acc1d083c3009e13b404e82f70012137c248817b04f100ee036805d00fa002c1598869000200ec429827d016e1054276854503f6157c08782f700fe26d44d6817f113e03ac02381b902321ad450f403b800214b4002862b001617f4151824f05a21ed40c9876b118a1e141d0804f0076107c2cd8799090101f603686ff002d019e334800480bb0014036805d1072002c080405d800a19a402e806700da005400b82a5000211cc36c892103860e84005800109da15142af801f143e030c38a820b013a22e42448075918a0334429405d800a19a40368075002a002c02e407580da019c00a80030016214c06481f905960b6c3ef82d9012205e2033c0050cd2019c0028839053e20ea033c0050cd2005403a807d00da002c00b82a500ce027442940678076002c0338089018622e2044c00b110e001400081c30bfa105405e80ab071a1b4c36d893508be03c4105867f075a231203ec075002a00142fe800100da005c152804900fa1a540fd82f680fb0124005852d0386091c1c688b900f304ac3984075802a01d403680ec80eb00540028001099e000c0da8695054201b400588870506251c03a81f910d21b4c2b782cb0c5627ec49486e90f4a0aac21b80dc80db19bc002400d844a08ac1288274800b0014339800c809b08f42e5400d801a09cc026406984861a0a026c079107601341528068809b01e4036883b001a01f4026877512c20ad4249404d80fa000403c883b063200146b0852d008a013203ec079000a1f8c03e87e3037206c464b407d80f220ec000800d000a000c15a886907ea1b644908675002a011450f855f00b605a43438545013500de4b08693006d01e6006849680ef0b2c379811480e70a9c0a0406d801a008202fc18902950036006805f000901a602e87e280bf19d4022801480bb000c12f404580d201f2009c0cd11890036000805d001a004c00281410ce601b4429805f008901b610f824304b22dec14b808705ee05bc04080931a6a157c2ff852d113e2f5c0dc859b143e24ac265405f84fa17fc2968cc1082e19cc44387bf030a) (ReplayFast.packedGroup 6 0x20b040038003033a10ac00680010012049a001c0070006001c33a8015000a01b400080670329001e00082c1000e002c01a8001000e04da005c0050bfe0004003810d024e0034051800b025e04dc00a852f002218743b587750eda1dbc52589610d262444015800f0026208c13782b9107d004e0028127092e246c36b82b9104a20c42b08022801f0004084841f001d004600680010212100c016800f82aa02342d48114801b000400b81090242074c19280b90a6d001e00082c1001a000433781270022001c3eb87cb025e004c33a800f0fc10046002800d000219bc093810900220adc33a8015018e01b4007843b029a01042168ad080230014000866f024e00340518cd5021204bc33a801500ce031c03680b3001e112408a8041085a2b440a6843b04ea179c06a81b90022006408b8215108d0066051882f12ae208a008c8af0226032a007c22500020424033806d004d00360a0803b000201b408480670b1a023c1df80548003000409c8001007a001408180018036003c3f1802500020a8c00e4001800a006c0188011008e300408a800f056621a4000827f04e6003429787e3003222e420a8021016e17fc012861d0ed61db43b78929149624442b0801f043e012c0438297118a020407583ad02c203f459a401f80621f8c45c80b710a603345a180e5014e028400f88c500470eb4094401f883e055411283fa801b0014006801b802200940178134803300dc008c005001e1f8c2ff8025004220ec152801900362384297801111721ed43ba8961107632dc00ec03510a500460028019004a00cc02080110045006e0078025029e006c45c4019801e038c45c80190037003c3f18415000a20ec010802500ee0e843f180b5009a13b4027817f031e1a840cf801f01ae08ec11f82410036010446280d1097e214c54c8149019202a4032400f805200fc01c800501b6003c020801d017d00e6014866b007100fe014803d000a040c014403d804a06742158021001300c4004400f804a0674215802102aa089424386ed001e2bda004c05b0d8e043c004401d804a10ac01083e9074201b4568801d08762bda01cc0250dfe0052014c0290ce20014006c015001a010401284ed003e00f2014c66b0052009400a802f800a046c06f804f047e00fa014c671002a19a40148005005e0034020803902ba00f601283a100ee00840ad84ed01a21a84049806b092208a414c403980da00941d0815b09da1a8400f811d00bd00be01288b702b61a8403f400d804a107c0aa82250b520454006808d0bde089c1fb867d00e60052014c0370051008e01281d3024200ec0108147151e03bc2f985ef077a0d4c011802f00e20d24045811506ea35e41384029800a00e40208025004219a40148011804a0ed40e9812100760084018813d01ce0d1c02c8053086604543b0826d027e0d4c008854f01b900a60e9814701de17cc1de8028807300940a780f90067074c1dc803d024201bc0aa82250b5219f408a810a805304441a94025805204e43398025118a00a4010883b006622e420280c10e36258441d800310a6097c48d4033800a040c0144025805219cc09c80210062016c012866f0cea089401988e0804f02cc08a8027008900ce0028003019202140d44029800a008433987e30052231401980410062011c0008c0104fe00dc05688b9085a11545b0871b0d26058c429866f010e087c08382f10ed2026c02e4037808e04f402485e70bda17d4446827e8067001401480410ce61f8c46288ef1076008401988b908aa041420288530e3600dc337821e806720ec010803b027a00cc42980430cde087c33a88e10f3a033c3b480c905d2041a019c0b5030a12fa014c673005200c40238c010cde19d408a8015001a046c0a98b3e805300a430b866f048601a40e880cf0ed100a601087e3107602d41528185082e0f9c4298247006622e422a866f0cea00e448d86db097a2a4c54d86c3126a1cdc07983af03460f3c030806300521bdc04c403991c200840a580ed00f60c243708911132d00ce070841b007600843f1883b016a061420b80310cde089433a88e1006612f42d7803880970964018804700f10126023811e8067352414240218066008421580490062016c028833513e22102010c27d0066012c41d87e3009201344708021117201d4429866d00ad01d600282a50bfe14bc3da877512c212a2010c12b004204f403e404d829e0e8427688b9003e035c248815108ea1224026807480bf13b405780c31621012e019804b00be04bc0418671002a057402484ed0742030c049849108f2107c334828302a215ec64f876502461d7a041c049017e01fe0a784ed0742007c0618093092203fc3c9407780fe13b202fc66900ad0136002803109da030c15d82f6809700cc05f804909da0e8400f80c301261244588810102a100ce0198003006619cc64b800500b60644025403384fa00ca022c04d010100ce01986730cde087c121806905ee033c3b4805f04c6021a019c283008a04bc00284110bfe00c433987bf110e1f8c41d885310d202f441f8b2d024619bc33a86d30db6231400a8929126a2d0c225807b015602743b48077013e172c5138237006501ee00a803102a601ec006809f02862cfa03bc0050782025c59686db126a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401384 : (runProg 6 (evenMask 217) (s2401384,get4 s2401384 0) p2401384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  intro h58 h60 h64 h84 h88 h92 h94 h96 h100 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2401384 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3976,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z1000 84),Z2222,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4094,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1341,Z2378,Z3322⟩,⟨Z525,(R u101 (R u65 Z1692 65) 101),(R Z2589 u122 122),Z3651⟩,⟨Z759,(R u101 Z1939 101),Z2791,Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1083,Z2256,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z415 65),Z4123,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u60 Z1398 60),Z2427,Z3386⟩,⟨Z572,Z1755,Z2643,Z3721⟩,⟨Z806,(R u100 Z2054 100),Z2829,Z3917⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4037,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1175 71),(R u101 Z2311 101),Z3158⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,(R u96 (R u94 Z1539 94) 96),(R Z2482 u128 128),Z3449⟩,⟨(R Z621 u5 5),(R u100 Z1860 100),(R u84 Z2686 84),Z3778⟩,⟨Z881,(R u121 Z2106 121),(R u64 Z2877 64),Z3936⟩⟩,⟨⟨⟨Z264,Z4058,Z264,Z264⟩,(R u121 Z1276 121),Z2356,(R Z3259 u128 128)⟩,⟨⟨Z486,Z4163,Z486,Z486⟩,(R u96 Z1585 96),(R u121 Z2532 121),Z3574⟩,⟨Z705,(R u101 Z1892 101),Z2757,Z3833⟩,⟨Z917,(R Z2167 u122 122),(R u57 Z2928 57),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u84 Z1020 84) u92 92),Z2227,(R u57 Z3014 57)⟩,⟨⟨(R u7 Z341 7),Z4100,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1365,Z2382,Z3328⟩,⟨Z532,Z1712,Z2594,Z3666⟩,⟨(R u96 Z787 96),(R u37 (R u7 Z1962 7) 37),Z2795,Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4021,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u94 Z1119 94),(R u100 Z2264 100),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z424 65),Z4129,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1469 u30 30),Z2435,Z3412⟩,⟨Z579,Z1765,Z2647,Z3746⟩,⟨(R u1 Z830 1),Z2061,Z2837,Z3922⟩⟩,⟨⟨⟨Z152,Z4042,Z152,Z152⟩,(R u57 Z1242 57),Z2329,(R u94 Z3193 94)⟩,⟨⟨Z469,Z4147,Z469,Z469⟩,(R u94 Z1551 94),(R Z2486 u128 128),Z3498⟩,⟨(R Z646 u69 69),(R u100 Z1866 100),(R u37 Z2710 37),Z3784⟩,⟨(R u84 Z891 84),(R Z2138 u58 58),(R Z2906 u128 128),Z3941⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4063,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1282,Z2362,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z491,Z1590,Z2553,Z3589⟩,⟨(R u7 Z720 7),(R u101 Z1899 101),Z2766,Z3854⟩,⟨(R Z938 u20 20),Z2183,(R u121 Z2937 121),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1027,(R u60 Z2235 60),(R u121 Z3038 121)⟩,⟨⟨(R u71 Z367 71),Z4115,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1386,Z2409,Z3337⟩,⟨Z541,(R Z1734 u36 36),Z2610,Z3707⟩,⟨(R u96 Z796 96),(R u101 (R u71 Z1988 71) 101),Z2801,Z3897⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4026,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨⟨Z444,Z4133,Z444,Z444⟩,Z1499,Z2463,Z3432⟩,⟨(R Z595 u92 92),Z1817,(R u60 Z2658 60),Z3755⟩,⟨(R u65 Z847 65),(R u57 Z2074 57),Z2847,Z3926⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4046,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u57 Z1250 57),Z2339,(R u64 Z3221 64)⟩,⟨⟨Z476,Z4152,Z476,Z476⟩,Z1566,(R u57 Z2499 57),Z3531⟩,⟨(R Z675 u30 30),(R u100 Z1870 100),(R u101 Z2732 101),Z3791⟩,⟨(R u84 Z901 84),Z2144,(R (R Z2911 u88 88) u128 128),Z3947⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4086,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1312 u58 58),Z2369,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z497,Z1598,(R Z2566 u58 58),Z3613⟩,⟨(R u71 Z740 71),(R u37 Z1910 37),Z2773,Z3861⟩,⟨(R u84 Z947 84),Z2195,(R u121 Z2941 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4011,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1070 u69 69),Z2250,(R Z3050 u124 124)⟩,⟨⟨(R u1 Z389 1),Z4119,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1391 u92 92),Z2415,Z3352⟩,⟨Z568,(R u100 Z1751 100),Z2619,Z3713⟩,⟨(R u96 Z801 96),Z2011,Z2805,Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1169 71),Z2299,(R u121 Z3142 121)⟩,⟨⟨Z454,Z4138,Z454,Z454⟩,(R u96 (R u94 Z1530 94) 96),Z2472,Z3439⟩,⟨Z599,(R u100 Z1849 100),(R u100 Z2679 100),Z3763⟩,⟨Z864,(R u121 Z2093 121),Z2856,Z3930⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4054,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u121 Z1265 121),Z2347,Z3255⟩,⟨⟨Z481,Z4157,Z481,Z481⟩,(R u96 Z1581 96),(R u121 Z2519 121),Z3568⟩,⟨Z696,(R u37 (R Z1888 u5 5) 37),(R u101 Z2740 101),Z3821⟩,⟨(R u84 Z905 84),Z2154,(R u57 Z2924 57),Z3952⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4090,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 Z1320 94),Z2373,Z3317⟩,⟨Z515,(R u37 (R u1 Z1666 1) 37),Z2579,Z3635⟩,⟨(R u71 Z749 71),(R u101 Z1934 101),Z2784,Z3868⟩,⟨Z958,Z2218,(R (R u121 Z2945 121) u122 122),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3978,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R u84 Z1017 84) u88 88) u92 92),Z2223,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z334,Z4095,Z334,Z334⟩,Z1358,Z2379,Z3324⟩,⟨Z526,(R u101 (R u65 Z1698 65) 101),(R Z2591 u122 122),Z3661⟩,⟨Z769,(R u101 Z1940 101),Z2792,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4017,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1098 u30 30),(R u100 Z2258 100),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z418 65),Z4124,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u60 Z1404 60),Z2430,Z3390⟩,⟨Z573,Z1756,Z2644,Z3722⟩,⟨Z811,(R u100 Z2055 100),Z2833,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4039,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1177 u88 88),(R u101 Z2313 101),(R u64 Z3161 64)⟩,⟨⟨Z460,Z4143,Z460,Z460⟩,(R u96 (R u94 Z1540 94) 96),Z2483,Z3456⟩,⟨(R Z625 u5 5),(R u100 Z1862 100),(R u100 (R u84 Z2689 84) 100),Z3780⟩,⟨Z882,(R u121 Z2109 121),Z2886,Z3937⟩⟩,⟨⟨⟨Z267,Z4059,Z267,Z267⟩,(R u121 Z1277 121),Z2358,(R Z3260 u128 128)⟩,⟨⟨Z487,Z4164,Z487,Z487⟩,(R u96 Z1586 96),Z2537,Z3575⟩,⟨(R u7 Z707 7),(R u101 Z1895 101),Z2760,Z3837⟩,⟨Z928,(R Z2168 u122 122),(R (R u57 Z2929 57) u58 58),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R u84 Z1021 84) u88 88) u92 92),(R u60 Z2229 60),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z361 71),Z4101,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1378,Z2404,Z3331⟩,⟨Z535,Z1729,Z2597,Z3670⟩,⟨(R u96 Z790 96),(R u37 (R u7 Z1971 7) 37),Z2796,Z3890⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4023,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u94 Z1120 94),(R u100 Z2267 100),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z427 65),Z4130,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1470 u30 30),Z2439,Z3422⟩,⟨Z587,(R Z1787 u36 36),Z2648,Z3752⟩,⟨(R u65 Z840 65),Z2064,Z2839,Z3923⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4043,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u57 Z1244 57),Z2330,(R u94 Z3204 94)⟩,⟨⟨Z470,Z4148,Z470,Z470⟩,Z1553,(R Z2487 u128 128),Z3500⟩,⟨(R Z651 u69 69),(R u100 Z1867 100),(R u37 Z2719 37),Z3786⟩,⟨(R u84 Z892 84),(R Z2140 u58 58),(R (R Z2907 u88 88) u128 128),Z3942⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4064,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1288,Z2366,(R u64 Z3266 64)⟩,⟨Z493,Z1592,(R Z2562 u58 58),Z3591⟩,⟨(R u7 Z722 7),(R u101 Z1901 101),Z2768,Z3858⟩,⟨(R Z940 u20 20),Z2191,(R u121 Z2938 121),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4008,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1028,Z2236,(R u121 Z3039 121)⟩,⟨⟨(R u71 Z369 71),Z4116,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1388 u92 92),Z2411,Z3339⟩,⟨Z544,(R Z1735 u36 36),Z2615,Z3708⟩,⟨Z797,(R u101 (R u71 Z1997 71) 101),Z2802,Z3898⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1141 7),(R u37 Z2285 37),(R u121 Z3136 121)⟩,⟨⟨Z450,Z4134,Z450,Z450⟩,(R u96 (R u94 Z1527 94) 96),Z2465,Z3433⟩,⟨(R Z596 u92 92),(R u100 Z1845 100),Z2674,Z3756⟩,⟨(R u65 Z849 65),(R u57 Z2076 57),Z2850,Z3927⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4048,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u57 Z1251 57),Z2341,Z3237⟩,⟨⟨Z477,Z4153,Z477,Z477⟩,Z1571,(R u57 Z2503 57),Z3563⟩,⟨(R Z678 u30 30),(R u37 Z1873 37),(R u101 Z2734 101),Z3792⟩,⟨(R u84 Z902 84),Z2145,(R u57 Z2920 57),Z3949⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4087,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1313 u30 30) u58 58),Z2370,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z499,Z1605,(R Z2567 u58 58),Z3620⟩,⟨(R u71 Z742 71),(R u37 Z1911 37),Z2780,Z3863⟩,⟨(R u84 Z948 84),Z2196,(R u121 Z2942 121),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1072 u69 69),(R u100 Z2251 100),(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨(R u1 Z392 1),Z4120,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1392 u92 92),Z2418,Z3382⟩,⟨Z569,(R u100 Z1752 100),Z2639,Z3715⟩,⟨Z802,(R u100 Z2048 100),Z2806,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4032,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1171 71),(R u101 Z2304 101),(R u121 Z3143 121)⟩,⟨⟨Z455,Z4139,Z455,Z455⟩,(R u94 Z1535 94),Z2474,Z3443⟩,⟨Z602,(R u100 Z1856 100),(R u84 Z2680 84),Z3769⟩,⟨Z869,(R u121 Z2096 121),Z2858,Z3931⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4055,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u121 Z1270 121),Z2348,Z3256⟩,⟨⟨Z482,Z4158,Z482,Z482⟩,(R u96 Z1582 96),(R u121 Z2523 121),Z3569⟩,⟨(R u94 Z697 94),(R u101 Z1889 101),(R u101 Z2742 101),Z3823⟩,⟨(R u84 Z906 84),Z2161,(R u57 Z2925 57),Z3953⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4091,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1322,Z2374,Z3318⟩,⟨Z519,(R u37 (R u1 Z1672 1) 37),Z2580,Z3644⟩,⟨(R u71 Z751 71),(R u101 Z1936 101),Z2786,Z3873⟩,⟨Z961,Z2219,Z2999,Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3979,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u84 Z1018 84) u88 88) u92 92),Z2224,(R u57 Z3012 57)⟩,⟨⟨(R u7 Z335 7),Z4096,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1363,Z2380,Z3326⟩,⟨Z529,(R u101 (R u65 Z1703 65) 101),(R Z2592 u122 122),Z3663⟩,⟨Z771,(R u101 Z1941 101),Z2793,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4018,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1101 u30 30),(R u100 Z2260 100),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z421 65),Z4125,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u60 Z1410 60),Z2432,Z3401⟩,⟨Z576,Z1758,Z2645,Z3724⟩,⟨(R u1 Z814 1),(R u100 Z2056 100),Z2834,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4040,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1235,(R u101 Z2316 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z462,Z4145,Z462,Z462⟩,(R u96 (R u94 Z1541 94) 96),(R Z2484 u128 128),Z3458⟩,⟨Z632,(R u100 Z1863 100),(R u100 (R u84 Z2692 84) 100),Z3782⟩,⟨Z883,Z2117,Z2888,Z3938⟩⟩,⟨⟨⟨Z293,Z4060,Z293,Z293⟩,(R u121 Z1279 121),Z2359,(R Z3261 u128 128)⟩,⟨⟨Z488,Z4167,Z488,Z488⟩,(R u96 Z1588 96),Z2541,Z3578⟩,⟨(R u7 Z713 7),(R u101 Z1896 101),Z2762,Z3840⟩,⟨Z932,(R Z2169 u122 122),(R u121 Z2935 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R u84 Z1022 84) u88 88) u92 92),Z2230,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z364 71),Z4102,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1384,Z2406,Z3333⟩,⟨Z538,Z1730,Z2601,Z3699⟩,⟨Z791,(R u37 (R u7 Z1973 7) 37),Z2797,Z3892⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u94 Z1122 94),(R Z2272 u124 124),(R u57 Z3123 57)⟩,⟨⟨Z440,Z4131,Z440,Z440⟩,(R Z1472 u30 30),(R u64 Z2445 64),Z3428⟩,⟨(R Z593 u92 92),(R Z1788 u36 36),(R u60 Z2649 60),Z3753⟩,⟨(R u65 Z843 65),(R u57 Z2067 57),Z2841,Z3924⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4044,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u57 Z1245 57),Z2335,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z472,Z4149,Z472,Z472⟩,Z1564,Z2488,Z3501⟩,⟨Z652,(R u100 Z1868 100),Z2722,Z3787⟩,⟨(R u84 Z894 84),(R Z2141 u58 58),(R (R Z2909 u88 88) u128 128),Z3943⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4081,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1310 u30 30) u58 58),Z2367,(R u64 (R u60 Z3269 60) 64)⟩,⟨Z494,Z1594,(R Z2563 u58 58),Z3593⟩,⟨(R u7 Z725 7),(R u101 (R Z1904 u69 69) 101),Z2771,Z3859⟩,⟨(R u84 Z944 84),Z2193,(R u121 Z2939 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4009,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1032,(R u60 Z2239 60),(R u121 Z3040 121)⟩,⟨⟨(R Z386 u88 88),Z4117,(R Z386 u88 88),(R Z386 u88 88)⟩,(R Z1389 u92 92),Z2412,Z3341⟩,⟨Z545,(R u100 Z1749 100),Z2616,Z3710⟩,⟨(R u96 Z798 96),(R u101 (R u71 Z1999 71) 101),Z2803,Z3902⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,(R u7 Z1146 7),(R u37 Z2291 37),(R u121 Z3137 121)⟩,⟨⟨Z452,Z4135,Z452,Z452⟩,(R u96 (R u94 Z1528 94) 96),Z2468,Z3436⟩,⟨(R Z597 u92 92),(R u100 Z1846 100),(R u100 Z2676 100),Z3759⟩,⟨(R u65 Z851 65),(R u57 Z2080 57),Z2853,Z3928⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4049,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u57 Z1253 57),Z2342,Z3251⟩,⟨⟨Z478,Z4154,Z478,Z478⟩,(R Z1577 u32 32),Z2511,Z3564⟩,⟨(R u94 Z690 94),(R u37 Z1879 37),(R u101 Z2736 101),Z3805⟩,⟨(R u84 Z903 84),Z2148,(R u57 Z2921 57),Z3950⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4088,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1314 u30 30) u58 58),Z2371,(R u64 (R u60 Z3281 60) 64)⟩,⟨Z503,(R u96 (R u94 Z1635 94) 96),Z2574,Z3632⟩,⟨(R u71 Z745 71),(R u101 Z1932 101),Z2781,Z3864⟩,⟨(R u84 Z950 84),Z2201,(R u121 Z2943 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4013,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1075 u69 69),Z2253,(R u60 (R Z3076 u58 58) 60)⟩,⟨⟨(R u1 Z398 1),Z4121,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1393,Z2420,Z3384⟩,⟨Z570,(R u100 Z1753 100),Z2641,Z3716⟩,⟨(R u96 Z803 96),(R u100 Z2049 100),Z2807,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4033,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1172 71),(R u101 Z2307 101),(R u121 Z3144 121)⟩,⟨⟨Z456,Z4140,Z456,Z456⟩,(R u96 (R u94 Z1537 94) 96),Z2476,Z3445⟩,⟨Z605,(R u100 Z1857 100),(R u100 (R u84 Z2683 84) 100),Z3775⟩,⟨Z871,(R u121 Z2100 121),Z2859,Z3932⟩⟩,⟨⟨⟨Z247,Z4056,Z247,Z247⟩,(R u121 Z1271 121),Z2349,Z3257⟩,⟨⟨Z483,Z4160,Z483,Z483⟩,(R u96 Z1583 96),(R u121 Z2525 121),Z3570⟩,⟨(R u94 Z698 94),(R u101 Z1890 101),Z2748,Z3825⟩,⟨Z910,(R Z2164 u122 122),(R u57 Z2926 57),Z3954⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4092,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u94 Z1331 94),Z2376,Z3319⟩,⟨Z522,(R u37 (R u1 Z1677 1) 37),Z2586,Z3645⟩,⟨Z754,(R u101 Z1937 101),Z2788,Z3874⟩,⟨Z969,Z2220,(R u60 (R u57 Z3000 57) 60),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3999,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u84 Z1019 84) u88 88),(R u60 Z2226 60),(R u57 Z3013 57)⟩,⟨⟨(R u7 Z339 7),Z4099,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1364,Z2381,Z3327⟩,⟨Z531,(R u101 (R u65 Z1704 65) 101),(R Z2593 u122 122),Z3665⟩,⟨(R Z782 u32 32),Z1957,Z2794,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1102 u30 30),Z2262,(R u57 Z3116 57)⟩,⟨⟨(R u65 Z422 65),Z4128,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1447,Z2434,Z3408⟩,⟨Z577,Z1763,Z2646,Z3733⟩,⟨(R u1 Z823 1),Z2057,Z2836,Z3921⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,(R u57 Z1239 57),Z2325,Z3192⟩,⟨⟨Z467,Z4146,Z467,Z467⟩,(R u96 (R u94 Z1542 94) 96),(R Z2485 u128 128),Z3469⟩,⟨Z644,(R u100 Z1865 100),Z2700,Z3783⟩,⟨Z884,Z2122,Z2897,Z3939⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4061,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u121 Z1280 121),Z2361,(R Z3262 u128 128)⟩,⟨Z490,(R u96 Z1589 96),Z2544,Z3579⟩,⟨(R u7 Z716 7),(R u101 Z1898 101),Z2764,Z3841⟩,⟨Z935,Z2170,(R u121 Z2936 121),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,(R u60 Z2233 60),(R u121 Z3037 121)⟩,⟨⟨(R u71 Z365 71),Z4114,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1385,Z2408,Z3335⟩,⟨Z540,Z1732,Z2604,Z3706⟩,⟨(R u96 Z794 96),(R u37 (R u7 Z1974 7) 37),Z2799,Z3896⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4025,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1125 u88 88),Z2276,(R u57 Z3124 57)⟩,⟨⟨Z443,Z4132,Z443,Z443⟩,(R u94 Z1475 94),Z2457,Z3430⟩,⟨Z594,(R u100 Z1799 100),(R u60 Z2652 60),Z3754⟩,⟨(R u65 Z845 65),(R u57 Z2070 57),Z2843,Z3925⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4045,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u57 Z1248 57),Z2336,Z3211⟩,⟨⟨Z473,Z4151,Z473,Z473⟩,Z1565,(R u57 Z2490 57),Z3505⟩,⟨Z659,(R u100 Z1869 100),(R u101 Z2729 101),Z3789⟩,⟨Z899,(R Z2143 u58 58),(R (R Z2910 u88 88) u128 128),Z3944⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4083,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1311 u30 30) u58 58),Z2368,(R u64 (R u60 Z3270 60) 64)⟩,⟨Z496,Z1597,(R Z2565 u58 58),Z3610⟩,⟨(R u71 Z736 71),Z1905,Z2772,Z3860⟩,⟨(R u84 Z945 84),Z2194,(R u121 Z2940 121),Z3966⟩⟩⟩,⟨⟨⟨⟨Z35,Z4010,Z35,Z35⟩,Z1062,(R u60 Z2242 60),(R u121 Z3041 121)⟩,⟨⟨Z387,Z4118,Z387,Z387⟩,(R Z1390 u92 92),Z2414,Z3351⟩,⟨Z546,(R u100 Z1750 100),Z2618,Z3712⟩,⟨(R u96 Z800 96),(R u101 (R u71 Z2000 71) 101),Z2804,Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4029,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1167 71),(R u37 Z2294 37),(R u121 Z3138 121)⟩,⟨⟨Z453,Z4136,Z453,Z453⟩,(R u96 (R u94 Z1529 94) 96),Z2470,Z3437⟩,⟨(R Z598 u92 92),(R u100 Z1848 100),(R u84 Z2677 84),Z3762⟩,⟨Z859,Z2086,Z2855,Z3929⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4052,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u57 Z1254 57),Z2346,Z3253⟩,⟨⟨Z480,Z4156,Z480,Z480⟩,(R u96 Z1580 96),(R u121 Z2516 121),Z3566⟩,⟨(R u94 Z695 94),(R u37 Z1880 37),(R u101 Z2738 101),Z3820⟩,⟨(R u84 Z904 84),Z2150,(R u57 Z2922 57),Z3951⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4089,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 Z1319 94),Z2372,(R u64 (R Z3288 u32 32) 64)⟩,⟨Z512,(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),Z2577,Z3633⟩,⟨(R u71 Z748 71),(R u101 Z1933 101),Z2783,Z3866⟩,⟨(R u84 Z952 84),Z2217,(R u121 Z2944 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,(R u100 Z2254 100),Z3105⟩,⟨⟨Z410,Z4122,Z410,Z410⟩,Z1397,Z2424,Z3385⟩,⟨Z571,(R u100 Z1754 100),Z2642,Z3718⟩,⟨(R u96 Z804 96),Z2051,Z2819,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4034,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1174 71),(R u101 Z2310 101),(R u121 Z3149 121)⟩,⟨⟨Z457,Z4141,Z457,Z457⟩,(R u96 (R u94 Z1538 94) 96),Z2479,Z3446⟩,⟨Z609,(R u100 Z1859 100),(R u100 Z2685 100),Z3776⟩,⟨Z873,(R u121 Z2102 121),(R u64 Z2870 64),Z3935⟩⟩,⟨⟨⟨Z261,Z4057,Z261,Z261⟩,(R u121 Z1274 121),Z2353,(R Z3258 u128 128)⟩,⟨⟨Z484,Z4161,Z484,Z484⟩,(R u96 Z1584 96),(R u121 Z2529 121),Z3572⟩,⟨Z700,(R u101 Z1891 101),Z2753,Z3830⟩,⟨Z915,(R Z2166 u122 122),(R u57 Z2927 57),Z3955⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4093,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1338 u92 92) u122 122),Z2377,Z3321⟩,⟨Z523,(R u37 (R u1 Z1678 1) 37),(R Z2588 u122 122),Z3647⟩,⟨Z758,(R u101 Z1938 101),Z2790,Z3875⟩,⟨(R u84 Z999 84),Z2221,(R u60 (R u57 Z3001 57) 60),Z3975⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401384 ok2401384)
