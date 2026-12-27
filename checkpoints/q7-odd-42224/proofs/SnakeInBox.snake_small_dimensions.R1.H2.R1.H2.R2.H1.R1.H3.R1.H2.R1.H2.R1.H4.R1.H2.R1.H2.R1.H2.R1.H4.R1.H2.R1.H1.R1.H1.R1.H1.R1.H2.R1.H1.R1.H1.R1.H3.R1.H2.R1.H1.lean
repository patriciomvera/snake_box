import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2296173 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 98966247473176) (lf 286725) (lf 286725)) (lf 106113677893785) (lf 811075) (lf 7986798679)) (node (node (lf 918828892453707908) (lf 12482797626) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994520702001000833058) (lf 5704933395) (lf 3293443)) (node (lf 99516339626117) (lf 3959857203) (lf 6241869909) (lf 3506487)) (node (lf 32437539397651) (lf 1126004372998013082) (lf 15906726115) (lf 3408231))) (node (node (node (lf 872488965) (lf 102265050841116) (lf 872488965) (lf 872488965)) (lf 15235063971) (lf 116561454579844) (lf 8523833403)) (node (node (lf 1187857) (lf 16913006656) (lf 1187857) (lf 1187857)) (lf 11068532859376786243596) (lf 1531274456545771540) (lf 3211535)) (node (lf 47830836371475) (lf 12550824083) (lf 1135028616763637916) (lf 3522881)) (node (lf 88521223397525) (lf 69823216672815) (lf 139104127393965) (lf 3359091))) (node (node (node (lf 7231862348606289805445) (lf 13087637548) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185315) (lf 1925325) (lf 1153060609606910172)) (node (node (lf 14161191059) (lf 14362001487) (lf 14161191059) (lf 14161191059)) (lf 4228259887) (lf 12618104422856248672278) (lf 3522841)) (node (lf 7895918115861830975622) (lf 34638441930791) (lf 23623090268) (lf 3391829)) (node (lf 4228112407) (lf 140200551866543) (lf 7449976881) (lf 3539327))) (node (node (node (lf 9731907717) (lf 117659824472116) (lf 9731907717) (lf 9731907717)) (lf 12282355879) (lf 13758931085) (lf 9445881521099734106302)) (node (node (lf 46732801155093) (lf 17046683750) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 1794139) (lf 3195179)) (node (lf 88520954929301) (lf 31339772813337) (lf 195720318058532) (lf 3318163)) (node (lf 35736342749209) (lf 1441187619047669792) (lf 679987) (lf 1105987)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201096216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 864779649745649816) (lf 1859779) (lf 2023639)) (node (node (lf 385055) (lf 116560715481146) (lf 385055) (lf 385055)) (lf 129205167038635) (lf 14430150867) (lf 3449251)) (node (lf 6641530511650192507012) (lf 3691405347) (lf 6241755165) (lf 3440955)) (node (lf 10404369013426501148690) (lf 35738356244535) (lf 16040943787) (lf 3539303))) (node (node (node (lf 4630618117) (lf 10469629980) (lf 4630618117) (lf 4630618117)) (lf 12013887651) (lf 963883583311200390) (lf 17114833147)) (node (node (lf 3288473609) (lf 14227767363) (lf 3288473609) (lf 3288473609)) (lf 130303739125901) (lf 121510599237843) (lf 3326223)) (node (lf 84023517438318590189256710) (lf 31339638464533) (lf 8523604059) (lf 3408201)) (node (lf 121506840682637) (lf 106115691405495) (lf 1957999) (lf 3252619))) (node (node (node (lf 319495) (lf 117659287601196) (lf 319495) (lf 319495)) (lf 11611185285) (lf 1925315) (lf 140754468831452)) (node (node (lf 7748434236364146507923) (lf 2064463) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468967) (lf 119311441748119) (lf 3326235)) (node (lf 13745439023113) (lf 93696104703966975552176150) (lf 23623090208) (lf 3539285)) (node (lf 10805829787) (lf 9371810785588751548590) (lf 202317522370608) (lf 10470088732))) (node (node (node (lf 1155085) (lf 102266795671606) (lf 1155085) (lf 1155085)) (lf 11879637129) (lf 8707854109071898083468) (lf 9408965512754617893054)) (node (lf 86321931657363) (lf 4362477613) (lf 8255168603) (lf 3457325)) (node (lf 119307817394327) (lf 34638576050203) (lf 13208400242012121219110) (lf 3440993)) (node (lf 35736342732817) (lf 141300197744817) (lf 2023635) (lf 14227767303)))) (node (node (node (node (lf 1597573) (lf 116558433779736) (lf 1597573) (lf 1597573)) (lf 1335331) (lf 696389) (lf 16577650871)) (node (node (lf 1433745) (lf 139650460008506) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 14430134419) (lf 3547567)) (node (lf 7822230220957683957892) (lf 12282405043) (lf 139103053766813) (lf 3277119)) (node (lf 981871590655615122) (lf 35738356211759) (lf 893035) (lf 3285391))) (node (node (node (lf 10000343173) (lf 10469818396) (lf 10000343173) (lf 10000343173)) (lf 29140078338083) (lf 180324605132808) (lf 17114816747)) (node (node (lf 7674638256168252833928) (lf 835651) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062946280693907620) (lf 990910679573217428) (lf 3227927)) (node (lf 118207768879251) (lf 1387137825643986964) (lf 52232909938719) (lf 3539273)) (node (lf 990878240020267148) (lf 106115691372719) (lf 7449927727) (lf 3277179))) (node (node (node (lf 1368199) (lf 100067638165556) (lf 1368199) (lf 1368199)) (lf 1368103) (lf 6241755205) (lf 14093884496544902529118)) (node (node (lf 46730922074131) (lf 117661971955796) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 9076770979996205891734) (lf 3440927)) (node (lf 31338296188949) (lf 105015642742935) (lf 811043) (lf 3473751)) (node (lf 10671579287) (lf 9371806279240076607646) (lf 974947) (lf 12080701492))) (node (node (node (lf 9887797112474236461060) (lf 12214460470) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1351817) (lf 1712335) (lf 17249050817)) (node (lf 117108525670547) (lf 106114751783085) (lf 14967087323) (lf 3424565)) (node (lf 119307817394313) (lf 11585104749883086422042) (lf 7449976939) (lf 3539297)) (node (lf 2214797329) (lf 140750441922736) (lf 1859795) (lf 835591)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 6644129827) (lf 5704818693) (lf 17181884632)) (node (node (lf 1433759) (lf 13893107776) (lf 1433759) (lf 1433759)) (lf 11068262641749675245580) (lf 51132995624981) (lf 3227913)) (node (lf 47830433718291) (lf 12550856883) (lf 139103053652125) (lf 3408193)) (node (lf 51129505521685) (lf 69823350956063) (lf 892973) (lf 3457393))) (node (node (node (lf 13221601413) (lf 100067101294636) (lf 13221601413) (lf 13221601413)) (lf 3557138469) (lf 12175328519692063703106) (lf 16846119099)) (node (node (lf 82814444134824463330082835) (lf 17046683715) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1062946280693858444) (lf 1761367) (lf 3408153)) (node (lf 100615985488019) (lf 99517749035156) (lf 140202699579551) (lf 3260747)) (node (lf 4228128799) (lf 140200686117023) (lf 140203773485231) (lf 3408255))) (node (node (node (lf 1677795333) (lf 13087703092) (lf 1677795333) (lf 1677795333)) (lf 10846928735012479320070) (lf 14832771277) (lf 14093884494345342271550)) (node (node (lf 29139004497941) (lf 14362132566) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 119311441764505) (lf 3227943)) (node (lf 10330428900450345598996) (lf 1107986125593821334) (lf 7315431461) (lf 3178845)) (node (lf 14966579351) (lf 35738356162593) (lf 1007699) (lf 12483354682))) (node (node (node (lf 95118293082253) (lf 12214648886) (lf 95118293082253) (lf 95118293082253)) (lf 32438747504683) (lf 14027440332) (lf 3227907)) (node (lf 117108525703317) (lf 106114751766673) (lf 14967070931) (lf 3359031)) (node (lf 972865490711134344) (lf 105015911211163) (lf 7449960491) (lf 3457381)) (node (lf 88521357631641) (lf 1597507) (lf 2023543) (lf 17046683655))))) (node (node (node (node (node (lf 286727) (lf 100065759117336) (lf 286727) (lf 286727)) (lf 106113677893777) (lf 1614019) (lf 7986798647)) (node (node (lf 139271) (lf 13087752250) (lf 139271) (lf 139271)) (lf 10994736881380318601250) (lf 6107619411) (lf 3326211)) (node (lf 117108525670533) (lf 3557187619) (lf 6241869853) (lf 3522871)) (node (lf 50031738724379) (lf 1126002723126591642) (lf 15906726059) (lf 3424615))) (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (lf 11476983971) (lf 1630279) (lf 8255266875)) (node (node (lf 1140957193) (lf 139650862661696) (lf 1140957193) (lf 1140957193)) (lf 97318390292645) (lf 1531270608053633044) (lf 3244303)) (node (lf 47832446984211) (lf 6863008549520194945170) (lf 1135028616360984732) (lf 3547567)) (node (lf 121506840682651) (lf 69823216672799) (lf 138554371817644) (lf 3391859))) (node (node (node (lf 1105927) (lf 11543371820) (lf 1105927) (lf 1105927)) (lf 12148056227) (lf 1794255) (lf 140754468946156)) (node (node (lf 10403111059) (lf 14362992726) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 12618104419007622332438) (lf 3195163)) (node (lf 7896026205551489900678) (lf 34638307581975) (lf 193520355475488) (lf 3424597)) (node (lf 6375596055) (lf 140200551866527) (lf 24696963180) (lf 10200743943))) (node (node (node (lf 10268778629) (lf 12080431156) (lf 10268778629) (lf 10268778629)) (lf 819750800901554310) (lf 15906611405) (lf 9445881521099733975230)) (node (node (lf 29139004465157) (lf 17047715966) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622125) (lf 6376104027) (lf 3375405)) (node (lf 84122774184073) (lf 35737953558553) (lf 65428391780423) (lf 3342687)) (node (lf 4362346527) (lf 1441187619047604256) (lf 13651140118577370775602) (lf 1597575)))) (node (node (node (node (lf 1106053) (lf 13087473688) (lf 1106053) (lf 1106053)) (lf 864779649745649808) (lf 1613893) (lf 2023607)) (node (node (lf 9961593105864873607174) (lf 117660227125306) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102816082649251) (lf 14698586323) (lf 3482023)) (node (lf 7822122132367603810436) (lf 3691405331) (lf 12839352759550854397980) (lf 3506491)) (node (lf 102815008792731) (lf 35738356244527) (lf 15772442795) (lf 3391851))) (node (node (node (lf 4630814725) (lf 13892812828) (lf 4630814725) (lf 4630814725)) (lf 15235113123) (lf 113263053914246) (lf 16980599019)) (node (node (lf 10805715085) (lf 14228676692) (lf 10805715085) (lf 10805715085)) (lf 130304007577765) (lf 121510599237781) (lf 3391763)) (node (lf 84023517546408279781031942) (lf 1387139475112869924) (lf 8523604055) (lf 3424585)) (node (lf 720662262378037388) (lf 106115691405487) (lf 7449960551) (lf 3449251))) (node (node (node (lf 581639) (lf 11543560236) (lf 581639) (lf 581639)) (lf 12148056197) (lf 1925339) (lf 2089087)) (node (node (lf 1220629) (lf 2064591) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 122610110881943) (lf 3391773)) (node (lf 31337759301653) (lf 93696104730989123407757334) (lf 23623073824) (lf 3359063)) (node (lf 10805829783) (lf 9371810785588751548574) (lf 24696963120) (lf 11543085063))) (node (node (node (lf 24740957921293) (lf 105565330604086) (lf 24740957921293) (lf 24740957921293)) (lf 1450151) (lf 647239) (lf 17249067261)) (node (lf 99516071190675) (lf 3288702993) (lf 6376087579) (lf 3522861)) (node (lf 119307280507017) (lf 11585104751532957909034) (lf 13208400238163494748198) (lf 3473761)) (node (lf 2214830097) (lf 141300197744801) (lf 2023603) (lf 14228185172)))) (node (node (node (node (lf 1204359) (lf 117657945423896) (lf 1204359) (lf 1204359)) (lf 2617548835) (lf 5704818693) (lf 2105591)) (node (node (lf 1695889) (lf 12885450816) (lf 1695889) (lf 1695889)) (lf 1053944579064422562) (lf 14698569875) (lf 3383707)) (node (lf 7822230220957885309060) (lf 12550840499) (lf 139103053717709) (lf 3326271)) (node (lf 981886983952629915) (lf 35738356211743) (lf 7315742765) (lf 3375473))) (node (node (node (lf 11074084997) (lf 16912711708) (lf 11074084997) (lf 11074084997)) (lf 3020202019) (lf 22012280840) (lf 17114816731)) (node (node (lf 1543675923) (lf 1597542) (lf 1543675923) (lf 1543675923)) (lf 8707655931444491223180) (lf 972894631594852500) (lf 3277079)) (node (lf 100615985504407) (lf 1387139475112755220) (lf 105785658223678075989245982) (lf 3162443)) (node (lf 990879889489035404) (lf 106115691372703) (lf 8523735087) (lf 3416479))) (node (node (node (lf 1630343) (lf 102266661453876) (lf 1630343) (lf 1630343)) (lf 30239724199971) (lf 5167947789) (lf 14093884496544902529086)) (node (node (lf 29139004465171) (lf 14227914836) (lf 29139004465171) (lf 29139004465171)) (lf 16040468655) (lf 9076798002144061472918) (lf 3178785)) (node (lf 31337759285257) (lf 855784546461073558) (lf 7181492323) (lf 3490135)) (node (lf 12819095707) (lf 1581121) (lf 974931) (lf 12214255623))) (node (node (node (lf 9887797121270329483268) (lf 13893025846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1450121) (lf 1695943) (lf 141304291885248)) (node (lf 117110136283283) (lf 12953460911) (lf 14832853203) (lf 3473717)) (node (lf 720660063086346376) (lf 94905178124557991190806554) (lf 7315742763) (lf 3375461)) (node (lf 4362346521) (lf 140750441922720) (lf 1859763) (lf 1106022)))) (node (node (node (node (lf 1597603) (lf 94568469331996) (lf 1597603) (lf 1597603)) (lf 87650737709102135901454371) (lf 117111747289221) (lf 2056315)) (node (node (lf 1695903) (lf 116561118134336) (lf 1695903) (lf 1695903)) (lf 11068532859376786292772) (lf 46734814781461) (lf 3178765)) (node (lf 30238650343447) (lf 12282388643) (lf 1135028616763703500) (lf 3440961)) (node (lf 10478164982626875818004) (lf 69823216705591) (lf 7315497005) (lf 3482023))) (node (node (node (lf 11074183301) (lf 102266124582956) (lf 11074183301) (lf 11074183301)) (lf 3020201989) (lf 1695949) (lf 141304224768237)) (node (node (lf 10134659219) (lf 17047249022) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 65427317907527) (lf 3424537)) (node (lf 118209782145171) (lf 99517749035156) (lf 1004422578034032798) (lf 3342667)) (node (lf 2080595991) (lf 105015911309487) (lf 139654017663182) (lf 3441023))) (node (node (node (lf 1677860873) (lf 12080242740) (lf 1677860873) (lf 1677860873)) (lf 10847144907794593103878) (lf 15906513101) (lf 141304358985951)) (node (node (lf 46731190542357) (lf 16913186902) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 14564384921) (lf 3260711)) (node (lf 10330428896601853558792) (lf 1107989974220062870) (lf 195720318304324) (lf 3277149)) (node (lf 14966841503) (lf 35737953509409) (lf 1007667) (lf 12885426183))) (node (node (node (lf 112711552868493) (lf 16912924726) (lf 112711552868493) (lf 112711552868493)) (lf 32438613270563) (lf 1728595) (lf 3252619)) (node (lf 99516071190661) (lf 12953460881) (lf 14967070875) (lf 3408183)) (node (lf 972865490711117960) (lf 855786745484361882) (lf 7181459499) (lf 3506533)) (node (lf 106113677910173) (lf 565315) (lf 8523800679) (lf 17046757502))))) (node (node (node (node (node (lf 286739) (lf 102264782405656) (lf 286739) (lf 286739)) (lf 106113677861009) (lf 1630403) (lf 7986667575)) (node (node (lf 253969) (lf 12482895930) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 5839151123) (lf 3350935)) (node (lf 117110136348821) (lf 3557187603) (lf 6241820749) (lf 3359035)) (node (lf 10404368998033204142098) (lf 9224227823600260169882) (lf 16040943843) (lf 3457383))) (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 12013854883) (lf 6912925767) (lf 8255135803)) (node (node (lf 3288473613) (lf 1597519) (lf 3288473613) (lf 3288473613)) (lf 130304007577771) (lf 12544200348022960848916) (lf 3260687)) (node (lf 47832447049751) (lf 1482805) (lf 1826911) (lf 3342663)) (node (lf 121506572230805) (lf 96111964126363120197550110) (lf 130307833036972) (lf 3424627))) (node (node (node (lf 73735) (lf 13892943916) (lf 73735) (lf 73735)) (lf 99517413499043) (lf 1925327) (lf 140754468946140)) (node (node (lf 14161207443) (lf 835663) (lf 14161207443) (lf 14161207443)) (lf 7449468971) (lf 12618104422856248573974) (lf 3244315)) (node (lf 7896026205551422750854) (lf 93696104730989123407855654) (lf 193520355475488) (lf 3473749)) (node (lf 6375858207) (lf 140200551833775) (lf 202317522370608) (lf 10201653272))) (node (node (node (lf 10268844169) (lf 16912908340) (lf 10268844169) (lf 10268844169)) (lf 11208532105) (lf 14832738445) (lf 9445881521099197104318)) (node (lf 46732801187861) (lf 4362477615) (lf 6241869907) (lf 3391789)) (node (lf 119307280507029) (lf 35737953542169) (lf 61029808136231) (lf 3375457)) (node (lf 35736342732825) (lf 11806208975238511067168) (lf 2056439) (lf 1105999)))) (node (node (node (node (lf 1204357) (lf 10201194520) (lf 1204357) (lf 1204357)) (lf 864779649745617040) (lf 5704884293) (lf 17114783959)) (node (node (lf 1187975) (lf 12483084346) (lf 1187975) (lf 1187975)) (lf 129205167055019) (lf 14295916691) (lf 3514795)) (node (lf 7822230220957885309074) (lf 3959840803) (lf 139103053766869) (lf 3522875)) (node (lf 102814874558611) (lf 35738356244511) (lf 9224444023324234498218) (lf 3441003))) (node (node (node (lf 78582687194285503361908741) (lf 116558702215196) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8338730055520019054755) (lf 4765294601) (lf 16980599003)) (node (node (lf 10805715081) (lf 14362001475) (lf 10805715081) (lf 10805715081)) (lf 130303739076749) (lf 119311307415701) (lf 3522835)) (node (lf 87421443301523) (lf 1387139475112869908) (lf 6376054815) (lf 3457353)) (node (lf 990879889489084564) (lf 106115691405471) (lf 8523735147) (lf 3187075))) (node (node (node (lf 1122439) (lf 16912842796) (lf 1122439) (lf 1122439)) (lf 99517413499013) (lf 1053962173398220994) (lf 69827243663455)) (node (node (lf 15944596496403) (lf 17046683727) (lf 15944596496403) (lf 15944596496403)) (lf 11879702699) (lf 9076798002144061571270) (lf 3490077)) (node (lf 18143619768329) (lf 105015642841255) (lf 843875) (lf 3408215)) (node (lf 12819112095) (lf 9371810785588751483038) (lf 24696946736) (lf 11543830572))) (node (node (node (lf 24740957888517) (lf 12214362166) (lf 24740957888517) (lf 24740957888517)) (lf 1368201) (lf 778319) (lf 141304359002305)) (node (lf 117108257235091) (lf 4362477585) (lf 6107586587) (lf 3375413)) (node (lf 88520954912905) (lf 11585104751532957909018) (lf 108203214782563297027211302) (lf 3490145)) (node (lf 4362346525) (lf 141300197630113) (lf 2056403) (lf 14362001415)))) (node (node (node (node (lf 1335431) (lf 10201382936) (lf 1335431) (lf 1335431)) (lf 2885984291) (lf 565253) (lf 2023641)) (node (node (lf 1302663) (lf 13087801408) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 8043744303020015894674) (lf 3178761)) (node (lf 1237015) (lf 12148170915) (lf 121510330736797) (lf 3350935)) (node (lf 981886983952621714) (lf 69823350956087) (lf 7315742765) (lf 3408241))) (node (node (node (lf 13221568645) (lf 139648446742556) (lf 13221568645) (lf 13221568645)) (lf 3557072931) (lf 22012264456) (lf 17114816699)) (node (node (lf 5570207763) (lf 2064451) (lf 5570207763) (lf 5570207763)) (lf 1062946280693907596) (lf 990909030104334484) (lf 3326231)) (node (lf 118208171548823) (lf 12148162724) (lf 140202699612375) (lf 3195211)) (node (lf 1302559) (lf 140200686117047) (lf 69826438324327) (lf 3359103))) (node (node (node (lf 1122313) (lf 105565196386356) (lf 1122313) (lf 1122313)) (lf 56628540137507) (lf 7315628109) (lf 14093884496544902398014)) (node (node (lf 46732801122323) (lf 16913170516) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 9076798001593970114710) (lf 3391779)) (node (lf 31338296188937) (lf 1107989974220161190) (lf 15772442787) (lf 3539287)) (node (lf 14966579355) (lf 35738356228145) (lf 974899) (lf 12214919222))) (node (node (node (lf 86321394720901) (lf 116560447045686) (lf 86321394720901) (lf 86321394720901)) (lf 96768164659336) (lf 1827023) (lf 3187075)) (node (lf 86321931657349) (lf 12953460909) (lf 16846135515) (lf 3506485)) (node (lf 972865490711134356) (lf 105015911276715) (lf 7449960547) (lf 3391845)) (node (lf 4362346513) (lf 1153027620231053472) (lf 1728691) (lf 2064391)))) (node (node (node (node (lf 873787397950718084) (lf 98966515908636) (lf 873787397950718084) (lf 873787397950718084)) (lf 11208532131) (lf 116561924366530) (lf 8523833451)) (node (node (lf 1695919) (lf 117660629778496) (lf 1695919) (lf 1695919)) (lf 11068532859376786292748) (lf 51132995510293) (lf 3195149)) (node (lf 47830836387863) (lf 12282388627) (lf 995415378645057692) (lf 3473729)) (node (lf 10478164980977407000588) (lf 69823216705583) (lf 7315497005) (lf 3506545))) (node (node (node (lf 13221666949) (lf 105564659515436) (lf 13221666949) (lf 13221666949)) (lf 3557072901) (lf 1679555) (lf 141304224768221)) (node (node (lf 10403094675) (lf 14227767375) (lf 10403094675) (lf 10403094675)) (lf 3288719403) (lf 65427317907479) (lf 3473689)) (node (lf 118209782210711) (lf 12148048020) (lf 1144036915530023070) (lf 3277139)) (node (lf 4228112411) (lf 105015911309471) (lf 131407344681134) (lf 3473791))) (node (node (node (lf 9739988966106397196292) (lf 13893009460) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11745419427) (lf 14832738501) (lf 141304358756543)) (node (node (lf 29138736029701) (lf 139652339056726) (lf 29138736029701) (lf 29138736029701)) (lf 16040583343) (lf 14564368537) (lf 3309863)) (node (lf 10330428900450345598984) (lf 9076653868811560468630) (lf 195720318304292) (lf 3211615)) (node (lf 1318945) (lf 11806208975238511067168) (lf 811091) (lf 12886007872))) (node (node (node (lf 95118293049477) (lf 139650191573046) (lf 95118293049477) (lf 95118293049477)) (lf 58826892337187) (lf 5839167571) (lf 3260675)) (node (lf 117108257235077) (lf 1466419) (lf 9224371956933029675162) (lf 3424567)) (node (lf 1269787) (lf 1126004372998078634) (lf 109412288176133265261609002) (lf 3539301)) (node (lf 106113677910169) (lf 581699) (lf 8523800663) (lf 85772107743256))))) (node (node (node (node (node (lf 548899) (lf 105563317338136) (lf 548899) (lf 548899)) (lf 725166411895472272) (lf 1728707) (lf 2089207)) (node (node (lf 647185) (lf 13893058618) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 102157552558725185994768402) (lf 3416479)) (node (lf 117110136283269) (lf 3959873587) (lf 6241820701) (lf 3391803)) (node (lf 10404369013426501156891) (lf 1564735) (lf 16846282987) (lf 3506535))) (node (node (node (lf 2483134469) (lf 13087506460) (lf 2483134469) (lf 2483134469)) (lf 15235080355) (lf 98531217821735768159698950) (lf 13946306040904549089338)) (node (node (lf 2214731785) (lf 1695939) (lf 2214731785) (lf 2214731785)) (lf 130303739125925) (lf 1531274456545656852) (lf 3293455)) (node (lf 84022336846697872777953286) (lf 29140480991253) (lf 6376087639) (lf 3375433)) (node (lf 121506572230797) (lf 96114251522628260181950494) (lf 138554371571884) (lf 3506547))) (node (node (node (lf 188423) (lf 116559775957036) (lf 188423) (lf 188423)) (lf 12148121765) (lf 1794243) (lf 139105000063196)) (node (node (lf 14161240211) (lf 1695846) (lf 14161240211) (lf 14161240211)) (lf 4228243495) (lf 122610110882003) (lf 3277083)) (node (lf 1253401) (lf 93696104730989123407855638) (lf 193520355475488) (lf 3490133)) (node (lf 86441664369572614550798358) (lf 140200551833759) (lf 202317522370608) (lf 10469212167))) (node (node (node (lf 684626317392527492) (lf 139650057355316) (lf 684626317392527492) (lf 684626317392527492)) (lf 1368229) (lf 15906480269) (lf 9445881518900173848766)) (node (lf 46732801122309) (lf 35737416605713) (lf 6241869851) (lf 3440941)) (node (lf 88520954929289) (lf 1531963) (lf 13208400242012121219142) (lf 3408225)) (node (lf 2214830105) (lf 1441187618644951072) (lf 2023651) (lf 1695879)))) (node (node (node (node (lf 1335429) (lf 13892780056) (lf 1335429) (lf 1335429)) (lf 864779649611399312) (lf 630853) (lf 17114783927)) (node (node (lf 1302673) (lf 16912957498) (lf 1302673) (lf 1302673)) (lf 129205167022243) (lf 14698602707) (lf 3522821)) (node (lf 7822230218758660702340) (lf 3959840787) (lf 121510733455517) (lf 3244351)) (node (lf 120409073885339) (lf 69823350956091) (lf 1941613) (lf 3457387))) (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (lf 1351717) (lf 22012280900) (lf 16980598971)) (node (node (lf 11879587985) (lf 14362894422) (lf 11879587985) (lf 11879587985)) (lf 792728653582860428) (lf 990910679573217476) (lf 3211543)) (node (lf 100615582834835) (lf 11363446580124630417428) (lf 8523603999) (lf 3490121)) (node (lf 990879889489084556) (lf 140200686117051) (lf 8523735143) (lf 3219847))) (node (node (node (lf 1237127) (lf 139649520484396) (lf 1237127) (lf 1237127)) (lf 810742502000967812) (lf 1679437) (lf 69826438225983)) (node (node (lf 29138736029715) (lf 17047347326) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 8191327264458147414166) (lf 3522845)) (node (lf 31337759301641) (lf 100617327796375) (lf 876643) (lf 3424599)) (node (lf 14966595743) (lf 9371810785588483047582) (lf 1007735) (lf 12080021511))) (node (node (node (lf 42334217674757) (lf 13087719478) (lf 42334217674757) (lf 42334217674757)) (lf 1450149) (lf 909391) (lf 17249067201)) (node (lf 99516339626131) (lf 11879702701) (lf 104576584825608357357961242) (lf 3391797)) (node (lf 119307817394325) (lf 11585104751532957843482) (lf 1925227) (lf 3514795)) (node (lf 35736342700049) (lf 106115624206496) (lf 2056371) (lf 14362402902)))) (node (node (node (node (lf 1335443) (lf 16912678936) (lf 1335443) (lf 1335443)) (lf 2886000675) (lf 5704884293) (lf 2105561)) (node (node (lf 1433735) (lf 12885549120) (lf 1433735) (lf 1433735)) (lf 59926403915789) (lf 1744981) (lf 3211529)) (node (lf 30238247673875) (lf 12148170899) (lf 139103053717661) (lf 3375425)) (node (lf 1286173) (lf 69823350956079) (lf 893005) (lf 3441009))) (node (node (node (lf 10000375941) (lf 98967589650476) (lf 10000375941) (lf 10000375941)) (lf 29140078338053) (lf 876621) (lf 16846250171)) (node (node (lf 1812127763) (lf 2064579) (lf 1812127763) (lf 1812127763)) (lf 1062944631225090188) (lf 990910679573102740) (lf 3375385)) (node (lf 118209782161559) (lf 12148162708) (lf 122610245099679) (lf 3244363)) (node (lf 2214846487) (lf 140200686117039) (lf 69826438291503) (lf 3383707))) (node (node (node (lf 13745036271621) (lf 12080144436) (lf 13745036271621) (lf 13745036271621)) (lf 56628540203047) (lf 14027432133) (lf 14093884496544365527102)) (node (node (lf 15944596496389) (lf 139652204838996) (lf 15944596496389) (lf 15944596496389)) (lf 12819226795) (lf 14564384981) (lf 3309861)) (node (lf 10330320810210796666888) (lf 1107989974220161174) (lf 128658095751330) (lf 3539291)) (node (lf 12819095703) (lf 35738356228129) (lf 1007715) (lf 12482723847))) (node (node (node (lf 95117487743109) (lf 117659958689846) (lf 95117487743109) (lf 95117487743109)) (lf 1400875) (lf 1958095) (lf 3195139)) (node (lf 99516339658901) (lf 11879686289) (lf 14832853147) (lf 3522869)) (node (lf 972861642219094152) (lf 105015911276699) (lf 8255299691) (lf 3424613)) (node (lf 87045020344130017658339344) (lf 140750441808032) (lf 1126035161941164210) (lf 2064519)))) (node (node (node (node (lf 1089541) (lf 100066027552796) (lf 1089541) (lf 1089541)) (lf 11476967587) (lf 112163408068740) (lf 8523833435)) (node (node (lf 927837191354318982) (lf 12885737536) (lf 927837191354318982) (lf 927837191354318982)) (lf 11068532857727317475340) (lf 1531274456545771588) (lf 3162383)) (node (lf 47832447000599) (lf 12550824099) (lf 1135028616763703452) (lf 3506497)) (node (lf 10478164982626875768844) (lf 69823216705567) (lf 139104127639725) (lf 3539313))) (node (node (node (lf 13221798021) (lf 11543273516) (lf 13221798021) (lf 13221798021)) (lf 10773132750418740527108) (lf 1794253) (lf 141304224653533)) (node (node (lf 12013707411) (lf 14228774996) (lf 12013707411) (lf 12013707411)) (lf 3288719399) (lf 12618104422856248672326) (lf 3490073)) (node (lf 6715326495144419672198) (lf 1499191) (lf 6376103969) (lf 3375445)) (node (lf 6375596059) (lf 140200551866551) (lf 139654017433774) (lf 3506559))) (node (node (node (lf 84122371432581) (lf 116560312827956) (lf 84122371432581) (lf 84122371432581)) (lf 12282290339) (lf 15906480325) (lf 9445881521099734106334)) (node (node (lf 46730922074117) (lf 2064486) (lf 46730922074117) (lf 46730922074117)) (lf 8781505959783715651750) (lf 119311374647448) (lf 3326247)) (node (lf 10330428900450345582600) (lf 35737953558581) (lf 195719646969892) (lf 3277151)) (node (lf 35736342749213) (lf 1441187619047669808) (lf 811059) (lf 1597447))) (node (node (node (lf 112711552966797) (lf 105565599039546) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 6107603027) (lf 3285391)) (node (lf 117110136316053) (lf 3691421747) (lf 1810525) (lf 3473719)) (node (lf 32437673631771) (lf 1126004372998078618) (lf 16040960235) (lf 3359079)) (node (lf 88521223381137) (lf 680003) (lf 8523800631) (lf 94568200896536))))))
set_option maxRecDepth 524288 in
private def p2296173 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e8621789750e4e1edc3d04a398bda1794502c13709a10dc631488671176233c4e983710b1e168451c884f0de608e434587790e8d23c629f81588e8f10442b046f18c360b84174884f0de20dac1f0827703da0ad403f88348de317bc2f2838707120d5c43e468d83e605621b8c62911e218f452888a30c5e224445d88cf13a6219c180862d0c3610441b8832b0dde1bcc37a86170d0e1a2c34687290ef21d1c21a8a5714a6015406580e501c220d440c807f02ee06c40cac0c303290dc618088cf0ff608bc11c884f06e20cb406580e501c220d440c807f056e0ae40d982cd05ee28121b8c6f1121a08e4427822f06021bb437a86930d1a1c143a38371106a293e0728a4891e318a431588bb119e219c52780e511e1295e526884e949f18a431588bb119e293c478c8f1106929562a685990ab9294e2af85dd0945293e314862f1122293c4334a518c5218ac31788911176233c433867111e220d40728a4f86020cb437a876f0e8e2922526c5991455292e208898e9493141c523c411094d23c64788648948b0e1c1aa4a4389b61862520c159022a0d5a51fc1ed07cd28f63388648947318bc3148891060222ec4678a3913a50dc603f82b7057209dc170837107ce05f40ee81ae947704dc1ab4a398b4224844274a3781c2128a233c2010c92119c0d9416782ce09d239cc25f06a919fe21c867f0e7128d603f82b894670b541118292832b07440ca46bf8ede1afa518c90d0d7528be14482b6945b04dc1ac4a2b8ab615842a68239109528a60238049069124ae2ed85d51255289e0708332944b18042d7852b0b9612fc511c79314431edc3a54a1f86320ea41bf4a1d817a286e27b819094330c4c19a471181160e9c35287910e21285e0e78a15815e027a509c1dd07c11cce1ca83de85a702bc169809e8ceb19d43998438942316bc2958656941f0c041954a0d8a9a1572107c7af0ced0826104808f041d282e05480a707c92826109825883ab075427d853c940f11f42604a0583f2027a32cc0e1065a178425146578cb2173c32b4a038c420daa500c5d50bb619524ffc55f13fb242419547438f561d0a4f4c2f513d127ee2ff839b068d27e6027812f0266007404f825f04820bbc13a49f793d6027c4fac18b077a0dfa4f5c28513d527ce2d785c293e318441ab49ef8cda25524f6c9970b991cd639a843893d70eec1be46cd8d1a1b321e1c60f06ad0f061e083c3013d27a6120827493cf0a1c1c149e581f2145c24484b093c718bc31a88e2936b0c640c583bd136926a61d589a893c314ac32a49c583920dfc1c181cd1389277e177809e93bb182c1ab49db877e0d5a4ecc26107760d4a2b9c299054215cc14149d7866e0cd407788f693ab0e1c1f149d38c5618b422649d18cda0fcc4e7c3b70772027a4b1c9630efd27361d483569397098404f49c989ba03e40bb49c7924a0cc24e2c2d7013d270e4be83e69383091419a46cb8f661b2a4dfc3e7137b25f419949bb8c1e0f1c1ab49b988be117432049b78c5219021c2c635070926d61ab89b38bca0dfa4d8c25f06360d624d7c25d04e926b61da860f0cc126ae3b3854a93530eb404f49a78ef21e6c3a2499d84c226741d889a58bd60d6a4d1c7410a852686168899f839a027a4cec3b106a51b3e34886ce8dd31e6c374499b85e6027a4ccc5cd0ac2265e3ca89958f661dd24c9c24306691a2634487689323190c324862b1205263e23e84a2931b153444f498b8d5e1b0e3d786c293131c64372c7b30dc9261e18b898581d60cda4a7c54b0e83253c3a0498385ea091c13a4917922e1dd249dc93b06712606379897f8d161de42af497d91f61c62370c7af0dc125ee17a827492f3245c36549778d261dfc2b348ab915600724bac47d0bc525ce3f588bf013d25c624680c88eef1eac3bb488391061f6400e496f90aa19c443246db8f221b6a495c92b07bd25b6305861892d719444b4c9450ec9259e0ea819092cb182426b861892c71edc3c949618736195237cc6f90f6e1ada4afc08b08721a843d7873492bb0d541ac81d70281256e2f5833892b31be4349871707c1255e28b864492ab18a432149538a8a254638f876d8ede1db24a7c7b30ecd253624484d0929725143c94949862e03cc19b492b8ca61ed649587b48f071eac3c147038d221c0a4a3c50703da15124a2c7b70f69250e19a833701e623da4a0c7830f561eea49fc31106ad24f631785f692770c5c18a801c927314ac2a249378a2e191a37ec7ab0df924d626089338f7624c63d5874e925f122c2fb492d8b1e190a495c7b70e2d1bde34886f69253122426649278dde1ecc35c4925923a1bd2491c0ed091a12c2392c7a10bc51aa6392868581161a14354492184720caa48fc22304c52476346874692370c04196491985720ad410f8292922f1ecc38c491589ba1862489c7b70efd244638b890f8f6e1be2110c2210aad24363d5871a9217002404586770f5e1a8233dc0090cf319ec33c49098de6241e3cd8778920b0bfc19647218d221c82481c50d0a261132480c7b30e8123fe00484390cf21ea439b48fd8d121bc247dc7b30ddd23e6123833491ef090c125801c91eb2224479c411093d1126224801c91e3144428c844c91df095c2d8856891db04942968393098217841a348eb8a12152a474c5030a4e1512473c2e907bd23961af83631001) (q (ReplayFast.packedGroup 6 0x4a60238128942f0efc567493f8c1624fa169c47705a5270623a8a1688f30c544e04067809a019a238c47108f105060278140828b013c0a2413f809e04fa0a1c04f0285247e16a891e8b7b11dc2de426380a2098a29ec4750a7912562038494883b100c20e441f8806107a210c403084116ee23b85ba8b7f11dc2df4221881208822abc4090aad14ee23a853a88531014214442b880a10aa547c2d9151d12b631484ac8e9701343a54a1d834a28720eac47503a92b5e2d78ad58a9a15a2569c47d023e1302568c6b307030e04045420f8012083c3574acf8c1e18d433446778cee0022566c293055d2b2e03082748f6f16a416f470d8e461c32382c7b70e09268605789a09593177c2ae4ac782760d5a392c7b70e491b16143837c8cf318dc1be43cb830a002433c86c487930f2c04c83c8958b14942664ac38c2204f41ab4ac18bde198a27ac4f509e2198a378c6f106592afe231846505692af602780510ff6183c1ae4abb9532198c13085ef06a92ae61248274956f04dc2674ab59522027c18c804f00a20d4a548c88715212ace18c8ab18c6e0a241be4aaf8c6e15fc2c18aad0cc1089611382250bed2ab62f5837c8da706441bf46a588fe23fa24dc49b093d07de04581f70d3e1eb436944d38122023c1e844cf899e17a426943818f221a921bdc3810bde0dea555c4f509ee0dfa554c8910a56222a553c079035504b6074812d02e92a9603e8249056d126e2ee849b0abd2a8e23e84a093970d5c1aa813313952a861308354953f13cc27884cc953b0ecc1d8809e95370bec4cd4a998c1e161e332866308ee161c2de4a97878a0f1c04f4a9581960cb2333c0650161199633385e50cc92a4e2ec849e8a4711f4261451f8a4610fc28f4a918fb2027a547c58905212a361208287055d2a2e18083309513120c29384be950f01e40ff81b2950b045426146998f521a62541c42514ff10bc25f893b94421c9a3a7c5450d131a243a7477f89a2134c247853c82e324ec0b881cd03961dfc4eec87d0c06238249dc7fb0e9602b445181fd00ce00cc49d81cd114607ec41a81fd1032072c0ee805513ba03643bf887d06c229ca3bfc60b0efd29f617a83f08e9702b4018816d00cd05c605687fb02e2019c01880330e9624ee19e88668e9705c440c81cd0396077402a836513ba29e446b817107a6082405687fb00ce00c4017874a8eff09b41ad474b839206c428b88e282e307e441a816d02e207340e581cf03ba01543fd88bb00c629fc1388a7d11c2141c2a688d7096e12c449d840b0bea11ec2f4848910ce10d41ab88dd0e4e1cbc43e84250f6e1dbc1af874b0efe1c7c261856b06860f82540c32d124a128253fc171039e077402a84ff14fb1fec45d88cf11c210ac2a587690f561cac2198435084a104446e88d70c1224a239dc0d914e510e639d843894f7256435d4a7981c229ca53bc313067529d60ae8a3107cd29ce0af8a71924e0cb24eec2fd05fe277443e4a6f8b1e191a536c2ff069129ae28b84b0933f0d641ab82db133d29a61a982650671299e3b4854a94a303840af4a3f80aa08bc13a4a39934e156a4fcc36307120c1c1ee89110d75274e2ec84a09287046c08b890a921b0bfc1974903882229423bac32f0de3178425046ef84be257235dc11f0c0a0d1a349c4250ad50bc617c82f1013d1a1e0f3854a895b17bc3fd88bb06e212b44a188d68c771eac35d44ad8c52219c314837111ae22ec46789d31206264433888a3095a115c230841b08161fec2f785e50c760d941af881910fa03b4470842b003a28e412f890d11ba0d64212816102c610bc058872913f21a1c3ba8a568c7718a44c88671114618bc44888bb119e274c481846106e2235c20d8301019618ec3fd832d0dda1bbc34986870e0a1ae438c86f1103203e40768835003a28fc17082e9109e090415c46f183e605641f381150de1240e3148991119e18ac45d837111ae240c2f686c18c2e12ba348c6910d812646314837111ae1fec45d85ef1322250c4334a6586ca228a4c8c6291176233c1b888d711c2153453289908d431a840454a658c5e18a44488301119e18ac45d837111ae240c4e985ed0b1e168422f884f096a08e40658a5d0ab9298e2128a618a9a159a52fc4dd09612976484833094b7041419b4a5980fe0ada4ebc72107c525d62d08a34921b18bc31485ef0bca097c1ac835502660b441e648f792a2152a3bcc90d0e551cde39b84388d1707941f0437186e218bc31488910bde1a2c30b83370ef20cd23d0c94f148d1de646787fb1176186c2f785ed0bca23dc13380bb11c210ac1ac84d110fa237418387a08d170dc431485ef0d160cdc19a80cb045e25d2345c41106e217bc4eb87790d161d1452c80cb066d296625384ff0c91275e1b885ef13ae08bc19a4a518a9a156a4ebc6290822157c2a688e092eb10443fd88bb0b1e15843bc868b0e8a129c28389d710690dc631488bb119e274c317889110ce0c041b8897510320d9407088a3082229443bc868b0de61d141988a47047213fc42785a114792946470854d14ae157c2d082f5045e28f423282b892eb18a4470862910ce25d426d88dd0c5e2244180861b0f43180421284110a9a1e824bac62910ce0dc431788910602233c3fd88bb0c36179430c867111460d941af881910fa238421584110a9a28e446e84250c02) (ReplayFast.packedGroup 6 0x1fe445c895e87870ed41e14ba98e4a08641b94ba7862e1e425d2c3ff07f6127a5d1cb3716e6257a5d0c05b02bd2e7e51084c2973b07bc3404b9b8b2e16442ac84390d06120406884a29733232c00d8011003200725cbc5250ca92e560f983e08f5b22fc3d64adf8c5a18ac407801115bd2e4e315862d15e12e46315862d15e51e9e3d3883c971f167c5794b8d87460e843504b8b8202220a56fc80f0c5618b456f4b8983d6152a5c3c1ed07c12e1607781010f312d9e5b3830710d92e0e28085449703011c022815c96ff0c4419b4b7d8eda15225bdc407081217da5bcc46d0a912dde282854096eb0e1c57f4b7387fe0fec2514b7183c20e341f04b6f81c2246a5b6c47d09022dae107812a969718840e18b4a96d311bc236865096cf0ffc200872496cb18842978b4a96c718841ce8b618b66194a5afc6ad0f752c7e08086db849a0cf2363c5ff023e14ac58f411b8c4217fc1c4830707c21c5c4878705128a27ec1a28a0306da2d5c32a8653022e046c164821709d6061412d86db0d8d2d760708b3e96b7165c39b4b59871e19525abc38f161d2c160f3850716092d5658a85ca96a70cdc10e803b01de00725a8c5af0bf619425a7c5910a9e15725a6c47f0a0212825a5c39f0ca92d2603d89188f5b00443d64b47871e1a2a5a2c5a90cc12d0e1fb83f307660bc259dcb3b11b12d0608a835c95e322645784b3f92360e3c59a4b3d92fa0f7a59dc47d16252b660088ad89673181c305887c966f011c022815a9387270c48d4b3592fa0f8258ccb1909a12cce297812a96630e5c1cc8680965f10c42af8b2d932a1ca24bfc97f0e892cae3be855e965318841c789e095e721745794b278afe16f2592c35506b2075c591c0bb02812c86439801b002200643c84b1f88fa1a342608b1d94421ada58dc9970b892c6609e8b178a7a1332582cb050b952c563b6879c9627036c28384a0962318844f04b0f8c422bfa586c31106692c2e4f088769613194449984be960f140428284388f6b18841c783df0f6a2bfa582c79d16071db42a54b018b661a024f0c5fd13c12bfe2fd85af0ca523c608f847d0dda1bd451086bf123a23c257ec54d0ad523c63d188f109412bee39587ba95b7004456d4af98a5214bc4af4ad3917e2b9c5694ae580222b9257bc48109412bd6338866b11452bce00d801900221e32578c01b003200443c747a78c8a18b432485a10b3e2264573801b0f4d2b764438adc95df03841964aed8b321d1a3bcc77908692bae36886bc95bb2b9c56e4ae9862e03bc19b4ae78c8a1924315862d0b420042572c01900361cd2571c185131604a2570c58f0b992b7e00d80190f312b7632286490c5618b42d08adb803600644414ad9803600643b04ad38c8a1924315862d0b421eb600d87ac8d530e1c29286628827104c253442788d61aa42134acf85d2173255ac60911b12ac6518815e938b17fc1a249b383a2030c0a2491f8bda12c23b1c6850ec522ee1fc8715121522de17b82ef156922ce17a83ee915f0a1c33c801a91570c845588018914f0bfc3e4832d11f61bea452c63909f90e1618c83bf07092256190831f088d21be15482a70081216618183050cf52106231845f0969209e18c83bf0c6a0df2405c06101611f962f589b28fc7062c1bd47e1863e0e0a3efc17b02e613640a247cd8bea12d23e4c2ff068d1ece17f83448f630c841c147af917e0a1c14480110f5b00643c547ab880612d23d4c285050e1d4c04f47a780321e3a3d2c09513891e8e3028ad2803b1fdc00e47998f8a1e623c8c7d50f211e3e3ee878e8f1b1f443c6478b8fd622aa3c2c7ef0f151dbe3f987848ec31f243b747578ff61d8239ac7cd0ead11363f3844c8e2b1f9439a404380861c52202c05308090fe63f083f88f37014448f442988e610a2215c47308551d4e3f38752884f11ac1fe8426889b1f8c226401b80361132008c0110899006600c844c803b22dc00e4799901600723c8c86f00391e3e44a801c8f1b216400e478b915e00723c2c8b300391dbe413801c8ec322ec00e4757908200723a9c8a700391cd6452801c8e2b1f7c00e4447888e0072202c40500390fe61fc801c880f101c00e443d887a0072201c40300391026204801c8d071c5434147138e2a1c4a36fc7150dbd1b2638a86c88d6b1c5435a408b8ec2022a004c761001119f63c8867c8db31ea436c46b18f521ac2391c7af0e6919de3d786768d3b1ebc34e468f8f5a1a3a05cc723017100b6391802c8dd71c8c37546ad8f561ab2395c7ab0e551aae3d986aa8d471ecc351421b8f66086a34fc7b30d3d1c1e3d987068e7b1dbc3a9472f8ede1cba353c79b0d4d1cb63cd87988dab1e6c3c246d18f361cb2313c7b10c4d178e3d385e28d5b1e942f146ab8f46178a2bec78d0af91a9e3c7857c8d471e2c2be44ef8eae13ba243c73d090d086e36a821a838f1b440e340b98d5a02e234fc6ab0171022e353808a8d1f1a7c04546818d46022a016c68f0059002634080088cfb19f400446838d060022541c6011505250e023894293ef0c644fb48ed8c0a23b24e2c09b1389119e28c846691df180c477412d83f204b2504c045141128be2cf8a2e93d70c644f549d9863227624fdc30713f509660248258824f011c093425b8092096a243c3ff090d14ce236853280bb011402e44278096109a095c0470255))) (q (q (ReplayFast.packedGroup 6 0xe5c1c38c4710d2184c44387d90fae220444285af0bf610ac5aa852515522ac426784cd111204f42fa835504a2098404f8c6f0a9a10440508af90ad216443c0899517692d562fd85af072e0e643eb8881110a31d4328861d0c3e2d54637895e96ab07d41768b5498eb1efc3de876d0e5a15241ec85ca91eb1964335899b10fe22443ec87d711022214446842b0b5e17ec2a68c6111ea0bb41728c6f18e21efc3de876d0daa1cb42b485c304a216446338af9081610442a0888909fe31ce24484ae98e316bc57f86570c3a2be2637c54d0b2e103c4f989970ab523d62d785cb0f261e7c3ca89450e42240457f865707ca1764292853f156223d2635c61f12bd31a6207855a988f19643358891111a16bc4cd887f072a17fc30987d9085631846358c69188e2ac4402852503e6195c636c9690a9131ae2d785ff0f121e0c38187bb15fe195c2ed8525068e04542674c69911215342d783950bfe1f5c440888511de15a4128841118ce2bfc32b85db0bb2187429284cf022a0d1c37d86ff121e2404368871711ea10d42828a0b15f1319e3dc87bf0f7a2654397872d0abe10d42e5822f00aa0b8413a4c61912216bc4458aa9142210943df87bd0e7a1b5425f8c5d8bba159a623c6590cd622442ff8489129a2ac408a81350a4a14f432b850d0f8212c438180ff18c130be07e84b3006a05da5c5c50d09612b7630f865095b713042ec89e08cb3317430c888d0cb2201448a84db1112222c208842508fa10bc5418729188e2b7232cc99b10fe2b6c174883b0cb2214c1238b8b185e20845f888888cb3266c43f8adb05d220ec32c8c2f1111318e47b83e095bb3174292852b18c519664cd887f06ca07cc56d82e91076104432c87670a9613fc56e4c6581b229c6538815891e30bfc07088f115dd31863e4885298bb1824445888d0c0e22444cd887f0c1621a41ca8a110f7a1cb42f2892d13e52b6e4cd887f111a2b6c303860b0c122244434888b0b5e0e542e5894b14212b6e446899b10fe317440281f318c2172c3ca879d132a1db42a4854b0a4a13fc631864b155225944448b05120620842c78ada98c722444c8865f0cc619042bf8c3a98c3266c43f8c5d100a07cc44685a90b5e22444c8865f0cc214941c3854918bf275c3b84c5d911a153430c891509b6222444584110c02109423e8c5b14fe28942d485251552264432f4c5b989e172a5aacb550a91316632f86610a4a0e1c2a4895107c9315e292865e98a307b407283e7189b25f41964c2d8c5a3056286864497b72b7441d4a23920212824cdc88d1336222c3008671189a30b42c78bdb100a15342128a230c2a314444889910c8a143460a8c558afe314e32f8661077214ea628c5af13e6313e4b185669447222c300896d0c3221a4303811f11222aa44f98a23098931364cd888b17b619c4444847d09be223430c84110c0e2aa45414c4b876e16f2623c4ff120223d25edc99b1116311c26e888908fa1854338888d0a9a10443008425085e2a0c39385251552244c3148bda989316a432f4c479336222c33886190bf2181c4488aa9111a15342d78425188b159c3c387830e7a1eec25f8c438bb22f624cdc6710c12266c521880493a3190c2f78334933719c444387d9111a25942a6888908222fc44108c3f15b6163c2ad87770f2e27cc44889d1139e266a56dc8870c92190c288851915b531064928a468227141c3d0410d821a00340894bc7987e2f1c54e899b83f6266c1f84c3f84060bec1fb4c3d8b82157261dc2dd0b7930e647d8aee986f03844534c358ab630ce4d3849e98631534208855e95b718ac56d4b158a0e07b458a4c2f985a2b742cf8c14985b190c324862b18292c762608b1d02b130ae18a86ee982b221c2868c149853181c31485f6984f079c0ac4c25870e1d944a289e098471cf43c34c218cd6198260fc57f0c853076125824311052c562a58b150b99306e335861898331b443b54bdb97b6197a60bc5f5096130562898ada98270e4c608c1e307c1303e492832c981b07cc1b28a7898171734604c72d0e39301e1b283e112fa2dba602c90f06892ac630484d712510b5606e89bf07ce008c558422385aa088a601c23d065d30065ff801d0d8b0c7c3624bff864206341bf422384460a425fec5fb084a14ac2b385490eda1e1a5fdc2ff072a0d1a5fcc1d7027d2fde2088425131e1d14368842e97eb091c50c4bf3848e2c3232cc8fb120219624e6c31106a906f618c89cc80e7066c0cf81bd00e61a743504bf18a0e079c06d87a097df0ed455d4bed8daa1bfa5f5c03d083d2fa618883588a63130c26284850cf614c25f3c31b063a100a298c7370a621a025f2c11d0232242a184c309061619da5f1c65117c3252c2e14bdf8b7219825eec63b0ed12f6e2d4856697b317f4295865097af129c5a6840d12bd2f564a585ca92d725ac2a04bd390362ba439a4bc3906204045e14bd1903e04043c84bcf81de0cea5e6c31106712f2e368874497930ed433783f2978f2a741f94bc58e861ddc2b0855b045e177419e80cb09452f0e41880ef0edd2f0624084a2977f0fcc1fb82f9139d2ef60db81c30a892eee08080ef0f152ee618685510d552ede18784810d552ed62a7855a976717742b54bb18e6e154433d4b618e462e345b0895e97170cd419e8317062a2e2a5d7c3170f312eb61cd86529757) (ReplayFast.packedGroup 6 0x18a46ae88070c8a190c2c786290a9a181c6af89031022259428688130c02109462785a91ab1313e62785c29abf1dec3bb876d0f2e17342e183db0b52315c2a44d5d901e1f146adc6290c0e161c4f7864507ee0fc423181cd075e273c1da8c3f1ab6312c2d28b350645356e2318607089615fc28e865f12ca14ea6acc6610cbe076c29d4d478cd6351c40b4d57891a35542fa83389aab090c12584069aa7145428780109a8f19bc3358d471a11354625984b108ba107a684cd0910c93536009800b002a33f26a3cd471a99353e027805106b1351e58683110cde19ac303864b04ce091c1aa83871a8d3536337866b1a912f3e40f8bcf067a352e4c98bd0979f0c5c5e74d4990f60d8c4504d479a5222846918d4583e60f8c2cc8c0a9a8709841e28354984718042eb85d90ad6308c26146ef86361bba39cc31b0e712ece5d984c299df08c433d40c3818633ba688cd1110bd35064318365113d34fe1288ad48b6f17ec1cb85b70ca5288e0f6850714452ebe19e83370486092c5d74d3d8486092c3ab4993862a264a69dc1011a6534e6225851c9a6f18bc5cb4d35903e34c65748d31062a1e445e88d3384960cf2698c81f15d20cd419b824317a134be3108b29060e2d7a696c4ff0c8930ae615801c9a572274174884898d711f46354d299a460ba457a88a09a472134335884e98d718042958d230b5e09446354d2791360ba44234d25913e0ba44254d238b5e17f456a8c430f0604543dd8357070e2842690c31b063a1e3a68fc86706c221f268ecb3906c2219a68dc89b1a3319c446a4cf186c633c268bc8a306c621f268ac58b05ae0a42689c87506c2217a688c36511352e362ff8b8d0d4214bc32a4a2394461512687c8e510052b5e2fd8ad694cb29944334d0d8c4225a2685c50712d134261b288a09a0f22741b288609a0b21dc1b088609a0721741b088729a030c5c3c74cff99e633d44354cf386ca33ca67ec78d06ca1e3a67dc47708ea197a67cc20707e933de4898ad4988714ac2d78ad50f0e1e0c39e87bb1886130267ac85506c2201a679c8e510a133c61748838857b0ffc1fd84a4814b11b433b867b0eba14cc1c7836b07c60af4052868087b307d41ec836b042a0af44854cef83a20502676c0dd00b2057a675c72d13e500c60ba803102f133a618d840499cf039406c881099cb0d941f04ce38822172c3ca8901132a294a622c8d7149e219a5cbc31306fd2b664158ad8934b1d042a04353934a0d4a584c4250bfa14ac62285d70bba2c2250ac1c9142913f623d85d9172e13f2670c62f0c722e6266fc2d705b608b2191c01b00320044226832316f533762518cdb8bba156a66cc559173611fc2514cd7870e1f22243c737090e18743924cd589fe152a669c25104e92ec62a78bb099a30bec1798a9d013e04cc1ad4ccf826e184426c894c999b032c1984ccb8a0614a42a04cc982f6072c0bb42c385860afc2b44cc7846a08f442c867701a60cb2662c32b0bbe157a661c2350cf5330610181fb013d32fe1da860f07e60fc44cd82d2989713c427a8c4b0cbd32f605385489977109464f4b358cde0bd45df8247066a0cf41f883150e960edc1318274829b05240a68b35065932e624484d7096127060f983e68b0f0bec17986070cde273c1f989c10b0d32de31d87690a9125064a08a62996b2594337842b194d32ce11a832a996310942624caf94421312656c1d9027d32ae4878913069215ac08a842309a12fb6301811f084a32ac26185e10bba0d245f6856a9957180c3aa87510e061b541a485df0ad532a62f084c292d319544b48544994f122426b86091562253444181d909623296278853c9947034406f8676994303e425b4c9f8ab62cb6596842e993b240424f4c9b87be0f9c609839103ea257a64cc6070cde245264bc1d9028932563038c938cde1862648c1dd02e5323e296852712bd3236305891499171a84340867710b2033c1964c898cca18cc29d4c878a76112c2de4c858aae24ba4cdc1cb039e266a641c411190310942174c7f83e6152a63ec5b30b5a257a63dc35904ce2c3248bc91707c531e60af815d01a204aa5e5cbcb0869288e511876698ef10342174c75884a16c462d4c618166049a626c425086530763b6854097fb04dc50284cf0bea19741ab4adb882210ba1eac3d5111d29862fd85af14c1298e2fe85af14c52b06295852d0e21266e5608356930b308c262488389a213340ec80bb027d1f666268b948faf1c0437e873d0f762b6a32cc9510a910f5632c86130fae19643358891133621fc3ec888d08560f545fe886906c60e541af880510a6307441d824708f2261419e831701f6220a60ec5af05d216642e587930f2a25144ca865712061494558888897fb266c43f86590cd61f5c44683d50fb210ac30b888707ae04dc09d880506ca214c60e8b0c944b14942a443d7899e13443bf85f503b62b0a1eac8910bf631841eb88910bf616bc4458c61084a2ff41ea85dd144931ae1aa8359070e045449a86568d371a3c34d8070930b0cd41268479130a220a634c3e5181217223ebc6590c2e1f5a5eac3970b660b945ea865696ef14142068b770e831d0424f4c478c3a31aa5dac47d097d2d6e217856712261c9a5aac39705ca0f92554c59116b51f5e3eb888c91eb15642e648818b2e31a23ebc6590cd622444cd887f11ea)) (q (ReplayFast.packedGroup 6 0x182c0a38d030ce2287c4188a7d07aa079c1c3862118d935e630581470bf616bc58488c30fde236c6818671105e036450f83d50c420c046b3884914fa0e1c32987c10f7a319c37b872d066215644f94d678b3229544cbc99713e5287e1d4862f143d25766a7895c8853014c2144ac3953a2b0c04f415590c615342fd85af02aa15a412885e31ae221743e887cf10ae216c305864b19e2217c2088bf118de2194633881d1a0621540f98b5707aa0c643178d7706aa33fc1c3809f15fe195c050861d15f20b942e587951ace26542c7890282ab218c2d785e31ae221743e887cf10ae216c325878712261cbc3b6879313e6172c2c8859710ca33c442f841117e210d440e805b02aa340c2a4885505ca2be26bbc31904c20eec1aa4d7190c22c244314d678f3a351e3b6854b09fe191a5e5cbcb093d287e18c8a1f01860d5a69fc5190c9134162fa84cc94ab08e452a4d038ce22f1a678c60b0912135c2158ab1163232d621f84f1164732e45f584ae8bc7340c0a38c150bc617ec2d78b091a0a33c41b087d5196a344c2088bf11646319c40f8671187e2d141c389a919e72c3c1ea4cf18bc62c2468285af0bf6051c6798d03182a1f4465a8d1308222fc44b7881d187e2d141c389a907aa33065878c678a9a1ef463386d51a7d2d161f883f305e63302591cb4510c92c262d78b08934730546788b2313460f52680c0db14912c8e1258a1893472c8c6a3842b02a2345c60a8d0110d62d5c3df87bd0eda1b5453189a31a6a329c0f38d670a0e152a680c1511a2e1884591854d0b5e17ec6a3842b07362bfc3de86d514c62b544d18251194e359c2088c6699e330546788d01107a35c46bac9930f1d35c660a85991ae131b663689e09ae30c5c19b833515d22524065822f1ae2359c5248d73934e1d1a680c4791a0223e24b5c52512d533c61b18d7519e220e42cc8d7313261e426bac479174e23e26b9c3631a6a2c544a48d669ae3207c1b188228ddf005c3774d6f892204ec26a4d6583ea152a6aec18d03611a2634484c48d2715343494d4d881e105447f4d478fba1f541b187c49a1f14ac4f085d9097d263e21284110a9a263c2b54cff86b2075c1aa498f8f021e1c480873d131e052c2914c2b9a9a1f1260accff1a1e201a5a2c81706c221ea591c89f06c621e22f1c86306c221e210dc3070a9a180c12a827b046615ac10d87808afb130c39e85e289cf16ac13f857c86b734ec3a9434187ee0fc41db8cc082a3181c6a386191aba0d04615835b19fe05444d184e710d6227c2a6862909be305459185250a7626140ed8b4489cf05444d186290c0e0d8c43c8d350a9a180421284e710ea35bc2d486610cbe076c6b24d6f925a313a4d1c89d06c621da0a8c6290c0e186426b8c7b0a4a359c696815102a605544d18a4682a310446b6843502a21cac3b485429adb10445e58a469acf21d41b1889a98f718a4591c6630cbe0b7460f435b8c52351c3038d5d06b6359c1888b231a8631ec6b5cc1f0cbd31ee30386190622132c63d4d678c52181c30c8d411a0e153426b8d110822359c21a815302aa35ac2c789030ef624746968a469ad718a432084ff0f41359e20887290e5624044ca87690ab6163c32084ff148e05442a5435b86b6351c30386290cc6197c1e28c1e86b735746a384b91646350421286010a9a181c30c852506b609442b587870e5e1cf4626814f09890d6e314835b09be359660a853a86b70f1c0ec835a9a1300d413a4b238c0e18a41888b230672099c121835506b20f1c0a080c50bee155c2258cfb8b0a14ec32f4b238c0e0c44314861919f60f1c591835900a2097c6848b7b020e137a6adc4950bed342607984de99f7181c1888d43127e2a640ec8b2298570d046a386070c32357446f8d09114235241888d4319f624fc1aa8a9904ce132c5e68c2b11b533ee303838719f6236c586831104ce090c12583590276007267dc31118560ce41238bc5109930ae25c87f701962fdc46a80f3020e30aa5e2c2e91a89260e39e877a8683351c6ae8d6506820edc1dc89830fee232c43d89cf06c2219461f883317e2235417d83f7132625240568263003a092c13a49838c0e18643148cfb1ab61914321804d00a202343ea87f309fe163c23183610fa2260c2d2844b0afe197c292853b09ae25cc2088903178a1dec3b4872f0a86055421a4c578b52315a52ec5990472297450644e781b62fda1a0cd471aca35741a082f307e10d063038d670c9635ac30d899113c618c431987f5119222d446f887b07aa16f45cc854d0c060c1c332844f0a4a35b446d8425023e261426285ab0b621d543a88a210e1a1b4436a87650ad60d0429d81b50866016c0aa895f0a86139c1b64d6d9196181c6b686189ad7181c6b3861919f6198c33085250b5235ac46f887b0a9a261446d8d6d89ae14e446a809f17e20bec4198cc107e926163018425023e26142b34d6b8c0e33ec6ad4d67812e1fdc3148661183f307c2de4d658c0e0ed46b2804f00a20d6a6b2c3b50c0e18646b58a9908ea35946608d6707e935ae1da8099133a350c2f7831d0cc6132c0a04d69863a05026b2c3b51ad22a6423a8d649ad3024404c82f319f135961da8a991aca359e17d826b013e07641a94d65876a0fc26b1c0530855357e20887430eee357c66e4d6180ea06aa6afc3290e8d35766a38815102e) (ReplayFast.packedGroup 6 0x267e3088b18915f0c7c45741719a9e267a056c0ad02e11bbe00a86ee93370f1c4cd415785ee055a66bc60f1a85268e0a389a2940b184450244278096109a3d2c08f0f4923964728cf4993b18446b74bbb820a2eea5c2c0f717092b964228ae498db18dc6704c6587be0f9c1c581f50d0130ae46780111855050e303861311c6181c0a188d70c12237423e88e10822179432186450b1e13fc619890298bb109423e854d0822157c3b9877b14421cbc48e84c30862128c08a8055019605da617c7250ee51d2e07d824b0671165664e87288287181c0a1874b0b2a347440c8b3989ba30ba2cac6150b292cb60f8843314af2bac0ae45958c0e1d2c4338143003e182446e88e11672182c2fc8c2f1032047c2ca80cb020620d452b890f14421f2408f88cd0ff222e42128bed04ae095426284c3038a121433b86a100b633dc575843294af219c17f86ed065916563038143185e20642f484b30962102c01a860711c22ce430488dd17da094408f874b10ce0bfc2ca8275165a295c17a88a311c6145c41a81f318c92cb62128b2c985f0034304860b0bd203f40318c2f155b33240a2495b92262bf23a5c5950286041c4ad45958286092c30385e9028600fc01d84b309ba2064117824918da213a298c2890705050e62e86070b2a20643a58531045e2ab40a1884f08d231b20a1c6090c16181c2f285e90bd609043ab818d17fe03240eb814298db181c4708b390c16347c43382ff06561bcc4838a54955b14c4117874b1672181c30488dd18ba165440c811f0c1617e4065810501e2219c68f875705fe0cbc10f86ed155a243c66b45318e96181c62e85951032238430488dd1672182c2fc85eb0bce31b408280f110ce347c3ab82ff17da08441288257045a0a1c29848a795ea19123a5cb390c0e182446e8c5d0b2a206408f88e10c1617e4448830718da032c08280f110ce347c3ab88a717da0844451825104ae184c3a589e90a63213c11c85308e9709cc3a5806709a60fd2636c5e90c2a35422cac5e909ba03e46a8453190ce10942a688cd0ff222e406580f90662206437686f50de6047c68f8a210d7e241c0ad8a0d18de016c2ca859d0a612ab62f28aac914f0e24453417182e2082a62ecb390c0e317443382ff106a182446e860b18da206408f8d1f03ce3192636cc6d19e533de68f8d7898db2ce43038c5d10ce0bfc30488dd11c217e40658cf718da0d7c68e88a3103203b43ab842506621bb437a86f312261cbc4838afd08662954128805513d2213a67bc60718ba219c67b8d818472213a67bc60718ba31b468e881909ba2ce4433835f114608bc67b860711c2182446e84250bf217942f4854d0ad61e1c397842f081612bc30988e30a1a144c6158d7d8b3e190a67bc2f504a209d40b6861307ed31b60658b390c0e317443382ff106a182446e88e1119a1fe445c860b0bf217a419686ed0dea1bcc48986bf0d9a1cbc3b689070a9a33dc6bc881909ba03b425784ff084a23bc626842f0ace31b420785ab033e150c0518c8e9af3047c6134cf78c0e23840658b3918ba219c17f832d0dea1cbc30488dd081632024acc9590f6533ce2f48ce389ba354262ec99318b933660478065028a05e2637c415047a157a636c1dd028e01540538179028a06d4340869900ba1054011855e98bb181c4a487569857233c00d80190ead2f86584886088d32ba44c98d3b0ead00ce03b800d007e00cc15182a706fe02c423481a3032113e60ed84f90a792dce1d58383043e0a42565ca21122631742614a3f8822128a3f5c3a906320d522f1cbe10cad055e1248aca82ab35f463681550bc6182c3258cf7185635e40ab84d7085733c402787e700a602543bf41579af20d940ab87eb1a3636142158d6703ce211c6c18a7d0eca0e1c1d4894519e5055e0248b090b5e17ec19f80e1147e2dcc2a68c6f0822338c5238c6709462d6c4f985cb0bb212042358591057e19445838af90a5e14fc35a805b025610d45758156947f16bc3a286d1120e1cb42e582e10a9a104451f4c2b99ee012458485af0bf631b40aa83650bc6182c32581471856224c44b889d0a9a2284678889b01c210446338cd905c2338c4f9858f1b021d143688907147f10d451f855e9b03104452384a309fe17643238aff0bde2912671c7950f2e24044ca872b1b02357a66cc0e10b96338c3ca8797047a08d44808cd91abd33de63681550bc633dc1b28d870b5e17ec305804f0fba0d4c0de8ad5070e0f546c4c7830f762c3a6c3c42b161216bc2fd83650c96361c56a889d0f021e1c67889950e5e226c6c0890299ef16bc2fd8cf70e7d31b66be85e300a210ac128815518da361e1b2864b0bf616bc6bc8d6715aa1e043c3891312022654397876d0f2627cc6c08d8303ce33c46c2c8d5117e340c4164d838a96152427f85251562235468d8ad395a6211a6c0c54d01c210445b98b5b086a294c025846b1b0131b60aa85e300a209441b2864b11261f6c44b8d410bf616bc6368ad519e21e043c3889b1202265439780e10822240c21a8a531b0301646bfc23519b135f663685e30c961fcc6a08cf111a6231c3f98bf111be340c4184c6d82aa0d942f18c6d113a2c246a04c6d8c16051c6bc87f311b2231c2958c6d109608e446f8d03143e20c41ea81e701b20c042a483311af71bdc3b84c6d91be236429588c70fe6)))) (q (q (q (ReplayFast.packedGroup 6 0x232c46786291679372e46586290c5e233c1c788869b9308d464546a78b5a1a9a6e3c1f51b8b0bb41f347a1932611cc23a8c9d16fe1e8458646d791f2169211fc24b1b21002600486d7047d370e03382749b83109425f4dbf89b6133a5b9c07d036111de5b9837e836f11d423b8387073606dc4674a6f89fe29ba35ac6b5160d225644a83329b7b03dc5bf4dbb860e0d126dcc5d916a136c6239847509b62ada6d4c48d080d364607d833c9b0703dc19e413f88e6026c23a813e981330242e5413f899e124409f473b83ce1cea3f3c12f06b11ea63f3809b012603d40748a1d0f520e0a51dc611147532ce1c48b86938b32cc33d49998492360a484c7e70136024c3a987a904820ac23f2c3071b211e8601d87528e67265448146138dee283a2f3c0b3069117161af82ff072a27122dfc72305c60b9c35044c78c12290a24ac909141d0b7602d8434836f19b433241a3863e36a431781b705ba10ec22288990ce2190c32285a5050e0bd41c181a307ed0b7600a82dd098e125445144c7802a0b7444f899310aa062c6b3883c85bb19c46d6428f8c12050c4cc88c6836f36a4317899307a6131c32581b70c161824147809b013a2174463887311860f3c1ca835f14221b143e088450e420ba4399428f836e0b74317831f0fca0df40c7828f0036184c6c942dd836e18bc16e86130c890b7632582dd031606dc2f3862f1326145c28c851100360a3c2c6858f0b8906de325862f13260c7c0db864709fe145c28c85110b7e36c42aa828f0b1a0b741be45bf8c960f4c18f84450136027442e88c7117e16fc59083cf1b6a1b1442245bf84be31ac46187e1101e07cc07087a0836f163c0db88c70b7e145c4cb88be8b7f18bc04e809b088a10ec32583d30c8a16fc1e786c50b4916fe21d84450b7e11cc23a831f04be1694143822d0be21b044cccb0911851b0630b84cc8b7f09042d242dd85ba16fa0dbc18b1326163c2e286c11b620c7c31785550bee163c0c5848907a6264c0db8d2b1096218c6928239081e2662360c18b0c5e264c2278d930a32191c2c7845f036e1b042e241b79326065c23d81b7091217161e98db90b5e17146938997932e240a2e2c5c50f2a26546dd8dab1206211a6ddc90310bd36e642588631a4a234c11c89ed0e8d06de1e98d2b118a1fc442588631a4a236411c85fd0a5617345ea87930f3e1e543ce8a210dd626543b684c1054215842a481b7082a07d434d4db785d236aa695c5af17c234ac6d58db396122122695c3d3161234aa6d8c18b0c5e006c28885a50c8d131e6d4862f167a062c26344958c5e2cf40a1831f002e19ac6ca8da50c861914288849500352cf60a1847708ea233c335865e898f0f4c6d4862f13260c7c263884b10c6349447082390cd6365432185a5051e19e4413838710f20d7c59e8c60898f050c6d4862f13260c7c00b8db11b66131c433884f1b6b0bfc1af89fd94aa08e44fe4db184be36c26d9c1430c5e0c7c00b887d098f19ac6ca8da50c8619142d28511092b15542bf85f70cbe125426386189b63050c4c9831f06aa0efc433884f1b5f0ba452a859913d936a66d48daf114136a646f899310ca232c0c5884d14aa1df437b8239063e0f4c630887b0c16097c1aa83bf11420ba42cc88e30b5e36a26d7c8cb0316213446f8015132621946d6866f1ace238a6d6cc3f13522d126d5c5991b5317143ca899514a9318617f835f06552c6e67f8d77013d2b163a38a2d8eee1e5c2e149df838205624becb1b1419249e4be89048fd7249c0ac46398bfa21820c5c63903162a3215bc60b0fd5062e00a82870c720adc18f89df03160dec1c189a118da118c0d748af8bbe17441a242b7850e18e412082b68847244c4a28a6116a2108c56247e18c1628b2107c20f18c118e600a800f0c7201fc3f088ae93bf005454682f713bd369e15a82af0b1e08bc2ae4da58c5e255a6d1cd9f1139337e17f86ba8fc30a1c00a800f0c720c7c03f8079003626a41e085550fc218dc0e989f7079e337c16e82ad0b19368658488de9b3f228c6cecb09113d366e2d0859f0035366657f88629b2f242419949bf81b207944df4d958cd618a46c9c64308c619126c8c39b1389363e189833693cf14342898b20912b038c42c4639831e18e444a89e69aff03846018d7f065d363607084a09b17034457b4d31832e34c258dc5af1635361e6b184d49b0b063c0d74d8380fa0ae25d3c315174d1dd648087748fc318dc3f04d6f850a0aba6a9c6391a9b063c1bf46798b0619e26a1ccff06aa08b416b83cc9a5f2ba44c98d3b0039347e1c383890cc6347631a83d48df312c46a98d508697057437c834a9a1f1224494888303b23544006813e97f717fc5fd4cf7831e06c267ac18f1149312e4c8850d0c81310e032817296c317fc5b0411b86c6046a596c05b1659263e300898e986f18cc6254bd786c230da478c36111e12db61ff8b6c9337183c4cd45a786ca2dba2d1c5a30882169a5b0cb6916c10af615e8bd68fb31804621414f86ca1f620a6c14f029931763008c5c99e717f46974ce187f6353227ec5d309f9323e2fe8d0e958311b45604c4b8896312a63ec46f18f931d62368c8e97cb180463a4bbf808e2f9216ac36505a922ee02188ba95f311b457c4acb8c022b2a5d5c66f177d2db60238b6c96bb23345d54b1986ca2d72363c3630d8d) (ReplayFast.packedGroup 6 0x1b343b6890702b2066c2a1855b0aba02dc0dd84bd09d60fec11a86770eba14ca5e4c9a7028e05440ae8a9b0ba62d144b2889b0ea636b239dc5d50e75269e0ae809d1322238430088dd12ca24b44d342cf876a2f241f880af1a8e17bc6a78355059e24926a3c3b5135a198c65f84cb1a0701441a949a7813a174c47088d71206269c04d4c89991226b2678c99112ad2a6e2fc815d0c32051c54d84df097233c41b288d511921fd46a34cf182ba17e454d8cf106ca18a46818dad8c5205742ea8aef065a0cac06c8239105a211c3218d951b3719142cf85110f592a6e67885f902ba186426b8ac306ca17542fc86291a060cb406c8a9b1685340e0f986a98dea23f43b6871b0a921aa46724cf1813a174c470860310fa33c446b8d0311c5343e27f8c6682bb02740ae8cad028e343c0a8866b0cde1fd445088c911be18046a3c1f301c202742e985d5181a0cb4540805b0dea23f428086bf0eda1c6c3d085491382070c29982e50ec5343e04e85d311c62bd44708d0383e6026c3a487450e861bdc48387690b4e240c2a583d50b1e13fc153415d813a05744ee866b178d057604e8cf10cd6057433788a082bb0274678866b0bf2237c30088db09ae12246b18ab10cba1ce44a6813b003a1ccc00f81150a4a232445a87f5092e17441b281f30a921dc43b387210dee1a444ca815902ba295406580d900b6348c25982a508162acc2af83d5046a2dc459a89c10582322a678c7fb19e2334646e860111c13306061837e995b235c33588d498cf163c4db4c0985d227025f5c8d30c0223425e3c8df0c0621ea5d5c8750c06234a58dc51315e12b9e5738b1a968b2274300889e968720bc3008830966b07cc32c83e095cf180c5734b1b90f2181446c4ac39586236a582c8490c02212a573c60110ed2b0e30088de953b122468784d0953718a44ab4a97995a133251cc5170c8e1ccc25785a1083d28561b884ad0c7a247c46b402f805e36b24fbc02f16351be601786f8939f00bc54d49cb805e366a1a0c02f0681062e017818a937300bc50a49a9805e33424d0c02f1689262e0178d02864700bc1914925805e2b0a484c02f178d233e0178b348b0f00bc2c343d7805e0f5a465c02f1685231e0178baa802300bc0084019805e0062461c02f15cd0bc601782f0916f00bc45b401b805e006a45fc02f153922ae01789a0913300bc54b43c1805e0f02443c02f139d21ce01789ca82e300bc0b8477f805e1dfa42ec02f13ed211601789a8813f00bc04f482b8b3e30aa407c103083612da3ebc02f15560064008844d16f51ea60178ab3115600445bd47a181c20d943464753924a026a399c4af007a12c2360c4af096226e45f544a98bfe17ec43c442b8b1e28e204ec5fb085617f446c84d711a60c942e985d50c2e02740aa843a88eb16444af442b8bfe17ec43c802f0bf60c940aa842b11a603842fc85fd11b2192c2e986191ac6026c1eb8749022a1a443468473913e111633888de885717ec2ff88790bf2192c2fd85fd08562362221c48f19e910ee4928aee86eb02dc0c2898b02550d6e46c8cb911a50a9e3178646854b235441985150a1e2e62147c5170a1a144c56c41b791b632e446a41a7871e0f82063c31906b1027646c896511a6026e2088a36805f00bc46785fb118d00be01788c6812714ac3eb402f818e233c01788990c96232c2398443013a026c23a843b11862ac430488bf012636c426d83cf099e133420e81310bea17b420888c70b5e319c5ab8887027e163c2cc88450d8a0dfc32387530322069c3d4824900c60102049c47308ea230c55888bf119e024c46385af0b1e04fe2e187330f29024e4618093101e11cc23a8ab1117e233c0178899118e16bc09f8c9d036e055418888f9108a0ba4582882b13260d6a0dbc8cb101e07cc30488cf054a06dc17085cb051e1e746e58d46854b07cc04e8445108a0ba414783871b960e3c39c888705220c641be41b788ea11cc64e880f1562233c3258443036e185c4cf41b783e622fc4658443087617d42f688f910ba2c6444386471212266428e413f836e185c09f428f98120f920dbc60908e611d43604093918e11cc23a8ab1117e233c2d7802f1132232c21d841118ce2d5c4438c6d0c8500be46788cb0ce2231c0178887051e230c0498387036e29f443988450f42359c42e428f918e031e58488ce812700bc44388cf118e16bc2398475156222fc2088cc0805f00bc0498773051e00bc6ea88cb087631b46e8858f0ce2191446384450c32155c2fb84a9120622fa017c8cb0ce237346e9843b18da3744222831f06421d4c2d282f514fa092413a8375005e0aba049c913119619c46e68dd3087631b46e8864509fe11146ea80930ea6375c28b88bf0b4a0a9417a824908f609d420880551795024e6ea8913087631b400680930706031c152c8c7119e11142ab85f714c618244614093919619c46e68dd3087631b46e888c7119e0274049844505220a9c152827500ce298c26388c29baf375446586711b9a374c21d8c6d1ba2110c04e809b012611143a9819107060a4415382a507ee09d403182069bab232c21d8c6d1ba2110c04d8445002e068c0c88383050e16926e9c43b18da110c04e809b04c61e6c00b81a3063e06441c14dd18ce2190a6e7c2ed05ca16442cb8af89b9b232c59ec671056e0ea413583f0919f)) (q (ReplayFast.packedGroup 6 0x14ac3a7497f9612222e26d8e0d105e0b46283894f149d049e305831d06b2098400981eb04da05ca052c60b1362137426d82d1024e018c052857b90c6234c46c8df31061049e3c687850f1637cc3b040a585a2182c4d884dd09b60cfc0b9897f07aa0e3c6f0835705fa37c41ea862103ba13740a3801f0a9a02942958b290f721efc355873d0eda0ffc23e8e0516f2217c093882c814b136c26e854d07aa188470688610fda22b4445882f0a5214bc07285070af6293c11a873f0e921c1439287210d9e1204052819e9bc307346f083cc92ff05cc168860b1362137426d8319018e353c1ab8171070e22ac055897f1be31e343c2878b0ec226d62958e1092ff137426d82670082107422f82b91a5515ee26d8e0d10c220bc2088a4f0a9a25fa168c60b1362137426d89b507aa18841c782d110c61fc445888c511a623643b7830108fa37d42958b29003e383c3e087b90a0a140438686ab06da0dac2bd8219016e23fa168c60b136a0f544d884dd09b60b4403187850f162ca421287bf0e7a37f2168c60b136226d470984db02e637c40fc8cbf079a0d3416882751c2a385e58487849c2b092469549d984c209d24dace13063227644da83bd1a9e027a0f5ce1303d5323e121824b0f1d2d66121824b0f15251e121824b0f09222e4a3888b16b21d924a3c8d1128e20ba391c9451442323c46d42bf80c603d4709817303d707e404f412783da14ac2128621071e2ca418089690f821efc3de85090a061c84386873d0eda1b541f1836d098a12fc0f5817f016e177409386af0d661c8c1c085b5057e15b24dace13136a32fa647c425191d1eae20387aa9c2701940ff817296b325145ac49ff83f227fa648c0cb192132fe25e8cbf06a516de32985b70b6a2be2326c5d70c9a15a2708c50703da25a42ec8bea96b318845ac4e0f911a1dbc0318621071e05cc0ee8968986715342088c330abd1d3e21281ed0a0e1d3c6fe4d0b83da342a700c311066e0cd40b28be9043a3802611cc230af91bc647d89010de1383626e88d09c17192432185110a3218ac4ed45f98a2217e2704c5191855381e21288309c0b011c02584c4954f004c0c68aa7013d380e28881ac9c030c446a7862f16fe03ac07d8b7a9bff195c29588da9547141c0728aa283d707ac2a44dfd8a562ed244ac895065537ee03e878a9bd703e46f54df987b20f7a24dc411132a240424d8a4683c7078c2a24df78c5e190a3a0c52b08fa20cc0f6850708221d042a24df58a562c444998a069be714ac6f44c1d983a1efa6f8c1691bad37be07480f5003937b607480f50f0937ae07480f50f1537a623e8bea9bcb122c67a4ddd8366010428c841c9baf07fc0b84dc98672092c6a84ccf81e6041c5bd4639813a18e44334c679ac6333a610c18d01912fae0728a229587144c3d449dd8b420ae23d4c011003630822fcc5190021174622687a88977117428d42cf840a07f404f409d8976375c16785f909b62b0c2fc82cf09b602746e48c9917d617443148d2d082227743a289070ab6163c4f745f98bf21862167c09d1bba319c6e485f9059e02746e485f91836205a6e4c5f91b92290c6684dd7897602742fc866f1b9233446eb84a89ba712cc01a8d50994318cc29a865e978f00a403949e589b2279225dc4bb1ba602742fc8ae718ce136c60d8bc698cf200c3018814984300643cc4b4582ea05ec09a8065013d2a1e1c882e507bd27fe0ff809e936f18a461045d58a2e32822e9c635150d12ee6e985f9097626dc25d85d312ca02742ea81511022104440b86291bd227fc196823919ce1ffc3fe86451b2a190c2888b438b3e272c00c80110f31174e25d85f90ba626de6b18de28ba719ac04e8816897702746ee8b450ba617442fc8de5122a2fac2088ac309762d0c194855f0ef61ddc4db872f123a1e5c46c842f093e158c27f8c670b852d0e56186291bd512ee2088de90c52174c2e885d513fe0cb411c80e5160a2d0c3228d950c8613fc288858f0b3e269464f84bb13b537ae56184110ba617442518745120e24b42ad4de98ba6174437a86f3123a241c24f8d0f0ab5379e6a7889910e537963358ac29bc7136c5fe86189bc302441054ddf870e16a429286649bbb204c300881492a325441f349b788221dec3bb872f123a1db43cb842f13ba12ec27f8549136e0f6c57049ff8ba217544ff43d983c60f626edc53b0cd1374e6e984a893bb174c47944a9895227726eccd631409374e2fc8cd11ba6375e26d8dd5826e358c1eb4dd3813a37226e6c0a915f12cfe0f68b3e9b97166464f4a87950e2172668ccd10bf617f446c4dc9903236c62fd88149b5b19b4314815c9b1b004c005876e9a8f37241954d038a2214645904ce9877e0c641ae42a5892e0a3c1524cbf84c2027a5e4c40b0b1e327a0e5c1ad0362072c055820c9757144c2868c2a95370c7467449db8022006400d8784934f006400d80110edd203e33689568ebb1454407473b8632276a2a1c635063217da0ddc04f00a613420aeccbf135902760dd8a9b0bf2057430c8543013a22841678bc6813b0274471454383762b0a25ec04f1a0506ee2fc815d0c32051c4d38151179206ec4b28dad0dea247404e89910ba617e43228d4709fe36345d541bb828e137c04e89910ba21754321864512ae163c27f8b4301b2079c39d832d008a016437a86f30d7e) (ReplayFast.packedGroup 6 0x1d463a887ec8a630c840c6853100312dce07b8d8e95f712045404adb81ca249e49383e0953718841ea4a2381ea2dca50dc5eb1a0902b607480ac9413188451183d5127b032c6c7493b81ca241248bc039083d1d460238093145102b6190813101590f3e0e683ce8e9b063c70146df862624f227bc07d1bb912ee03e81b30356010427b84ba841706345ff81218bda0322057c395071e21a2056c4911841029605281210ff6228c0b881c310ce182c6468a9b11c2237433986df106a07b405680ed01fa1d5c12f831b0e7226c467f838702c61d044278d29122e2952056c0a5024205c44708a9b11ba323433986df084a02bc02a8063015a10cc6a881750e4e11ec08a8b9e815f048445180a502e2238454d88dd191a182c33986df106a07b42a6842502ee05ec6648115025e082c05580af127608bc133894f0bea11ec1aa84c3070e1d543a687510e42265436a83e313af28342e08566929f354401f84b2927709d4128825f15fa1d5c3c380410e5e253a36fc60b0ff62f9c08a842514d6175423d840b098624ec21745b1838213120b8c121014a235c470854d02e2219c1888d6308222e0c46e88f9084a372c42741718242235c0528a9b11ba11f4470854d119a22e43fc833f02e2109462e841115b61c9c3948c9f16b6244c48085910b621a4c24f8b070dbe282249ac5650b95048605281210622070c6b18b8311f236f430583111a1624d42958c6b1612234c23e85070822269249ac8d911a216bc3ecc599027d070e188855d0386128a2aec063009a03fc19c82431b52354225fc0cb1495128e07f817706721d2c02782431aaa100c259420f922625142b485d716a1070e075812f02ed048605281210ab905c6212814708fa104462e8431046a08f439387291442240429184bf0946070c059820e824304840528a9b1ae104863058d9f014a048403180651ac62e0c49a826d04e205c4097813302c6027c6a88d770be217d46a1840682e326c46ea8358824305c43058d9f014a24d46468a9b0ce62bec0978133196214ac0908b0910621dbc0f6825f0e7215243a083870ee234944eb41218c162bec0978133196214ac08a80fd02f6077410587d90fe222c4462854917aa1d943b8876714422514390899509822ca4090847b07aa0e1c25883190c5e286c1bf47d98fb234ac1288156996320bc46087ed115a23646958cb10f0a097c3a04cb18b5e15340f680fd049205ec10580a10156055c020825108162b543c08787122626543b687930ab615244758ccb0b96164429782e512bd2bee0bb89b101da03f46864935814a05c454d8935157320bc46882d183da0b4249ac52b1612234c6f4883082e3029449a805500c601940b8806500c6182c6cf80f917ce35441368271025e17c42fa840713ee350a0b8c0a51536182c6cf8171022a04cc04f8d7707aa0e3c65888d911a210445ab8afb086905c630589b1157205d40b88dd5863a343670b876e957303a46ea4935814a343454d860b1b3e375c64680f917ce33240bd81150ce607fc535809f08f609846bb8ab907aa14ac49a8b289baf02943058d9f1536375c09981151a1a37c404f81ff02f603d46f08b090ede1ce40d183cc9be3182c1308d7707aa0e3c55c8cb18a562ca46fa87bf11a61cf46584ab991b234ac3a082ef15721e126f0c13311b237b412f87411a55375e686860b02ee26c407a8dd59bda2c243b74db99b7213025f3c0f902ee05d4709806302e217d45f384b29b6f16bc6db4a6b81f229aa6cfc04f00a2025404b84bd018e0f32686c12f01d205da685cdb3109531ae4168c6b106115766b18d9f17062272090c6570caa0f8c2d685d70bb2187c2e082ed0982156c2ae840f046a257c0908ce092ff03e44bf4beb961220c25f4cb0911a12e0e305813707ad2c6e2868b1a953718446ea497f8a2e247c323488b851e20b23a7c529170505962fa8a9b1409029605288e109b62374305888b10ce1d3c07580fb02ca25fa3a7c88b10ce137446b847d179a08bc619874f136b141c41a488b9146182c26e88d7111620d43a7816501ea03a44bfc9b10ead1d3e21284dd11ae1d3c08a85230ea21b4456d494f881610ba445c47d03da0394283894f09411d3e30589b1084a1d3c0318de10ead1d3e709860b1362137446b87fb02e6375c0f581f9063a098465f8757115615342088275193e09242cc884e8e83090413a82ef05ee027a093ca55109d029605281271b3e14ac26e860b0e9e2f3458482430496234c3b78dbd0e8204bc4188e01127e07b428383d5070e34323a7c60b0622353c26e80eb01ee03ec0b2893f13620e1c3c58b7b0ec2186c68541278c16136c09380eb01f605944d88784824f136c3058bcd128e04bc1338be8814b182c26d80a502ca26c4093889f0af72c2444e412789ba136c093886311a6236423e852b17d620c407a80e90edd049e58484db10c237b409340a589b6368c26e84db014a15ec26e84db0e9e2c24093c4db105e07b444540a5814a045426e84db024e234c46c847d11be14ac2608a2112621d943dd8b2907aa18bc30b864509fe1502093cb0909b6383430b85af027e163c70588da814b136c6d184dd0c16136c052831d06ae0e1c093897f10c6234c46c89b5106125fe093860b063a0d6426e84db0e9e09b40b981dd12fd378618e826d06b11d3e430885f103a))) (q (q (ReplayFast.packedGroup 6 0xcb460981a7177a08d406581dd03ea19dc5a282bb0d4102b63fb80ad031637bc00e806300fa092425d8cc9008207fc04f841d05de117c51a42e391921fd445a835f072a21343a58239121e31841718bfa8d4b029443d44f989b613de6d088da897f21944c9823f04db261c00e416b83da13da096c12d02d6226c1ca8b5910be0d7c25f88d30b5e09b45c38717121e25145fd86571422045429288d11ac6133a136c16b097e234c5ac8be902d620b4469885f113604b40528d67108e1c2413644f78cb22e1a25fc4db08eb234458488d287b31c8437b870d09ed05ae0b58ccb10aa0f640b58da302d6227c2d787db112604b409f854d1ace16442cb883d08ea208c28380e5149e35b439f87450e86244c396876911de172c6e6854088eb227c2a68cb105fe1f743ed8893112e1c2427c887f0f1e18841cd821115fe1ee44ca8bb70d490f660b584db1b4509b61af82ff09720e540a3826c85cf16645674253872a0d7c17f875104a505ae096839502d6264c4c3823f080a0b9c3b08a090a4a14ac3c284db0c12286c26784cd066a013c6aa42e7930e264c07b8d3b067a08bc12389ed0e6905ae096839502d607b428381d50a9610443b28767128a24045498d9883ab0d7c56d416b825a02940b581d510c620746b885af10b6215c3e787d1196204fc208854d0b3216442cb88370e1213e41ea878d0c420c1c5ab82110f721efc4ca8bb70d561cbc2af847f086a10e4011868283ab04b41ca814705fe0d7c0ea8751079e0b9c1ec43cf97d620ba173c12d014a2bb41af839505ce1bec38089010eda0f3c2958093022a12fa1e7c84908ea068c1e7804f09f21e12173c62f06be2fec08a847505ce062c1e7852b0dfa1cfc3b284bf897e341237eca211bfa10946c684f90edd11d642481a3079e37b43c283c980c605da0eac12d06be0bfc1ca80a5028e12e40ea826d87920f5431080b70dda1c5c48d81a707be032c0ee82e102f605d4026826d022a2d143e486fb0dfa1c1c3dd836b0ca609dc3db41d58c12358c096835f072a07543e38829104a20c42d784110a9a04fc2c78597054e13fc23a81150f921bfc38086fd0daa1db43dd88ef1aca31c223ac4d1099e11ec29289a483ab18bc3048d6306be0bfc1ca81d5022a1f2448787170e12239c3e584748e1318246b181d5026a013c658818b09f2101c2238b1689f309244ee44758dfa1eec5f386fb1202243c208884b177a2bfc2ec883e83ab18bc26884cf0bea075427c837e82d7136c6b884db072a051c17f835f0ea205ac1ecc3d504a7094c295847d01262ca44998cf302461f0420087210dee1c3448d80e709ed094e310839506be0bfc3a888c1115a02dc37687170eca246c50781a718260f7c07380d503ea0f6438487070dfa1ee45fd82530b8905ae0b58aed08ea2faa4bac23918c111d61ca835f0126049408a84db0a5624cc23e862f05fe1d44173818b079e288c3b2897507f22ddc5b085490a0207d423a4a2383160e541af8093022a14ac4878a21128a17146fe86570aca1dbc4bac0f512e90b9e1ca835f0126048c295893308fa0bfc3a8841105ce20fe41f86ed0e7e1dcc601849f09fe141428086471762163c2ad42e7944237f4212884a82d70e5426d835f05fe1d44460882f115a2b443e4890f02d61d2c424416b83160f3c5118ded0f0a05a40b582e695a3136c460835f072a051c08a8a23109208e42088c6105c71bd447e891d0e362ef41714a2383160f3c6f689750f0913ae0c785111445096e109825a816f188417f8395121e1c144a28bfb06da2d9432a80b709d62b8a3a5c6ed0e2e241460980d50e95078e29781e289ef18840d38df9141d0b9e12484f685c70f7c60982e705c62b440944afb81aa2bea129cb8d0252094c5684c0381ce300a5acc993130e1e2c5ac8d909997264c4c3823f0f1d317e1748c5f0a952f064a3833c92eb0924031807d0082002c4ba84f6977b03545e04b8d8d0619f433b86b3025202240428bbd171a1874583497583d61074177897497cf11bc2368656921714045d8474b86be1bb438b890518c20f7c073823105ce0b8c485412d814a21ac09688510e9634d41ea80af17ce0ba441c88f9048e36445d34be783da2f9a096c0a510d621d4096883915db08e44f6c59905d227b4576412d814a21d4435812d05a2207a658c609092204c46b184d0825b0294658887510d61f540968b0b13ba1e4410881a307aa02bc180862110e221b43e988790b5e2c3c2a6813f0f722edc2c88597132a1a963558c6f0d49277603180f500fa33240bd804103fe027c17789dd08392c2e12482410f2104b6052886b025a0f3c07483d5015e18846658877161614ac6fa87bf022a1db4682c17503ba1522665c6090262358c3bf4cb189b631de43b8b0910f131ae1778d6e8e970c4c4c983370e9603ac3c84b618a5615020e9c37d03a60e0a107c5af041d024e04987c8884f188418383950a961d943b887690e0a2514390872b14062bfc3298b6307c615e41768b61084e31da504c50703da25a42ec8a088b2b10442ca842e97ab31f4623865288eb31f45ea84750bc5308623e848102512bde06a8af697cf0f8c38b8945161e21e20e9c1d303212e7e10f8790970703ec36d43cf8c5e03a4190818d17fe0e0c1448285079e06ac0d6807f0a220062499c46b08de23046fe89330cad) (ReplayFast.packedGroup 6 0xc641ab41af8f5e0e541c382a903e62c641ea81af0fa617443e541af855207cc58c83d50f5e0e1c3178bff014a24041ff839501c20d94140808701421bfc0c586af0ba21e4400f807d0f6208bc5178d031642063c1bf81af0bea08340e78cf48f6324045a688fb0c5e17c419784ff0a0a0bf42ed85df10b2191c1be87370b1e09dc351c5ad0d451bfe480862f01c20d9441c860b06320df437f84ff0c8e19e411183548dff07cc250854b08f61dc42fb86910b161a341118b40850307cc58c83d5070e18bc5ff80e112022d341cb8399072a0d943d8818b0f6617443c8801f046a21c4480839707322cc435086e117360a0433d86ff0a0a362a2e8c62f0d5e062c305831915660dfc0c785d08f6724045a688fb0c5e17c419784ff0a0a0bf42ed85df0c8e31f41be8b690b1e09dc351895e8f6307cc58c83d50c5e2404070884310721a14305831906fa068c6bb82910ade2c1c15e47af855202943c6c1f301c20d94672814f0e2e1c6438d85db0bc20bfc1818305128a23ec480863b13c2195451b8a2707fe12fc346852f00562daa3bcc5050a951d4663e875117a91dd62d78c710ea30b94634470d96aa2f54384c52f0a910ca62978c7c8553029419482a88dfb141c352c54b07b31bc43b34329872a200c1c783d5063218bc1c3837f02fa0ca455983d90ffa339c0f68507033615c636589aa87b318bc357818f0f510ca63ff82e9102a16bc6d542a9814a1c241ec8571014a1f0c404880d05522014180870d0f821ee43df87bb0dee240439784111abe10d42cb86a5177a16440118329046a2d3447f46a58822265419880e701aa157c485849a8ae31ff467381ed0a0e20542a587650ece251448089d315fd0aa60528571054e0aa42c781dd1abe1c6c3b487bb07c6152c28286fc87b3029435283d910091d2e6738b3e87b30f6448d86ed128a1c321ecc7c31012203407380d507b21f0438643d986020f62386c6210e191c8e28c85110f511a9605287c31012203435287fd19ce07b42838b870e2e1c644a286cb11f624040cf8333065a009c2ed85e106060c145008653094a1a0c29485ad08a610e2352c0a50e1215c435282a9019607741f087170e32251447d832d0bb61c3657f88148e1302943ff89ed04721ffa383c2e911ce1c6447d832b10b22c0449546ff988e257c63e854f0d451bf617282ed0f8620244068c7110291abe28c86ab8b42191a154c62f0316191c2d0859f0f52063c0d7807d05521ec43cc46a58c5e191c2d0859f0f521a660c7874d036201e4154820d039a0dea2f8c8fb0ee9171609585bf860a2bea012c5e106060c1451b80250cee1abc21685491bfa2cca15ac5190a221eb43d7859f056915c60c5862f0a32144429887a90f32167c1448aa487ff0ffc1fd88a9146e20222aec45108aa158225fc0470fd21e843e140ad982612fa052c0a5015a238a25fc5bf1935029605680a505c6219a0f5c4dd03d50b8e4c989871a7a36443ab42bb81d603ec3ab40a5814a02b443e88a3119a22e43fc814706be0aec26e81f511c223742a6842505c620d40f684bb05ca0bb425f823d024a1a0409686990dea01743978432824b304c092852d195e1c5a25fc35f18c2128c37686f3081e243c510890711da2a245a7895e89770d7c1f387190e361c7447d872b0e5a318447a842e85c717545e4897e857702b4052887d11460d7c17f88cd11721fe40a388d705c62384208854d1b6a213c251823d09f208d434182bb11ba12fc62884bb106a0e243848890897f0b9417684be89f303546078bbc897f19ec33b86970d0201743bc8c1289770d7c1ef87170e361c74487872b0e5a1ecc49a842e8947260463042e391ae0dc426d88dd11c2104423e84250a9a16545378c9e8577104423e84250a9a16545ad8c9f0ae22c1a0efc1df025908b618b80eb067105ae38c814591f625d2056c0ad028a05ac0fc8da282d705140b58da282eb122c5c5416b815a13640fa4145815a05140b580ff09ba05d42f585e91b9105d6339891482d7051405681f91ae202b40a281f9045a137446f88db06be0e540b580930e4620cc08a871701f2284c0ba422d828a1a920fcc67312c90516056814509ba07d46b881eb81fe07ac2fa894f067907ae07f855d094612346e44145815a029419284dd03ea31dc1ca82ff06be05140f581ed170e256438f876d03f214ac2a441f9872a0d7c5c38717128a2f9c38e872d0e3223ec02488ad11b2095c2d786570b9614bc176812c83d72fac15d414589ba03e4535851703d612344d9814503f206b20f5c4dd01f229ac28b89c902ea17c42fa848d009a018c0ee81eb0f560f8412e8271045a1c5c13b828b0e0a280c1ea42bb89ba23644178a6b091634ac4bf85a10b3e276a129cb0910ed07d66b184890c122ac44a681d90a7a10fc2868b2282d70d7c1ca852b02d504b63508681198e2252056c0ad025a2352090c1850d922c1a056c12d114204b405684be816f264c11f89870ec102b609686a5072a02b40f681d4815b04b446487f5116a13e4352835f072a051c41980ad04a6236c1ea8093022a02dc426874b121e28844a285c51bfa37fc2b288de816f1fdc0c58def02ee05d403181eb003a0a14190818d02420e0a056c12d09f21a9425c88330fee23243fa88b506be0bfc0a3841105c602b41ea80b70dda1c5c39f8c611806)) (q (ReplayFast.packedGroup 6 0x25a43b3834b9202274a063c93d062618bc063833713262fd419a883900761b1c39a8849017a03043048d370706345436f40c7862618bc3058b7f161a367c01d899311f22dec05d80bd0182031c1c186df0b16088a16ec047008a01241a5402180421a6a15ac3e712f2066a149c6450c5e2f6a0d3c0250322069c1c38395071e21441ea829305532fc440e42938ba227b441b41a7804a06440aa81f310ae1f3c0d3881d01b6141c10687650ee21d9c4a2872112020f9425382ed16262d3420b85d9027908362838c7e834f00940c8815503e6216c42b87cf041a141428081a70eca1dc43b389450e4226541f28b5505da2f5409e852f0bae30f432b41a7804a064410685010a0a13fc0aa81f310b6215c3e785490a4a14bc2958861082227b441b81a707aa188414987170e36251439582dd02790a4e1f28b5504120bb44af87b9132a2d3a0d3c62f054e069c3578b8e841b31fc24d876684130f94176870c834f14442214191804a02944008baf0196061c3fe811383da044a0c3cbaf0057264c5c24025804a00ac450410f858e15a2015c10f03220294012802b10fe0e6c194839f06021884403889b030e30e42808505047a08d407087db11261ae43dc820902b2069c5b6873f131a1c92104c1f10a7e31f432841a78d7208f411a80e102b22db404d41878602038421d8a4680570ca4403889b01c200ac41181e70df900ae3178367070e0ca4403889b01c21f6c4498897032e2ffc0d184870f1e08d411e8239054e20f42cf85a10ba201f4578886b09c2063c01582ff07460e841bf81dd0bea33d40e7820d01421a844a186c30cee05640c384810d3e1ae20cac5a115e1043e0c88387014a0094194889b100e082427f85071046289c3798907034e21fc1cd886b0c161d1c2c78325021e06c441e410f8e72191c08785ef0c5a09241ab878f032a02ec0e541a7900e03840d182a70b1e0a4c3798907034d0a4e317832f121a0bf4435837d0cf2182c2e88d7705210a062d687368413009405283291136201c0708c41144d06c652a889e8323029401283290552201c44d819110fe2dbc3768945050106460d88507104613fc070862f0c8e163c11e8239107a1abc2cf8af1031e06442ed8c0f0411064628085050fb6224c44b81910f821ef437b8aef05fa177c42c83830e6e09dc35342098bb2026a0d8c0e10de21d9c3dc82090e921bdc15a8aee821f1f74323862d0c562bc403f8a59146a0b341498017001e043c0d989b90361121e317822f0a3214442438239107a28bc298807d0f1d121e28c851115e10ca6403832502a90aa601282a911350af63178644856b176c0c842a9814a201c51386ed128a0a0443f80a5100e038451386f50eda1bb44a2891d041213fc3798907054e163c3a34281961e227a104c7db112e12842ec86550ca614bc2d985ad0a9607c415e41a7941a227a0c8caff113d04f632983290ca9009609e802511a904f601280a503220f541c7813c832300940c88387072a069c43d860b06320d5c1aa88df022a09442d787a115aa1b5435e41a7814a205a0c8c025014a04f63c68816804b00940528811064a34440d3882d027a1d2c1ea413d905a082440883670c5e0aa41c3839510ea182c18c837f05021b144f58357018604ec09e878b12e6064445b806100ee02c421f847085030c9468888471a4e0a02154c82d01b20c94688882d170e1c6447d8717128a121c19641a7804a0aa40d38387072a0e3c43a85d107a9069e01280a5102207cc1928d11056a0f540d38717128a2d5c46942b5804a029440881f3064a34445ca82b511a214ac32c42b5814a009440883251a222e5438f876d0e3a1cb438c88fb0e2e2514154862f0d5e171417082b50c8e167c3d6818f091e2294292853714022a543274093823e024a327c18f0e9a06c403c820c856b062c3178511056a14c46fd45c58c5e07cc2a584ff15c2191a154c025014a20440f983251a22211c604871f0eda0aa41c38395071e21d41ea860b063218bc1be81a31aee0a4433c8cd5054d0aa6052802510220c946888d2705520f543da88d2855302940128811064a344442382a910ea204425fc16b18110aa631780a5004a2044305831913ea35dc4b980a1064a34444238c090e2e251469381f305aa0aa40a784878bb62bfc46942a9864a34444238c090e3223ec38b894503e622f445487e9019e0aa41938a010a5e1c1a154c945108e349c45e88a90fd20cac118867b0cfa234c2d78aff1422175c30f84870b3631a2140c239137d06be3228d930f6100ae2888d84804b1ebc15481f301c20d94052802b0f821ee43df86f70d22240439e876d097e1a340af83ff12020e540f98365004a2bba015c7af07320e541c382a903e62c641ea80e106ca02940d7802b0e321ae43b38dc7097e1a345bc8b31022a1ac41408df30a0e1712015c62f01c223ec48086f115de289c1ff8b4d09fe141c28282fd0bb6177c2f086470f8e20a41be8a370b1e09dc01588590d461cda0d7c7af072a0e1c15481f316320f5431780e106ca2ffc0d787190d721d9c3ca89c118121a3417081150dfe062c2e8879100fa2c2c15c85490b1e193c2e141af8f5e0e5415481f301c20d9405288fb120206bc57783ff18121c5c38d871f144218ec3b684bf0d1a00940af42818502207a3d8caab0a391bfe41c82818c16) (ReplayFast.packedGroup 6 0xc26184834686e7079406d815883c30c0c0f0434b932a28aa186c5810aad0aa6188860b070e0e3c1aa83d504ce286211dc499120908ce17f8aee83c3216464581e11b89077e39086f707be0f8417682e503bd085636c8258841b168459041e183c22e720d3c83301de069a104cc6d1a9a2e620f7c5310c6e0062036c1ef00b629d2016c06d047601640168b2a83c7336c25241d192822bfa0e5c243003906461fe84010acd062601d80bb0215030636f8a191b1e030401d8406830b112c31b86d2827b092c3b0411b89da12040c440c9848e090c1258734818f06340e58d5d019201fc2f684930a61020e1e9864b014a125c012811b06de20040f9885b10ae1f3c43281d1018e2e5438b871b0e3e251431d876d0e9e1de42cc808302be016c09e408387a6192c0528497004a046c40080df01a207cc1b7808310ca07440638b950e3e1db42a5871d0e5a0ba442d88570f9e17242d68b0704661a0a09ec7090ea1031e08d864b07a6125c01280a510ca20040e8836f03e6215c3e78185018e0f5431081910a0214140f187170e36251431d8ba10279078e31081f310b6215c3e783e516aa0bb409e87bf0f7a1db4396870912be31f42c885c2832307cc0f18190818f061408d864b07a6125c0128837014a20041b7886503a2083440e862f0d5e031c27f82a70b3e2bcc0c78b950e2e1c644a2890109fa28fa0c2c11b0c960f4c24b8025106e020c052880106de21940e8820d03e6216c42b87cf0196034406f82a907aa18840c285010a0a12640048bb90e321d9c3dc8208830b07cc27081850e2e1c6438f894512021db41d141858c4207cc4b485290a5e13840688b550d421b0c6518185061a08541b98b030e150aa608d864b07a6125c01280a510020dbc43281d1041a207431786af055213fc153859f0d322bca154c64b07a6125c012811b10ca029440081d103e623dc1b78b95100108360f987cf01b6141c10681e30ece0d2c0c841d1872a2144305838f10a60c641c388630b5e0d5c39c8d770c5e0e641cb880103e6216c42b87d10f9e0dfc1be81d1013e028434282a9052a0ba414885cb0ade1e745838b02855320dc2e882a8856b07cc06d8507056906460f984e112d214a4206411b884e0f4c32580a506ea110c1ea849b0322020c1178b0d179e07cc08d449b830e1ff45c381ed0a0e23da213c083045e0f4c2138b0d1345109e22183d50c420dd41e9864b014a1f0c4048baf019600ac3fe81ed0a0e317c4b481e30ffe14ac2948bf3084e200a0d3c1a71065110e090808286eb020c1c7812107a90dbe0aa8800824308bc50c4117872a21ea041c64b07a6125c04180a5102e00944328375022e0c5c189831507aa00740c88d3b1065045e32583d3092e020c052802510ca0dd440b81f3119222d41b783d50c4206441c78833090e21345ca87170e361c7c4878705128a18ec3b68b2916ca1d3c221850509360c1c4fd836b06da045c13f81208937194c32a81f3119222d43fa88df0b6a16dc33f805b0d6631e2221c38f018f031c5ca436f8c960f4c24b8083014a00944328375102e34bc419836f0a0e192c1e984970106009443280a506ea205c0f98387072a21ec305835706aa0454221883301b61a3431d8a66890f0cd419b8ae90076091400e444386262d4c19a4375902e0f4c6a4831113da23e442642dd8d961ae20d3c1010039021e188862f1a6e021c1be41918a0e0e3c16e40838322069c052808313462dfc586803b06ea065c08580bb127e0e1c50485250a56110c0f9850718bd110e5f988491ac632721bac36313da04ae24d8d34810706440f981a7010604ac1c38395071e0f5469b817d06ea036c28382e90569021e5bf80bd010d0dd6189862f06fa34dc6c780bd010e352a095c12b06df141c16ec0c7170d04ae0f982dd07aa18841f087170e321c6c38f8705128a240431d876d17ce2d94588874f08860cfc305831116fe2c340658159022a0dd41ac836d06de08742f0830f04fe121c25086b50255110e0f9811b1a690b766c7862f03e60ba41f282dd09c213fc323858f18d216bc1d0c99317850b760f9871b0c761c7c3b6877917021c5c4a28be70c5e031c27f86470b1e264c24387751785031e38f876d18fd020e0d38083070e0e541c783d50c5e0c4c69b837d1b1e02f40438bf51071021e3058b0d1b3e00ec10f8b7a810706440d380c705ba0e843108085010e020c0f982ed07ca1c5c38d89450c76194c2d68ba10e0a140428285070196037c068849916fe2d9c58387370cf61b24186818517510e861ea84ff0c5e191c2c781f305da302c1f242dd8322069c06385010a0a141c1d084430c4210ec16e87170e321c6c4a289010c762f9c5b2865316c616b45d142dd8c4207cc1f282e10936264c69a82dd090e04f43e086910e06057c3f2805504a209d401d824717a5121e41280ef02020fe2221c3d50626141c21d899317ea121c19a43a18886069a063c1f3018e110c47b8a0b07423592270c2ed11ee0f92063c0c707aa07cc47b8b4709c21f2c16e87c70fa62dfc23c8ae90202010a270c0c707aa07cc31089690a5e14a4221840d98fe1d943b389451202194c25383fb081a31f224dc43b13262c345f9848780762f4a221c0cb0877264c19e83370496091c18b8734874718844b485290ef22e9409e43a197ba057a0f1c52f03c6))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc697829d9066036c1b985070d7218ec36589010e361da40cf84a71812371c4758bc683970ad41c48497028e072c14e88770cd60e3a14ec38703960ad414e866b093216a4012837110c624b409f429d870e0e2414e41e38032078a14ec02506e20a7401283710c1a19ac24c866309f714d46ca86430afe2c8214ec60d0cd60a720e5c2b50712219446d887b0c1a0e1c49f813b0e72072c5e681a797e2069a22dc07705650ad668e82b510c2214c1c388650c1a19ac33185350cd636543218aaf15e50ad61ea83131a3a0e1c15a88db06fa19ac24c8d950c8a162455589da856b0c4c68e83870c1a0ad4335845a83f30e043af8b4d03f10ad668e8313070e0dfc0be8d2f17ea20cc42682e9056912a6283819a88b70df433186611b26191429a858900361f5a200c14702a10e5603d88b71332116c40541c5838a0e521f2c09119ae35a465f41b98372277a1ccc115084d0e560dc81c1163904e608f87ea818b24fc18881430e720dbc06281390bee155c22585851bb50e3e26f896c86df065c1888abd02861ce45bd82370697092c5e6429d927e198c265896c850313ec4b3423782022f4455e8b7a80e300ec10e8756804f0a7414d802700e107e6299854883eb10042af41d18c6e0a020a7c0e7046e0cca08bc01300161e6205ec60b06222ba44ae40939382262414d407588fa1d4c2d3402583f2192c05e80a303a202f401281f9022e01d41ea836f172a1c5c4a28b571652236203ac07518ee0dbc0a780931ae1053e317836f118222b43f6886111b236d42d7814f109220bc35785170c8e163c2cf85e313b614946f240758c5e0dbc0a3864b07a6182c6bb83191b3e1bbc1c783cf0a2e14bc6d28647077a185c2c7830d013e195c497848d080e2574081875d00ea06cc25b801103ba102c2cf8d0b05d20f9438b8719069607d21c7c3190c160dbc1c78b091ae223143f888b1029d0e3e317836f118222b43f6886111b236dc0a78849079e145c35786470b3e0c3449789da86df051c1b2836e83a302f40fc864b01460742154cd8f03c312ac32241d183f202f4012811703c20f5431082a9048e11e44a4833d020e1e140e8876e85532f1468541e1828e192c1e9862f0626286415489491346251c2958b34817b07840128117071e0f5431080bd0fd222a40f9839511a50e5e69d8ae913261e2a1cac5af15fe1efc3de876d0e5a15244f98dcf0b950e3e1e98bf5017a211c6938d448503160c1c1414f813a07cc06c86a303be2cd40a7823d0ee21f0429485db10b223ac14086528553182c5868b7f1b3e2c9410e8cce804b07e408b838f004a0f52057c6f70665009632580af004a028c0f0c64b07a60f5c2544025870e0e5405780251ae21c1c31783970732051c1548bff0a5e21c443687d310ee068c0f9852b0f22152400f87710e421bdc6e381e11a8d0aa61c38395015e35c4383839707320aa2384c52b01b20ccc5be86f4855307cc3178147079e1c2430582a88e1321c443687d310ee14ac38442a9863233041ab40258c9602bc31c808307a6009442f40af855202ba384c5490ee21c8437b8dc7025914be30585d1063218bc28b852f0c8e0df4061867904460d72383c14706ca1b7c154836e8dff154c2b346fd8c122532341c11f121e288434146df87a6268a1ebc09d004907e60fc83d68da7194446d4093813a024a0fcc64b07a607e427b46c986ca079406c89268caf195c25846c78a4a1af66b18ab08d6b12346a846a386ca079406c89bd07c11a7e4c9869992921a4e083801c8d0732a435d46598a9230642194657895e1ccc07884028ca3358c327c4d70c122a72326c4d709122ac465a899e8c47094429845c5848e170e19e8335062a2eea1ebc3d70bf602f446943d78106235201fc03f0805045e08b85c30b8a0f4c32583d70149173e48a85e90bca1b022e2c09d07a6192c05244a9817a217a0f7c4db0c7202920b8cd631105031e06385150a1e07ba08bc5c302e2192c1e984a9014902be057811682e3170c05e83d30b8a192c46985fb02e1171626e81c28b8702f43258811102e028c2c588148b5b041c07987988b172c2440941cb8496072a2b5c04b009215aa0fac945122609444318d990b5a07d205ec0bd0b160274041458b81060f5e2fd8862845727c43088335066e264c25e813b00762dea06bc58b0456155a05ec0bd0c9612a404140bd81ae020c2fd82a9017a065c1d08b7e817b07cc4188bf30a0e317c42540af870e0e540578d37062618bc50c8d8f06fa00ec05e8b9e83c7004400d8b7a81af020c32584a90106035c32585fd0bf6236409b84db1ac60f5a06bcdb10105011620b859703c500ce21f8032805b035c0164021808a00822dac3190b69139e2c984e68b6f183c6f344938c52203a107c629092500ce0478032805b105401641258c0a04920fac5fb041d028e26b81f48043028c010440188022ec22dacd4f13ed139e31184e687af18441eb45b38c222ff227cc30509f10afe00582be8b5b173c3264581802a1d02105c321041515be04e8bd68a87136c6584537863227d2298c6010d2514be317837e89fb183c2a144ed840a310a270c09d0f91126e3068ca08933181c4db4493942a2642230c6071835110e3078ce8884f183c39d440d8c5e37421efc461122d0e8e1888ba681ab03541bac305065907a617681e907cd) (q (ReplayFast.packedGroup 6 0x140424e81f4836b13c463d4093845e27b2030c0610492010202bc02507a6024c02b8a650dbe2fcc234884f106a069617485991629015e012809303e6015c1f0871f0eda1de438d863b0e32240447d87171226050c45c88cd0ff2069441a846910ce02740708aef144e035411987a102be2d3417e85df0bc20c0c011887d022a28dc47f835904a223842d5842d0ad9024e5f88092835f079443d88db1af228c41f041a58a0e079402b8c628343254c1f040c193260304186864281271004049419b8c1e06261df81b482fb07cc672414185fe0c0443440d18b523162049c0930cd60342090c6050d05034604980250286015c63d80c58a4a2cd2049c057012621940f980c510f60f84603871b07aa18ec0d040c580ae0bfc2b7814d181902f6604871d0e5a0b9a054c71707b9024e69788328113295c2184087877e0d5203ac0c9066901c61888d4e80af015c0128089070e0f4c0a1807114ca1b7c188835511c209444c7407180e201d428380db03ca009404486a510cd01d6038819701120e1c0128497028e01d4448838910fa24fc586818916fd01d60388057004a0224471838707a634dc043817d10fa047c1134071804a02241e9883500ea299403886de80eb022401288350286015c25c88e306e20e1c0a380c50126219c478887d015201d444840a997fe14dc18c85d102820d741be86790445024e41a8143070e051c0498891071221f41888b0d16fe02a405e40c580ae11f425c80250112238c1b888cd0ff20314433863901c223c40e2864709fe1bc454087190602371c4e082c10e210316012808911c6015c062814309720dc43fd8387092e051c3238519034a14444488c2b071221f41888b0d16fe02f4574803b01a21122062c3710c8501c61888b7f01de34f419a4057804a0224471807110ce03841e98a65070e031443e805711f61bc42d38a27112226d42e88d80818b0094044807110ce03841e98a6507220e4c0d7409397fe34f450c4071804a022447188dd06e20e1c0388093062208aa049c50703e6009404488e3070e21f41c483d51a6e05f40cd4071804a050c04488e300e20dc41c3883501260cfc1888b0d16fe0d54054cae9043a08da049c02501520224471858f06e20e1c1e98d1710fa0e241ea83131aa60df433c8c2b04ee16844278d290242024a038c089004a01c443380e107a6299447183710c8e13fc37887190d721d9c02b81b9072208cc37a891d018901c6044802511ba0e1c0a181f9062224fc1aa813b161a01c45bf41f9804a02a40f9808911c60dc41c383d31a2e21f41c483d51a6e0a9c0be84ff034a20d40cdc5710335069618988e306fa09dc5558d3707a6069428c833b185608bc144884f1a521664049419b83ca036c0cd40a981120094054833f11c60dc41e981f910ce299407080571a5a1bc202bc1f3004a022445c88cd0ff21c6435c89c10582015a0fcc089004a23740548611067e238c1b8838706220d5c09d836f17e220d2054c025011221f424b838711c60dc41c488910152219c070839307220f4c68b81af84661bd447e891d0eda1c6c062c1f3004a23343fc81f881530c4c69b81af031e364c32186791855022624b8147011202a425c82b4815307cc062829d07aa169c37a876d123a1afc1c580a9067e125c0a383ff01c20d9459b8b7900ad0a76012838701120dc4054866b028606d618c829c83430e643d040a9811200940a1838706e219ac331849903e602a427d8876815303141b282330dea1db40128143070e02241b8866b0cc61494696854480af03841b2815f0372015c2d389c301520dca02bc365004a1c441d38dc700ae1c3c0d08718811307cc06280891a3a0e2443d85ef03690b562a4805b05b902260f98089018a038416a408981120e3c43d8319111e0e2c062836501c20bf457786f50d7e06e447e871b0eda247446487f5004a07e66e381f881130314070808905ab2fdc46f41a190b230e2044c1f3071e21ec06280e106ca06d444780890342121c41986b90a0e1bc2044c8b50fea03841b2808905820b541f387190e3623ec31d80d515de05641818b6a836b00940a180e106ca0e1c2d386f50d7e29020d0c1f310f623243fb87f506ca0e1c0128367090e1ae431d88fb12021c6c57783e71812371c2f082e1109a1c4451b8c01156621740da840b00c226641be837f041221bc0d08394890f21ec012814301c20d941c38a40871f031447880c506ca08cc47e871b0dea1db448e82ff07260e4401288c90fea03840f98c0d07ce02a40fc437383e61bd43b6891d01c200940fc40c5828e054406243698cd60a7216ec7630a65072e1c4887a818b072c06284b9092e0b660a382b589be118214ec6610c8a13d46c986430afe078a13dc58905b216f2113c1f301b60dcc16e84a883c711340f140d1844e005c6ad40c590ca23243fa81cb09720e1c15a893f022a031430d86330c6234745cc838b089e07cc068883301b60dcc28386b90c761b2c480871b033e129c6048dc7178d03460f9838d07160e1c49f8115062222d446487f508fa065c243884d18120ba438c871b0e4229d4372863b00421a3406580d101be2f34117829904fe0da413d88ff0a02149c27740c5828e0e1c49f80c3022a23243fa81f3071e223c1c5829d070e009419f80c4871f0e1c5cb42b591921fd443d8391023e) (ReplayFast.packedGroup 6 0x79601288d700ae20620f0c4dd08c106d61338358835f0e741b582c50ca5062632486450c5a272a068c0d110aa00ec117818904821e3c07680f11046201c0d784ab09ae22740f388a103620ca438441b1895a229a0d7c89f1142118445180a30af5062641e818901a2215401d822f049e005c10f81090196027444f8a550efa1bdc19882ff060221ac43f88270149062606888550076032c11780f10f1e068c43f830106621bcc48381b082ef18a4052414d887e112c2d240dd89ae31ca068c0f3191d031e12f8580818b0094338883c81532ab40bb40718622353c5bd406d877e0ea447180251141007e00f866b0c96050c038806d19e20344063896503e603741ea83010152031406c814909fe0cb458186f4829319ac3148644818b0274335864b028620c4703854d018a16a46278b5b0ace1564309878881530c040f987ed118220bc06c80a9065903763148188818f007c038806d0c9619ac67880d1028e194406e81f302820f5431481430292031c06c86a90659031e0f980c7103d052643b882f07121b2206ec66b0c5237dc6ca86450b3e07cc28689e7051e0e644ed40d180da030c325866b19e2050c3e78857103a07944b2886310c218042a68425018a16a46278c5b0ace165c2c882e505da1e1c63a8b7c818719ac314824708c2078419e406d80ae01b2054c9c311fa0b94113871b16e101b633586290c96050c6ca86430c8a167c0da87ac80c31abc6cd8642803f02a403080c307aa0c0400f88db03e601b441988df01b229c453980d1070e0532036c1f30fea22d41808057032e01b40be8b350e2e1c6438d871f0a4e14b438288fb132a18ec3b6832b123633b42a58235019e19f41e5875b06da142c2eb888080db07cc3fa88b511920c0404e838707160e3446f80d1019e05240368681035e03744e241af884a1bb437a8acb0e5e1db42d5842f081e0ad20a4c425022a05241a98c4d04a2256c39340d18602246c53886ed022a244c3118352803f02a406183d506020b64030864b0286135c4b28d63129a2ac408a813b0a4a197439c88c9116a1fd400e81f3166a01b400f854907160e34154877081870b64030864b028601c40a3863506320efc6bb84270e7203440618385051216f450b81d9190a14ea068c64b02860efc39c848909fa2acc2ab40618152034403083d510f60e2416088da818f047c0fc40618152018406881f3018e036441940c790f6088408f88da80c318d406880a905b201c41e98147031606bc063801d0016092403e8c6b046e01840088289055e0bdc1e087e3013d0186124807d18d6002c20d851500c21f340d987a5013d031e19080c680db0bb403642378a1e33da0ddc1430c3106be08181f3019603c43c281390f2103460a3865105b102a616c864b028601c40a380d101521bbc4328699053902a6325814309ae12244b281bb1ac62ac432d865d0e7202a443240d185b201c406881af07aa0b741b780cb00ae091c2e2833905fa21ec41988db071208da0d7c07117ea2192068c2d900e2192c0a180570fee21ec43282470b8a034441981af0d8e2cd21b7c85110c20e2418381f314f50b760a3865085b3015c46a42d5863a2b1a154c6f71a8d0a761238bcc846f1aec488868a83f30e240fc4227860207cc48d8a730dea1db42a5850305a908863f589048337092422d40d1870e0e241ea8635062629dc3628cce8113105402c8088815f0364482407180e219ac1b940a98622333c6e44071844e0344054860f0336051c377837300e202f440d8849160a212c41b854d084a036406285a9189e2d6c2b38559015e1e22062c629018901c6314860f0c960c440388ccf179a355c13385f719fe0c341108c4b19f5089e4b280d180ae0b72054c373053a07941ca82d901a202a441c885101b221e452a82391b2d02a61ca81e5015221241cc883681530aa417481e50cd6192c0a186290732218c2a68227046e02a2154c36f10c10346335864b028618a41548ae7074e20e443b887905d2153421280d118b50e9e1ea8389060e0e9c53d8848874f0f541c48bc485b30e5416c439981b204e21cac057028e194416ec0bd108d0a761b9866b0c96050c0cd8057028e20b440d881f05d207cc328882f023e0a74154881d181207e438f8d1f0eda2892154c66b0c520aa4230429d93f20f5213bc6610446198a0cdc05704ee0dcc314866b053a18a4335819b07aa183c02b82dd108e20dc425851712ca02742a686411092163c2128c4f0b52031624c865f070e031216ec66b0c52015c1ca85170c82163c16e439590be234c1c7c239092a29521b9c0bd10990cee1fe83fb085d0b761748c0b18110ad60f980570a92152c271867f0eb6142a13bc05704ee18a4335829d056a211c41c88370a2e36941ea838905ba2124160c1f3023e07e215ac05704ee18a4335829d056a21d44288da507aa08e450786f3120e295443c42b584ee19ac1608da507aa0cec1c486290cd6145c16e82b506df36d446c433b80ae18a4335829d0a2e07cc16e886105d227e216ec4d709121b02160c05704ee18a4335829d097e217a15accdf028a1bea14ec6450a2e0e5a13bc87b109a34bc25f8864846f21844318425024108ae11c8a0c844f0e1c68f8661044714942d48984843b0f9c38c88fb124104e609c890483f30f8448884e083eb08f466141c58a0a))) (q (q (ReplayFast.packedGroup 6 0x2ec43188df021a205401084ff013a22c43f987f102e205b423e85bf0822127c5e587490e8a1d0c39086f7120e1da466281bf16c2008c11a884b11c219dc34b805d0142371c44f888714f905a646f810d102a02ec431809d02d2078405241bf924208e42cc8ac882d3043440a88df0042143428989a7074213fc05d8863013a05c464c816d191a35f4470887910962d8417f8d7b124104360868445072a06fc469896511b2237c0b4883103ce02ec43180d9028e04e443c860b143e2234180828a837f05a441881e70176218c06c802109fe1a920b4c8df004213fc05d88630a2e144428c88d30742269c07086430b3e212c11c8c410665008601088de821b0dd444f4021873202ec431810d102a00840b488d3030a0dd444f836b1062036412e888d06020adc1ad41af81320f920b4c0bb10c6043440a80e1030a015c44f825d111a2dbc37a891d169a1bcc483872f0176218c07088c511621fc42088a5319ba10d401182351735056e3358d58821b0434469802109ba12c42f480bb10c6027416f8914821b02ec43188df021a02740b8816d0042056c4188aa30e861da42838b6103ed056e23383a10c89043605d8863013a02940a488de810f25442a54083859e05a44ce40218176021c46980cb10c60274462825f01062054086818500ae065c46f82bd111a191432481b106022dbc31083a10b1e1bb437a86f3089e168438289450d7e2474374884b035e06fc5a68239053e008453c81f11746153c0ad429f85420a7c175827f17450be61fb83f305f22112041c25f02da237c04388d30822032c52587450da210d43a187690e7e25145108147010607de0a488e08107234c05d8863013a23143f8864b01060f5c2958b6104ba281c2a48cbd0a0e22345a58b6303ed097e12f80bb10c6027416fc17111bd097e04388d3102a015c23941718ce219ac052408784be236424484d7156a021c44682df113e0cbc1c5866f12da05c21c5c8d90146237a197c087111a0b7c44f8ab5088a245216fc8d909ae2ad406580bb10c60094470832f01f220c416f835f122a21e46b185b285bf02ec431891b11fa1c6c5c38c67071221e212fc8df0176218c043888d0602032c12f883107960ade338828b102a13742e7428b8176218c0a381e7030a04e419688790dea1afc3b681590a920454292852b133a23841da8a9884bf02ec4318087111a0c0406580f9102a061419686ed0dea25143b68375113e19c40d8852b162215241c381dd07e5061640a80bb02aa0544470408791be021c40a80bb04ba0e2a043c0f901da03f4043818511bd097631786710c89061605d88630ede02743f981e1030a0292043c0fd01da1dbc05d8863063e027412f8087056e02920c2c3ab0fe606144e781fd073d061618f83ef059e07f412e828b030a16ec16f43ab89ba0eac42282cf05f6336406e841f08ae0f7c33343dd86ce0e1414943998ce2227c012866b11c10e5605d838b913e35041ba42cd8912136425840bb91be0b3405d83ca859b234c16680bb113e00944708057102a237c33586291a5a05b423e8411093e1d143a189070ed215841178399106207b42a542cd8b1e237c05d889f004a23843358954849718844b0416d91b22ad452140bb8716212c2cc88df088a092c0a3816d01760f7446982cd10620e5419a822f1ae634021cac9930bd617bc30c83ed09bd0e2e46f824b072a234c1c5819708f2051c0b680bb07f60fb42f788f887db19c432286431b26147418684f109e60fb21fdc0bb10f21fcc46c8b3b0e7e288446783fb0f450fb630485f71b0e0c5c5fc43a18c5a18ac4d341d18626363c50c83ad143a074423b439592920e5423c83a10679092e40a8987132608fc3b7416d87ba234c1cf87f302da205412583ed13422fc4418424b888a0fc20b6c39f0fe60b3c179816d0496090c4c3876e82db0cf407d80eb02da26bc3b7438b871620c21ffc60d0cc10fee29588e087bb25244c9876f04960ece083833c873f11141f942cd95d234ec1cf42a38a0e1a1a148c2a3059a0a421d3c3f707e60ecc4e743a1820e1dba05dc311066e0e841888335074e065c1ee8311066a0cdc01d860b021602ec0da43dd86220cd419b803b12920e7a1e5c89f004a23840f0832e874f0cdc4c3803b073f264c3b7439d825e0c7470985b68733065c19e8335062a2f0a1cac24d048a1dba1c5cae908f22f0c36d876e870b19c40a480a486eb009400f88e0865f2054163c151003d033e067837484b7027424784cd0a6a02920adc62104fe1a9a053c11f01c20bfc04e873f0e92243c51086f70d22337c1a48523065e056c0ac81b9058e029c04584250dba096a098c491026213421a2c3f707e2081442242899aa212cc006828882530d241a281c102510dce3188bde832b065441e436f889a006c00880190806101c257436d8b3a0a84229856086d7145c4ab86490bda18b431584b51082004420f43298bfa28844a28db8861317d423d8a8506b10b7626d87e10bea281216cc62117590b16335829c85830e1c18441c781b235e20bfc52d02fe131449881c6832b167c0ca40df81be104a15acb930a32208a090c11f144204845658ddf09890aa64c08330853b0f5c4514289806a02a2127c1511145021e3078086837f0e7c1b681bf0ca908de2868ac2844f16ac37f421f860224820fcc5170c91) (ReplayFast.packedGroup 6 0x25942bd40a391460a746ce80a311391006584802085b719bc1da83f484c70b6c13143ff85ee0bbc0284167859e09840b3899c842b15341138afd0ace1cdc164821487f704bc21343ed94660aca1f4c31d0fcd0f96188899d09da0b3c0ad8a6902e50f862a68c2f14190f6e11c8a0d00410f5e031817a879700fc68443c180ca05e2102c5e90bea0b3c10283b101290eae029837e87530fa419783a782660d4a15fc2bf0266014200fc365003d0e8e48180208743016c21942f98c12135c6b1894c83fb28844898bb283a70be41a281fd0495005e00b82870316074a1cfc2950b450e66670855a8017002c1d343958016242205dc00b0175020e005808285f3002c17c438b801627fa01fc00b007d0d1600583448183002c06043758016355a1b1c00b0f550d760058dac86b7002c2e942cf80160b3a0aec00b02b90d060058cce805f002c017432f8016273a178c00b06810bae00589a885bf002c4d042dd8016262a169c00b1aa90ade0058924853f002c467428b8016161a13bc00b1195097e00588c68497002c17841f78016100a0dfc00b088d05fe005844882e3002c2034169801610f20adc00b117d048600588aa822f002c44c409f80160f0204bc00b110d02560058872811b002c169407180162172029c00b10890146005809e809f059409b8030809b03646134015802a009400f8756802b002c00e83d3080e10241b18cfd0746009461487568027135c54b84d08017004c005801500a21e640b8878f009a013c3ab81431925013600a8013001601443cc81710f1e0084038833f012e025404680530c2e013432585af16121e146538973027e163c2cc801d0e6a37dc1e88a7c809b185430b80150026002c028879902e21e3c010854d00e2180c3ab815102d2013408b8785023e2fb42128277165a095c12a8121003a0e1c1d786b70e4e124c1ea8c4d0ec201640f38d7902fe033445d404d8c2e0054009800b009a163c321801c809b005400580130eae01340468097012a25cc09f8020809b00540058013011a025c04a89730822014426f81510c2e1e640b8878f004215340388603009a16a424d8185089a0f54318830707fe0e1c0ad8903193e1dcc2b28c0482b7185c00a80130016166400e8d7d0e69014600a800b002600842a680710c06025c04a808d00a2136c26e86170c2a1e144b98b09084a10440fb847d037e1d5a028c0150016004c027875708c20072027c0150016004c010809500a6013c3258b0900a21e1208bc053009e135c37e40518c121dfa026c051009a117c2318441087e025c04a808d02b625cc06e87ef0a76045c00a800b002605c43c7415b809a1fdc2c780211b2a04fc2d787fa80a301443e2404d888210fc04b80150016004c026878f004a1d5c0a181710f8a16f43fb862908c2136c0ad4171802a002c00980250eae01c419f86df003d013621f8095009a14ec3f78441012e045e08b86070cde16f432f81698c521fda08bc1690ff5014621f824b02e21fca026c117009a1f1426d8c94809b045c33780150026002c4b2878b0822014402680210a9a097c481855f0b3208bc4bd873484bf00540058013022e19bc4b2878b0ef62474680825e822f182400a800b002610fc04a8053009e14f43bf8ab109b61e2c08b8617002a002c0098bf104bf1d8469f87f6849736543fb41f786e21fda0c2c3af0c6a0ffa0b8c7fb012a014c027853d161236fc3f7410d8cda1912038c7d50c161f5400a800b002601c40c287f7021a01c433889650fde05a658487f2821b05a400a8171021a055408b410d8faa013c0288071021a0d4c1c383590bde18840fb87f682e301443ea804f00e204341ac85ef0c421fdc0b887c5009e01441a9838703ef014c33882dd0fde14ac4f08d2d183905c63ea804f00a205a43e8810d002a004c005878b06a60e1c5b786ed02db25140b84071802a002c009878f004a005400580130eae1fdc314800b002a004c3ea80710fa202743c7866b00a60144010854d02da054464682dd0f161fbc208847d084a06fe53f8c5716b505b63ea80530042013c0288353070e043400a800b0026007c3e28c8d05ba05b43c587ef0e62320a0c2c757076a12f20b8cb0f004105b6026804f0e421bdc1f08c91123505a63ea800b0746353a086c7d5012e02540468051002a002c027801315220c6422187fb021a0d741d480250f1d043630587d481770d141f982fb1089008e31a86610cc6008c547837d06f60c841404023802e0c7c140837e8043008c0c288df021a234c05d8863004605a443c835f113e008404e817102da07dc470814306e230dc0df87450822241c1258d7d1b2a269a125c0bb10c6293442541f78176218c011835f113e008427f809d0fe614ac5b08c1d0ece092c480888d154600bc418410d9ac602ec431802302d221e41af889f004213fc04e84dd193223840fb84b90a562d843b288df128a145c289850d021a092c1d089a70bd617a44468289081a03b42c181d283ef008c05d886302d221e41af889f1932137401088d9156a2ac44a68135194905a6011802109fe02ec431809d0fe6182c0b484dd09b6234c46c88df02e206fc3a287430e5a1da45b088e1132207dc44f854b0a820f6c2928c490b9507de4c8815c837f11f401084ff11e505a630580bb10c6027446f810d82e21862011c16911a6)) (q (ReplayFast.packedGroup 6 0x219c04e8a2112262a24298822704b22d740008213081e01745974085884a153404e80850a5a19642a487650ece1da45108913132a1cac544822718de10bc02e840f07321a52002c54d085a10940f6809d000a04b429685490eca1dc451085b103bd0016212854d03da027417681e9010e316c38b85090a0616ac489823f0146225400281f4885b0b945f241259ac6074443381ed028622e43fc833f06be10b446e8425087a12ec09282ed05ca04b221ec35f0a9a1bb437a86f311fa244c35f872f120e1c6c4778c6f1826371c1518695038e0174626442d8c9e096e4a6892904b610b221cc1d110ce0f6e17385990f2a26541ed4349841e02942458a3881af0744433809d15ea235c0f28021070a13fc06b822911b9035e57a81e503a219c40f780211ac6219c0a188d715da213c208837109fe18fc21c870301ad08a623e84250b29035e27f84110042050c2a18a9f06920154139827100c62f2c158875708f6035c11485f686930d2429e81d9039e05e21a4c1d110ce027426784cd156e045409a847b10fa0ffc61982ff06be08bc669834888731cc43a48771085e127c2a0842508f6149426688dc87cb2bd41d1c9911afa2eac322436d930e2e0c23c875685c7027453642a18a223822148c61102b62a8415b41d183a2235c4a489931a7a0ecc3ab41d188220b8c40c805711c62bd4471837103a21d14483827f8c86163c1d141d185c62064234883501b6141c253410d81d604bc1f240e981ea03a43ab406b86360c743ab40378522226c01b888903a2072201bc06b0522226c21c803680d70a4444d8397021900de0108037108e166403582e107e20e1c13cc9f312962c3a035c621004216bc01b8847072e20b42cc87e91152171c3c9879f0f2a2514375899505360a841b6827f04f201ac57c8b50887323541cb8037045e0cd42f786450872190a148c02511ae08cc5ac881083a300dc46a862f1bee074432241c986260fc41f9832f0f4a072431b837b1432264c14841838302060c20d410d91ae00dc46a8991021a27bc21ccd93086334e42d2438d871a304201bc43111ae009444d82f50862235c012889b006e0fc41fb824701550a7e5f9829e886300dc4aa88d481570ae415880ab02d90ec622083f107622d240ad416d839a10c201bc8d5087220442d0859f0f5a18b432284f108f200dc21e878a806f11e4030882d03ce191427f8bf5111209345868335067a21d42f5803702da235c33184430466226a221c25f076e0484566416d8736152c0b68764887311e421c443d862e23e221ccb83130e1e2a219c50b07321d62218c2d700a101c631a8070885b04d429e410d8c520432106c59f04190b36166892301510166212872f0e7a313426184c500b21214296867b02b90856180809d01ca0cc437686f51226251448e84a10bba16bc2b481f915fe094452282528147028c10a40a78146029a213c0a31551071605181c48837028c47f41df8146077a096c0a3025902b605180ac8827028c6bf440981463192203c0a319c1100e0518b0687cf028c34d4073814601ca1ecc0a312bd0e6605186748703028c33f4333814610e216cc0a30d090b1e0518380858b028c350408b8146022a151c0a30d1d08fe051873682bb028c34041598ce20b12095c0e5064a141c0aa83d9054504260cb8108819f033c07781011ae9033e07b8057020203bc4c987988147028c46440c389122c8a051c15d101a0084051885b019e225c061846f0ce2259445e8159027e2fc430185990255057601080a310b6264c4c3823f0e29033e0618025119a19ac11984c71019030e46080210c02153406787870e7a0b1c45e89130f26028c42d846d08de2c2446686290cd6030c0f08843101a0b9c4c2889702ba21c2163c46d08d62ed2053c361014d04e61b0813884430d8411042a786be24ea14ec6011b81071e1b081c6835f0f140d74233828e0b1a0fcc5ff05b106e61b08cde83330d8411940a3919206e444b8025119a028c04e81e1033106e6051809d0372233464c8198837311ac53087810f0626543dd8a55108623245f38671070e29f2051c0a3064a20340a88155119906660ac88bc8147028c45e809d02b311bc235854d08222d6a051c0a30eca244c04e819881472324051846d0a8213fc0dc815906020af41ea41b9813a1bb448981998a9a033a0acc46d0a822de405184ff02b220a40cc832c82b311b4237809d057a221467881f90c42163c5f140a38ce219ac05140cf88d611bc2b340a381460082052c9370d5e20aa051c0a3013a02940128819064a299401288e3103207940f9849711722334067808707ce13fc38e871f0e5a1db42e685cb0a92163c22a85ab09c60a9c33f83d50eb6270c06c850a819f00940f282e505da358c40c81f311721fe4466809d0a9a056411a823d037223742128bbf06660a743b287710ece288456586f7132a2a242e080cf07310cce2a685910b56313a0dcc64d194d05660ac8591169e16ac51641598a9a0b9417681f311721fe404e81b9106a145c0ac80cb19722374212829d0eca1d9c489899513ad0a762a4854b18ea114422a8c9e82b30b9417681f306661bd437988fd0d7e1db4483871b02b215242a5817d0382138c2ae8b5c83730b9417681f301b21a8c19986f50d7e1db40dc854b11d6140c5ae40a38146228c339829d0042) (ReplayFast.packedGroup 6 0x341a090c51709ba29ac1668c1702f617a4090835482c3003c1e541338b32059a05dc0bb0266037628b86710c92255c678836b0c5604142d2845f01ba35c2099c0bb026619c41b541338176145c05381b104ba19c41ea86490b1e008467586f3043d02ee05380bb10aa04cc28b81b1026f359c01041338176215428b813702c212c40b2813282cf08e42b041659726117c30b864882c3102c28b80a70bda122449b8957113a163c1ef82390ac206cc3bd877703ba1db43cb85490b9a14ac69441378a2e12d425b85ed0267185c4ab40bb94b6041418b8c8f0679017602e80ba825b244c48788ef04ae0e4445741118dee1c840ef81e9150e0e4c09640d78616179a062c25115aa0082058c489091a17a418882d3067203fc377834080eb261c03a40a7909a044405880c50222029c41b80d7103600844c9843b0266211c6808745120e30c4481822f0b1e2742099c949020e1cd206bc0a7106e065c4c98d3b17a5029e06280a71072044401083951036035c1ae884e814f0314053881b004200bc16f8c3f10760e1c04b884f04f2163c3218d3f0c5618b457240a7818a0444053884912ca211c68087490dee0662053c11101b2079c09c409b814e026a058c0b1107904ae0ed808a824f05246ca843113dd045e12e840d08c610c2088c1110ffd031642680c51a45044608b884f1a46044208bc021004a20f46d9860909b600ec42641118042181c2a68915108e10442638849084a11f4426859501d3343c64f40d79b662594095884681630094119884e80f70ed464440658dea1bcc48e890719b9013e2838228807b08a40104039801607ba018c03909b600e4027803d006200e430881cd1ac628142478de30a7900c601e8039026e05e4018806502ca1f84130805103b6013e6b18ab6807b00e426d8a3b0bea376201cc161009e00e400788db03c2108201cc04f00f607dc01e803f004200e4005889d179a36bc430407b809e0584006831d025e0fec0b389bb016210fc0c9842101da25c201cc04f02c2183c4248039063a0fec1f485b705ee02c4133807a8163003420f407b8882117c03d83ec80732124027816101d200fc0fb803904ea055c1ff8117074d00e6424816101d2013c01c803d0222035c417838b057e05ec17b80b108ae137420e40d7909205840cb81270c6a0efc18c837d06fe0a0406b4127809e00e446d81270882117c519826b0565049e027816103c21072027c16100162274010804f0b6e0c4418e831b10c203a43c28daf109209240888051057e04cc41782d111a23834093404f8042002c44e804f109216640da87770f2e0b9a0dac22b120621844688e0d0385013e032808f0016227406381b5049201dc02080fb009e37b455c8860836b0584307800b113a1e141f4826702ce20bc0da82d1045a21820dac78511a2383402786b482cf05846f6839c82c3002c44e802511b9049e3c2804f079103a6031806501d21e12088c2ef13b1035e13d80d681d30c6c2db40d78c1e19a450b8631146502fe093886681070c0452e4081881e167464f406b8c4a120c2be403b8ce21862005c00b026e267405f82cf01ad002e03581330076020c010832f05b6334426e8115001608bc04080e9084a148c4c18c30810300ec035812f001608bc0108e0d128e10442a688610abe1dec48e8a4f105e0b7446d403b80d6002c1178021022200ec102816112da253c337867101010446138800a807701ac099832f0076056c1f7403b801605ec0358133065e08bc01082db007603e416e8081824a237462e88d6807701ac099832f05b6002c01d812f0222091c121816901010446005803b00d604bc0108111191a19c447181259612236a040c4710102199a086c17f037e05a4290836e80d7267416780bf02f202fc26e806a817f002c132806502b60d4a035c99d059e05cc005899d059e02fc010806b11a203a658488d6817f09bc16d406b801600ec30581bd07aa26c405f806b036902fe01080e901fa188458480be81d303a45848dec81fb0f3c41a40bf8a0e002c01d860b045e00843c288dd021a02fc10a886081af136c0bc404f81da03f43c2400b809e035c005412396121d5a06bc05d02cd013e33783d3009e025657a88e2809f185c04a8261009e0b3c06b84010ce2236a06bc13707820a4204ac3a904ea01940ad804f0c160252045c4f10a75013e027808b04ea059c1a7834d07ea185c0bc40a191aa03f400e408b8bd609ac175404f8bd6013c13482ea809f059c18e831b00c6013c16d8756809f0c7418d806300422c243c284db009d021e2468170810b121409184c080bb0bcc167404d88f225243b0824d0765001647181430ce22bd40e8886701ae185c21c884f069220d40f680211ac6049443e800511ba319c4a68929103204542928365196e0132002c87d03da0744433809d084a001437686f51442244c397876d0a6210bc2a58251081613fc18484ae800b1534216842510fa074443381ed013a22e43fc800514ca2064042805d01420bb40438a2112262a242988251061216d44488301011610bc64f87290b2e265405182130abd022e04e840b081e12cc05180cb04260cc2043c7170e4e1d941f1842f0a960e1c20584ff012a17d4257405d8a9a074443387f905461a5404387270ee63134637805c810f1fe404586dd05461a54212854d03a2)))) (q (q (q (ReplayFast.packedGroup 6 0x22cc053424b8496029a127ca8d014d093655980a6849327a4053407980f2029a03bc077014d091e15680a6848b0aac05342438b3e029a120c2950b4901f603e80a6847f0a1c053422d85ea029a115c2b3014d01fe03f80a6843f168405342158562029a109c2b9014d081612480a683d3090405341c3848a029a0e0c24d014d060617b80a6819b091c05340b9861e0604066848501721d5426141bd9b122b5a0dac8dd004a2274338805c83630a14053405d80ba0d120d1c2af014d061e018886a824f00dc42f40c18056200c0d886430b1e061c09380c1034620620d8c5e5033106be3228d930a39049e14f8126834720141cd81a283330664053802b100618bc402862910320e6c2cc81a384f200820cccadf0b420bd451e8adf0b4218bc315863d0e46119455f89190122026416b8cf8832719ac3388819004a201a015c193103218a43358199078a35ac0c9881903320f1c1c3802b0343022c0a4402b8a4a20640a8866b00420d74403862912ca14d440881a3100200ac69687fd03da06820d1cdaf05a2029c3fe86af1686190a0ccc193103219ac2308499157606640488099035e132c65f4199903219ac3148c1e83270094403867100762cf401085af1612204c26b8811027e163c2cc892d014e2b7c17a83b0830b1024172815c805700ac5bf415b82b60fc20bcc479014d034619a80d1066d05a600d801100321012044c089014d04b63048143004a227208ec603195504363378b0911c503f62a68b5f16a103766658806819307ac4a48799002a1e3a044c29508f202244a480c91292125c19e85c301b9022623c851f15d22c7c04440dd820e12ac086408982d206fc28d407b8aa6139a021c52b128a244c2d7854d14220ca45a8813301ba070431083330e260e92017c04310ce00bc400802117c2136c096402f8086219c012885500f62074017886512de008416f838704f2163c3218d3f172100be1ea804310ce009442a807b103a25bc017407b80f62fc442f407b80f603f44b2407b808635c44334043808619ac43240438042010c400812d0086200403d885502f21374430886501d2217a03dc0431002326442f866f025a136c430886501d20082021c043192a064a021c021023a0b842a6804310be135c43084250c02061438087870ace0b0c2d48861032619bc0a388570f9e054403d8851023e02240ee83f5070e0ebc1a3830710a5022608f8b2d01120664292852d0cca0b0416241998d12152203dc66f05b6266c03d418590c2064c33781470c0e215c3e7815100b221440d78bef05b6266c643807a80b3109439783a10c022fb408f825504ae0162021c1930cde06c43bd891d1a02010c40e411d832619bc0a38607004205442a6811d10ca18a40d1892d10be137c2e38411120616a464f8773033219840c285650ac6243c42883871b76214a08ec1930cde00842a688570f9e1e4c3ca87971442244c4ca872b0362217c4b28861189a1094300853100b610bc11385670592103c63a811c8363240c43286291259068e26b866f0c0e18a449685c70b52314c2868148833319bc30389ad17de17bc26583c2832708cc42a417989ae136c42f80571001059e5fb8020825b03f4096413d8a7a10fc27880c2825b06ec2638d7081fb2194335896f004a001206fc58f1bed025e543812d0e2d008e33683af14fa008a021c66f05160bc2004c0b71a762ba44c9801d1a76264c574816902fe19c400486450c9217bc36b400985ba34c43388021187e0b7c04b81d10c420e1c57f87bd0daa2b5c12a872d0f72265448087bb0c060c1c2a68ae9132634ec1fc8043064a13fc28b8397176e1ab423e8785098e061c06f89f31862166400440b786ce03f441986711326008409e8037016e27bc32188350bde16bc47c8335014e08bc2cc8ac4816f163c3388021016e052432288350bde16bc19a822f158902de4c9813d08c614740a68671016e0bd45f98a7d053e0fdc0e684d3040d03f6419867101fa20d40a1899102ce25944f786451b26049c2cf8c3715b1059e3388021105e03a441689ef0c8a059c0a68c55111503a6212854d082203a411440fd9066188433880210b5e192c40e809d01fa131c4b28d670ffa20b4053815501c204fc17a8a7d0b1e0fdc1c38a3d0156194c27f822f0be21ee209ec949027a0ecc3b041678c8a35f4147416586ba074416e883502ca153433889651322235c6228643082210aa0b2c35d02ca0b7441a416580160d7440c81d110ce2cf444883d301b2050c01d84df07ca020c05341619442120c39284e905390476212829d098a120c08e83d8826714a456e41218a02127a087c49f090211fc20d40dd8596043a062c31702fd00d60538035018a226c68d82dd006e008443a885f05fe27f2062c89b1a360b7401b802105be30fc68980971022235c05dc4c717d100d605d803501ba19c41b5896519e203e416e802104a60d842c54035806a21545748c8f0b8500d605d8035018a13742ea40c5864a048201ac325006a04840788517091a297a01ac325014e00d43c780c50243201c0a88155114503160538599014e027426e84610346008453588a310fe11ec11c862106020f8201ac40b02661dcc489803504a203144f2889d0a620082062c09d018a00842d7824e806b00d408183250a2e0584090880702a232e401088a314c6) (ReplayFast.packedGroup 6 0x16bc0c8854d0ad603ac11a823d0a5630d420b841b15ee1cfc5108085008503062d78239158902de0a3800901ba2dcc08b40ab892e00940a380ab005e002406e85990ce2261c066822f0182360c19e85ef062a03ec0df81ae815715342fd8497004a056405b87b90f7624044ca8a55015611f4356830107aa0a4c06f84ff141a0c9c25040ab892e0564263889d04d608b405583f6816f16bc2fd8653070e2f64012849702b2265c06f859907aa0e6c1358186815f001401c80af016d03ae2d78ac4816f001401288a1116a1fd401c80b7005e0274010854d0b5e03ac6b181250822182409f81310b1e16442cb80f900aa018c21a801d0e4e1ca41088945120226540998bbd021731bc20d40f9845a002c085820501f209d2085c22d001600740f4824901f31e6c10a40eb89b6049205fc0f507ad02de00480af8b32265c0104039800a009401c8d1b098e11d204ac22d07ed00e6002802509ba025405780211ac600e4584825b113902be0028095015e1374338803b191a131c2f485e50042364c32286430a1a2ce402e828907aa03b405b829d04ee048c4ed40b789ba00ec01085e90ce2131c64682890196020a057c0af098e13da057c02109ba043446d82f90d7a04d409e409583d600ba01ccb09025900160e88867007200141af83611032025446b810b11c5029607c8022812b00e40e88867000a0d8440c835f11c62bd41b884c7004223742a6892d082232ea002c021007203ac46b800509ba206426b88dd11721fe402c86f50ef6238c26e8819007207444338617132202fc05b80af00450016010803901d6235c002881911c6074443382ff0a9a27f405280051032074443380950072241447e871b02fa1bb40f980eb11ae050c17f81390442237424483430239029610781d110ce032c06c8175014a008a04ac0950375042e0a18af51229001607588d70286001448a40ff848600fa075c0eb1032074447180ff03de00140dd40ff8ce2131c46e867106e200f632284ff007903ae0e8886701c203ac379890700ae238c45183710ce209fa075c1d110ce241401c40e99826057201cc03911c502de322864304860a8201cc87d03a2050c0028619016e00e440c40b790fa07440108867028e03a401180d9016e03ac0f28165114502de43e81d10042219c6d78083016d03ae00282aa81d321f400282dd114633c40f240b791462cf4448401581fe03cc08380150b59008e01080231046009405b883504661ff40f08832816f008c4118025106a08cc3fe882d106619ac26380e9105d008e05b8821106619c402e862f167a008449680eb106a050c01140eb9ac60f3c2d7864f027e20b2067c96313e5032614e89e6818308bc11c8335005d02ae4818c310b1e08bc11c80aa814f0024017409b98621dec3978c8280eb11f404d403f80360afa004c0a708760304004816f0c3217ac03a4009807e029c01b843b0196030407580c902f200245c280fb0ec2141c263878508fa12843a1876904be2d8415d40c1887605e40048b85007e029c01b80cb0ffa03043cc8317066a08bc5248745120e30c401040c18192002401f80a703820cd42f580c1102d0336506897d0ee60b844a28b7507e1002606480cd14320f54053803f006e2fc400440c9807e029c01b80c901ba10ec06781988193009401f80a7006e10ec06780c902160ab421d80eb01f600fc0bc8d95029206fc28e40c9804a050c01f80a7006e015c0f2881712aa3654314814904861ea427882b909e9029e05380c901ba070c3358817014e032406e81c30cd600fc46a80a7019203740e1866b021710ec07b80cb022620ca064c0c9014e19c40bc826d102d0326053843b01f6064c40b40a78192015c21d810b014e0404087819997e2208a087c0c90876042c053800f0ce2069a064c03f1a320322085c31704d103260a3889b04660a52053c147087600fc08581791776033c338801c81132d3c2b08a530abe165c0e28551021d01361218b1a807f10ec0798107007e35d414f804d02f20224064404d83c600fc05381eb092e19c414e81791292259402684ff0a2e1434289888b046e00444ed81e70a5624e43b28199095610ea0ccc96d0f22008408f8328809b078c01f80a70ce205e44a4896503d628f4322825706c617bc2f2861b03321e1408283350a56013412281e707e230942a441e3819a078c4a486930679078e18a8334807f00940e8803f062a0c5c0f582b3011307041d9403f804a050c0f18089058203fc26e82b1124600fc25b42c1804a050c0f18233102d0afe00c80110565078e314866b12aa05246ca850d0486078a15ccc3b0cbd0ace00a8798856303fc19c429d8c560a720e1c02503a100fe0e1803e852b079444d414d852a053208bc295022d00d614a8034817f0a5405f40a787ca029a106c20d014d0a7e14f80a6855f1aac053404d809a029a156c36d014d0aae1d180a680e301c405340ab8156029a0e9c1d3014d005e00b80a6814b029405342a387fe029a14ecd7d014d031e06380a683130624053419b8336029a148cc6b014d018603080a6851f1abc053428b89d6029a143c581014d0a1655380a685030d6c053418b8316029a13bc9cb014d09c66d380a684df1b1405340338066029a0abc157014d09ae53e80a684d323e4053426584ee029a12fc25f014d095e46180a684a7)) (q (ReplayFast.packedGroup 6 0xe4403832502aa013206ac03d00e2135c44e8b090072201c06a804d8472013206ac03d00e2135c44e8b0901aa01360828af5007a01c43d3804d0c85035652a80351b2d027e01e80711612227435e82f903b2052421f850d0185019619486b6808713440ec8148807b064c42a8497007a010c26381591141010e02184110326215440388e501c2027c2cc823900ca243204fc497032621544508159004200f4304809f020a190c0ca82430246065a04fc09f114100f644e803d114101d621280be807b064c42a87db008601d4403809d092e00f2021c19310aa027424b886b0086201c0c388a1007b05640bb803c8087064c42a80e10086059c44e4043832621540708497008622840ac8021013f16bc09f8bf10b1e190c15a86488087182c0c98855092e228408281590c32008409d8121099626c4021835706a6027c09e8cbf063209843c7827b164e21fc04180d48087182c24b819310aa22840ac8619004204ec26589b10242044c096887f00a2010c041834d063a055c3c7413b892e064c42a8159020a182c0a28147025a307a021c60b0326215424b810502b218640108d6301060664093812d00a204ec4d881710246010a0b8c14709aa327413d8b2701aa05c209dc199024e04b4028813b06a2132426581570bee065c2aa878e83330d5c26581448327064c0104197828e30ec0a24193832600242cc841112061dec48e8197094e13fc4508105114d065e065833d066e0c5c64741938b5e1f640044191881610542ac84b710b233320c7c197040d06360cb851c804706ac011418b835a008a0c0c1fb004501e603c802282fb06a4011407d80fa008a081c10300450406080802282f3080c01141758402008a0b9c517004503c6078802281df03bc01140f781ee008a03fc07f004505be28c802282d7063c0114161831a008a0a8c64b0799053e32583d08293192c29e40058cd200120a3c65f000905163318004827b1984002413587720012097c3b7000904b61e28004824f0f1c00241238a6a0012090c539000904761d7800482330ed400241178cba0012089c3bf0009044632d8004821f19b4002410d8cde0012083c60f00090416314800481fb17ec07e40ff86be044207cc60102c103a62f48308815f180405740b9823202e2009c6090025000e283800281b711fc09040d58302066a00bc31f002d02c6083834a815b17b4058403983c200e204fc61105a901860308d1a811f326401c407180c2226a000c35f05fe02741928a29000101be6e3805f950e03a2024c38711cd00a6014850d004a05240024029805200fc10f851300921902014c05f00520f540118243004a00140f6801f028619ac0a8802b0c82200c27f88f71965007e012801f0009017e019803f048637dc024c025008319ac00240338a260aba014c937051e03fa003c023004a062c6f78007003a01f404f800513c601c41408827077e017c104845900661174020402783ba1f7a001c0db03ce067a000c02f02d60184017804905fe239c1c483910726000447d80d51b8e0572000c2e900c200bc024839105fe0e4c6e3815d01aa1bcc37486ed0f2a314416c82c50d3a023c012800104720bfc1c883931b8e057406a86f30dd21bd448e82e918a20b64162869d011e1b842b9800301ce01bc01484a508fe02b42c980270af21722001c2c50dc215cc07c83e7086e0a0a000c3910726057435882ff05d231443b3809d00ae000411880f9042e09f410c82e318421c94001854081f30a6c14c859b07cd03560a780d519de0caa047c2ff013a141420185930b9215e42bb8575004e1b8c373872511fa08ea024c025000a051438c88e707120f5417f82e918a2008c02b8809013e239c1c388b50c6a181c1b44047808e012417187d2800f04bc10583bb077a0e2c1424003800e000c2748627058e0e042828d6480ef023c1518077040a084a030c02500c232b40934061804236bc004802f01f220440128005020a16a446a8cad0c520184011810d0b1e190427f8025000a02740f6802108c2131c2a68e0d0a9610944bb8764821b009400285a9013a008423084c70a9a313c2128e0c820b041401280050c0e03e440888d50c52126432f81db098e0682082c025195903ee131827481f300941198004806b03640708035004503d60d9802281d7144401140dd81e6041c3c240c190be241443a40bf8a9a104464f409f86420c7c04f85f5007202fc00e81490cd613fc263802104521e1205fc1f70f1637ac26e84b2813f030405f861701ea030401c809f06420c642f785eb0cc6018c0b984c7192d027e04f83771ac103361518205034503061c580dd040203344508319062600bc06081dd15da03d42fa80f906be03ac43a40f985d20bf410e40eb89ba1be2066c0c104020c4c2fc82bd019a215404e8384819b03042fc85ef0c8e03ac0668d95048103ae2f7828b051e0042066c025000903061c581ff0bd60334002809f06e619ac1c5828d018217bc2f9858d073e037603e80cf840a0a42066c64b007103061c585b9007102de0828022815f10940fe408588220cc415486f50bba247451f403980720082021c1950c8500e600280af0072125c01280ab0c420f5405b802f02b2037c0678005004a00e424b80af015618841ea80b7005e187430f815901be17ec06083dd09fe176426381b50bf6) (ReplayFast.packedGroup 6 0x3e000810f005e001c52a87770ef61cbc3b9809d001601741ea8141010601ec07280d3001e00042a689130ad6050c01d84db1c1a109464080f90436101a003c001000e002c43d811705fe05d42a68a550ef61cbc2cc8239082201d421a88db00aa136c0bd80cb0551001e0038000801f023c43a400782ea043c1f9814b00cd0006000804c800b01ac20d40038a9a340420887490e8a1b3c4838c310ab60a5c0014001800e0004002800f002a0ba42cc8b1500e2205c173879f0e42270406386de802b06940f58070801f001c0008005001e16641748b1500e2264c00a8040801f009c00282e90b322c54000c005009a0004007801f00ae0114038401f975e264c057400f809a03dc0f58028800301340078005005e007c0188107100630540004031801e00e40268005005e2bb4038400f801e0134018803f008b02dc020cbaf017a0cda01fc00f006202dc1ba8d3319c500c6026807100ae205c002804d001e03dc014c07101260cf2007c04d000f00141ed802e800b0134002800f000e0024017801f0052041c4014029801200bc01c82d100e1003e0268007000a041400780310052029a018c07100ae00241688800801f01340038005001200bc1af8021012e003c013c03900e1003e17f835f03da0cfc28380e503aa0a9c628838907261bb437a86f305da243c366891d120e011c2548045058a01cc361841902361292003c005001e0414003400f800a003c08281430082065c32284c7011602640ed85bd0279003e121800d820a04ba003c0411b26190c322824301d600fa002c04d025a205c45a87f5009a00240a1802f013a00341af887b0062009c01084dd122a109400381ed001e017c00288e900b2152c38c871b084e13fc47d872b032210ba007c031097210a424b80ed001e0282002c05f0009001e2a6842d09ba125c04e8143116a1fd4052800707aa0c0402f8059000a16442cb8717009203e4219405f884a1d943b48a2112261cac02f40058a9a10b421280590b22165c02484ff096e12c448f840b08f62a0c5ad85250a7e16a42e089d5000901662a6842d084a327c627840b081e16ac25b84ff009315046b28c74804f01c440b8009005e0134006835f10f600c445a8021013a1044212809b0452320411a85010a0a1c9c48980a2801b0024017809d009a205c037802109ba00340f6802710f600c421280490e621d543b887891902152c298840b09fe094407484ae80931534216842510f607b445a87f50e42077c02c8dc71582223c2a480490ec9009e0f68021013a22d43fa833f012e03fc3b88789004e10942a488eb0976089c1768c74804f050c6b1891509ba125c46d80270d7a122409882f9022204840508163044a0a1a006c0210a9a137404e88b50fea0294006887b0062001c212842d07aa016439887550f12017e64085310816094407484b280b30c042a6809d0e421bdc6e3838d065a0cac0ae823502ce1b6405a80b304b2308a006c4dd014a017c0068021067e01643988771004e12e462680550151009e26e800d092e236c0db86bd091213fc29281211ba6009c2a3405f854609cc664405985fe0cfc04e88b50fea1c8437b87031b8e017c4828c61045e07d405980d7068e0944091827500b2018c00e406f809a01c4037887b102e00c40388009005e22d43fa802108fa1044212809b09f22a0c05f81f5027501be004802f116a1fd4010854d05fe104427c84a3047a08d40fa867d0d66039c044872100dd039e17f809d120602fc03a813f0ee615944878128811310443a4877d01b6109c0fa808501ce02220b3c38d03ea06120a4c213042a01e403e879b1b85051e6c9864302921912095c143027a051c263812a820f041c01540af81de02ba003c06d049a001a09dc527084d049e3218d93024d045614e83228227364c19140c7818e2dfa024c0490041034612a841a815f0404159405993c60162024c1070632044c09d8355022a09440574001804a050c020810501a2190c6c980010482243c2bf8717009204f202cc31f00b1056e0b2802082b3047409e415789e2065a0a8c17907ed0536132818102f2092c0ad414b85f602b20a4c14d031904ee083811306ad04be02086428247072c44740bd8246002409183110dbe02f2096c0090245049e2bf82408247007c0174117811e2352084c07900fa014c137801d064205841d540d582c20072068c1730c89031e4c98014801b003435a40ad826a04bc028403f807e2bc204fc23901ca271c524406782ea0fda01ec25d0079016611f801702d60e0a007c60b001e26c439c81d70546031c0b181090dde019c558809100f2045c1278150809b228401ec03d00e201340108b09113a135c04f404d807a01c457a803912ca04140a1802100b21bbc026802f015a0c441a085f706720c342ab82671896161467f853b028d0166010854d007a01c401c880715ea259444e8143020a224c3ed886b1346035402c83870e0206e435d802f05fa034206ac145044604f2026caf50286013406a8618809b00f40388039100e0274192854d1346182c0aa8af5020a259444e8425009a288448985310ace09442d48147027a1494089812d024e131443f8051022a052c04181571a420d62026c04d007a01c401c8807064a055457a8965113a1bb43938773189a28340a980df151621fa026c03d00e2))) (q (q (ReplayFast.packedGroup 5 0x1fc51e81890c8a091c07d8adf00aa0554528401582be2bac21a400d81c21f043dc86f7120226542098cdc801704cc1ec40078042000400380610175001e6b1854d00020094026800b000a0024017809d082216bc09f8b5b0b1e165c2c8804b07fa001c43d81250c12136c098800d0a0e293c39f874312261da44778b8915f21502006c0010b5e04fc2c78005045a0024017817507de0e1c00683d500a601e403b824f003900362a68411013a00042d78b5b07fa012c09f85910b2e18840de81f904aa1ee44808995176e036c0854007800219c4055861b0c8500160108001004a013400680070b3227cc00a879312ca122426b86090ce2108c0028a9a802b2c244c9894901ba2f02003c00d000e00842cc89970001003601781370001001e0308036800b1a7c6c7400387ee0fc40bc80528003000c0048007001a21940018001011e205c086800503ce0364116896511b604e443d811907e100360018001021e0414616803302860414087815b04d6047408a400780060004003800d11aa005446a8bf1102d0056432810d03a60f54180850701ca22d43fa822d0016293c6b680850e921d1402a822f047a08d4367890704ea00843cd89030b1e165c2c8822b030601a40ce400d800600040108165020a043c11683f10286003408e82430c8a055c089400f81d61eb2003c02900010016086822d003d000e0108015001e001c000810d004e00a440b88b50006050c43d8bf111aa04640588739139a007413380f31799000e001803712ca0c1c301854d0fea236c08f8425043600c405c802d01020012018c07b0f06089a014c10d003e0bec19780ad03020fca013c3d5023a072200fc3f107ee05e40564015820a0004007810f1b2619143218993002a051c1208949028618640bf84ab1a6500566c986430482264c00a83371a66031200ac0ef020205fa007c0070002003c017810d028629543bd872f002a0f541c78083102e054c0708c4d11aa259446d401593c604740ac814507e60fc40e7808c801f00bc003800107a6043c00a800f020e2cf406c808307a9003e52a877b0e5e0cec04e854d0ee6244c2b5877d0dee288411c800f003e2594013880310ee00d401684250662089c0408a8906060c1420d4027813a153452a8773122615ac3be86f704720bfc490833106c2038c0698813084a03e429882270102034200fcce71022344c0604015800204140878143024e04f409a80ad065e0542003c001000e0054086801f011e131c01b804f11b5007e0ba83f302960fda00ac001021e041432281270255003e11c8507013e17846194007805e000452a877b123a001c0078a4f022d) (ReplayFast.packedGroup 4 0x401488d500060f5431080210b5e04943638be2802b00140148009005e000422a85910866187c29484e5000200a446a800307aa0c0407e802080070014116801d0006093c00a8017030205e41f580510362033c06a837a802f0014116824f002e0fbc01182a5075a05841bc80cd02fd005e002818b01ea058403e83df06c6005c25a400f805200140308ad3053a003a015c8d5011e205a014c497000d009e0028008803b01fc00e40178bda122c00b4025947a30b4106401f804a013200ecc6d0211005607881030039003654f800b80861332003c02100020094003801f11aa205c5f88005001200bc40b80e10002055445a87f50b5e01341168411027e04942cb85910c12009c43d801500160f540368d770632094c0bc82b6801702740008301001a2d945b1800a802b016c0f88014804f00042d7813f0b1e0384002833f05fe05241178084803f0004012804d000a19c41358095070e077400f8ad309fe152c3b2876b128a1cb457f89f30c3624b2007c16f001d007e0008025009a0014338826b012a07341c385af001200bc00f8ce7031e0244013814f01be04fa013c507005e182c59e802b07aa055458786f10f71007e0028671012a077413583870a9a0004004802f045a0534001817907aa05b458787c10f721a444ca827102fa)) (q (ReplayFast.packedGroup 3 0x1433880c9001d000e0108027005e000400f808f000a00243388c2d053a005400d87a9002205a400c8003010e004c3c240158002007c002821f0a2628f2004c001003e00a40158001003e023c36980038002000c29581c7023e0192001c001003e00a40028003115222d40b98671147a30b40c48257053a087c00c83f88007001400180090ce20532007c67100490026001800f000a0054004820d0ce230b2004c003001e002400a858f004200041cd8278802b000c0078173147900260b983d3007a0f52001c005001200bc04e8015000200a446a800300420f5409285af0c4225ac35e4015800a00240178015013a) (ReplayFast.packedGroup 1 0x380030c1600840048001003e00143388015185a0a744b28b0913b500260008d63024a135c244800d001610fc0614003800e000c43d8001003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296173 : (runProg 6 (evenMask 217) (s2296173,get4 s2296173 0) p2296173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h36 h44 h48 h50 h56 h58 h62 h64 h84 h92 h94 h116 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296173 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3942,(R u1 Z6 1),(R u1 Z6 1)⟩,Z796,(R u37 (R u1 Z1678 1) 37),(R u57 Z3013 57)⟩,⟨⟨(R Z298 u69 69),Z4051,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1044 u5 5),(R u57 Z2074 57),Z3325⟩,⟨Z483,(R u57 Z1242 57),(R u48 Z2330 48),Z3578⟩,⟨Z605,(R Z1497 u94 94),(R u101 Z2732 101),Z3786⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3964,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z847 65),(R (R Z1762 u100 100) u114 114),(R u57 Z3118 57)⟩,⟨⟨Z334,(R Z4077 u62 62),Z334,Z334⟩,(R Z1102 u30 30),(R (R Z2140 u44 44) u58 58),Z3384⟩,⟨Z506,(R u121 Z1280 121),(R Z2379 u112 112),Z3619⟩,⟨Z679,Z1571,Z2799,Z3833⟩⟩,⟨⟨⟨Z87,Z4004,Z87,Z87⟩,(R u84 Z891 84),(R u101 Z1892 101),(R Z3205 u122 122)⟩,⟨⟨(R u65 Z422 65),Z4116,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1137 7),(R Z2193 u44 44),Z3439⟩,⟨Z541,Z1346,(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3708⟩,⟨(R u7 Z722 7),Z1594,(R u56 Z2863 56),Z3886⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4026,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z948 84),(R u101 Z1938 101),Z3259⟩,⟨⟨Z456,(R Z4161 u115 115),Z456,Z456⟩,Z1182,Z2276,Z3519⟩,⟨Z573,Z1397,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3756⟩,⟨Z764,(R (R Z1629 u30 30) u64 64),(R u57 Z2928 57),Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z807 u112 112),(R u101 (R u65 Z1704 65) 101),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u7 Z314 7),Z4056,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1058,(R u121 Z2093 121),Z3333⟩,⟨Z487,(R u57 Z1250 57),(R u48 Z2344 48),Z3593⟩,⟨(R Z625 u5 5),Z1554,(R u101 Z2742 101),Z3792⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3969,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z854 65),(R Z1813 u100 100),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z340 7),Z4085,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1112,Z2144,Z3390⟩,⟨Z515,Z1302,(R u48 Z2385 48),Z3653⟩,⟨Z693,Z1580,Z2806,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4009,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z902 84),(R u101 Z1899 101),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z436,(R Z4128 u62 62),Z436,Z436⟩,(R u7 Z1148 7),Z2200,Z3449⟩,⟨Z548,Z1365,(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3715⟩,⟨(R u71 Z733 71),Z1601,(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3898⟩⟩,⟨⟨⟨Z247,Z4034,Z247,Z247⟩,(R u84 Z1002 84),Z1957,Z3263⟩,⟨Z467,(R u56 Z1197 56),(R u37 Z2290 37),Z3531⟩,⟨Z579,Z1461,(R Z2616 u52 52),Z3760⟩,⟨Z772,Z1641,(R u121 Z2937 121),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3951,(R u65 Z23 65),(R u65 Z23 65)⟩,Z811,(R u50 (R u36 Z1726 36) 50),(R u121 Z3041 121)⟩,⟨⟨(R u71 Z321 71),Z4064,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1072 u69 69),(R u121 Z2106 121),Z3339⟩,⟨Z491,(R u121 Z1265 121),Z2365,Z3610⟩,⟨(R Z647 u69 69),Z1558,(R u56 (R u50 Z2754 50) 56),Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3975 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,Z869,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z3142 121)⟩,⟨⟨Z386,(R Z4093 u115 115),Z386,Z386⟩,(R Z1124 u94 94),(R Z2166 u122 122),Z3425⟩,⟨Z523,(R (R Z1313 u30 30) u58 58),Z2395,Z3660⟩,⟨(R Z703 u94 94),Z1584,(R u56 Z2813 56),Z3870⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4017,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z917,(R u37 Z1910 37),(R Z3232 u64 64)⟩,⟨⟨Z444,Z4132,Z444,Z444⟩,(R u71 Z1163 71),Z2220,Z3463⟩,⟨Z558,Z1384,(R u57 (R u50 Z2497 50) 57),Z3721⟩,⟨(R u71 Z742 71),Z1605,(R u57 Z2920 57),Z3904⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4039,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u116 (R u84 Z1012 84) 116),(R u101 (R u71 Z1988 71) 101),(R u124 Z3303 124)⟩,⟨Z473,Z1210,(R u101 Z2304 101),Z3566⟩,⟨Z590,(R Z1472 u30 30),(R u37 Z2703 37),Z3764⟩,⟨(R u48 Z776 48),(R (R Z1654 u92 92) u94 94),(R u121 Z2942 121),(R Z3929 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z830 1),(R u50 Z1732 50),(R u124 (R (R Z3101 u92 92) u122 122) 124)⟩,⟨⟨(R u71 Z330 71),Z4069,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1097 u30 30),Z2124,Z3353⟩,⟨Z497,(R u121 Z1274 121),Z2375,Z3615⟩,⟨Z665,Z1563,(R u56 (R u50 Z2766 50) 56),Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4000,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u50 Z882 50),(R u37 (R Z1888 u5 5) 37),(R u121 Z3150 121)⟩,⟨⟨Z410,Z4101,Z410,Z410⟩,(R Z1128 u94 94),Z2170,Z3433⟩,⟨Z531,(R (R Z1338 u92 92) u122 122),Z2427,Z3666⟩,⟨(R u7 Z713 7),Z1589,Z2847,Z3882⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4021,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z938 u20 20),(R u101 Z1933 101),(R Z3236 u64 64)⟩,⟨⟨Z452,(R Z4142 u115 115),Z452,Z452⟩,(R u71 Z1171 71),Z2253,Z3501⟩,⟨(R Z569 u44 44),(R Z1391 u92 92),(R u50 Z2560 50),Z3742⟩,⟨(R u71 Z749 71),Z1614,(R u57 Z2924 57),Z3908⟩⟩,⟨⟨⟨Z287,(R Z4045 u115 115),Z287,Z287⟩,Z1025,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3321⟩,⟨Z479,Z1222,(R u101 Z2313 101),Z3572⟩,⟨(R Z597 u92 92),Z1487,(R u37 Z2716 37),Z3780⟩,⟨Z785,Z1659,Z2999,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3943,(R u1 Z10 1),(R u1 Z10 1)⟩,Z798,(R u101 (R u65 Z1692 65) 101),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z303 7),Z4052,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1049 u5 5),(R u57 Z2076 57),Z3327⟩,⟨Z484,(R u57 Z1244 57),(R u48 Z2333 48),Z3579⟩,⟨Z609,(R Z1498 u94 94),(R u101 Z2736 101),Z3787⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3965,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z849 65),Z1765,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z335 7),Z4078,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1103,(R (R Z2141 u44 44) u58 58),Z3385⟩,⟨Z509,Z1282,(R Z2381 u112 112),Z3620⟩,⟨Z682,Z1572,(R (R Z2801 u114 114) u120 120),Z3835⟩⟩,⟨⟨⟨Z88,Z4006,Z88,Z88⟩,(R u84 Z892 84),(R u101 Z1895 101),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u65 Z424 65),Z4117,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1139 7),(R Z2194 u44 44),Z3443⟩,⟨Z544,Z1358,(R u48 (R (R Z2457 u40 40) u44 44) 48),Z3710⟩,⟨(R u7 Z723 7),Z1595,(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3895⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4029 u115 115),(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z969 u115 115),(R u101 Z1939 101),Z3260⟩,⟨⟨Z457,(R Z4167 u62 62),Z457,Z457⟩,Z1184,(R u37 Z2278 37),Z3527⟩,⟨Z574,Z1400,Z2611,Z3757⟩,⟨(R u48 Z768 48),(R (R Z1630 u30 30) u64 64),(R (R u57 Z2929 57) u58 58),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z808 u112 112),Z1712,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4057,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1060,(R u121 Z2096 121),Z3335⟩,⟨Z488,(R u57 Z1251 57),(R Z2354 u62 62),Z3595⟩,⟨Z628,Z1555,(R u101 Z2745 101),Z3803⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3970,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z856 65),(R (R Z1814 u100 100) u115 115),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z362 71),Z4086,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1115,Z2156,Z3403⟩,⟨Z519,(R (R Z1310 u30 30) u58 58),(R u48 Z2388 48),Z3654⟩,⟨(R Z699 u94 94),Z1581,(R u56 Z2807 56),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4012 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z904 84),(R u101 Z1901 101),Z3211⟩,⟨⟨Z440,(R Z4129 u62 62),Z440,Z440⟩,(R u7 Z1149 7),Z2203,Z3452⟩,⟨Z549,Z1366,(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3716⟩,⟨(R u71 Z736 71),Z1602,(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3901⟩⟩,⟨⟨⟨Z261,Z4035,Z261,Z261⟩,(R u116 (R u84 Z1003 84) 116),(R u37 (R u7 Z1971 7) 37),(R u124 Z3291 124)⟩,⟨Z469,(R u56 Z1198 56),(R u37 Z2291 37),Z3534⟩,⟨Z581,(R Z1469 u30 30),(R Z2618 u52 52),Z3761⟩,⟨(R u48 Z773 48),Z1642,(R u121 Z2938 121),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3952,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z814 1),(R u36 Z1727 36),(R u124 (R u116 Z3083 116) 124)⟩,⟨⟨(R u71 Z322 71),Z4065,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1075 u69 69),(R u121 Z2109 121),Z3341⟩,⟨Z492,(R u121 Z1268 121),Z2372,Z3612⟩,⟨(R Z649 u69 69),Z1559,(R u56 Z2757 56),Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3978 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u50 Z871 50),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R u121 Z3143 121)⟩,⟨⟨(R u1 Z389 1),(R Z4094 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1125,(R Z2167 u122 122),Z3427⟩,⟨Z525,(R (R Z1314 u30 30) u58 58),Z2408,Z3661⟩,⟨(R Z704 u94 94),Z1585,(R u56 Z2815 56),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4018,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z928,(R u37 Z1912 37),(R Z3233 u64 64)⟩,⟨⟨Z446,(R Z4135 u115 115),Z446,Z446⟩,(R u71 Z1165 71),Z2221,Z3469⟩,⟨Z560,(R Z1388 u92 92),(R u57 Z2499 57),Z3722⟩,⟨(R u71 Z745 71),Z1606,(R u57 Z2921 57),Z3905⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4040,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u116 (R u84 Z1015 84) 116),(R u101 (R u71 Z1997 71) 101),(R (R Z3314 u112 112) u120 120)⟩,⟨Z476,(R u84 Z1213 84),(R u101 Z2307 101),Z3568⟩,⟨(R Z593 u92 92),Z1473,(R u37 Z2710 37),Z3775⟩,⟨(R u48 Z777 48),(R (R Z1655 u92 92) u94 94),(R u121 Z2943 121),(R Z3930 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3961,(R u65 Z33 65),(R u65 Z33 65)⟩,Z833,Z1756,Z3105⟩,⟨⟨(R u71 Z331 71),Z4070,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1098 u30 30),Z2126,Z3372⟩,⟨Z499,(R u121 Z1276 121),(R Z2376 u112 112),Z3616⟩,⟨(R Z675 u30 30),Z1566,(R u56 Z2769 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4001,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u50 Z883 50),(R u101 Z1889 101),Z3186⟩,⟨⟨(R u65 Z415 65),Z4102,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1129,Z2187,Z3434⟩,⟨Z535,(R (R Z1339 u94 94) u122 122),(R Z2430 u112 112),Z3670⟩,⟨(R u7 Z716 7),Z1590,(R (R Z2853 u115 115) u120 120),Z3883⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4023,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z940 u20 20),(R u101 Z1934 101),Z3240⟩,⟨⟨Z453,(R Z4145 u62 62),Z453,Z453⟩,(R u71 Z1172 71),(R u124 Z2259 124),Z3503⟩,⟨(R Z570 u44 44),(R Z1392 u92 92),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3746⟩,⟨(R u71 Z751 71),Z1623,(R u57 Z2925 57),Z3909⟩⟩,⟨⟨⟨Z289,(R Z4048 u62 62),Z289,Z289⟩,Z1028,Z2064,Z3322⟩,⟨Z480,(R u84 Z1225 84),(R u101 Z2317 101),Z3574⟩,⟨(R Z598 u92 92),(R Z1494 u94 94),(R u37 Z2719 37),Z3782⟩,⟨Z787,(R u37 (R u1 Z1666 1) 37),(R u57 Z3010 57),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3944,(R u1 Z15 1),(R u1 Z15 1)⟩,Z801,(R u101 (R u65 Z1698 65) 101),(R u57 Z3015 57)⟩,⟨⟨(R u7 Z304 7),Z4054,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,(R u57 Z2080 57),Z3328⟩,⟨Z485,(R u57 Z1245 57),(R u48 Z2340 48),Z3589⟩,⟨(R Z621 u5 5),Z1499,(R u101 Z2738 101),Z3789⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3966,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z851 65),(R u36 Z1773 36),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z337 7),Z4083,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1106,(R Z2142 u58 58),Z3386⟩,⟨Z512,Z1288,Z2382,Z3651⟩,⟨Z685,Z1574,(R (R Z2802 u114 114) u120 120),Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4007,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z895,(R u101 Z1896 101),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u65 Z428 65),(R Z4122 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1145 7),(R Z2195 u44 44),Z3445⟩,⟨Z545,Z1363,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3712⟩,⟨(R u7 Z725 7),Z1597,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3896⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4032 u62 62),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z999 84),(R u101 Z1940 101),Z3261⟩,⟨Z459,(R u56 Z1191 56),(R u37 Z2281 37),Z3528⟩,⟨Z576,Z1406,Z2613,Z3758⟩,⟨Z770,(R Z1631 u64 64),(R u121 Z2935 121),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3949,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z809 u112 112),(R u36 Z1723 36),(R u121 Z3037 121)⟩,⟨⟨(R u71 Z319 71),(R Z4060 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1064,(R u121 Z2100 121),Z3337⟩,⟨Z489,(R u57 Z1253 57),Z2361,Z3596⟩,⟨Z631,Z1556,Z2748,Z3805⟩⟩,⟨⟨⟨Z61,Z3971,Z61,Z61⟩,Z859,(R u36 Z1822 36),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z365 71),Z4087,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1121,Z2158,Z3410⟩,⟨Z520,(R (R Z1311 u30 30) u58 58),(R u48 Z2389 48),Z3656⟩,⟨(R Z701 u94 94),Z1582,(R u56 Z2808 56),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4015 u62 62),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z907,(R u101 (R Z1904 u69 69) 101),Z3225⟩,⟨⟨Z441,Z4130,Z441,Z441⟩,(R u71 Z1158 71),Z2217,Z3456⟩,⟨Z551,Z1378,(R u57 (R u50 Z2490 50) 57),Z3718⟩,⟨(R u71 Z739 71),Z1603,(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3902⟩⟩,⟨⟨⟨Z264,Z4036,Z264,Z264⟩,(R u116 (R u84 Z1006 84) 116),(R u37 (R u7 Z1973 7) 37),Z3294⟩,⟨Z470,(R u56 Z1202 56),(R u37 Z2294 37),Z3563⟩,⟨Z583,(R Z1470 u30 30),Z2620,Z3762⟩,⟨(R u48 Z774 48),Z1652,(R u121 Z2940 121),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3955 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z817 1),(R u50 (R u36 Z1728 36) 50),(R u124 (R u116 Z3086 116) 124)⟩,⟨⟨(R u71 Z327 71),Z4066,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1076,Z2112,Z3351⟩,⟨Z493,(R u121 Z1270 121),Z2373,Z3613⟩,⟨(R Z651 u69 69),Z1560,(R u50 Z2760 50),Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3979,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u50 Z873 50),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R u121 Z3144 121)⟩,⟨⟨(R u1 Z396 1),(R Z4099 u62 62),(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1126 u94 94),(R Z2168 u122 122),Z3430⟩,⟨Z526,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2420,Z3663⟩,⟨Z705,Z1586,Z2817,Z3880⟩⟩,⟨⟨⟨Z141,Z4019,Z141,Z141⟩,Z932,(R u37 Z1913 37),(R Z3234 u64 64)⟩,⟨⟨Z450,(R Z4138 u62 62),Z450,Z450⟩,(R u71 Z1167 71),Z2222,Z3479⟩,⟨Z563,(R Z1389 u92 92),(R u121 Z2532 121),Z3724⟩,⟨(R u71 Z746 71),Z1611,(R u57 Z2922 57),Z3906⟩⟩,⟨⟨⟨Z284,Z4041,Z284,Z284⟩,(R (R u84 Z1017 84) u92 92),(R u101 (R u71 Z1999 71) 101),Z3318⟩,⟨Z477,(R u84 Z1219 84),(R u101 Z2310 101),Z3569⟩,⟨(R Z595 u92 92),Z1484,(R u37 Z2712 37),Z3776⟩,⟨(R u48 Z778 48),(R Z1657 u92 92),(R u121 Z2944 121),(R Z3935 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3962,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z840 65),(R (R Z1759 u100 100) u114 114),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z332 71),Z4071,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1100 u30 30),Z2135,Z3373⟩,⟨Z500,(R u121 Z1277 121),(R Z2377 u112 112),Z3617⟩,⟨(R Z677 u30 30),Z1568,(R u50 Z2772 50),Z3831⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u50 Z884 50),(R u101 Z1890 101),Z3187⟩,⟨⟨(R u65 Z418 65),Z4114,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1132 7),Z2189,Z3436⟩,⟨Z538,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2432 u112 112),Z3703⟩,⟨(R u7 Z719 7),Z1591,(R (R Z2855 u115 115) u120 120),Z3884⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4024,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z944 84),(R u101 Z1936 101),Z3247⟩,⟨⟨Z454,Z4146,Z454,Z454⟩,(R u71 Z1175 71),(R u124 Z2265 124),Z3505⟩,⟨(R Z571 u44 44),Z1393,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3752⟩,⟨Z758,(R Z1627 u30 30),(R u57 Z2926 57),Z3910⟩⟩,⟨⟨⟨Z290,Z4049,Z290,Z290⟩,Z1030,(R u57 Z2067 57),Z3323⟩,⟨Z481,Z1235,Z2325,Z3575⟩,⟨Z599,(R Z1495 u94 94),Z2722,Z3783⟩,⟨Z790,(R u37 (R u1 Z1672 1) 37),(R u57 Z3011 57),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3945,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z806 u112 112),(R u101 (R u65 Z1703 65) 101),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u7 Z306 7),Z4055,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1054,Z2086,Z3331⟩,⟨Z486,(R u57 Z1248 57),(R u48 Z2342 48),Z3591⟩,⟨(R Z623 u5 5),Z1553,(R u101 Z2740 101),Z3791⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3967,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z853 65),Z1791,(R Z3129 u62 62)⟩,⟨⟨(R u7 Z339 7),Z4084,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1109,(R (R Z2143 u44 44) u58 58),Z3388⟩,⟨Z514,Z1296,(R u48 Z2383 48),Z3652⟩,⟨Z687,Z1579,(R (R Z2805 u114 114) u120 120),Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4008,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z901 84),(R u101 Z1898 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u65 Z431 65),(R Z4123 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1146 7),Z2197,Z3446⟩,⟨Z546,Z1364,(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3713⟩,⟨Z728,Z1598,(R u56 (R (R Z2882 u40 40) u52 52) 56),Z3897⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4033,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u116 (R u84 Z1000 84) 116),(R u101 Z1941 101),Z3262⟩,⟨Z460,Z1196,(R u37 Z2285 37),Z3530⟩,⟨Z577,Z1447,(R Z2615 u52 52),Z3759⟩,⟨(R u48 Z771 48),(R (R Z1632 u30 30) u64 64),(R u121 Z2936 121),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3950,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z810 u112 112),(R u50 (R u36 Z1724 36) 50),(R u121 Z3038 121)⟩,⟨⟨(R u71 Z320 71),(R Z4063 u62 62),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1067,(R u121 Z2102 121),Z3338⟩,⟨Z490,(R u57 Z1254 57),Z2362,Z3609⟩,⟨Z635,Z1557,Z2753,Z3806⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3972,(R u65 Z62 65),(R u65 Z62 65)⟩,Z864,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z368 71),Z4088,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1123 u94 94),(R Z2164 u122 122),Z3424⟩,⟨Z522,(R Z1312 u58 58),(R u48 Z2392 48),Z3658⟩,⟨(R Z702 u94 94),Z1583,(R u56 Z2811 56),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4016,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z915 u114 114),Z1905,Z3231⟩,⟨⟨Z443,Z4131,Z443,Z443⟩,(R u71 Z1161 71),Z2218,Z3458⟩,⟨Z554,Z1381,(R u57 (R u50 Z2493 50) 57),Z3719⟩,⟨(R u71 Z740 71),Z1604,(R u57 Z2919 57),Z3903⟩⟩,⟨⟨⟨Z266,Z4037,Z266,Z266⟩,(R u116 (R u84 Z1009 84) 116),(R u37 (R u7 Z1974 7) 37),(R u124 Z3297 124)⟩,⟨Z472,(R u84 Z1209 84),Z2299,Z3564⟩,⟨Z585,(R Z1471 u30 30),Z2700,Z3763⟩,⟨Z775,(R (R Z1653 u92 92) u94 94),(R u121 Z2941 121),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3958 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z823 1),(R u50 Z1729 50),(R u124 (R u116 Z3095 116) 124)⟩,⟨⟨(R u71 Z328 71),Z4068,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1095,Z2117,Z3352⟩,⟨Z496,(R u121 Z1271 121),Z2374,Z3614⟩,⟨Z652,Z1562,(R u56 (R u50 Z2765 50) 56),Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3999,(R u65 Z66 65),(R u65 Z66 65)⟩,Z881,(R u37 Z1876 37),(R u121 Z3149 121)⟩,⟨⟨(R u1 Z398 1),(R Z4100 u62 62),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1127 u94 94),(R Z2169 u122 122),Z3432⟩,⟨Z529,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2421,Z3665⟩,⟨(R u7 Z710 7),Z1588,Z2824,Z3881⟩⟩,⟨⟨⟨Z152,Z4020,Z152,Z152⟩,Z935,(R u101 Z1932 101),(R Z3235 u64 64)⟩,⟨⟨Z451,Z4139,Z451,Z451⟩,(R u71 Z1169 71),(R u124 Z2252 124),Z3495⟩,⟨(R Z568 u44 44),(R Z1390 u92 92),(R (R Z2537 u114 114) u115 115),Z3741⟩,⟨(R u71 Z748 71),Z1612,(R u57 Z2923 57),Z3907⟩⟩,⟨⟨⟨Z285,Z4042,Z285,Z285⟩,Z1023,(R u101 (R u71 Z2000 71) 101),Z3319⟩,⟨Z478,(R u84 Z1220 84),(R u101 Z2311 101),Z3570⟩,⟨(R Z596 u92 92),Z1485,(R u37 Z2714 37),Z3778⟩,⟨Z779,(R (R Z1658 u92 92) u94 94),(R (R u121 Z2945 121) u122 122),(R Z3936 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3963,Z35,Z35⟩,(R u65 Z843 65),(R (R Z1761 u100 100) u114 114),(R u57 Z3117 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4074 u115 115),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1101 u30 30),(R (R Z2138 u44 44) u58 58),Z3382⟩,⟨Z503,(R u121 Z1279 121),(R Z2378 u112 112),Z3618⟩,⟨(R Z678 u30 30),Z1569,Z2788,Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4003,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z885 u20 20),(R u101 Z1891 101),Z3198⟩,⟨⟨(R u65 Z421 65),Z4115,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1135 7),(R Z2191 u44 44),Z3437⟩,⟨Z540,Z1341,(R u48 Z2439 48),Z3707⟩,⟨(R u7 Z720 7),Z1592,(R (R Z2857 u115 115) u120 120),Z3885⟩⟩,⟨⟨⟨Z178,Z4025,Z178,Z178⟩,(R u84 Z945 84),(R u101 Z1937 101),Z3258⟩,⟨⟨Z455,(R (R Z4160 u62 62) u115 115),Z455,Z455⟩,Z1177,(R (R Z2271 u100 100) u112 112),Z3506⟩,⟨(R Z572 u44 44),Z1395,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3754⟩,⟨Z761,(R (R Z1628 u30 30) u64 64),(R u57 Z2927 57),Z3912⟩⟩,⟨⟨⟨Z293,Z4050,Z293,Z293⟩,Z1032,(R u57 Z2070 57),Z3324⟩,⟨Z482,(R u57 Z1239 57),Z2329,Z3577⟩,⟨Z602,(R Z1496 u94 94),(R u101 Z2729 101),Z3784⟩,⟨Z795,(R u37 (R u1 Z1677 1) 37),(R u57 Z3012 57),Z3941⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296173 ok2296173)
