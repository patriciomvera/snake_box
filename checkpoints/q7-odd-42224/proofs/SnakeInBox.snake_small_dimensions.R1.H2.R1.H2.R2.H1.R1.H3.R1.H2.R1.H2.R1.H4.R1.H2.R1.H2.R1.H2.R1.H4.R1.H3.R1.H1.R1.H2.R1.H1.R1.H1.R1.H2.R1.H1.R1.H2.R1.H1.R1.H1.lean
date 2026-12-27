import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2368967 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1638535) (lf 286725) (lf 286725)) (lf 123708011454617) (lf 1581121) (lf 1108016365720846534)) (node (node (lf 112710479093893) (lf 123156845821996) (lf 112710479093893) (lf 112710479093893)) (lf 32438613270563) (lf 1794253) (lf 679987)) (node (node (lf 98966516703364) (lf 688195) (lf 98966516703364) (lf 98966516703364)) (lf 4362477615) (lf 531476438915366982) (lf 572024230804963390)) (node (lf 121506572230805) (lf 12953526453) (lf 139103053652125) (lf 3227943))) (node (node (node (lf 2483134469) (lf 17046683655) (lf 2483134469) (lf 2483134469)) (lf 15235113123) (lf 1153027620231053472) (lf 15906726059)) (node (node (lf 1302663) (lf 15302295604) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 6241755149) (lf 974903)) (node (node (lf 963857191877664902) (lf 1638484) (lf 963857191877664902) (lf 963857191877664902)) (lf 3557187619) (lf 123709622509721) (lf 141304224555201)) (node (lf 2080595991) (lf 855786745484361882) (lf 105785658223678075989245982) (lf 3227975))) (node (node (node (lf 1105927) (lf 15302066200) (lf 1105927) (lf 1105927)) (lf 12148056197) (lf 125907571875973) (lf 139104127590573)) (node (node (lf 10805715085) (lf 138550679928886) (lf 10805715085) (lf 10805715085)) (lf 130303739125925) (lf 778319) (lf 8523833451)) (node (node (lf 119309428072601) (lf 1884367) (lf 119309428072601) (lf 119309428072601)) (lf 3557179412) (lf 14832853147) (lf 3178761)) (node (lf 1318945) (lf 34638576148527) (lf 53332622934048) (lf 3244383))) (node (node (node (lf 13490004101) (lf 123155772080156) (lf 13490004101) (lf 13490004101)) (lf 127005875298467) (lf 119311039013061) (lf 1144045712696787118)) (node (node (lf 29139004497941) (lf 13087801408) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 1728595) (lf 68727732019293)) (node (node (lf 120409073885339) (lf 15302656096) (lf 120409073885339) (lf 120409073885339)) (lf 531454995955236886) (lf 53332555767837) (lf 3211543)) (node (lf 87046200935750735069642768) (lf 140200686117047) (lf 9445746396616225063072) (lf 10470088732)))) (node (node (node (node (lf 9518817198302440767492) (lf 688135) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1335331) (lf 4362584096) (lf 1108016365720617126)) (node (node (lf 918828892453707908) (lf 139649520484396) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994736881380318601250) (lf 1794243) (lf 2023635)) (node (node (lf 30238650343447) (lf 15033172035) (lf 30238650343447) (lf 30238650343447)) (lf 11215908654132681342992) (lf 122610110882003) (lf 141304358887647)) (node (lf 121506572181645) (lf 864792845495992472) (lf 9298167940976811278492) (lf 3260715))) (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (lf 29140078338053) (lf 565315) (lf 9224444023324234498218)) (node (node (lf 1695919) (lf 102266795671606) (lf 1695919) (lf 1695919)) (lf 26941055082509) (lf 15906513101) (lf 17114783975)) (node (node (lf 17593863946260) (lf 1884360) (lf 17593863946260) (lf 17593863946260)) (lf 3691405331) (lf 123159866572952) (lf 141304291655872)) (node (lf 6375858207) (lf 1126002723126591642) (lf 140202833862871) (lf 3195211))) (node (node (node (lf 581639) (lf 94568469331996) (lf 581639) (lf 581639)) (lf 125906229502117) (lf 1026932878448541828) (lf 1067481769849749676)) (node (node (lf 11879587985) (lf 13087752250) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907620) (lf 1827023) (lf 8255135803)) (node (node (lf 7969822186296669536392) (lf 17047347326) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 99517816152213) (lf 14698569883) (lf 3244301)) (node (lf 53330676293663) (lf 69823216705567) (lf 141302345490653) (lf 3342687))) (node (node (node (lf 13490135177) (lf 139648446742556) (lf 13490135177) (lf 13490135177)) (lf 12416508069) (lf 972888033719779464) (lf 909361)) (node (node (lf 46732801155093) (lf 12885590080) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 6107619411) (lf 8389492828)) (node (node (lf 1286173) (lf 1884388) (lf 1286173) (lf 1286173)) (lf 7010591510958326464662) (lf 68725718556749) (lf 3195163)) (node (lf 123705863954589) (lf 105015911309471) (lf 15772459235) (lf 12080701492)))) (node (node (node (node (lf 1335431) (lf 15033171975) (lf 1335431) (lf 1335431)) (lf 6644080675) (lf 141300197744825) (lf 7315742819)) (node (node (lf 385055) (lf 12080144436) (lf 385055) (lf 385055)) (lf 129205167038635) (lf 1679437) (lf 2056371)) (node (node (lf 84022336846697872777953286) (lf 1884227) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12953460909) (lf 122609976533143) (lf 9445881521099734106302)) (node (lf 990879889489084556) (lf 549473243359494170) (lf 53332690034775) (lf 3244351))) (node (node (node (lf 13221568645) (lf 10201096216) (lf 13221568645) (lf 13221568645)) (lf 12148056227) (lf 1614019) (lf 8389501005)) (node (node (lf 2214731789) (lf 13423263798) (lf 2214731789) (lf 2214731789)) (lf 3984712917445207425036) (lf 13758931085) (lf 16577781943)) (node (node (lf 101715094462613) (lf 1695828) (lf 101715094462613) (lf 101715094462613)) (lf 12148170915) (lf 6241869851) (lf 3195139)) (node (lf 14966595743) (lf 35738356244527) (lf 140202699579551) (lf 3342667))) (node (node (node (lf 1630343) (lf 105563585773596) (lf 1630343) (lf 1630343)) (lf 30239724199971) (lf 7896134315035445444742) (lf 8523735087)) (node (node (lf 1812111379) (lf 12482936890) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 6510223377) (lf 16980599003)) (node (node (lf 32437673631771) (lf 1884244) (lf 32437673631771) (lf 32437673631771)) (lf 99517749035156) (lf 53332555817045) (lf 3244303)) (node (lf 35736342732817) (lf 96114251527134608856825886) (lf 141302345474265) (lf 3252619))) (node (node (node (lf 9887797112474236461060) (lf 105564659515436) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 828759099600830600) (lf 745551) (lf 60480387940400)) (node (node (lf 83417800140907063963435012) (lf 15436611648) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226795) (lf 51132995624981) (lf 140754468946156)) (node (node (lf 414348759850500116) (lf 17047535742) (lf 414348759850500116) (lf 414348759850500116)) (lf 9076653869361651826838) (lf 105180088500219139439820828) (lf 3178785)) (node (lf 88521223381137) (lf 140200551833775) (lf 15772442787) (lf 12483354682)))) (node (node (node (node (lf 872488965) (lf 1884167) (lf 872488965) (lf 872488965)) (lf 3615787041520735256611) (lf 141300197630113) (lf 7181459499)) (node (node (lf 1187975) (lf 13893009460) (lf 1187975) (lf 1187975)) (lf 837765199746654370) (lf 6241755205) (lf 1126035161941164210)) (node (node (lf 118208171548823) (lf 17046683715) (lf 118208171548823) (lf 118208171548823)) (lf 864788446912544912) (lf 9076770979996205891734) (lf 9408965512754617893054)) (node (lf 2214846491) (lf 105015911211163) (lf 69825498701855) (lf 3195205))) (node (node (node (lf 11074183301) (lf 13892780056) (lf 11074183301) (lf 11074183301)) (lf 125906229436579) (lf 1613893) (lf 139104127639781)) (node (node (lf 5435957257) (lf 117659958689846) (lf 5435957257) (lf 5435957257)) (lf 97318390292645) (lf 8707854109071898083468) (lf 8523849851)) (node (node (lf 88520954912905) (lf 15034081376) (lf 88520954912905) (lf 88520954912905)) (lf 837769598330101922) (lf 4501428942933745877018) (lf 3285391)) (node (lf 12819095703) (lf 35738356211743) (lf 1843297) (lf 3244381))) (node (node (node (lf 9731907717) (lf 10469629980) (lf 9731907717) (lf 9731907717)) (lf 15503515811) (lf 119310502125765) (lf 131407411994799)) (node (node (lf 29138736029715) (lf 15436562490) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 123709085556881) (lf 17114816699)) (node (node (lf 10404368998033204142098) (lf 15302574166) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307581975) (lf 51133398294557) (lf 3178773)) (node (lf 53328528744465) (lf 106115691405471) (lf 8302034753247350751392) (lf 3342715))) (node (node (node (lf 95118293082253) (lf 11543371820) (lf 95118293082253) (lf 95118293082253)) (lf 101166882275464) (lf 876635) (lf 974899)) (node (node (lf 99516071190661) (lf 1638595) (lf 99516071190661) (lf 99516071190661)) (lf 16040583343) (lf 414377900465750036) (lf 2089087)) (node (lf 88521223397525) (lf 101717107974297) (lf 139103053766813) (lf 3227941)) (node (lf 123705863938193) (lf 9371810785588751548574) (lf 125909249589412) (lf 1597447))))) (node (node (node (node (node (lf 286727) (lf 1695751) (lf 286727) (lf 286727)) (lf 123708011454609) (lf 35738356162593) (lf 1108016365720846502)) (node (node (lf 112711552966797) (lf 15302230060) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 1925325) (lf 549504032302579762)) (node (node (lf 1237015) (lf 1597524) (lf 1237015) (lf 1237015)) (lf 35737416605713) (lf 531476438915366934) (lf 572024230268092478)) (node (lf 121506572230797) (lf 106115288703129) (lf 1135030266232520908) (lf 3309863))) (node (node (node (lf 4630618117) (lf 17046757502) (lf 4630618117) (lf 4630618117)) (lf 8338730055520019054755) (lf 9445602264933327044768) (lf 16846282987)) (node (node (lf 1433735) (lf 15436513332) (lf 1433735) (lf 1433735)) (lf 26941055131685) (lf 7315496973) (lf 8523800663)) (node (node (lf 963870386419851398) (lf 14362935382) (lf 963870386419851398) (lf 963870386419851398)) (lf 3557187603) (lf 119311441666201) (lf 141304291885280)) (node (lf 4228112411) (lf 1126004372998078634) (lf 123710025195735) (lf 3293511))) (node (node (node (lf 73735) (lf 15436283928) (lf 73735) (lf 73735)) (lf 15369412773) (lf 125907840311429) (lf 130307497500845)) (node (node (lf 11879456909) (lf 139650191573046) (lf 11879456909) (lf 11879456909)) (lf 130303739125901) (lf 909391) (lf 8523833435)) (node (node (lf 6789122479188201341064) (lf 16912449615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 29140413874196) (lf 14967070931) (lf 3227913)) (node (lf 18144022470681) (lf 34638576148511) (lf 53332622835744) (lf 3277151))) (node (node (node (lf 10268844169) (lf 15302098972) (lf 10268844169) (lf 10268844169)) (lf 127005875364007) (lf 972891882211819716) (lf 909421)) (node (node (lf 46731190542357) (lf 13423345728) (lf 46731190542357) (lf 46731190542357)) (lf 7449468967) (lf 5839167571) (lf 68727664902236)) (node (node (lf 120409073901723) (lf 15436873824) (lf 120409073901723) (lf 120409073901723)) (lf 531458844581478422) (lf 68725987057741) (lf 3227927)) (node (lf 87046201075363972919820304) (lf 140200686117039) (lf 1859683) (lf 11543085063)))) (node (node (node (node (lf 1106053) (lf 1106004) (lf 1106053) (lf 1106053)) (lf 2617548835) (lf 35738289045536) (lf 9076870067985174806694)) (node (node (lf 253969) (lf 100067638165556) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 1925315) (lf 2023603)) (node (node (lf 47832447000599) (lf 15033983072) (lf 47832447000599) (lf 47832447000599)) (lf 11879702701) (lf 122610110881943) (lf 141304358887615)) (node (lf 720662262378037388) (lf 1531963) (lf 1135028616763637916) (lf 3309867))) (node (node (node (lf 9463472261) (lf 100065759117336) (lf 9463472261) (lf 9463472261)) (lf 10773132750418740527108) (lf 581699) (lf 1941613)) (node (node (lf 927837191354318982) (lf 105565330604086) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926672416805) (lf 14027432077) (lf 17114783959)) (node (node (lf 13745371906056) (lf 16913072252) (lf 13745371906056) (lf 13745371906056)) (lf 3959840803) (lf 1794139) (lf 141304157438144)) (node (lf 10805829787) (lf 9224227823600260169882) (lf 140202833862815) (lf 3244363))) (node (node (node (lf 1122439) (lf 98966515908636) (lf 1122439) (lf 1122439)) (lf 125905692565637) (lf 1630279) (lf 1135037413930401964)) (node (node (lf 14027202705) (lf 13423296570) (lf 14027202705) (lf 14027202705)) (lf 1062946280693907596) (lf 1958095) (lf 114248139091603012690067514)) (node (node (lf 7969822190145161576584) (lf 14362001492) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167217918116) (lf 16846119067) (lf 3326221)) (node (lf 18143888220177) (lf 69823216672815) (lf 141302345490649) (lf 3342691))) (node (node (node (lf 7379382255801213173892) (lf 98967589650476) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12416589991) (lf 972891882211819656) (lf 7449747505)) (node (node (lf 29139004465157) (lf 117660629778496) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 5839151123) (lf 139105067180253)) (node (node (lf 18143888236565) (lf 16913301628) (lf 18143888236565) (lf 18143888236565)) (lf 9076653869361651925158) (lf 51132995575837) (lf 3244315)) (node (lf 106113677910169) (lf 140200551866551) (lf 15369789603) (lf 12214255623)))) (node (node (node (node (lf 1597603) (lf 15033491552) (lf 1597603) (lf 1597603)) (lf 2886000675) (lf 141300197744801) (lf 7315742763)) (node (node (lf 647199) (lf 13087703092) (lf 647199) (lf 647199)) (lf 102816082649251) (lf 5436448837) (lf 1859795)) (node (node (lf 84023517438318590189256710) (lf 1884355) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879686289) (lf 9076798002144061571270) (lf 9445881521099733975230)) (node (lf 990878240020267148) (lf 549471593488007194) (lf 69825498701915) (lf 3277119))) (node (node (node (lf 10000375941) (lf 13087473688) (lf 10000375941) (lf 10000375941)) (lf 15369281699) (lf 1630403) (lf 8389500973)) (node (node (lf 5435957261) (lf 12214460470) (lf 5435957261) (lf 5435957261)) (lf 486415151055323148) (lf 15906611405) (lf 16577650871)) (node (node (lf 119307280507029) (lf 14362001487) (lf 119307280507029) (lf 119307280507029)) (lf 12550856883) (lf 8255168603) (lf 3227907)) (node (lf 10671579287) (lf 35738356244511) (lf 8265145767599913156766) (lf 3211601))) (node (node (node (lf 1122313) (lf 10469531676) (lf 1122313) (lf 1122313)) (lf 1324083581831888902) (lf 8486430125394151096454) (lf 69826438324271)) (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 3288719403) (lf 12396644407632502292496) (lf 16980598971)) (node (node (lf 32437539397651) (lf 16912449620) (lf 32437539397651) (lf 32437539397651)) (lf 101167217803412) (lf 68725987057755) (lf 3260687)) (node (lf 53328528777233) (lf 96114251522628260181950494) (lf 141302345474257) (lf 3187075))) (node (node (node (lf 9887797121270329483268) (lf 11543273516) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 101166882275492) (lf 876623) (lf 1007735)) (node (node (lf 83418980732527781374738436) (lf 138551351017536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452267) (lf 50583239802948) (lf 140754468946140)) (node (node (lf 414348759850500108) (lf 139654889193596) (lf 414348759850500108) (lf 414348759850500108)) (lf 9076653868811560468630) (lf 105181121531399715726917660) (lf 3244321)) (node (lf 106113677893785) (lf 140200551833759) (lf 8634112179769926238370) (lf 12885426183)))) (node (node (node (node (lf 1409359877) (lf 1884295) (lf 1409359877) (lf 1409359877)) (lf 11208532131) (lf 869299194036617376) (lf 4501501009324950700074)) (node (node (lf 1302673) (lf 12080283700) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 7315497029) (lf 2023543)) (node (node (lf 118209782161559) (lf 17047249022) (lf 118209782161559) (lf 118209782161559)) (lf 1466419) (lf 9076798002144061472918) (lf 141304359002337)) (node (lf 2214846487) (lf 138001528610987) (lf 69825364418591) (lf 3227973))) (node (node (node (lf 13221666949) (lf 10201235480) (lf 13221666949) (lf 13221666949)) (lf 12148121765) (lf 1459208065340948484) (lf 130307900350637)) (node (node (lf 3288604689) (lf 123157516910646) (lf 3288604689) (lf 3288604689)) (lf 97318390292621) (lf 1695823) (lf 8389615723)) (node (node (lf 101715094446217) (lf 1867855) (lf 101715094446217) (lf 101715094446217)) (lf 1482805) (lf 14967087323) (lf 3293443)) (node (lf 14966579351) (lf 69823350956087) (lf 53332690051105) (lf 3277149))) (node (node (node (lf 110510650499205) (lf 13892812828) (lf 110510650499205) (lf 110510650499205)) (lf 12282355879) (lf 110514274869385) (lf 140203773485231)) (node (node (lf 46730922074131) (lf 138550948364346) (lf 46730922074131) (lf 46730922074131)) (lf 3154468903) (lf 123709085524113) (lf 16846250171)) (node (node (lf 10404369013426501148690) (lf 15436791894) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 279253416822489110) (lf 68725718605853) (lf 3195157)) (node (lf 53330676293657) (lf 140200686117051) (lf 9445746397716005191840) (lf 10200743943))) (node (node (node (lf 112710479126669) (lf 13892943916) (lf 112710479126669) (lf 112710479126669)) (lf 101166882259080) (lf 12175328519692063703106) (lf 1007699)) (node (node (lf 99516339626117) (lf 1695811) (lf 99516339626117) (lf 99516339626117)) (lf 8781505959783715651750) (lf 50583239688212) (lf 69827243663423)) (node (lf 88521223397517) (lf 12953526455) (lf 139103322218701) (lf 3260709)) (node (lf 123708011454621) (lf 9371810785588751483038) (lf 1062975421309026468) (lf 1105987))))) (node (node (node (node (node (lf 286739) (lf 1105999) (lf 286739) (lf 286739)) (lf 8265006124671624773776) (lf 35738289045536) (lf 1071983720075411622)) (node (node (lf 918820095555379332) (lf 15436447788) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994520702001000833058) (lf 1794255) (lf 2056439)) (node (node (lf 30238247673875) (lf 14362001475) (lf 30238247673875) (lf 30238247673875)) (lf 4362477613) (lf 531472590289027094) (lf 572022031244836926)) (node (lf 88521223348365) (lf 12416622745) (lf 1008927827197264028) (lf 3326247))) (node (node (node (lf 2483200005) (lf 85772107743256) (lf 2483200005) (lf 2483200005)) (lf 1351717) (lf 1153027619828400288) (lf 16040943787)) (node (node (lf 1433759) (lf 138550545711156) (lf 1433759) (lf 1433759)) (lf 59926672416811) (lf 14027432133) (lf 8523800631)) (node (node (lf 1253401) (lf 15034024032) (lf 1253401) (lf 1253401)) (lf 3959873587) (lf 123709622395033) (lf 141304291885248)) (node (lf 4228112407) (lf 1126004372998078618) (lf 140202833862875) (lf 3342663))) (node (node (node (lf 188423) (lf 138548666662936) (lf 188423) (lf 188423)) (lf 15369281669) (lf 1026932878649893058) (lf 139104127393965)) (node (node (lf 10805715081) (lf 105565599039546) (lf 10805715081) (lf 10805715081)) (lf 130303739076749) (lf 1712335) (lf 8523833403)) (node (node (lf 7969714099905612644488) (lf 16913129596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557064724) (lf 16846151899) (lf 3178765)) (node (lf 35736342749213) (lf 69823216705591) (lf 53332488618016) (lf 3293535))) (node (node (node (lf 110511187435657) (lf 15436316700) (lf 110511187435657) (lf 110511187435657)) (lf 8486322024707295297670) (lf 7969930299079227113608) (lf 7449976913)) (node (node (lf 29138736029701) (lf 12885549120) (lf 29138736029701) (lf 29138736029701)) (lf 7449600047) (lf 6107603027) (lf 8389607532)) (node (node (lf 119857371906203) (lf 138553498501216) (lf 119857371906203) (lf 119857371906203)) (lf 105015642841255) (lf 53332555702301) (lf 3277079)) (node (lf 88521357631641) (lf 140200686117023) (lf 1594332548849745954) (lf 11543830572)))) (node (node (node (node (lf 1335429) (lf 14362001415) (lf 1335429) (lf 1335429)) (lf 2885984291) (lf 35738289045536) (lf 1925227)) (node (node (lf 385041) (lf 102266661453876) (lf 385041) (lf 385041)) (lf 102815948431523) (lf 1925339) (lf 2056419)) (node (node (lf 47832446984211) (lf 1867843) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783085) (lf 122609976631447) (lf 141304358756543)) (node (lf 8117288054694580748428) (lf 279255615845777434) (lf 1135030266232406172) (lf 3326251))) (node (node (node (lf 10000343173) (lf 102264782405656) (lf 10000343173) (lf 10000343173)) (lf 1315075282931302404) (lf 680003) (lf 8389501035)) (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (lf 216197523944275980) (lf 14832738501) (lf 17114783927)) (node (node (lf 17593863946248) (lf 17047289982) (lf 17593863946248) (lf 17593863946248)) (lf 12282405043) (lf 6376104027) (lf 3162371)) (node (lf 10805829783) (lf 1564735) (lf 140202699612375) (lf 3260747))) (node (node (node (lf 1237127) (lf 100066027552796) (lf 1237127) (lf 1237127)) (lf 125906229436549) (lf 1468216364241534982) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 12482895930) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062944631225090188) (lf 1712209) (lf 17114833147)) (node (node (lf 7969822190145161560200) (lf 15033172052) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167217918100) (lf 9224371956933029675162) (lf 3162383)) (node (lf 35736342732825) (lf 69823216672799) (lf 141302345490641) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 100067101294636) (lf 24740957921293) (lf 24740957921293)) (lf 11879637129) (lf 972891882211803272) (lf 892977)) (node (node (lf 46732801187861) (lf 123158187999296) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 14698602707) (lf 141304224653533)) (node (node (lf 144131132739452940) (lf 17047519358) (lf 144131132739452940) (lf 144131132739452940)) (lf 9076653869361651925142) (lf 68725718556701) (lf 3277083)) (node (lf 123705863954585) (lf 140200551866543) (lf 15772475619) (lf 12214919222)))) (node (node (node (node (lf 106663500628100) (lf 1867783) (lf 106663500628100) (lf 106663500628100)) (lf 6644097059) (lf 141300197695665) (lf 7449960547)) (node (node (lf 647215) (lf 13423247412) (lf 647215) (lf 647215)) (lf 129205167055019) (lf 6241787981) (lf 1859763)) (node (node (lf 84023517546408279781031942) (lf 16912449603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751766673) (lf 8191327264458147414166) (lf 9445881521099197104318)) (node (lf 990879889489035404) (lf 4501284809600976371738) (lf 69825498701911) (lf 3350935))) (node (node (node (lf 11074117765) (lf 13423018008) (lf 11074117765) (lf 11074117765)) (lf 99517413499043) (lf 1728707) (lf 7315497005)) (node (node (lf 2214731785) (lf 13893025846) (lf 2214731785) (lf 2214731785)) (lf 486413501586505740) (lf 14832738445) (lf 1144050110474928310)) (node (node (lf 119307817394327) (lf 14362992726) (lf 119307817394327) (lf 119307817394327)) (lf 12282388643) (lf 6376087579) (lf 3252619)) (node (lf 12819095707) (lf 69823350956091) (lf 9371954918371161129118) (lf 3244369))) (node (node (node (lf 1188959098322862084) (lf 13087506460) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11745419427) (lf 8486466157489704943750) (lf 13503584176538449985582)) (node (node (lf 3422740499) (lf 123157785346106) (lf 3422740499) (lf 3422740499)) (lf 3288719399) (lf 123709085556937) (lf 17114816747)) (node (node (lf 50031738724379) (lf 17046683732) (lf 50031738724379) (lf 50031738724379)) (lf 1499191) (lf 53332555816989) (lf 3293455)) (node (lf 53330676293661) (lf 106115691405495) (lf 141302345474209) (lf 3219847))) (node (node (node (lf 86321394720901) (lf 13087637548) (lf 86321394720901) (lf 86321394720901)) (lf 96768164659336) (lf 745539) (lf 974947)) (node (node (lf 86321931657349) (lf 139650862661696) (lf 86321931657349) (lf 86321931657349)) (lf 12819226791) (lf 50583239802900) (lf 139105000063196)) (node (lf 414347110381682700) (lf 106115288719541) (lf 139103322218715) (lf 3277089)) (node (lf 123705863938201) (lf 7084410014100092207262) (lf 129757741859012) (lf 12886007872)))) (node (node (node (node (lf 2483101701) (lf 16912449543) (lf 2483101701) (lf 2483101701)) (lf 11476967587) (lf 1153027620231119024) (lf 16040960235)) (node (node (lf 1433745) (lf 117659824472116) (lf 1433745) (lf 1433745)) (lf 1053944579064430763) (lf 5167947789) (lf 1040503)) (node (node (lf 118209782210711) (lf 1638479) (lf 118209782210711) (lf 118209782210711)) (lf 3691421747) (lf 9076798001593970114710) (lf 141304359002305)) (node (lf 4228128799) (lf 102816351084699) (lf 105784551419033653416149022) (lf 3342661))) (node (node (node (lf 13221798021) (lf 117657945423896) (lf 13221798021) (lf 13221798021)) (lf 11611185285) (lf 125907840344261) (lf 139104127639725)) (node (node (lf 5436088337) (lf 15302311990) (lf 5436088337) (lf 5436088337)) (lf 130304007577771) (lf 663631) (lf 8389615707)) (node (node (lf 119307280490633) (lf 1867983) (lf 119307280490633) (lf 119307280490633)) (lf 29140480991253) (lf 14832853203) (lf 3326211)) (node (lf 14966841503) (lf 69823350956079) (lf 53332689952801) (lf 3162463))) (node (node (node (lf 10268778629) (lf 10469670940) (lf 10268778629) (lf 10268778629)) (lf 15503581351) (lf 114912455614601) (lf 140203773452463)) (node (node (lf 29139004465171) (lf 139650460008506) (lf 29139004465171) (lf 29139004465171)) (lf 4228243499) (lf 941365585509941392) (lf 16846119099)) (node (node (lf 102815008792731) (lf 138552827412566) (lf 102815008792731) (lf 102815008792731)) (lf 531458844581576742) (lf 53332555767885) (lf 3227925)) (node (lf 53330676293649) (lf 106115691372719) (lf 9445746397716005126304) (lf 10201653272))) (node (node (node (lf 112711552868493) (lf 11543412780) (lf 112711552868493) (lf 112711552868493)) (lf 1400875) (lf 1695949) (lf 1007667)) (node (node (lf 85772108734596) (lf 1597519) (lf 85772108734596) (lf 85772108734596)) (lf 1450033) (lf 1761367) (lf 572024230805094494)) (node (lf 121506840682651) (lf 106115288719513) (lf 123709890863261) (lf 3309861)) (node (lf 106113677861009) (lf 9371810785588483047582) (lf 129757741613220) (lf 1597575))))) (node (node (node (node (node (lf 548883) (lf 1695879) (lf 548883) (lf 548883)) (lf 8265006124671624741008) (lf 4362584112) (lf 1108012517094375590)) (node (node (lf 918828891648401540) (lf 138550008840236) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736874783114616866) (lf 1925327) (lf 2023651)) (node (node (lf 47830433718291) (lf 14362894422) (lf 47830433718291) (lf 47830433718291)) (lf 4362477585) (lf 531476438915268630) (lf 141304358953151)) (node (lf 121506840682637) (lf 12953526425) (lf 1135030266232520860) (lf 3195179))) (node (node (node (lf 4630683653) (lf 94568200896536) (lf 4630683653) (lf 4630683653)) (lf 29140078338083) (lf 1597507) (lf 15772442795)) (node (node (lf 1695903) (lf 139650057355316) (lf 1695903) (lf 1695903)) (lf 59926403964965) (lf 14832771277) (lf 7986667575)) (node (node (lf 18143619768341) (lf 1867976) (lf 18143619768341) (lf 18143619768341)) (lf 3691405347) (lf 123159866687688) (lf 1157564759124213952)) (node (lf 6375596055) (lf 1126004372998013082) (lf 123710025195679) (lf 3162443))) (node (node (node (lf 319495) (lf 139648178307096) (lf 319495) (lf 319495)) (lf 99517413499013) (lf 918844288368394372) (lf 1135037413930598604)) (node (node (lf 11879456905) (lf 12482797626) (lf 11879456905) (lf 11879456905)) (lf 792728653582860428) (lf 1695943) (lf 8255266875)) (node (node (lf 7969822190145161576596) (lf 17046683727) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973740181) (lf 14967070875) (lf 3195149)) (node (lf 35736342749209) (lf 69823216705583) (lf 123710025212113) (lf 3318163))) (node (node (node (lf 13490069641) (lf 138548935098396) (lf 13490069641) (lf 13490069641)) (lf 11879637157) (lf 936859236700815496) (lf 909393)) (node (node (lf 46730922074117) (lf 13893107776) (lf 46730922074117) (lf 46730922074117)) (lf 11879702699) (lf 5704933395) (lf 8389607516)) (node (node (lf 119859250970779) (lf 139653010145376) (lf 119859250970779) (lf 119859250970779)) (lf 135802505322663) (lf 68725987057693) (lf 3326231)) (node (lf 106113677910173) (lf 105015911309487) (lf 15504023779) (lf 12080021511)))) (node (node (node (node (lf 1597573) (lf 14362402902) (lf 1597573) (lf 1597573)) (lf 3422855203) (lf 4362469408) (lf 7449976939)) (node (node (lf 647185) (lf 105565196386356) (lf 647185) (lf 647185)) (lf 129204227498147) (lf 1053962173398220994) (lf 2056403)) (node (node (lf 47832447049751) (lf 1867971) (lf 47832447049751) (lf 47832447049751)) (lf 12953460911) (lf 118211661586583) (lf 9445881521099734106334)) (node (lf 990879889489084564) (lf 549473243359494186) (lf 1826911) (lf 3178801))) (node (node (node (lf 11074084997) (lf 105563317338136) (lf 11074084997) (lf 11074084997)) (lf 11611185315) (lf 811075) (lf 68726792478765)) (node (node (lf 1140957193) (lf 13087719478) (lf 1140957193) (lf 1140957193)) (lf 486415151055323172) (lf 15906480325) (lf 16577781975)) (node (node (lf 17593863929864) (lf 688207) (lf 17593863929864) (lf 17593863929864)) (lf 12550840499) (lf 8255152219) (lf 3187075)) (node (lf 12819112095) (lf 35738356244535) (lf 122610245099679) (lf 3293515))) (node (node (node (lf 1368199) (lf 102265050841116) (lf 1368199) (lf 1368199)) (lf 1368103) (lf 127008023060679) (lf 8523735147)) (node (node (lf 1543675923) (lf 13893058618) (lf 1543675923) (lf 1543675923)) (lf 1062946280693858444) (lf 6510223437) (lf 16980599019)) (node (node (lf 1269787) (lf 1867860) (lf 1269787) (lf 1269787)) (lf 828761849185206420) (lf 1810525) (lf 3211535)) (node (lf 53328528777241) (lf 96111964126363120197550110) (lf 123709890961617) (lf 3309935))) (node (node (node (lf 24740957888517) (lf 102266124582956) (lf 24740957888517) (lf 24740957888517)) (lf 12416508041) (lf 647245) (lf 7315529777)) (node (node (lf 46732801122309) (lf 15302393920) (lf 46732801122309) (lf 46732801122309)) (lf 11745452199) (lf 119861130453186) (lf 1153060609606910172)) (node (node (lf 3394345040695296950284) (lf 16913318012) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 9076626847213796245654) (lf 68725718491165) (lf 3326235)) (node (lf 123708011454623) (lf 140200551866527) (lf 15504007331) (lf 12482723847)))) (node (node (node (node (lf 1089541) (lf 1867911) (lf 1089541) (lf 1089541)) (lf 6644129827) (lf 141300197695649) (lf 7449960491)) (node (node (lf 9961593105864873607174) (lf 12080242740) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167022243) (lf 5436448781) (lf 1728691)) (node (node (lf 100615985504407) (lf 16913031292) (lf 100615985504407) (lf 100615985504407)) (lf 12953460881) (lf 9076798002144061571222) (lf 9445881518900173848766)) (node (lf 1302559) (lf 105015911276699) (lf 53332690001951) (lf 3178821))) (node (node (node (lf 13221601413) (lf 10201194520) (lf 13221601413) (lf 13221601413)) (lf 125905692565667) (lf 1859779) (lf 68726792233005)) (node (node (lf 3288473609) (lf 12214501430) (lf 3288473609) (lf 3288473609)) (lf 486415151055273996) (lf 15906480269) (lf 2056315)) (node (node (lf 119307280507017) (lf 15033172047) (lf 119307280507017) (lf 119307280507017)) (lf 12550824099) (lf 6107586587) (lf 3260675)) (node (lf 14966579355) (lf 35738356211759) (lf 9371950412022486253726) (lf 3178845))) (node (node (node (lf 84122371432581) (lf 13423050780) (lf 84122371432581) (lf 84122371432581)) (lf 12282290339) (lf 114912455614661) (lf 140203773485287)) (node (node (lf 1220629) (lf 15302344762) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 114912724066449) (lf 17114816731)) (node (node (lf 50031738707987) (lf 123159664394326) (lf 50031738707987) (lf 50031738707987)) (lf 34638307680279) (lf 68725718605909) (lf 3326223)) (node (lf 35736342700049) (lf 106115691405487) (lf 141302345441441) (lf 3277179))) (node (node (node (lf 95117487743109) (lf 13423181868) (lf 95117487743109) (lf 95117487743109)) (lf 101166211170440) (lf 876611) (lf 974931)) (node (node (lf 99516339658901) (lf 1638467) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 46734747664404) (lf 140754468831452)) (node (lf 414348759850450956) (lf 12416639157) (lf 123709890977949) (lf 3178789)) (node (lf 106113677893777) (lf 9371810785588751548590) (lf 129757741858980) (lf 548871)))) (node (node (node (node (lf 4630585349) (lf 16912539772) (lf 4630585349) (lf 4630585349)) (lf 11476983971) (lf 1153027620231119008) (lf 15906726115)) (node (node (lf 1695889) (lf 123157382692916) (lf 1695889) (lf 1695889)) (lf 1053944579064422562) (lf 7315628109) (lf 974935)) (node (node (lf 819742003801809030) (lf 1695944) (lf 819742003801809030) (lf 819742003801809030)) (lf 3959857203) (lf 123709622509769) (lf 141304358772929)) (node (lf 6375612447) (lf 138001260044443) (lf 105785658228184424664121374) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 123155503644696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15369347237) (lf 112713432342661) (lf 139104127590605)) (node (node (lf 5436219409) (lf 15436529718) (lf 5436219409) (lf 5436219409)) (lf 95119232770189) (lf 647239) (lf 8389615675)) (node (node (lf 119309428007061) (lf 1884239) (lf 119309428007061) (lf 119309428007061)) (lf 3557179428) (lf 16846135515) (lf 3350935)) (node (lf 8191210140627843104918) (lf 69823350956063) (lf 53332622934096) (lf 3211615))) (node (node (node (lf 110511187370117) (lf 117658213859356) (lf 110511187370117) (lf 110511187370117)) (lf 15503646887) (lf 119310502125705) (lf 1076488969238724782)) (node (node (lf 46732801122323) (lf 12885450816) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 1008921229322190992) (lf 2072701)) (node (node (lf 120407194837147) (lf 139652339056726) (lf 120407194837147) (lf 120407194837147)) (lf 531458844581576726) (lf 68725987057749) (lf 3277077)) (node (lf 87045020344130017658339344) (lf 106115691372703) (lf 9445746397715736690848) (lf 10469212167))) (node (node (node (lf 95118293049477) (lf 117659287601196) (lf 95118293049477) (lf 95118293049477)) (lf 32438747504683) (lf 1679555) (lf 811091)) (node (node (lf 98966248267908) (lf 1695939) (lf 98966248267908) (lf 98966248267908)) (lf 35737416622125) (lf 52232641470487) (lf 572024230805094462)) (node (lf 86322065875085) (lf 12416639129) (lf 139103322218653) (lf 3211559)) (node (lf 123705863905425) (lf 9371806279240076607646) (lf 131407143297191) (lf 1638407))))))
set_option maxRecDepth 524288 in
private def p2368967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11fc2448582968b12342c14b4384ba19743014b418bce18022c6c3170849161e2c684810b0d2a860308aa0967f1ae43734b3d8206145a59dc7f101552ce65368340966f040c2c78516966b189414d4b3380f22cc400a8059047a033416384d90522123a598c22f165f0a341634b2d851a088a595c22f165308f400a4b2780ce09e2274c4e90b221402592c6b90e012c8e03c81f103292c863e9872d00111e6e3e8879a963f097c58ec06904f11d0e3e8874293d70dec4f54b1b8a32146c27685b496330c4420e4139818a00b409c806a962f03b4577caef06812c5635f8b138ace1b9a588c38106a52c3e3d8847a961b0cbc1a84b0b863a0d824f6c36f06da0bd44f64b098d26182a583c0e9025d2c16097834300a608941384ab7956e27aa581c68506d52c0603481f3029a28ac07a801495ff1a2c1a54afd80d211a257dc55f09e92be622785a30c0217b42474af78cf613d257ac31d067d2bce0848105132d2bc61a18aef8d0213d2576c58f0a392bae36d86dd091d2ba608586a706bd1e3e18a830d01550c26184878f012d2b9e0e785c48e9f1d3c04b4ae58c8a2af2571c25f06d52b86121838106952b7e124835095bb1a8446147ab8f5611ea56dc1cd08112b6608d851895af16ec0944ad583b604a2569c3ad06d52b460f98194959f1a342fb4acd82360dfc1b64acb81ae0652564c08303292b1e07484f6958b10f42fa4ac3860a103a517c6cd123625245178ac30c7e25b2561c6cd12da1b3448d8949145e2b0c21e892c95871a342fa4a318a4a28c2560c63f0bed2afe12b836a8f5b1eec39cc47b0e721eb255ec083059d2aee177821f053d263e34685e9131e1bba55cc4410bf12ade0818128956b0a441664a8f8bce2a3a018c24504ee17dc2fc84af0062111a4d2c1ed13492ace08d836e94b3179c52c4ab18c662622557c045008e0d82556c0e906892aae19983d507492aa62598621091d2a9e2a08164954b0cbc1a54aa3812e0f4c3c9c7530f9a1e4a550c24504ed2a7e0d88a9d819202aa54dc00901e61cb43e987589533092c11b801485331b342f386570c72180c38886290bee096412e83db047e0a622d1c5a3152f13b42894a95822e02aa549c225067d2a461dd8406951f08cc2fb4a8d8bd217d2545c033006e0514288c51108c92a2606482ed01551e9e21d87a70fa61e5a397c72f0f4e11ea543c11b089e1462542c31f067d2a0e3ea87308a8f0e942a3871895031ae43724a7f8c3a198417c8a7d85e60e8a53dc44f14161a4c3034a79816e02d42064705836e151c2da470389c6140a339c7050ce61c0a53bc6c5071d29d633c867d0e0129ce0f981f511d9291e1888a4694e31a941e2835e94df0c2c1384a418a4a2902536c67d0dcd29ae52b80ab14d305741f483a494af0a2c52b4a4985162922533c30f08360bd413c4a038702280a532c68d0de9298e359836c93771c744dd4a61889e147252fc5eb0bed297614683a08f531ea423d4a5b864a0ebc1c84a59889e1abc3034a5787ce0e8a52ac15d037d294e1f683ef0155294636986d90e45293e38d8a4d8b521aac3894a4b866a0052524c15d0155291e1178270948b1ca43794a43851a0ea2520c1f5028928fe36986d912e528f61fe83a4940f0ccc0ae83e9140d1cfe39f87b093eb0f5c4fa4a3b8b2a1c0251cc1ab143f0e941d481af143d28de18580aa946b0fac1b64a3384b60f9c1b44a3189aa1782517c6cf0da2123a516c3e307ca02aa515c279043609ea514c55f0b89289e12d80aa944b14940fa814a94470e94510c3370029287e17880aa943b08cc13b4a1b8bce17d250cc23506a1285e32085f6942b08d41a54a138bce17e2508c25f04ed283e2a6848e941b1b343774405875e1012505c44f0d5e1462504c6bf0dcd17fe2ff8718940f0db4502c6850749280e188823b04f52806117830b04aa09d24ffc257066a0dba4fec31d068527ee1f086ad0e2127e600a89f7886210cc23449f587b202aa4f5c25b13d60f744f9c68b06e127c600a8257066a0da24f7c2eb13db06bc05549eb87ba0da24f4c30f0155279e118834a93cb0cc41a5444988d611a4252844893c7138c27b49e18d56145a4efc44f0c0d1da63ea876893bb0c4411d838104e1276e32086f093b3158427d49d7847e09d23c3c7d50f0d27561c3831104e1274e11d888293a30e144e7c387111d240e4818014939b202c49880aa939723243f8801493931c6c47649c791de08044b047898eda1f343c449c58a4a08040a549c3870a090c13b49c18d561c3a4dfc3c50e0126f604b847b0e9e1f543d449bb8d9a1bc24dcc56103aa17024dbc6d30d3126d62f38602936706cc08f49b1839a103a4d7c58f0df926b6196825f06d6181c30485ed05f219824d5c1b50a9926a62be8577091d269e2b686e6934b07fc0554741812e01543a687d30e81268e03c82ce8eaf025c39f87569343087c132499f863e0d024cec2cf0596087414f499b83b610224ccc3810839265e00480970e621f543a7499580121cd639a8732932713b428e4991863a0d024c7c5750af6123a4c6c09b013a0fd24c5c00908f61ccc3e887aa93131afc372478f8e9a1f4c3c7498787320b2a4c2c6d50dae123a4c1c1f903d202aa4c0c1fb084125fe10e829b12fb122c00a497b821614124bcc10f0b2e0ee44bbc5030d020d7a4bac305080d) (ReplayFast.packedGroup 6 0x288c2948985009a014405088130fba03a457d84e109c6203c28a85190a761aac2da49858dbe161c5d08b47130a2e540fb80791722160c59884b316522af2511c7a708ba20045114a5d957a111c2fe4a238dbe161c5d08b6d168e261452e8b9100f2160c2538b8500ae12cc00a828d0595261636f8b8d173227d23d3c45d11c5077e04b81df0ee31d343e987708b8f1abc4da451b95320b3a22ecb550a9e171c511845d130a146c439887910ea21ec41380e9171226a43068af109ea13ec33d84e500521e9c37149858cf21a844c28b7f03f6213228dc54f0a362e2658b882501d22bc427a84fb044a19ec21c86e30c562d962fe88628a37153c28d8af31055146e188854f0a361f74579c0e91671260604e809b07fd173e5ce82ca8a3707ec2a786df0b9e146c5798b6513021c7c5c3ca09105a237407486b915e213ec371822508722e8a5b2c3ad063a0d7c5048103105a03a457484f511a6138450588d895e70c742a7851f0ba210841d68a09105a2ba446945cf898a131c41c80e909ea13ec2718439126a147c231451b8aee07ec28d85cf13ea26042e98b6513520a4436d83a70746060c510823d058d146e26d851a8b9f07ec2bb85cf0ba210844fa851b80ce2e1222ec54f08ba146c58b88488a371b7c5b6851b15e527a632b87108a3721ec3f285250a9e0c3c18b838700d202ac4e289e90232174c43f851b08d92bce3f288750a4a2bca22ec6df16da11744c2c6a117162b7445787ed116a261222ec31108b92dfe07683408bbf132426285de960308f413d451b88722de222ec6df16da11745d645158a2a1a2428d4af3870e2c022c5c6af089e146a22ec33b0dbe01942a78a09162e11742c58b8888bb153c58b812508ba2e845bf458b88fa12142c5445d8a9e282419d86df00ca0eb42928b6d17422bcc51689f5170e22a446e858f063a0d741af86b90dfe093c081864d1482051c46c841111ae179c2ef845d0c092bce1d684c9098a22d42ef831d06be1044081814680cb14945b684db00ca03345c2807900ee14ec2ef841102020532511cb550b8e153c5118af310e621e4436882701d227f427a84fb0cf6139401486e30c5a1e9e31887a708f52bce2a78af30cee1a844158ba981d213d2579c31115e52e96055815d074e0e9415c82bd05761a54510818b002e00ec06b85fb09ea13ec33d842d09ca1b8c24d893b087618b4397879695e72bcc5d48ba50096013c4eb881697531b7c2c381f7062a01e40338ba1031603342a084a70b052bce36f8b8d0a9e0eb45cc8ba913ea0f6c02088050ff6204c3f687dd10460c741ae835f01d22bca5d4c3ad14121fc441688a911aa231c3f788cd145a03a418e835d06be2374579caf109f61ae437f802904161b8c3328651145207645794b998dbe161c04e81f7062a01e45d0818b0a82160c24184b3130e2672511c6df171a2d1c2c38b550b8e153c5b68ba90fca21b444086a1063a28244378b99175e0c5c187838700d202ac20f815d0e4629441d383a514461a2c19b8143166a06ec38c4baf8a9e2d5444086a1063a28244378b990dbe2eba511c18101ea288a5ccc3ad17320d7443f824f110a29644414ba98b8e0c442e386df17522ebe5b68bad870e106a1e8c3d10f271e4c04b47538f9a1d4a5d5c4a709bd2ea61888ba91756012c5d486df0b0e2db45c6854f1756013440987ed0d422e840a28523101e28243f883db104616545c34bab8dbe2db45c68a2d0e462d5a5d4c6df0b0e2db45a38099062a019403c80cd094e160c2a0818b01ea0054515c38714552e9e1128af0974b1b7c2c3854f14122e845ca882d115203a44fe84f509f6089433d84390dc62e8e31585fd11ad2e562c38b8d172a05f40f380ab05160e9e1d3869107412e862a780d703122bc427a82250cf62e7e1678b9d8c561b8a56ec69d15b92e6e112827497330eb41ed88890b2a2c9252ecb470b0e2e540c080f5002a288452e4b95968e161c5c88b95172f12cc2c14b95971a2d1c2c38b910b0612d40c58b9394920b2a5c8c541171e062c03f8a20971f14fc2a083a4971b11f4242858297171a7c35088b897131f844fa884e970f0eb4592882313ea23725c2c0cd096a01e42c54b8381d220925c0c3db08412dfe026804b0fc229043ee49858a3e26125bec0b50e812dee081836096f3138c2794b778db6123a5bac07f047a0b325b9c07f030628841d44b718cf61b8a2e3c8ab0a9e171c41780e913fa13d427d82250cf610e447786e30c5617f22e3c8f100d22d5443887f511ce23842a786df0b8e23ac27184f3087223bc5adc23f1425171e2e38b5a96df138c27a4a2786da0dac08b8a2696db07cc100858696b7148c357844f16da160c29e853b0a252be634e89708b8f1494357844f0b462db42358af9091e171c26d865916b6146a5b6c4ad094e118a4d7c6af089e179c300851b0c9a26ba5b5c069029927a620f8425037227a25b4c22504ed2d9e07a814c96b30f7c1ee80aa930b1c7c35585a90bbe129c26d898516b12d96218843308c52d8e18b89e88c471ab438a871309961a44311836b04be197a5b0c3f107e602aa5afc4db0bbd2d7608d814a96b704640554b59945a1c4a38bc06301991c5638b86850e292d5e1c3842496ab153c5a64b5386660e925a8c6e7169f19ec2794b4d8c661ba25a5c06904ed2d262718504968f)) (q (ReplayFast.packedGroup 6 0x1754145898311da1f062af8b7115f51ec60418b548bab29240ca8191058e058431080ff091e00b425480cc87371fd447388e100ca0e6c17585d487370eb4417839b038203a418e86a106ba093c582439b905e0eb4074831d0d421fd447388e511c21fcc0328ae906ba0d7c4fe8109044a292c041807914a623d435c86ff164a163c1cd855f0e650e6e37184f50c561384164839907360a44507473385c6082c2ab859d0f821f443c0825287f305a445583f90e66231447288df0fe6146e35f831d0d420d0450484f10a361a0a399c8e111ce1fd43e5876b0e6603240f28a368ed7020c15d807f168d1cce47387f50f96238403286df032a06445bb81610db21b6c47a8725091e1ccc476855f17291cce51888e28b6f17842ee85210b6d146e4cf80df01de0c7419f821100121ccc3e8876b0e7a1e543d886bf0aae15a428d847b078618640ac83928f97237c3f98b2f0f9623125c6c103049e0d823e5c6bf063a1a84504834101de037c27886830dca0cfc108862d0bcb00242f2873d0f2a1f2a597c7f511ce238459781f103ca02ac14583a70e7f05ec39f82c696ef03d400a8a2116e70a341d14b6d956e2db45b9808300fe0afc5a34b73972606425b6c07916460b2c07a8b9c965f1fd447388e100ca2cbc5958a4901062adc5248b5580fe0b0c5a3ca21074e0e8c0b08b769493064452482c6965f01e459180d701ea27f400a8225165d2cee36d83a2956f0b3c164807f17390fe61fc83ad02d222ac46f87f300ca2adc4628b338d4228242ab851a95d7157c5044ab785d61fd447388e10bab175439ac31301551c9e321863b091d17560d781b50322020c15d807f14422bac1d4451b8d7e0c741af838f0722267c19f820d01a60684077845d82b2002439a876a87f30fe428d88ab08ba1fd447386df0baa07d40f88a530e4d17562ea88aa8f1b01e4525873f953223ba1fcc8ab075a1a8447288df0542155c2b4878d118a0c7439f43f787f202941fb478d8f1a22aa52ec4db0bb11e362af8a730bab11743fa88e700ca1b7c2ea8a530e491cfe39f835c8bab01e45918a4b01ae08944fe445d80ca1e3422e8a5d0b72175428d4a5d8f1a0eb435087f511ce23b450488c514ba07040f885c514a623d435c86ff0cca1b8a52ec3ad0d420c74476835d049e1e3450488c50fea239c47080651656292c03c807f14a623d435c8b250b2a1b8c475862b11e223bc52c8a5c949706444f8c399058d1e361d6831d0d42239446f82a100ca157c2ab856906ba1cfc46285d508b91cfe35f838f067e1b9410682db0c260a1c23d873f0f19175653988ed075a1a843fa88e711c217542c781bd164a23d41f685a5166602aa2eac5db0bba149409f8b23032a020c26e445d875a0c7435087f511c20d74595824f04e5061e02e814a80cb2d5422e806510e2061c42480ed0a9e2ce20c3c54f1676292c55b84150832153c0c3887b0fca21d418b830f0baa02ac07a811713e12ade2a7818710f61f945a3882701d20dec20d81c103ee079c55b80aa968f153c0c386df16da0df420d4a4b8a9e292c59dcaf3104d292e2a781870dbe2db459d45d586fa0c5c18780ab022e050c02e826d14960da20c3c3d5141221ba032c45d00ca061c18885d4823b1acc08e836c96770df420f4aa98d221c4a29fc53f0a761c4a4d4c4b3096a0b2a3d3c04d009e208c35683728bab1e9c36f858706f61752311c6230e26096c348836a8bab106c2ea841c8f4f0f541f0854f167e282446e418780ca153c58b885080cb11740c387a7062201923f8c8cf167501960fd8ba10a9e28241ea85770a9e233c3f888c916b201e4032882d01d22bc411282cf15520b1a032c3d5119e1fc45ac86df0676019446547a788ba061c47388e113521e9c5a382eb06261fd4473845d0a9e02ac1f4851a8f4f1e9c4628b5386661b6c14883a2968f061c47388e113522d1c31d88ee968f1fd447388e10a9e2dcc28dca091189061e28d83110a3611742a786df030e2d1c50487f0968f013c026833307aa0dcc34286ad16a61c8c0be8420830f146c36f8b8d168e11745cc837b083610740c381f703ce1c8c05586ad04b60dac3488a4b047a0b3c1638aa905e614ec38c4b998dbe2e345cc8b58974b03a45784ba186f6106a28dc51b0f4e23125c2c05d02851e9e2a78a088a371b7c22e87f50f4e23d434e86b9066623b447288df0fe62e345a3854f0dc618ac318862d11de146c5c28b8f0b0612b45ca817d07420e9415c868d0bf52e5635c86e311de18ac3fa8b94973b0a3400a4b9586160c4c11f8acf17492e1635c83ad07ce0fa459286ff015616642c98651015a26f228dc54f0dbe11743fa87a711ea1ae437188ef0c560ccc5c68b47170a2e3c2c184b50a352e1631583e707d202ac03c851a8f4f0ccc5c68b470db20fac1d183a514d62e3c1468aa902fa06040c18583002a12b425387a70572031c01f47a7859e00bc5c2445d96aa11743d38876930b1b6c30e86210e221a2c1d147a78f4e11742a78af310691e9e36f87a716da261422e854f162e282448f880111f2232c42b89a90db62e54186831513ea2e925cac91f11f226a44008b730c76249a5b9c9a905221b6c5b982ca930b11745aa898510ed2ca61278278930b11742a78a09130a232a3b8c771012d26163d383111309288e3558718930b11743d386df171a) (ReplayFast.packedGroup 6 0x288441c88b5098e13241d383a313661a343478685002a14741118935049e042c1b04611832a03fc016803b098e1314233891e8b6f089447f8afb0cf60e843158ab6891704f424585b7105622a42eac0e9133d16de24585b7027a032c03285d50196108438f831d0d4204f40b48aaf0f961c9c1e286108e4f04f4032833b105a03a44fe822513c2020c03c807f0e4d23262f385f685f7097417d47279192232c46c88d71402123c39382c9051e0052500c82d140203fc0c74a019192057c00a80ab140209640298a590256042c469473381d21ae418e8aaf06ba0d7c37f8b2515d2082c08282e304a61ccc3bf84fb0faa00a4398c731001127860ca82cf058e188407f800d005a0a7c17782748bab0cec2ea8a2d07ca0f8c323c079032206540b380ff091a003411e8a4a8bab0eb42dc8169063a1a8455787cb0baa18464cf8b3301d220c22eac6b90d421bfc261831d0ed62c941ae8aaf105a03a457489fd0e662e1a245c13d0196019419d89e1091622bc2ea448b86760194065813d13c21b7c5158437086211fc245800f106603fc0748195031e27f403c815d044a02ac14582c90bf2191a2dbc13d0196019451b8a990c2220b446a80e90abe16dc57d84fb044a19ec21c8ba307411846350831d155e2bac5048909126e184254cc8bb15d622a2525c29f058d291e02c8270946f0cec4f0833b1456003c485883301fe157c0748195031e2e9427a807902ba0894055828b0cf60b2431583a094570cec2eacb2b0ba927864f089f4827b032c032813d0976200c47d8a2b116a0df420d83e107aa25242e788ce945723ec40184bb02d228ac28d88ce945713142648a2b14631764292891e94571b7c1c38425083626761ed8722827b032c03286df027a0df420d83d507ba0f7c5ac80791646064407a816709021234244899d002a191c54c82c7043e28960318a46827b032c09e8bac8f97251c48c851b11b91dae1e6835f034e2c921d0c55f0dc504f606580650ed628b41d083ad070e10945158a31027a035c0c7814f036a0ffc17882c9047e235c18f86bf072104f61d0876b145a0e1c2128a2b14621b7c3e58083146e02ac0de81b50372063c09e8a25133e232a51bc38705e20b2411f8a6700d2249a518c6df0f96020c1628a31015606f40da818f04f604f6034813d09ba1762518c2f504e51f2e0c887cb036a0ffc0b382f10902123424482c71532191a515c6df0e4527be2dc87228f97064416581b505e20ffa3b5c3a1013601e4591819101ea059c244801500c628aa1d0c6df13ea01e45918a4b032203d41d089868b6f157c57843a18e2e2cc411f84a9002a122c32340cb8f9616dc1d080cb0fea239c3b588c515d623b418589828ed717fc064833314d628dc34281ad13da09ac1b945ff819227ba2dbc7cb0ed6231418f85b701962bac47685ff105e1ec607483408ed723842db88e700ca1fd41d0876b0322057439fc313146d1cd62f582228b6f16dc1d080cb0fea239c39a831316c11cd646288e511be1fcc47a85cf8d3a184459f45b787420bac06587f511ce0fa439a43a18b6e20bc0748a49146216dc4178b0510a2173c06587f511ce238419987b10abe23b44c1828b0e7e0e823d8c0cb0b6e20bc582885114622d4c19985cf0fea239c4708ba5044a2adc31587b1058e0a3459788f50db20e940b08179091e0054257803f018a29aa597c6b90dc528c62db882f01d229242e781af0b6e20bc582885101961fd447383eb07ce23d405589830d720304476855f174a08945cf45cf8b6e20bc07480cb0fea239c470806506762c144288a3114920ccc5a985d50b9e020c15f848f02c20e822eacab70f621752582c0e90ada2ce2518c5b7105e03a406587f511ce019419d8a311493267c4624a3187ce0fa405589e180f2292c2e7c195007203fa2dbc5b7118a173c5758a7313c1283e014872d801208b439687d30eed173e2db88c50b9e278642886198ada28222e7c5b7118a2bac47680cb0b9e17fe2ff8a0911ca237c3f986118ad2155c18f834101de037c27886108bff1a6c34e869f11ea23ac478811b0a4216a44f085150d2e1a3c2ff83728c231afc18f86830dca0cfc10886111315173e2db88c514120eb42db88c50d7e032c3fa88e700ca173c5b088f50d3a1afc18f88df0fe60d0407780df09e229dc341833f041a18642f245cf875a231403c831f0682035c0c6814f072116de2db80cb0f960ccc3fa88e711c229cc0f881e50abe29ac05586b70dba1b6c145848f0106173a2dbc5b70f9721443c6c56d162d16de06587f511ce238403286df0f9623b43c68b5316da1ec40c8819502ba05845bb848f0db212a439285b68f1b032c3fa88e711c201941f383e90f1a02aa3e5c0cb0fea239c47080650abe1f2c5b687b1141e06423e5c3e707d202ac03c8b231496035c5d340cb9156032c42883f981da26421cdc23f0bf9032e45588e511be1fcc19d816907f20e24065851b1189032e41787f511ce2384032839b0f961dac06588e111ce1fd43b580e913fa089451882cd0516260c476855f09f610e42fe88ee9463239c47082bd074e283e0b08a0e81971fd447388e1067606540c8815d02c203fc01c803b14620b3414582910156123c06584b89463058447388e1141f1c9c47747cb905e03a43fa88e711c2019419d89fd044a2adc31587b1058e))) (q (q (ReplayFast.packedGroup 6 0x154427a43c987921c025e8c14f0b1e15325e7c6cf0c721bd25e6c27d05652d560078b5497970ed456d4bc9909222045e4887e96e3239c5b84bc989c62eda5b2c00f16c92f1e022804302552f16225864d0c012f0e1de83bf0e752f0631f863917392efe36283b517552e7644c8b9c977b0dac1b781b902412eee0ed81cd10c12ee645a8013001e21525dbc0e30ac213d25dac6c517552ece1268ab897630cb41a54baf8c02181c17b8660975b15442ae8b0e97571a8c51d4ba78e761e842264b6d801e2db25d1c1b5037a15325d0c5930b3226f2584cb090a392e1e0078b86973f139c27a4b9d8026003c3fc4b718026003c4054789919e2dc2143c1590f120a1a5c4c33110e92dc65c48b70973303ec0ca4b95899e26f25c9c617172300243c5828697131bcc37b86cf0da219140074b8780261f325c0c44f0c022df6349851296ef004c4194b718de61bdc36786d10c8a2db600989ca96cb004c3ea4b5580261f825a3c58f0b812cd65748893075a163c389427f84fe265a599c5f90bee12bc2234b2b8d4a0d72594c6a90cae1802582c1b302452bf603c82c6827709d409d8272956f242449b8811132d2ad6180862d137909be1278361020605141378146954f1d5c3e44a9f8cae17b43144a9986660a34117825704461a1c1b7836b022e0f9c0558063062609c2545c3d515130c445d64a83851a2cec0094a7f8dba153253dc5e90d31144628885d894e30cdc2444a5782c21b745554a0586420c8c4ca49f786660fac4f0c6d9074526b61868315122d246e3458a04922f27d4055815d074d244e2a086dd0912243e19b83a892170c741af4907863a0d72302c6050d0e1822481c931051a0a4400787e091ff0a2c14687c5015523f601b808491f31ac44d648e18a46295a457c0a113ed224e35389e0802b204c00a4875903e224a419c7dd106521563f6887490171fd442a47f98fd21fe23f0c80b12051f6640787d88faf206c3eb47d58fc21f523e9c8170fa51f4641187d08f9b1f943e647c790021f1a247c807091d1ef640287bc8f2b01043ca443380a210ca213c7fb084d1ff617c8a708ea7013c3a94455898e1152228c4c708a1114e26384528f8b201c3e2444d897e10ac226448f8ffa123a009c013091d003e007848e802b242c00a4893922e0052419c833002921d6457801490ab238400a47f9912600523ecc90700291f5e48980148fab215400a47d3921e00523e8c91b00291f3643a80148f8f23e400a47c591fe00523dec8fd00291e563fc80148913122400a443388660052213c427002910d621a801488ff11fc00a44318862005221bc43700291cf63ca873c8f0b1e543c2476f8f2a1dba3b3c7950ecd1d2e3ca874a88f71f1c23d40978f8e025a004c7c700111ebe3e387c48f471f1c3d147378f9a1cda3bdc7cd0ef51e063e887808ef31f443bc47638fa21d8a3aec7d10eb91e863e887a08f531f543d447318faa1cc23ccc7d50f311d6e3ea875a8e8f1f543a3474d8fa61d323aac7d30f791b2e3ec86ca8ea31f5c365447b8f5e11ea04bc755012d1d363a680968e771d4404b40098e76002239bc73700111cf639e800894e31c2c30e866094d712245c849ad86ee26b2513c37f144d295e0158a8a8063003c01842998d520a62525c33314d525e635389789473132c53f45478dba151a4fbc0a7147111264fb84488e83010c3a04a25870e28924c7c437131d28de3578a7a94671aa45a14a2b8c7a2ad2510c33314ad28661998a32942b0cc450c49c3864a29c24d9c06913850446022811084a7011c129443b885210ea32ac4c30ca9168626085a08b3b13042ce459f8982167a02ac04300a91136024844c89a712f42694115808a0452089c045022526be2628baa89170fac24549a189962a223c9c4c9153d1dae1988a14888f10c4223406b809601aa26ec4c509b9137e26284de824301340904123809a048a08fc04d023d1d4e17789a08cbf132c32f4265809e09922dac4c90b6913be21a84ee888b10c42224661899619822f9c4370be516ce26485b288ab10cc22a445188661142229c43308a51c161798b348273012c09c451b83022a9a1eec4c90e0904f602689b28197032c09e83dd0a351cce26d80aa8b9f2bdc37345b780d224b2211c71f0845146e3c687df10a621644278a090a36173c2af884d10d221841f0899f0e3e108c074837d10490f7609e83dd0f1a216a1eec0cb0b6e04f41ee879301961e3442689af0f1a04f44348793104a03a44fe82250e662cbc27d862b08722d92399c31d0ed61ae407489fd0f1a216442987df0abe218439983cb10ca215c4318a2110be147c3a94a218216278c094812b00522df2500c6af089e18024f0c4e30216140a4d7c78d17021c7c430855f17111e4e065879306fa0f5420d4793827a1e4c06547cb889e2bf23c9c3dd0f1a213418e838708360eb44fa835d00c62ca23a9ca59171a26ba393c7650c8f1d4c04b461180122a0c3b043dd8cf21a845bf884c827b04f41ee883901d218444cf88ce89171ab436c871887bb122c09e80cb00ca0cec30883dd17410f3e3c983ce87bb0f741ef864716b1184624580cb0b6f0f545d0448b891622d4350831d027a20e4065806501d2200c47d81690976146c46789fd0b6e24e426484c50bba1c7c4a4876b044a23fc19d8733075a184403f8b9d11fe) (ReplayFast.packedGroup 6 0x1846adc24504f5356625484de9aaf157c2ca86b90dc616fc3328c729aab08c412087d093cf0cc44f34d538da62d926a8c34b069a08c46344d4f8a9e1bca6a6c64d0c09352e475830510fd3526474830510f9351e47883051109351647783051105350e22784689a83012c027827898331a9460c874f1a7f16643804d3d899613243874d3b860a209a335c06704f5186e5ca866b0c350b4e0ee8403071e083416989969a7306cc0904d378b4a1b5c3894d35866a09841b74d338ada2dba698c335086534be13980c704ed34b607680e110752c4e35c8b129a57179c12282330866181a5b2c32f074927ce42d8b6486d327cc1b44a9d8d3a0eec38041ab83562a72304c6af089e1822694cafb0cf6318a60fc4e10cf6307c2a64d278da61b746104d2585e20bd41114c2b8dae1aac61549e5847227924c9c4890fb210cc02686ab1325047e2478013086a10cc3ec85a90d5614742898521023d0ce6009800f091e0ce46014d2395ee1b8a2aac5550b2617021b8c387062e0c3c5ac80ab022e0dc2674c56701c22ce22adc55b19d12a563588a949a43158458b4a1186fe284268fc0b7154534761bf81170295346e0a681ad0291346616b85c50b8202fc0d4873a9a2f1e0439d4d1584be1ac41bf836a9a1b07dc6864c5d84be3172689c44b197d342646785791a1134463208d0f847e2322686c1e70155342e0c7818b096a021a5abc1f316ad34262c08b6c95530f84356841f083a2aa44d04d07817202d42e14d058c9e19c2681c2fd04f134061138cde99ff1aec31786e4989f076c2074c13989e08c46094ab5860e18c455a4cfd8f7e167a67dc10b025a06745744cf98b52144c28a868f023e06e43894cf78662272a67ac1db0abe1702679c6810a0933c606d80e70e6133be24989bc99db1a94303824f120d33ae2a98ce98d7a1b9a673c6e70dca127c2a987aa99cb101c2078c95076e07744de4ce38376048a670c345067e03945024cdf8e9e1cec3988a0501b20d02554c1ad03622aa266dc62d19b533761808ab5137a336e35d86e499b3194432789bc99af138c0748afa99ab00b401c827699a708f403f82cf058e188414f4cd18e160be41fd4ccf819e0442554caa906d92b3e56786f4999b146428981bb023d332e3358b950d821bfa664c0f91395331e28a851916361a5c0de811c998b08ec1a54cc386d60eb43394caf995e17d2660c74d0e8a01c265dc6c1197532fe2718500997b0ef4180840c99771b0c4de4cb981ee0d3265bc2fd04e132d62f6869899671b0c37e4b9589a22e52658c44b0a0d32be01e8446995b10ec39e879c8f131e244374cab83ee1632654c6cf0de1329e17c865e994b073c0944ca3848208c44e54ca1848225f264fc237049625f264ec8cf0c7218fc5b64c9b8bce181a64cc2431621325e45486bf118132561dc8c9383921022648c7650225323e17a82f70e21322e1778c8a991b21d45b9c33716e5322e10f829a99130c741dd835e990f08ec5524c8582e205dc0d180730e8e1d3a641c7a10f55320634586950c011cce2ed85e10b561cca63fc0e1068131f633e86fe952b0df45ac836b06da098c54a4c7b865a0de41b74c79864e0ca43984c778cb61c4263acc4f048e08d44e54c738d46165437e4bc58d4614045e286fc98e30e44069838f0722184c0ac876f161d31be1a6835306620924636c24d0f9931ae43280fb0fad31a642680fb10a928a626881d91451128e38f84a298cf035c27b4c658ada2cfa631c55f0dcd310e49b8c4298c30b741594c5f89ce13da62ec8d714b2232a62dc19b034e17020ccc3b30332102262cc0fb0fc106660cc839087870c9408483c298af03ec3de4c558fbe214c4de4c538f5230645f089bc98a304240944c4f86960d4c1988c12989b09241a54c4b878a1bfa624c4e509e5311e32986fe988b208448c89bc9887204448489bc9883075c2074c3f8c9e1bfa3d6c7ad0ae106860d08390987b218407d8014987715a431886e298730dd4196834b049a092411c87cc986f12f426085be986b10b421484f2955f2abc3f54c33978e2fdc4de4c3190f21f8c43989bc985f24ec4868815137930b651786f2985713b434c4a618d5e2982614c1d70e75128e2d485dc855b0abc15684a300e1309e33d86c70d922ff45874c2580fe00fa1e1c3c306bd308e326862898432514009800f10e9307e2c7870096ab24c45aa4b778da21b3c41c800f16ed307634f870298371a844454c19879a0f2c3a74c17940a1eaa60ac32d06ea0d2a609c0fb13952dde41c86cf0da22dda608c1d508112fbe5f784f5181f2ff45fd4c0d81f620ca605cbe5064a22b2604c5510b81010e02280430259301e19683750699301638e872112cd27264e488f4980710d421b8698980312f426085c297ff133c2ae85be97fb13d424c84f697f71ce43dd85728f6f2fbc3a686470f6e1f0c2ce84e313c613d424c85728eff1cc43bf415589ca05542ac8bef0a712fe65f7859c97ef10b421484f697eb071c1d9840897e7190437a4bf1838e069c0944bef89ca14b427a4bed8b2a04525f5c61102290f2636281a707912fa63b881e297cf130c26086fc97cb10b4217868297c71b141e38be18ca21bfa532ca650bf52f7e326860297bb091c1a94bdb876a1c02151c2a314ed2f661d6841a97af003407f4bd58b8619ac3394bd389ca)) (q (ReplayFast.packedGroup 6 0x37d63d889309b1b1a1c473838706f620e445a8d7f81d226426b3c93511ff24f471a877d8d5e2502115c2430dbe121c23e868b1b1a3134325400980121df411546878d0e24f20bfc23b065e201c053809f06a203ec47f8df502fe0b32343ce350d0e1b7c243847d1ace090c6bf864b0bed35fe71688b51afe233c1d789891c3719b42034d7f9ace090c71a8687161a386c71b862b1afe38e270dc6850d160bf42038d8d075a386a71ccb0d01ae2a044a486ab126a278c4984e37900e029c04f82c91bf623fa71ac4c709962d044a04e338d6225026b3c93d1282226426384cb0bce359c6f68601049e097c35488b512920eec4834e31849e359a717c8b51c5b250412f8d669c57009447d8803097610244858907019e066c4cbc20b132d38a61278e0a9b5718c46d54e278d522502712c6310dd1388e07d8e2180fe064a2b7c6310ade1ba270fc6330dc936466c883a49613131c26484cb1611387626484cb075a0f146c489489c370af41d149df86d6277c1b4437d86fa07cc20d4e198b2a1c0a70bc807014e027c2bf81f51c1e23fa6e7cdcf0689385667887b69c2703dc7044e118992132c36686ad0e31383e03f80f50329383607c83529bdb37b4705cd671281382619683790699381e2bf86f69c0b0ebc6084e03865e02a4053848707460e9414d851b043a0d42700c249161937fe5be860a9bfb07743ab4dbd847a36f26fdc23d00660b3a6fcc23b162137561928dd499f31aac67c4df780721f126f6c6a11bd937d619780a9014e0ea41d386d907fa37ce1bb8c869be3033c1b04def860626f26f6c94104be22d2595c31d07762caa6f5c377069534f63568d3c9bd31be41fe4de781f61f126f2c6a91a792c263578b089bc316042bc80129bbb1c840fd857f0bb9362638e87149b0b0e044f34cab995627d46c24b319af636240554a438abe1ba2487c1a502511cfe4a780e910810b164878011051a0b145218b310bfe08bc39f82cd02ba3782521c28d058a37741d3490f802200345218013058a0a346ee890e86c703dc1a9435b86c619e41ad4de380ca23a26f0c4b3032125ee271897a966f2cdc38042ed85da1982541cc3501be1cc2308c0ef01be18446674237845e00440068a43051a0b1411b82cd1bb625aa162c011001a290c04182c51505377e12c8b2c9bbb057439fc0110e7e2cc211bc237059a376631d8dd89a4b0c7457442c5851a00440068a43066e020c03c801313ea294c2f8890f0db606d452583fd1a4a0be416286289bb7191431e80129bb3190c0094dd78de212cc3794dd5878a2caa6e9c00b00221f1a5a2c48316893746197834c9b9f03ac5024dcd8c821b4437a4a4382c21b745388a429743036c5cf46658cca19442e285bf03b22e826e2c6d3179e1bd431f8bb89aa337146a849e187b627826e5c3d7074d37262bf8c2c9b8f138427a4dc582d237141208dba9b8b0d4c1a5833118d10a9e18f8393067e0a9c3724dc3852e243a6e0c161032136fe2af84fa9b7b01fc1674dbb866221526dcc70105ca1bf2487c6db121d36de14582c69b6b1b746d9c16107492cee3108b3a9b6307dc6d7c075032936b64b683bb117936ae2b186e89b5335ec1b5822305e20fea3b8c77103c12cb619b85ef045e2cb2644c6a519112f7e1278bde94ff058453f4ccb897a332a629c6a518a52fbe5fb8bee9b3b038c6ce4a9980222a62543c6b3150d369e36c86d50dae2db26bec04f00a218126b3c4c70996181268cc55f167d33761838cdc98a72f9c62942c1897a0b023dbc4c10f6d2fbe2608bee983f300468c46778cee307a66cc6a31af92e562618cd892ef12f45ca47338d4e25da2efc5df0e6505563648154974313045d045118a3e1442669c2451acd04761bd811c98ab00346694c45928e3112550c85918a92a661bf8a9895070cdc54149ed9ade27b2018caa100612a1e2918a869adb0c7c63f42998e3a0a62523c313148d30363568d6c95b31acc56c4ac58bce2b12457c09b115d301607b8c0c939330144e44a9f8daa2a7a594c5ed16512e1e43d8b8696db233c5b64d278db6349a67bc32f19ed23f625888fc88ab014422a445380a2114a6d2c6850d1625fc1d14da3832a368603f87d09b3f101c20783b103ba1cea25cc949001e12e26cec56d09e9366e07c8d9984820d3a6cbc63d0de136560858ca49b270ebc204461b8eae1f242cf44b99292004c3e842c18cde186a03bc55f15e500be03b803d005e0ae416083a5019a12e40be81649b230f5c1d4821d0535363e05e80bb0ce1363634385f69acf11046b38d590bf9357e12f86b1193519ae18b866a948f08f452349df8d6634e208ec6b104be113c4ef8607062e0c3c08e49df84be277c34a868704be357a6c5c6390de1047634a811c88a30144228411d96b20474055406b9a5e01ac13b4d898666096c1f3836a9b0f0c5c02c827a9b0b107420f830f1a19360e006802d19aa00ec13d85f905d2179c1324d818bde09643014d7f887217e26bec595175619ec2804d7b86de06e41b54d79837a14726bbc6b90df935d643180fb0fa535ce03a818a9ae308c412084349adf0134027836e9adb096c1f8836a9ad709cc0178278957f0cd455f4d698626268a6b3c0610882119a6b2c25f06dd358e11389949ac318cc5404d5f9a820dac13c806716b1334612f860306d60dbc0dc8cd09abb) (ReplayFast.packedGroup 6 0x27c5c7800f091e300a2a2cd2b04e513fe0748ad480d7179c695803100d5132e2f38bcf175d13262a28698898f153c37a44878aee11f62768a7e880b110421843fd8e521bda1c6c05113f109b643e8bf3129d08ae2e084950b8505fe1da840881530ccc1b7409f9bda027a053c32d15c1027e05480a704da239c04f889902fe101445a83fd119e0fd41d7832506ba093c242887b0476121c17e822b10b62b6c41c838504e508ae1158945119e0c941d780a918aa1f143b5838510722ba423e8935129228bc1c64487813e226413688e702fe101445a83fd11f6233a242c30511f511f61d7832506ba093c1af8103098e132c36289410e022c2449a8ae909fe20e434183850bc63314345860a87fb1014115894508fa349c37a86f3100e12141c2883904562514197847d1a4e239c45a848710f61924182824306a2035c1fe89490e3624e40ed840d02520eb4085838d12690ff6115847d1a4e02a405384870df20ff46c683a2890b0cbc243847d190e1212202c22b128a121c23e8377065a331420288cf1a4e1bd4242c34b04861922202c8e706ee08ac4a2832d198a21ec182838b0bae10144a486cd1a7a1c6c49c81d503b6216c709883882ff08ac4a2809f113209b4473848508fa05fc46784c910f60c1440188fb116a0ddc19685d7129234f438d858513ce379c1a645d78152029c37c83fb12821ac42eb48fb875e101a401c8e71006101a264c26d013e22640bf88cf11ce131c26584c90d2a0c6c345832d116a0ebc1ae824f1681132604f8899047609b40bf88cf1262153c4738cc506a20ddc06b88b516de0ebc192893506be28c41ae417f9262153c115894511ce02a405384c908fa132c693832f11f621ec643823b02fe0ddc58686ed01ae146c5b783a5126a27041fe48fb860a23ea0bfc22b128a11f469386f1065e121405480a7190e08ec0bf8377161a161428d871b147923ee115847d1a4e0a8470183ad080d13161c28cb8880b08ac4a284050816131445a48038456251436686d312920ed4467438d8992132c511420f8d660ccc566409f9ace08ac23e8931071a233c693826d11ce2514271809f041e13cc2a789751005083e13688e7080e0c1443d84390456251449e823f0c8217f204fc93109c6027c5fe820f09ed200e403887a841f23ec4018341068a083c1918bb5805232b25abc7970875201e5f9893c813f0e3446783ad045611f469380ed10b6037c07484c90996027c4a48e270e311a1e0ee84bb860e103a04fc83901ae0eb4115847d1a4e09b447389450152027c24383bb116a0ccc1d18687081e070425d89391c2e15fc14d8195001a021a25dc3bf0776200c25d859503ba30745e18763199d1a1e1d6822b08fa349c1dd88b506660e8c1df8839128a200c25d8305060e21ec5e18e170ec624e40888e18871b09b4473822b128a2a1418f899f004a035c07680df0d0e22d41c684c5875a0ed47088948871b216c1158945098a1324203840903820e3449c857f0bba063c38d814f12921b141c8438d86020c1c47d8803097607243a782d30ed21cc43648159041a0e32343c26d11ce267c54283af080e0c1c1808e2a84db08ac4a2826d12921b3438e8de5128109b613680a9014e1be43438e2d07fd1a1e13686f90d0e24d44038899075a0f5445a890b120e28c6081824f1461201e05480a70702361440383ff154a09043e248079b0a301c6fb8c148d0f38bc1158945099213143438ddd10b61c8437c826d098e02a4053847d09960d541ff8d27128224f464086f315c224c42a788990efb138c07684f48d0f09b41d68939176a2eac2ca88cf0cf625041ea8503116a042c41c8687113238c4483426d84da1a2c5ab880710721df449a8d57113238cc45a86b502160c7471883608efb1df4136480784da38cc4034b578456251426484cb1b11201e45a826d16ae233c714880696af1a14345848707460e945ab8d8d9916382a5abc485014e2a240f981649683182c4a047a58e7a1e92518cb09128109b61368e0a923f07cc5444687870e247a136c687116a093c1368807119d247e6c287c511ff0904706426d8d0e23fc136875291ff08ac23e8d27098e02a426583a30d2a0cdc3008264900f08ac4a283251c3a0d72343c37b1282175e26384cb04be0dac34a860a88c70364072873c8457250411589490d5209b649e84c709962d02115c68711ce1b7c26284c90df22d5c391826d040208ac44c893100ca28c2136c93d0df21b7c5ab87230d0e239c49884630bae201c2b6885b1bea24c45ab86f90dbe1c8c23185d711fe24d4271891f10721a1c47384c7098a3634074899f158e233c21c846700a604ac081810b116a0f541b4826d0835118e49e891f098e13142318439126223fc49a84e310721a1c4738ac713c6226406b8c98900f24f435c868711ce201c371862b0c6621ec18880cb11320e0464c89e71bf61f126fac899070237d271ac31101952d5e5ab8899045724f434388e7070208ac71a4df593ca379c64c4d5795c224f25abc9310d0e239c26284c900ca2d5c49a8d57127217746fa81fb1072216c0748d329beb131426482010bb92d5e4988d8d0d0e239c5ab831b063e0c7446788b507aa1acc1b5825f12812d5e498868700ca2dfc42d8b571bea20e25abc9310d721a1c47384c5099207cc2ee8939074218cc43d831116ad)))) (q (q (q (ReplayFast.packedGroup 6 0x10d46bc80aa98f716ec204421b86f20cb41a6834b026631ec10d8e309cab02f40ef4e5390ba2c4c4a94e51885610b448285950a01393e0f2818a84c315e41304e4d8b0212e2725c0450092141a724c89d10be34844a54e478d0a29126ccc303081d32861b9821f07450be62bc818e82d7178c0da818a826f1ac40b5832d06f235bc12f8c7b06d604cc6cc860305f2198409b8231194104de358825f18f604dc5084d998bde366421b4e45886e390e17c86029c77165460e4e1992ba38644a94e2988120754714885c9c6f30443ea4e3186f20cb46b786d31c1203e46014b2d92d608e412688748efb15843be416b82d623b447a837f147623ac59688c50d8a38f2596c16b06fe097c35883331ade26b46978d2b11dd28ee29188e282d7097c3588a3b113e259c49b890910222cb44308e3111aa0c7c36283b502fe267c0b583909c630dfc19980a906d604dc1d68409080e0bf418082711c6608946e74b2d9476259c44f8811126e04940b48b2d11aa0c7c36283b502fe2f8c7184b2d90260dfc12f86b106660dac4d683ad12ea22045968a47002928ee71b88a71c86223436283b51c7628ec44e4e4386fe097c35880a9026e38fe71f8a109c8303d43fc4e3f84be1ac469588a09c77148c44a4e379c6e38ea71ec59504be1ac45d586fd075a19341b586950c0538ee358825f1c72114464d89269c730dfc12f86b100d2284413c822505fa0cfc203831b15a538de1bf825f0d62046c708836f075a101c17e8c069c6707140e8873a81bb0c8c06e83409c63066420380bb0ee11e8e3d187829c5f0efc64940d5999e044406a83409c5b165465f4ba7897e2e9a1fec64507f933662158cd9120938ae022804916922032641c595175633645bc85bf0d821b0c2268493190538a668c88669b9f373c19f4e278ff2267c4e54d358d6234d26eec581010206526d4c6390e521bc265ac1c90b812b7636986f0826b04d456e469b8da60ccc35882c51072377416286d3164615e42c084ef18061a6c0074c8181ea21d2638c0f50fb12d7e07a87e08887110c01f4af9832a00fc2c0844495bb07c446741a1834231c254bc37704be0cb42f782311b511a6e3678cb48cf316a408d85210a2e1a3c28a80510e36349c52682f916be24d2252c4a5190219e4421869b0a4624a234dc4a50d36320433c88430d4222fc57c811b06fe28d446c892900d20524543c0d7133d129635084a504be2a5c34d8e2702360dfc5434a978d3e097c33c883d15ba1a6c54b83eb11a638ac2288c9b12b12a5e33c869f1c5220f2252c69b15ba2e2c33c882b1162148c22780690f962ca423584a5177216b454b4a8786de1a5c543892716c31a5412f803116c1016e291805a9c5701a45088225150938a634f825f06fe1a6c1b58abf0d2a1f64018895885a703441694e278cf2097c34f883d1082296441a4e1d807617e270bc58100f60652709c00f002620ca130c581001d016e08d844f150e29642c58b2909da013c13182610b6210d4055805b001d355e07a805703e2051256ec69f0d3a19e434d8add108e208c4af811b1c260dfc12f8e110bfe355a709c69d0d3e257c33c88471c26148c4964e138d3a19e4423869f12be2b7408d869b06fe097c0c3836f066a1f42708c37f04be0da21b8c25f06e1382e03c85e293d31b544f44e0384be0dc413c4dfb895a160a6fbc1fd03d602aa612c0f51849285e11f8a16880b148c227806914b211a412c84049beb10f42fc4ded876e0c042034de783e202aa6f2c00f00261f4a54fc291153d29ae5358a7e823f003c08f4b5f90f62d7a6f0c6410bf535a636c8d689bbb03d46014ddb9ade24d44734a1d84ae28726ecc24500ea00fa6c6c09d04090b4e0e482d29b1301741bf825f06d20dbc6038cd50bfe050a6b5c05d030e05242ff803904e13536127844b1a9935a659188389acf19142c083fc9aaf15144b64d438c1a26f269ecd691071349e366871b0e1d2df628f844f16fa181a686c6570bda182a680c71d0d9a1bca511cbb7109919e6511867912a1288e51186a10cf222da511c67904be1a7c4a5894f14b2288a663c5790b022ee2655c6390bf5320634f895a980f1a5412f86071ad634c25b1c3eb06660dca5b0c25f1a62326a5acc25b01552aa62bd8aa89683003c00987d89663003c00980149637004c3eb4b0980262b3600787d6955318fc5064a998bd61a6251ac33314692a5600987c694a718ac3724a4b809a014428c49fb955227ea51ec04d009e0da2518c94d0afe2172516c9670afe21a2513c57916a9288e33c8920943f0c1462746798cf21ec24fac95310fa1b344ed49ed8452340204fc09f1bc1270604f8caa935b027c59842c5813e0b1208ec09f023926a604f8b62934b027c6ed498f813e376211bc09f046d06ae04f81aa86e3027c1b8411f813e047a19cc09f0671260e04f8cc69293027c6864945813e2a52007c09f001d1e3e04f878e9283027c54c493d813e26b248bc09f122d004e04f80129273027c5ac45ff813e17fa49ac09f16c124c604f8a5291f3027c51648e7813e289a467c09f13d922d604f8b1a9133027c4c7487b813e269242dc09f143d20e604f8a4a900f027c4fa4803813e23e2055c09f01551f1604f898280c3018421f8d428bc7062c0ca854102cd135e04182c7135200e40ca405b80b610fc26b846c8baf) (ReplayFast.packedGroup 6 0xcbc4f38d9b10a935466a8884c9d0b08c412088549b5322ac45988ad0fd63484426817f11521b4c7408dad148a36a46634e8384662152740ce2f080e102417f83030e761d3c740855d0b7632ec3804e8195de03bc5418e7f940a089c19f4e7d8ec6044a489c18b031e020c15f89130b0539ee06b8990966f2cdc4854e79922a1ae45f24165874605941d44e77970e2f3c44149798b2a0eec54e867d0d821b0c1ae89790ce6170c17189769ceb091c4be4c7b8d720eec59f8c7b153939ce22085fc9ce32e5465d86fe9cdf19cc38086c317292e7e27184e7022506d606f8b9e82cb06d40b24bdd81f22f726a6c9071c5a35343394e6d8da62fcc2bc858100fe092c515800e9c7f153c2af8e3e9ccb34644794e5d8776390c33984c31cb939860ee8303081939761dd870114ea19cc35b867b0d821b0c1ae8a4505c6153c2df85c109e6124c6fe8b0e967b0c6c34b8b3d06bd37fe227858b020637fa72ac24706a137fe357835b06be093c33e8a750dfe163c3268dfe9c4303d4710413380be04ca6fec1c91bf939165a786fe9c870114023835a9c7f23cc71ec6d3148937ee2e08e550b7d1e963d2844c9b1b1cdc3af80f085f3058417c49b7865e26da69ac64115b9330e05d8e5c990719341278604984b13f466c8e2d175612fc22686c10d86320c3cf855d0f512f6e19886970d1636ec67b84330d8a14742c78a9c95f301fc57c4ad380fe06540c5803f0a8237ea54bc8b71307346446048e787760ed4454469b89ca1682169c75b0ec102a605485b701520b4c1c6896c85a702a44b841338882092c61240a981520cb41bf81330096017403182d30d62097c4738d7b135a02ac54b8e4485a702a44b4832d06fe090c1a54133815204cc4018a1104620904219413382660dfc054832d12520b4c35984551b3611a4224837f13662874220804f08610b4e494813301520b4c22a837f1b190b4e1bf811b1cc2260c0a3c9ff1cc902a6054814705a60e344b042d384be1ac4409837f00ba018c1698117002a02ac34d8abe85a734d400a414792c602a6054837f02660b4c35883fb1cda0dfc0a38bdb02062b4a5edc25f06fe384469a8d6b0fc22efe68c8874940f01a449442d38152281a0a3c3e9129502a605488f111c601a41c688ee815302a40a382d295a71654281867b1c790e3612f86b11a5628420a3c13306fe1ac41fd8e6d071a16540a38ad306662f6c4464ad384be1ac41bf8d7b06d638fc02e80630ff202ac34dc5ef1c850e3612f86b106fe217c44e81d5120a2034499817f11a610241998ad2828f1654099837f0d62097c71e867d0cf60d0428180d702060e340a340a982660b4c1bf86b107f639b41bf80a9113a1654450825f0d622d844da864d198502a612f86b106fe1a6c2ca8e3d177e19ec28181031c2227fc0548d6b13951a6e12f86b106fe399c199836b0d360eb44ba887e9cdb097c358837f0236260c70889ff1ad610ca735c04b02910b4e16986b308aa0dfc09989291cd301a46c6c96908d2287422087d6871b02a46c6836885a70dfc1fd813305a624a41c6845512d201a41bf8a1d08d211044fc438d86fe04cc730838d0a2f218c4508d21129d0e361bf80690236052c1fd8517071a363228bc37f00d2046c0a5836d06d21a5c72d825b0a2e1e4c6ae438d86fe01a408d814b041e17fc6ae810085a70dfc1fd8133125225a41bf8069143a27e41c680f508aa0b4a1fdc04d009e02840518a3d01520fea733c933101a24140bf88d2871b39844c180f50719260e08d89829ccb03e42194e638a9213ba503ca0712a105fe4cf817f1509393e0ae8e4e9cc31acc08d89831cbe0524229805f1a61397e359811b0292051c06288ce9cbb02fc2e14c098b26302272dc6971a622b6209bc8d7102a243449d817f133d04ce09b813312e113ae27580cf0a09396618980aa9b1b06bc6c683fa9caf096c1384e098462090400a4133826604dc4b142d388823764669421b81ea005209acde705a504ce09b88f1026a04dc10d8103023604cc7044e318462090412187d29c130dfc4ad8e3b06a635c611882410fc132e611882410fb1086e09a81370436256c2ca837f19720dfc70489e701f21f544dc87e099730cb465c421b865a0dfc09b86b30a4627fc6b7836d08a6086c2c7851d1ae210d407c834e84370eb438086b90d8a25bc10d88d8826b04dc09a88f09c4f017407a8de702860b4e0f280aa826b04d409b895082ff009418f83b50d8a0e440bf82d3080d379e03181f1028504d609a8137140f34644b743e99a3225721b3cd1911490bd60f28de6826b04d408182f50a4604dc71d895a826b04dc1f4813505ea01a409b8e27075a0ed446c837f06d2281c5ac81f106ce050a713c1350d0a0bd42918137122224fc4ad8c831af3153c52243678d0a1a2c1b383a50302391a09ac2f5026e04d41f48333066a01a41bf8d790286035c07a8e269af301a41bf81f103ca35e45acca3d16b20da26bcc33306ca0fec13cc2eb04f104d6034837f06de095c1f48135028603d43eb42f5826e0bd41f4c8a31a42219217ac5270236114c1bf82f501ae03d41f483350666389a1f4c6b31ade0db41b78257086a1224713851d07d216d217ac52702361acc22982f50d2e0ccc28e858f11b22f6e3628bda85eb046c359837f1ade0db41b7813504ae0bd40a1805d00c6)) (q (ReplayFast.packedGroup 6 0x21a41a08c9515ea03bc06f822513060edc1d788dd146e222411b89790fa128de11387310e9e265e0ee8d989307101c204890701760b544cb497980fe28ac09b8d670971125e3cf844c87932f7c37f4135826a23b40548497113e22ec1dd851711aa0f244b083251366093c1ae48ff9c120d4a1e4c8bb0a2e235436283bb0792375437f84fd049e1934228860512c5145e1c28516892f02a409a88bb063a253447683bb102224dc092890b092e2caa3adc5e919551c0e681840c8a2f0cbc4f38d9b00290f264ab88bb0776204449b81250d8a0c946ea89c30dfe040c1e482e30eb6218420483911c66054c73e4497880e10241a082d50176066c0768770888b0e1447f43e981ae0d02154c2e3197505ce11988ee81d7171460f80bf1b9e191c3a6876d0e8a056c0b8817301d6125c1548072826b02a409a83e9116e23a463d895287d304d40548e6513062a5c3818a9707d213f454b83bb024a390c572851706ce0e1411d835301ae2cdc57d8bf70abe1a042224517877638a468c8a371912207c4bc810300ba03d403f823d1aae145c5694ae595ca0d9c57c8d19166f219c07b8b2d06a529be06b8352930739944c18b3707d329bc1f44b378a4634644954af9870a0d9a51bcd19146d2b961dd8d19122a20744a18e81110d28de48a881d128605fc46d4979858a2efa381c3bb182104de0b085791c4104d609b8c191b5204d409b88e90e060eec497890110121b7c44d890b12f205fc08181d511a221744ba8a3710f91c0e60c83bb125e240440486df024a226c18e817f11a23224608810310ba28dc43e8703019e0d0251bc2370fc22d7c005805d047a01fc6ab81450a2f07040f2840d01560bf46db4137826e145c5ed47c78bce280228bc1371b5204d46908517078a2314369885111de0c7452285790b020cfc5b882250bd218e42fb45179a9a242c081890711d6093c4788a3711c504de6d4813701520cec1dd81250a2e0d7c39381030ac229bc1c289e70f8e1f5442f824115f11f1e3ad8bac8e4f0eec7218a6f186a111228bc31b098a1f1a045ca6f063a0d04077808a826f36a409a813714de145c44e4445877630943bd835d088a07542aa840d0e4e1712222c35d088a0d7a28bc5170776224472e858f1bfe228a3bdc59919690b6620685c505b2332a393c2d519951c0e2038c9506060bfc393811284a3037c1a041379b520eec09a86df024a390c6448dd30206094466c8e8114de399c43f8e49046e1dec09b8c710fb2022c02e823d00fe153c0a28a2b032607040b0840d001e0bf4572425189fa36a41dd8135024a1c0c3bd81370116153c7238a450d1e1adc59b408b8776374c5958c891c8630d40da8c5b0226022c3b282510c8e30960ee840d173702fc2e2413781de04dc4fe47039b522e6c381854f0776374c721831d10ee291474086b717c91c0e1dd8dd31c8630d47408876826b04d4381889b18330e144f387e11ae23832381c1350e062f6e4e8888f11ff279c47f880a8e0736a409a8703077629bc44e8bad1822217a5d6c38501ee32e41a94a6f87763092381cda9026a148c28bc3bb01521c0c28b8a6f02060e144f38af9048238da57cc34b06a603e45ed4a6f87760d7c3e3c3850636366c34089e7069a035c27a85610fa91c0e3818103112a1d6e07b8385098a0d4c1208bda8e070eec1af831b098a225228bcc11109511166e9844509ea19ec5cf86ff0eca0b8c32344459ba6033c08987610eca1d6c32380f105c6009c72241359b521b7c745851711d22024480892f077605fc4688c8916563044081824f10ba08dc5af87e100ba08f403f8e6d007e28ac09a8523088a10fc4bc8b5503820be209ac23d00ba01fc01f800b026a2be228bce8b1b521b7c092851711ca1fcc51d852711d601a42ca877d0e0621446a6810f078a0f2c6fd88c50a9e08dc405823d01ea01fc710803f1456058421f8b708123037c62f408b8e7a1cdc3988765022602440458c5b18321b045d645178a2e149c6d483bb1d162cac1278c25088b0cec36f8e491cce111411b8c70888b01a419d86df1c92399c11b87d9047a01fc01f8a2b087e09dc5a0814105f104d60a08135088a0c2c57245178a4613f46d483bb1d161b7c0928d211c8632245958103049e1dec6e988f710ae05fc4658a6f046e03d43e3413786761b7c00b8517026e08dc3e94dd3898613043394a6f8dbe215c46582371ba61f1c02e823d15f2050453781348ef72cac64482a1063a190411f8e8d04160d0464a80ef01be044c116877b0ec93a365958c890776390c18e834301de037c567854f186e30d462d8e5d0226164c3b087651506094432381dd081a332c2e24e8b9b520c740928e8b11d22024480887d07760d046448c1115ea033c113822915353a2e6d481251d163a3451d88eb0b2a1c0c087877d0fe623946a683c50796231471f8dfa9a9b16546a688f09d1b3a342938b9b80d22e6a746c3bb0a461ffc48e88f71d012e6e1dd8b2b080e2bd412782fd17353a2e6d4887107763a2c612887e9d17148c43b4e83848a3a0a6d4c0a9115622dc6d4888b070a3a14746886d1d163312746ce8711ce0e146a881d508170c142054da9815222ac3f688b3115a1fac36f8d211b522134436817f115208dc42a823d01ea01fc5158cc7032a2c8c0f28e8901553a2e7068dba9d130c2c6db4e87870a) (ReplayFast.packedGroup 6 0x260c433411586ce1ebc2aa84010df20d9c68c87af077628640ed8043156e1b4c1bb88b302292ade1bb88c094331004054837710551ebe1128aa51762239a3bdc037088d15561bb88e686cf1be42008366899f0d2c1a68039046a21d21b3c0a901160ad41b384cf075a0eec1da877b0542155468c881f1182236c19683770f5e3864081836d14322bfc6d2803906991ebe1bb832d0d660db455f810315aa21d406b824106a51dee1da83bb0f5e076c021877b0abe1ae45f3801a8ef70ed41dd88870ef6230446d823b0ac20ddc4338353058a260e07d88748f5f2114413882b105a319411d8377104a0d4c1628c04899f15540ed8043099e1ae42af82d98e02164c61a82d8899f076c02189151286133c2ae85510b311dee0ed804317b50b663bd82d88f071ebc3c147c78b022e3a15ac2b50f8e260c55b81cd179623541978409077622ec1bb8e09069529e65e588d50da607340718129025e204449b8a450a9e13d457b8b6f0d0213945ef88bb0776042454e835d14f21bfc2ce82e3154d2ade15a87c71022242449b89830dbe2cf460788bb0776102c0eb81c7156e194e06e86ff0e020aa63db82e30ca60d743408bee81bb19f433d80dd06ba2ff41548672956f039c06d812706be0d6c33e83270dfe0b8c55b440b91760eec2054c0f865a0ddc4f38c3d069930266078af6967b0ad43e380a91022260c36f8881181222ec1dd8bed11aa1b1419283c31386375437f870115d2040c12782e312ae08ec22f81d7024e1eda22fc58f1022103417e845f06a2035c0978a790f6d117e3458697167a1474294845f04e92fb61978bec98130ad44c18bdf11012fb643088130da60b14522817f187a15e41a88e7516610e5613e839497430c1c20642b597421f1c0ed8983008630245f6855d0ac2153c1de83bf076a0eb40ed8c01189e0c0c3a6874518be04bc60c82b51827239c427832d1825317e1d680d701ce01c415a88e7183f0cb41bb834c856b1b4c19783a30dea09f431582b498270ddc609834c983300646604c1795aa039c3a0812c98132e841da8bed0a9e1ca43c4c6f30da61e225f6c7c703b6010c5ed8ba097bf0cb41bb8cc497b7076c600801a899f076c6048dd3186a171426785989743266c3e34b77810e27b24c1c08b113e1f1c0ed8c09112e22443f389830b320ed444686d3022b35e400dc3bf0776076c65e85c10b8a2e842ca84d117861d8c08a812d0252006c3a04599881a0c1c2cc447d8af211f2481c9e718091f1e04580a9107e20a43ed88310e522f6c3e3854f0aba154437986f70d6e2ddc48186451cc2209a5edc3ad07760ed4415882d06661b4c6a986f10de6375c2a08b3b1c251f1e5ed84f50cf6138c37f883d0c9a210c42087c710692f6e06b88411052090c5244bd59a76101a524c82906a60d441bb831b0e4e20aa045c08b015223a441780e9149223b471f80a9105e2efe0748aee975b179c5b08cd0971f18fc37a4b838da61bca481c6ff12061c025baccff1bdd2d7e683812c966f31944304b2b96720d042ab8c1695f713942738158932f1bcc6eb8996952f0b144098b31145601fc4be4a218c7a0a4416449ed8af237024cbcb8f0b09260e2ae84cf0b89166665e840d1ce216645ea49038b322e521fec5810af2384a155c5e90bed05fe2c086450de903ae36f82371cda20ca045c0a9011603ac41d894d10122404497895303b631ec2078e5302fe2a5c17e88d1066638bc4cd8a8107fa18ac155822510fa0b2455e89a30516240c4e686dd14d103ae04580a901d620fc49b8909102225944bcc0e90eef0d04579868106420c8c2ab8569068a2b1c0148a0516421eac3bb8cff045903ae2aa807701d2245440e80eb0aba2bba2aacd19108913fe358825f13690b6616c86fe811702a4045883f129a03a42ea88d515f62bba06ec67b0d822fba045c0a909fe10a4045854f01ba24bc0bf8e3d11a102de05b801d19bd0ff61dd81db067e0d146708321064603945e18731016e330c3b08bed025903762ae80dd01d7076c5838b2b0f6103762a780a9106e05fc71e882c811702a4717842909fe30dc0bf808b07fa20ec42e81db133603742078555077a03aa1fecd2117062bba045c0a9085213fc61b817f1c5e022c41d88d103b6266c369840f0b8a0eb41dd83bd05fa307c05f84cd116e0ccc1d28161144221f44f68ce0811702a421484ff186e05fc57781b501ae03a4077882d166e265c41383fd011620aa1fec9790dbe08dc4c183fd03820eb42044997844e26544cb4b3781522bbc07484ff085230dc077817f105a0cfc5028997104e25e459b873e932f3a044cb8bc2966f08fc3208ace96571a041908323158e007c6564afb8a9e38f21fec3330da62d4c1d2816107fa384a510c3330da629a451089cd0dbe08dc5a983a316aa1f84322802f13452be63b087990875260e0ca807f106525e636f82370b0215e470988330c7a0a445ba4429885a10a44808ac7106113fe022880909fe1f6a128cc9519fe37bc6724135804a242c0678982815304d405488c312ce25e44aa8af911ea25cc2af89471232208418e825115de2bd46318b51192a1ba407786bb0d7a126c4c187a919ca0edc2018b9b0e9d25e609a897915f3229c572c38513ce355470687d0892f125c5a44979826a255409a88f512ce02a4461831d0dbe251c48c88211a42))) (q (q (ReplayFast.packedGroup 6 0x1fac45688b30df22f0c24e8dcf1b5a281427c82290a9e2fcc43640d5876a0eb415a80ed01aa1c041bf834106360fea595cc5d11b11c0615a80d5076a0eb4199820f198a18241d680d506fe037407683410cfa2f9c5e18d1512b612744f140d58c121f6c41b80ed077e0ef41dd8bc30ec6210c5d38841106a097c06a834114b21a04282883c856b0ed41d68147056a20b4446837f065a0fee06e88d8856b0ed41d68333056a0dfc06e83fb1145008e27189e317fa05b4011807287f70ccc1bf83fb1b3614e64f387d2856b0ccc414837705690dbe2bd8c2882eb191c3e1836f17f21bf429c8b950ad605d427d453989ca156429c42b58dbe0ad45524609860e16760e8840e893b373c57f834082eb12740ba436f8cf618220a3c0090b72167440e89151286051c1b780e916562e8456d865198121c045f886509657250c48a881d077a0efc22fc0e906822ab43408c7b005213da1b7c59d028e22941b788c1103a24544a188a508be200c32980e715e710246f68599024e31e41af4803974200242dc81cd01c62b8c65e810b0212191c3e18bf90e0239bc2b58af68ca72e8400485b90ca6071c628460997fa32ea1b7c59d08be1be4196837712de097c358836f020618245a4844b100518264b7800912ba2bcc339864d0c1224aa579c95d12de163c5be892a95c70734071812888bf0eb41da83bb11b6230455b832f15c5051e2ce814708be229256cc4391969117e5798943122a207422f88c114df3224204899115b22bd222fc96f108a38e449541478b3a051c4608845070a2bcc4a1881d080e10246f68305110e08ec1b18867038a38cc3b18781108a25bc22f88db0d8a270c6ea8325173e094c10a868288bf221c11d83851bbe0d4c07c8874828f21141c28af31286245440e80090df210040a3895d09c6101c2048305060e0c04443823b06c6219c0e2845f0dfe32ec5378bfc88bf0cb41c2881f0c9a25bc12f86b108be180a579c845075a0ed41dd88db11820ccc1bf8ae381ba25ba2ceccc115c61ae42ce812501d20d0457986810ad22f9c5568bc7085213dc66d8029165516761dd8ae30df216745408d610c5621b445f8d0f1b5916761da83ad0b3a353641688d911ae0dfc3588b6101b916761df83ad167e155c5408cdb0d7230ec1dd80090b720ccc5f38d15161e1ea43b3879f0f7e198c06a844d0dfa2d242ce4d159062345448844ff908613fc4204c7b864231ea571cae30d721bfc63ac66315012e860eb8ba095c70ed46328d6115c6239c446884f10de0ddc63a4ae39ac231941dd83ad15c6222c45188a1112a0ccc12f86b11abe29641b9844b113a34ee0818b4895c72b8c19783771be603744424d03977201fc53c4cd999b61f8c4398c3119ba3102668c6b106d5332e37f8669080d33163ed8e2b041e1fba604c6c10d863022328c6ff0e0219443db4c098cf63022660ce1b15012b262be8ac8996b153c5bc4ab38d662aca44cc6411132285a656c6430c762e72655ccc510fd16660e3859898f7281466f8bb1097531c631f8b86952b003c54a4c5f8af6191437b4c298aea384a60cc57f1705303e02b80cc95c7213443682c515c6091c42a4bed8732062a5edc19f0ee114de29b86989763071c6144b8f871e2e06109825296cf218c44182c51aea2c3412387d2967b390c3f54b37858a065403f87f889a7134c3384aff80522812571cc6916192b660cd8134956b09241a989e518d52a760078a798afa065252fc05f16cd1c9e3578b808a6f15241d4445f8d1a17bc6cd8c0287f7090c5524147865a1484359811b1cbe051c19685210d66046c72f8ad907f627fc07c84348817155c37342b5905a21146e886d300720e8c10e8832855309043ea42a38a4a24a206ec6b115c5022e29b84e702b5006e11d823104821f32004c01b0df21004045889f015220fc004845f0e4e259415a8a4502d2037460788d511760c9415188fa81bb006c20086f9015220fc004845f0116227c3938965056a089452281691212204449b832f154a0d441bb80d71176102c0e381d701ba2a7415486fe948b2eec204472788be002400d86f9080202a441f8909102224dc59f85690aae101c20482ff038e2dd222fc01b0df21004045889f076a0eec46a88bb06ee117c4b282b5044a2a9222fcc65181d002600d86f90802022c44f80a9107e2424408888104761c9c5228965056a2f7c53c88bb17da23543628325138637541e186ff0e022ba40818105049e082c17189570012117c0128a4983ae1eda522c01b0df21004045889f110202a441f87271212204449b86b9148a23545fa8b3f0dca101c2ab8ab4948b006c37c84010116227c4408c65166e0b1461e8e0112c11c9e1da83bb11aa37cc45d459983ae1d3a1e4c1811b850d9e1e48dd4846f05a411b8c3c822b08e452f401b8df2100404580a9022a20a44cd81150df210040458d19114a0ed444680a910521b4c6bc88970fce006a16cc2c3074d045608a899b1a320d9c11286f90802022c054884505b229241a8854f0d22291216cc4010df202a408a8d19108a0b64412883710621f6c04580d712062f4c1bb882b0e4e153c2ae8e3d105a1b1438085bb0b311c9e27a86810e4d0b6620086f901521f6c1b38225011607542b082d91492035c57b4a1984221a0a4c1c02909f51ebe0c48579013e269414782cc8aab) (ReplayFast.packedGroup 6 0x3a456d8650804705d4011839501aa2234362869d11461bfc5e5864d0ca217cc09389c311161ac412f89b5114117ce1ca802302ea1a7444686c511ce1bfa0bac023072a0efc1de83b502ea2232011c39501d60354011869d001217cc32880d701d2212c2bf8a390da60c1420681c105f20fda2f9c3bf077a05d42f948038d62097c1b9417581aa1a740748bc7024a10a43d8817508bd17ce1ca80eb0d3a0024011884b0afe1b4c1d683bb11160ccc6da83f7893a2282011c0d515b60354071869d17ee07340218cbd077e008c22f834102eb19f45f34023872a0eec4458333112e0efc1d680d5039a010c65e80e301d61b4c2078307060a1d3c3a383a5029e008c0ba43958be6200c51e865101ae307c59e869d01aa17cc0758803147a194406b8c1f07ee039c6e9800917422bcc1ca43f7918e1b146054395860a0bf437c8401183e0fdc51e884d115221b42bf86c50476285437f88bf06a22154326831b1c46315417d814f07292e862038a3d876a304a473c6690819200e2f9869d01aa07340718bcb00862fdc4668a3d17be239c40188a8947b2b0c43745f3865e28f42f9865101ae37441a883770486243459e832f147a17cc32880d706a2090c11d80d501ce1a742008ba11a8a10325d0c0d71ba6049c5d0835f18f219f45f08598974337441bb832f1d0a0d42328c0d5178e2fdc06a869d1742374c00485b901d61b7c32845f3947a17cc075832f0d3a00241d683bb1a9a21342bf8db51ad7371445e4d4d86ee037251ec5f301d60cbc34e80d5039a038c571804317ee040c6a68dd3081a200c1828a3d1acb0ddc3588d649a9b03545718103039a03ac1d683bb1aa6053c68a88b31a9a05d4207458b8a3e162a6a6c3bb01d603545718103075a34544598d53029e0efc07181cd008632f44d88307060a1d3c3a38022947b21b4329cd11117917ce075832f0d3a035400486df024a35342f98dd3147a0ddc45f8e431222194c06b83511acf09046a0c2310fad28f61a689e718d517ce369832f0df20eb41dd8d530be61ad4426813d0afe350437a46b586ee1acc1a5834d13ce28f401c8c028be71b4c19783a31aa634e47318d15109a1ad42bf8db5136e371431382210be53456369832f07460ddc68a834b069a279c51e803912f9353634e80d5039a038c0218bf71a9a0eec6e9880282eb0efc34e80d501c62fdc0e68043197a00242dc830702e9298e1bb8a629a9b03540e68d4d081a0c1445f8bdf1109353606a8ae302060734071812f008632f407586d3065e0eb41df8d530746053c6a68307060a05b40b880190a9e15ac37a807316761d1468a88b30e9935364d880d49a831b4c19783a3167622fc68acbdf06ee322c1b44b0d84762c3263ec6a518fa2ba2687c00f0026300a665c351028f387459940eb8d3a051a06ac69d01d603540a3897519962b3a651c0f7070a006c1a945fd91160e146a8436f99460d4a075c0eb0012051c06a86d306de07d42bf89750bfa1b4c442888310ee18243e3806905f227b407a87cd0466096404380c304e92e3e19784c48f0318ac37a436f828e03541b7897510922194688886281d70dbc41281470f02209c07588408f0303544ba45fd858a2fcc70787d286df17f41b780d5028e101c2048ded060a1e04567cacf10dd1e062fe80d51c86374c7198781064a1b145c78dd48bfb0dbc2fe80d51152332e3628cca979b18ac5e6436f81aa0dbc20380ed01aa19a437f867d0681343642188411a22209a1b7c0d5080e0bf4182836f028e0c1451c8c87865e0e146048c8713ce1f321b7c1470da600244148827047628841b78cc597e62102567c8d91a22235a380c88310ee2214034838c8bfb1c041bf81470bfa03540048401080e0bf41828b1f159e08fc44c827b175a281a5edc409080e02ec5ed470181aa1c040a34a37845228da5bac2ff16e900be240802e950703bc5414bad8d622eb265ac6b119690a9e35f82a698f71ac463d49ad866626b2603c6ad180d32ee1978c4c8ccb193c332402f813600ba65ac37b1c05328619a8ca09913002c6b54c7b801636224d6cd6f135931761628da298a309146c14c298016389a351c6a31c59301e1bf8dda86e31ac41b846798d5a19e25d3c68b180d016602c8dd88f97148c3e54b0b894a2c2a024c049174d29a61998a6898130e146cd4bf18da60e925b0c68b16c12f562bc8dcc921712944854907894a241a5e1c0f71c812aa638d8aa896c71ab45b14a358d5a28d24f4c6a913d12df63548d0c86c70e0c1b14b77865a36ea4a0c9031ba117f606a8147001210043808975080e0dfc36982fd1a822b3c4a08b1f17e6190411f857b0aea17f4510800f08612c7e1bf8969163e249a567c2fd06fe351c58f8876947321ac4508d1111451c0642188410bce285c5ea44ff80c609c206ac147001216e41d683b507760ef41df80d509fe20ac45488b30fd62134369857f03ea1c044368305081e22f445f877111623a0c3e385e70bf202b46e2844116ed1c065b98e0f10a913fe1da83ad1a9a03541d6814700121be419984ff06fe083c06e84551252149473444ff86661b4c412884309fe21042bf825f0d6228e46958ace8c1339dc3e3888289f3218c5f98848893b2f0437a43fb81be0ad6191834081ab0eec1da814701aa20ac4548e871116182407683410d020eec1da88a90da6)) (q (ReplayFast.packedGroup 6 0x29e6678867598f219d434149a7834a140a336c9331b9d031e01180c7153a0eb453c866d134e2ad2336c66d0d220eb453c80c7190529e633686d50dae1a3453c83af177222f4558886d0492190c2fb4aa18c66290a336c0c7004619b454ec8dd07620ecc0118919128e208441c466d875a2a74550866d039a2ad65588ab48cdb103c35f866d0dc92ad619683551a9a0ddc5f38ab512d12a860638a9d075a0cb46414a9d953a2a841d78aeb11752a8654e80c70fde233446388a911aa0edc1dc81db0abe1714627840b0dce2d4405f86bb19dd2a7654e8b8b1c5629e435f83b107660ebc60588b310712a761d686ab0b521c6453c83af117a2ac443685a38d5622fc32b8b5b116210f428f844f0b4529e606387ef119a231c45483b7077220e66d4840b19b612f666e8c411379031e06383ad097a186e49b84c383b6300225ec023128e12fc26084d912661aac36c847308e211bc04a8093011e130c25e85a90e32186c618883916ca21640a781cd01c615b40b84839900a0cbc6da83a507460574179862501561f145b9807918ae2a743de461b860a18cc33844d98d3e32fa157c2c50fa2091e07d8e54818f0cbc1d68023166e07040e681db09b237141d182af065e0eb40118b37038207340ed84d91b8a0e940eb81c70716049430d8aa115460b4406384fd1a72091c53c884c848f0cbc6e283a31b6a091c5b98291107229e61bb8a34907322ec6348d0310a9091e19783a502ba0e8c440886d0f4e1ab45b18ca10156370c6ed87cc818f07040e681db0046371419783a3024a031c5dd8849109a217c1488bca818f0cbc6e283a3074a1b7c6da815d15be2dcc1488ac90f4e20e403c8a79187a00540ca8247172e2b4c06389a294f337141978db5074a05745b983a305222b243d3883900f2310c53c4cd981f6300a53cc7d9168203ec53c4c43865e2f2e2d4848b168b353432f4ac99176047c6348ac895bf0cbc440887f10da1aac2d487191b860ddc4ef4aa1865e0e8c02087e30fbe1fac4088b73052220e46da879500f203ec54e461b89b22cdc0ed81d7038e0eb40118355076e1a84205874b09fa224c715861a8e97102c01181c1039a076c0eb81c7065e1d2c550886315be035c6dd4aa1865e37141d18291074a36d40ae8aa10922047c5984aa1865e37141d2815d1b6a0e8c148840b1542336c6214aa18816047c2be8083032a035c66d8c328e97102c6d48cd889b32cdc0eb81c70046136436c86db0dba208448c84b909222f2c1db874f081633fc3d444d9966e100c0ed81d7038e0e2c1d6802309b213f434f8e2b081633fc6e68dc115460b4416e8dcd19fe102c0eb81cd00462a8448c874a9543373467f840b03b6075c0e680231542214c3a54aa1824a13f419783a51a720e8c15081c10dbe05745508813117602ac3568ca116892a8619783a502ba049427e8d3907460a840e08aa10f4e1ab465080ab0e0a0a6c24587111bb225f2550cdcd19fe102c456874a89b32cdc20181d7039a0cbc1d68023074609f426c89191b5d0936126835089b30cbc1d683a304fa2a8459b840303b6075c0e381cd0382008c26c88531b5d136619783ad07460e94150838b024a057426c88b9101a255c69c87a70d5a2a8c65082d10e0a1f640558ddb89161c446ecc0fb00ea17240ca44d9865e0eb410e84d9117536be2058cff1b9a1d2e587874b0c6600825a2c29b187a00545a28dae89b335344b1421d8d560cbc1d2815d1b6a0e8c15085a90e320bcc3128705001a004410e8221002602ac2be84d90bb2147c565cb33124d2a861508b3703b6075c0e381cd03820cbc1d6802306aa0edc2058cff1b9a310c5508c451b9e36d41d283a302ba2b2a6e7c905101a26f26e6c5691b392b2e35585a90e320bcc3128705023e0044248857d015630cc03d8aca9b8b1b6436d86dd12ce222443484b9058a15f462e8b9981f61f42157c967111221a45b982911b6a12e43e8857d01062e62010c2b3055e00840384dc38c4a322a269c08d05ca134a6e0c0230772224c085859f16921efc21587a89b3b18dc37446758cea08541b04b37881e0c1459b4bcb8db2230c5e5896c934f269c33d8d9c966f2cdc16b840e9b77336c6d48c32966f2cdc4878b37081e010c5fb8dad881636a466e4c8588161b9c3748b51186a1aec24d8738966f32141dc80d7166e0cbc56f8df311793216197840f0086102c06b8c851b5315a47124c8599ba336456f890c97cf21b46a6888488171af42054b3791062f2c4364aff95fe2ab22b5cb3710d515665f386b91285056e2b58bfd011605c2039c74d0e8a191c3b68c8500e615640b680d302b50a06195828114ed095612a822297c31b6c5f04da5844a2e923bdc4b10ef532be65785f68b47168c5dc4da3866e15dc00986db1b370a5c1d14d89971e360e0778d7984520d125c7ce7f13290dbe1c289e71af22e3c07b836e9af3213c1548aa49a8b228c227889c9893155c6244d1d801620ca679c023129d32f627b86810681320e6a688d898fb2214609c2c50fad2fb643682c510a92f8631083a897970ccc1218dea974318dc3178b0e95fb01e45f68afc93e327c40c54b3d82162cf21b3c6a506cd2cf66798ae895e70d4c1a5833118b128f60858c7d19060d6a473c6d30de919463698bf28be707b468e403d807a10c20bac681067d008e06a81750046) (q (ReplayFast.packedGroup 6 0x42c1d6822115c60b02110c023145e1c6c389858f1125085e5e088a080e713f41d68073042e08845dd840f060a2f7c5e44221865a008c3568a2f0e361c44379853f020f375c08386f0842f01cc1d680230d5a1a7c51784e309fa05a40b68b8b1c560cac1a38c1d1692163c21587190442085c56a80d7183d085e260821711a90d1e19683ad02060ddc1b6415b825e278c00f8740820f187418340738d3e13f40ad871b171638ac195834702d201cc34582c1116622ec0ed8a1f189e21b416b874f0476041a160c69f065613f47158b8b018e008c1db810b0c36224c5a4874f0eae10ac3e482c102161a7c27187b70b3e039c2998a78868f138c27e8bbb081e0c145e48347144622ea1a3c3af02162b8c094884f01ae2c32039c69f02b60cac27e8e2b17161c6c0118401024a05a423e88b31176076c50f8c4f10da0bf416b874f1546354411d838b00e6041e1a884bb01ae041c56a407396ee0d1c03944bb915a091c1a8885501ae082409789e3003e1cc223ec15b065613f45c5871b004628bc1d683af076e042c30d88930b1e1c6411088d50583076c60b4221865e354c1d18db51cc6189417989b704420a6c0bf830682b7008c51783ad02b611f434586a905820ebc08584bb0de6375c3788579183a163c38a861d0cbe29f45b644bb804628bc271899711aa2edc42742c1804628bc27188bb03b6353c5db85c1109a163c160871488fb008c51783ad0e261c442c78893004628bc45d82c1137221320adc023145e0eb46e4815b0d161aa445f83af0216224c571858f109e1c541d1862505e6197a0adc023145e0eb438987111a6e163c449815a860f123c687415b9bae056a160c6f30de2187466340978042138c06383ad114a1a7c04b83550d5a0cb45c582c115c6307423e81db060d11f6195858f018e1ab448a8943103a0eb410b87b308fa1c6210bc0c700460ec410b432b83ae12ea10bc74f0eae1edc67887c90656167c36485350d06085c1c9447d92f2236a183c40f156e0c14267888685830cb41aa8103156e0db204bc0c711820ebc46d832f02160ee41db881d012e16e460e8ae3165a0d4406b8a490251025e06388c1075e236c197810b12ca2b5406b8b2d06a101561238c8c804300841d7840100aa025c44e88b90582217c0e6840f17be352a160c023065a05b44ab81db081e0c141bb8caa82db1c6c6e4409780aa00841d7816d012d0a1650f8a3882db0ebc0b6423789ca13d20b6c3ad02da008c5178a4f1176076c561820790da194c45f416d865a008c51786b482b71bc430e8bb8827b219c2be896480ab031c4528021075e031c1d688c1065a2d12010c02100aa025e56f888a80ab00841d680c70f66229444e8a4f113e076c44687e7112e008c1db83b9081e0bf4182830710d62dcc02a80e310961fe403f823d1b7a28ac3228b9d00fb16b423e4021818e1ecc1d6802111b6234c527807d165622a203ec8d503b61fbc4668023080204941db83b90d0e287c627886f05fa08ec02a80d701c60d444278cf700e7315403f809d014a081c2f14055812e1e2c39d8743025e0b04142800100a9008606383ad024a0084039895d1aa634e468a4073865e031c3d983ad0d69008609e832f018e1ecc1d6802112ae22e41db83b9074609f40ed8933101a008c200840f060e352c11d835101ae0b02010c13d065e031c3d983ad0d5601f46a983a300e607340eb81db08062eec49b8811117636d41db85990e8e3824409827d065e0d4466c823703020a5c00988810f021244010407380fa0eb406387b31aa6053c09e85b101c62e5c0718937102222ec1db83b9081e006618283070c8e1db4571812f02da056c00c80728b630eb419783a304fa354c2d88a97109a36d40ae8e8506a2146c6b54a97865e008c1db83b9153a186c2078305060e0b0406b801b06a10b0632387c317a604bc5fb85a10b861d0400f84f70cf619fc16045b1865e21842078db50b170c14704888102fe2a5a03ec13d018e1ecc063896503b60cbc1d683a312ca207c35584010e561c4c388840f0b1e16b42d8862505e60bf41828c210156197c443807d0476170c167892b099a12bc033844f08cd04f619780c70f660eb42c58a4d027a1c6c5a2cd4d12dd25e619783a30c4a0bcc5a2458b865e257438d8dd70de21bcc1d1862112f104f606383ad0f66293438d85a9024a0cbc1d2813d0d561c641d1862505e6197c2c5892a972f15840b84a9d9022076c02149798aea2d023d9c6cd0db2236a063c0230f66031c453802301d224644a388210eed1ece3d989790db22a7403b85d511a92a7606389790d6e1ecc631889e92f31ecc4bc80c70f662a7435683ad113e1b7c200872b172d25e603b8811121224dc4bc4b978e26163c67a47b38f6603a4092834116720c841918569155a2f1c2148bb519792d9627e8e2a966f06a44d3490f833a243a3d9c0c711221f9c44b87b30db222341d883b310711ece06388910fce225c2dc8a9d00462d942058cdb1b521ea43d987bf171620e466e859f076226c42078c1d111a212c0938b6f09a61b8459b4b8b834a06a460e4b65818e2b7c54e4b378fd21b94450862b0c6621ac11f8d3c95bf228c45088951a8a357a564c40b13152ad635488a2953b031c54e888b116622b43f58978953b031c1db83b91afe225c3f38891107112f635e86bb0979) (ReplayFast.packedGroup 6 0x38542cc4043804213f400c80230d3e38ac20484070816071c0eb81db008622b44598dac808713f4715810b167a224c1ad84bf0b3e0b5455340218042031c01080191336010c45c88bb0b5225d445e886d0b4622fc458851f0e4d010e35f8019064a1a846058e4306be0d741e18391071e02fc203840b0dca041416d821308e6010a063c81d1286245446080bf864a1a8400c835f06ba0f0c2048407020a049c16a81d70b321d5c3b48c270722056457d853109e9010e15282868043006401086d90f66369c46387ef119a02fa010c019018e0cbc02180210c56047c4338407060a221c162823b0aaa0d4208fc32f0032047c0b8884c823f1a8400c8409080e102c37486e5038e075c17e85690cfa1aec182835f06ba049c12782d5186630c44028931123a2d9c03389d6818f006446d88c70fde233402ac409080e071c6d640218086006402a8021103e219c498840705fa053a010c019023e29141978019153a186c0c08909102624c420484070382071c17e8021018d060600c899a823f006408f884d10a61f7c42c8409038e37b441c411f865e00640b8870d07de006420484070816071c0eb82fd060a37b46d48cdb0cda30c411d8487157a0b24148811e80ab006402a884d065e05c64ba886d058a091c42a40558032390c2048407038e0154433885310b236b202ac019080e0bf402a881f1262053e18288870476268a02ac019080e0bf420481db038e0704721832f00aa186c4848813004224c4063c881058a091c03c89a3187a261c48940558032101c20481c71c860fbc197805512662414010887f058a091c3ec40558816006420382fd0812075c0e386ab0b521c3c24383051b5237b466d8c3104762af41648625023d010e021801910ce21642048407060a0c043a540438032010c45c899b0d561fb419783a502ba36d41d188bb0b521c64179862501561f145dc807b0afa0654634828d043a21b2021c32f1b6a0e8c00c804300aa2dcc12382910f2a109c3de87d90d560c1c05fc4910812101c20581c719b9010e00c8409080e071c7218305110e21cc43c8dac804337342058b74803300840118019114e053c010802302e2006602181cd0042008c00c8bdf15862222021c0210046031c4b98a2f00860f4c039c32d06ee35541a540438086008401188691716031c4b98a2f1232251c41081810dea076c2a785810af2103c5bc85c10b8a12e416b8591017e124c6a140438042008c03988a70086053e31580e90046008448c894710420d045778d7f197a2bfc135834709321ed45d8840309a501ce01180c7004225cc4af8a2f075a11f4039801981c607340108023018e25cc4a38821075a230c1d783b70772103c46e8d53029e006223ec0210046031c4b9804312be28bc1d6807307a721a41d688c3075e23741978db5167612e43e3896c80870084011804302e3229c0748023018e00844b98a2f098e2bba021c043080200840b882d18b721ca20b8c171065a0084011895f018e25cc51783ad03020b445714181945a1bd20b8c0210046031c4b983ad11860ebc46e8d53065e239c0a7854f02e221a40c08d5506a105c60e680e302e109ae0118021128e208423e40438042008c13588a700860d544a3882107a611f60ed834687a70084011826b114e010c1aa894710420f4c0e6834687a7008c010896701d2031c4b988691832267c46e42d18206298a135c0210046031c4b983ad145e010c039895e8087008c01088c3075a031c4b98a2f075e23741358043058335fc4534043865e354c4cb81611bae010c378426b8042008c46183af11ba031c4b98c1910d20eb4517826b114e0c74071834084d70cbc3798dd70de215d4021cb3b0971008601182c1145e008407484a5018e0eb4092804309fa138c5b28b3708fa07340ed84bb06aa1ab41a0831b063e2bbc5568429197a2ff4112843915fe1e443dc83d30ae60b442968c1d02060dcc12f88d9099e1c6c1358bba899f1ab4388865f0eb625a225dc47d0806076c0eb81cd004203a402184a509c62cdc5b282c100460d0418e831f116622b442688bb15461c6c7038cbd17fa18ac57f87b509a511f602180211afe12945b28347050b12fc26084d884d727dc5b1825b06661ab45348db504d6370c38c87110e3616ca021c023058228bc01080e9075a0494021871b149e35fc1a088b906360c7c35688d31a6e1c441d183a50c4a34e45a0837318be322a021c2c10046010c20181db03ae071c01080e91212204449b834115de1a0418e831f0a9e2b1c5fe8aa3155a10e457f82250f6a134c3158a6512c1010e0218933101a00846bf834684d70e8c14883a502ba28d45b187a704d209ac05589a30c8a343a021c47d050a00840218c01068d11f623e8355075a008c1608a2f149e24dc4088021068f03a40118341068e103a23ec3ad00460b045178a4f050a22ea1a3c31f05ae243c68f8b068583031c48a881d004203a41a0868106420c8c5638bfd176a2ab2142cd7f004105b6011816c844323541d788ba82b708c412087d2812f13442e24073865a1ad202ac32f00a90086010809700e6056c142889e82b7008404b80730442222c3568897004628bc1d6871b0e26163c160884b0d3e138c07189a7039a0cac4d882d702b50b06356871b1a6e15fc38d8a2f042e1bba110c021012e01cc55a8021012e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13163a688f10ca6258c4a8801910861894197867903aa131233cc9510e9a23c400c88430c4a2b0c64346538e9a23c44a8802312e21894329896f0da60cbc33c871b1706375c3788575161218840b244c5898a219233cc6250ca625bc3a688f118321c6c4b8839512a1194e4a8874d11e219e445f893f12222064267874d11e2006442183850ca518964b488d90c4a258c3a688f10cf222fc35a896f0e5225c438d874b0c4a258c3a688f10cf222fc46c86b512de1ca44b8871b141a190424288848e531d3439446258e9a23c433c88bf11b20ebc608874d10ca359c312474d87021d323abc6c5137d1d2e2bd85750e96362c58447338c722c22084c1090252243c0cf8732838704240e181288eab0f6c36c871f14991d364b4824312d227941a9834b0d2a38743eb414786a60d2c34a81468e971b443678b088e870cbc6e88aa507b2146c5f08d9082ef072c0bb45a18d7e1ae446c83db12e102e62b086a101c604bc09489d917a62bdc2e087430172042400f849308761e5c3aa874d0e5e16841e58c468e8f0cbc57046539ace194a3a1c56115cd1c56212841f07be26a233cc715065a2b844b44453823614842d485150cf2114a38ac8f112a200644218379065a1d0c6048c070e2a1f5c12b8d2e8e8725c4394c8f10e4f008c4a8471598123502386c37f066a095c27f8c068d93325409a46b5927e20640ccc6bf075e0c9435088fb08120d741c7819905aa02ec68b8b808cbf0c940cc8af5026a0d02312c1690c4a194e1a9834b066231aa312c625070a210a312c8f10032254230dc4bd0321178e3158a80877f1b7436d8b08877b16e4494896911e2006469083bf108621941de87d700d2110407a824500b239cc6ac8cd308da148c22a43bf927e24444b78cdb18c636a42f143bd92d208cc2f58209001a24a44788d2110ca24fc4888819142e17e42fb88851a8e10e421e86391586024458d8cbd0382072406b80ef05f226546cf88d8839b0b141f5833316a636d456640b7839a038456d8341081e0efc1de8321068a02dc0974617877629ba2f1c55f0d7a1cbc5a887970b9e16c6013843a856b036415a459d87f62b222b7ccff1b9a102c3d5427f894a0c7c362868282a7109420e81fd100d0546362839114ee05440a9827e85bf0d841ae81a50225083616f802514ee0e4437f8617041a03445c8455b85be00941e289c31baa29dc37f80cf04162e4a267cded0ade156c1dc84ce8ab7336c2ad856f137a33742ce45a380aa0cfa2ccc6d518ed162e0128cde8ae71b1462545558d7e1a0a29fccd711d514d61e2890a8a671b6c34c452d804620ea282c33319a104163568104893312646538d3689a733fc37485630f55133e2ad84070812071466e44c7852224f416544bd92920a2c6e544bb8d52180a250c1d5081d12662d28d26878f038c6ca42df878e0e3c16f86fe892b1bdc37986d1134905ce0b9880a88fb138c60e8501021a1e9222fc5030a02043c024442d809a39aa0d3c1a712150f4e196837506d5075e0eb8d9885130a241148ce0865710ac2168504854b0edc135c2ff080d071e00c840112a60a94395801904d621f44808809125e1be420085b91a9218cc4d88ac3065625d40e38cff0dca1ba435e86bf0f5a2a8c2508c6084d7006443e8901101224bc200826a854b00644a9887d07a6117c44d847d003221f467f86ad120224bc20085b9092a234436c83eb0e2219346a486330ce226c437282a50dd1125667f86bf054e28246b686e50a6218dc3d6447d943e253222fc3d30032254c1bb845f11a21afc70f887c88bf0cb435686d907d61c441b58dc307450f4e00c895310fa2404404892f080222dc135cd4915622b0c0e38975076e16643c3826a86b718ec1554213847a084a1a3c23f0eb50b6e04e831318a90b5e0708990856708cc13942af8d9a1ab419983eb0f8e2f3c6da8d0e8513281414442a58d7a12543d64289868203645c7428784161cb2135ccff0c661ba437284bd09420acc15b820d0511091e4f380fb0f9908762be8577091d084e05587c506262bf20c0c4e115d9049e0c980c1031d031e2d480bf8a2a008628f88008033008c0108019114e24644a38821024d0066011802100e6008c0108919128e208400c88c3018e073443480bf080e23741978305055e22220b6c2d5080d047e0718d32804300840e680c68087147c52e402180320084021816d0e36266c00c8909126e204408f4171932222ea0b6c043004203a40118a2f1a9e2bba02ac31d063e22a2021c04300aa060444f40c78032102202ac043109605b401040438032015452280550046008451780c70d5a010c1968377183e279c66c40c78032266c00c8021004628bc36f8909126e204445d80c7017e255c46a807d0b16101a0acc6a71679053e0d783f480ab008c010871b1b92006402a840717be0c1442440558046008438d8dc910b21f7c4298a2f0dbe213406380bf0de6217c42785750d5616a419781071a4d00860108055114a24544a1881d024f006408fc407060210240e3845e80ab008400c812500aa03a43d8840706420c8c5568bc7197a10a41828a0e80ab225c3f3889100320152082c3eb06d50086010832d003225d41bb801b0695010e19683771add00860108043103a250c48a88c1018f042c00c8c1d15d20d6c2048407064e0b540e381d703b6) (ReplayFast.packedGroup 6 0x15065058042885b0e142164511891e13565be8042898b19346be881a896b2fcc40b44998fda014440b84879abe010a235c0110016115601187e088a71ac402144238e423062159c2bf03290a8e291880082eb1abc021413180260a7a021c2a301ae05d44b1804311e204c439082b304021314451881b06461e5a151c04311e20acc1c3804311e205d44b182b304020a8c503814c826325444b7817512c60acc02188f104021314451806508a623642118885151604c445f83f910c9108e0ba8963008623c41598201054613144518065084611542358d6112e111ae38f85ab0bb5115602188f1103626a2211c17512c60acc02188f104021314451881b01962214319838702ea258c159804311e208043728a810b42108c4b8445388a62ac44424453898a228c0ba89630566010c4788201103638d2151c2b302ea0a8c4b14323870e054c20f8317100d084e1fd87b2826305d44b182b3008623c410087810ca60652021c453056605d44b182a300862364191896f12d21ad445f8131110a08fc159817512c6206c109445380862364191896f0d6a22fc15987b50969084e1bf85f304ee09ec1748e5882631314451804311b20c7c098886516fe25420c6c34101de037c3d9413180862364191896f0d6a22fc0ba8963056607d4494806902620dfc3c840438426221402183ad12e9010e0ba896304262214494813112a2008c4b886d900862932098c2b300d205d44b18525098a228c191896f127e244440c845508d2254421c80910f161eca021c4c5114605d41598453042624a403489630a4a25a40fa8043031a035c098814b06fe264445f4131856603d43eb8233066e1b640348131090e09dc50e8b050ea60eaa0c6c2b300d205d44b1852503ea29040a6837f090e1154582812308d611a404d85d309aa0632243c17512c60acc0fa85a9090e2c242be84d5087a1442021c4830db205d41598453042624a403489630a4a25a40fa84991482010c04d815d0232115423584690ba6063622080870319126615980f50fae0efe19b8d9a8087120c36c81750566114c494806912c614940fa881b148205341bf8123077e1aac2d487d70e32368c32d804301550efe4b48929048a17a455c421382ea258c159845303ea206c3c082c50fae01fc0ca85770afa254401183bf001e25c414885410b92084c1d1868b0e32187424c454188a605d44b182b303ea1e0416287d700fe06542be8951004625c42bb800f0522206c109898509330b3464f89688427114c0ba896305661e0416287d700fe254401189711c9e206c1f6821288a7219426288a3064625bc3c68950864712644a8802312e20c8c442817512c61c6c3e2432382ea258c26288a312a20acc092802312e21c6c24c86d3122220645618541063a0c8419188bf12ea1e2c22986ad07d6067439b895b0e261d942c78111183915060ba8963098a228c1a080ed1832219224cc8d90a82156c24c8951004625c43568485117d156e0ba89630e3612d63938970893312643788727145d12660ba8963096a12644b48aa90e6512662468498896b23642a084b512e11506393897102ea258c38d888502ea258c44c8968896b0ed44ba42b3898a228c421817512c6206c4a8801911e20acc390871f12de25c4632886503f638d46b0888485672544159896f1086131445180e906822bbc18f854f17062362159c843098a228c074893f122220643bb42658d5a1b341f0871d0e250836362855a82eb05d44b441cd867e1b141064175839a25bc159854f098a228c4a88b1710ca15e42c08b090c7217a454685f7087208940ba84f2839b0acc2a78769039a0acc2a78b4d1109073636f87c910860acc2dc84c51146129425a80a90a8216242c382b309660a8440d82c50f0218940e68e891c9e0994055831300c609d22c4c5410f92210c150881b0b121e043128e891c9e396416745898dbe0acc2dc8586896b1b7c3e4884310f212d42a0c23f12d112d61888387056616e440d82cf10720b2425a858905160efc2a08df715562a243a984ff100d21e6159854f0c561ba241cc31103e6247c3c0865313e1204e1ea833307451fbe316898a8f930acc2a784c511462efc4a847c59a6a25a2329c2c50ca50ace15989688f7307cc1c387b780d2148c0a647a7847a3a221dec23f1bc10ace4a882b31086006447884c5114603a43d3886500ee26442ea8aad197a25bc45f88d9044a10e45e78a6514ae18fc58442b3898a228c15983bc8f6b1ab41bf881b00ba018c3eb8935157d1e2e0778cbd00520d12159c4c511461e2c3d38865103607cc1c38a0702860acc08188bf12160eb40d9c18f083606cc4d447b3971e15ba159c1f31036050c08b89a905651e9e2628d2111451e96034838704f51e2e26280d711461e2c3cbc99f11b11e2e4b48951098a228c1de878b01ae16e4528879712de2f3c37a863f16121314451834115de0c742b088bf14ae21923cbc4c50f2e228a3c5c95101ae1314451878b11b22e0c4b787978abe2ce23c8c52316b91e2e2628a87114505e60bc84bc8f0f109420f8315100d1e0607a8c128edb163c3ab4769941223623a6c80701561d2e0ae8bf08e530e1c0a942b3856609ec12287d68cf301746ad42b384ae0aca329c07f0fad0b2e4a484bd051605ec1654393863e0e4a072c0e51af11896442807f18f9)) (q (ReplayFast.packedGroup 6 0x12641aa80a3014213d4699854f103e131439086f917060ffc20f411f89c6036c24c80110016042c071811f09ea207c2a78721098a2e0c4e189ca81b7004400587e1002a04fc1e380db02821fa43be82a28283126435082050022002c00a813f02d20b64345869719ee2c5440f83270282203a193c01100161264028804d0a3a163c3ab87d1098a26ec2d684b30b09050609f80110016005458a881f040a050421c80db09321a8404c8051009613f42668527098a26bc23342d98022002c00a87e1027e15841e380db05b2035c5b782a285b308141e3838306990816008800b0fc2005409f856102d20f1c24c86a101420264025804d101602a41028d210fd226e42c7818109ea035c1c281428303014402684e109c610b440741418022002c3f08015027e15841e384990d4201440268141101602a45bc880f0d5613cc0c089b88283004400587e1002a04fc2b083c700a2012c0268b79101e276427980d701da13843f48383069a050c34581c105b104fe008800b0fc20f1c3ea81410b1204fc40f8499063a1fec40280410f160cfc10982250b0e1f320a0c011001600543f0813f103e157c24c87fb100a01044058141076e0ee41938c6308161ba435d849b19ca26f42018b9a864f004400584b500290b665a3851c8283126435080110016005409f881f0fc2157c1e3812502820b641af8511064e009c24745118022002c00a813f103e12d63f0855f078e036c5bc82a2891f173c40f4327903e157c2e7881f024a201406780f1190a1d7a16cc4990ff601043408327065213d427980271b19050624c86a10022002c40587fb100a010418e83410d920cfa09fc00b00221f541e3813f01ae156c5e1413f893204fc008800b002a202c3ea87e1078e036c05180a101321fec4028041096a07040a082d90fca10241d783b707721fc46e887e9063a0fec51b833e85b3036c1e384b502820704008800b1016013c0258703078e12d424c86a10022002c40580a90d9a028c0508099075a0ebc3f8817f0a22123c2bc81610dea0b640c945118c7a0a44473817d074d12d61e3804b009a050c24c86a10022002c00a880b0fc21fec4028041070a1fa418e84b50fca0d041fd833f192a04d41db8a36896b0f1c24c86a101521b3425a8051009e15e42c08510827f002c00887d5078e04fc2c442a38546203a2c4c1f30096004402687e917860e0c0a14587809e012c4ea413f8932036c1e3804f0096161c06b813f16d227f22c3c00b00221f541e381f300960134294c387028514660ca818f0106058424744cd8b2a1d5a083c80f00a20044005804d0fa228bc355871d132614743878697020d1316008800b0fa228bc266444994c2010a216c6ab0a390f1e1e3880f01b614a40278817082f296402143d1889a1e8c12943c78022002c00a84990d4234741e383d10fa10f760ec8b5e87a30144027881b0d52326c40b43c78932042c2ca85030cf6131463941db8c06010a06dc011001600542168d1d0b0e076c06d86b7078e28bc373881e878f0144347804d0d0a146440784990146028404c8595112627320edc587002210b468e800b002a0284028804d01ae076c1e3880f0a2a163c2e081cf07a21f543558c5910460f742da84f50a7616221e8c0d709320d540288011001633346e387e0878f035c24c8011001636545b78c590fa9076e06b84490931036e2c38011085a347400580150142014402680db101e14542c785c10382073c3ea81db0fd20f1c35583d0878f0144008800b009a14643f084e11751076e0058011002a10b468e858700a2013428a858f0b82073c3ea81db0fea070405083d10d560f1c28c43d187ba16d429d818e81b7028c050809901b627321e3c69705670e041a640db802210b468e84990216161c350800b002a0f1c00c8b6f1126138c3ea87f50b2a165c3e880db0566207c4dd85810af20f062478639102d0ace00c8499100a0104536835f06c20b8451483c107a1036e008800b0932224c2ca87d100321fd4266881f01b629b42d08b3481b700643fa849916de004400588930b2a1f44266881f0b22165c2c783c70faa036c07384e302161fec402804114520acc574867d064e1b8c61d87ee856700643fa801100161f4407487e9099a207c24c86a1075a172438c82b30783039c24c87fb100a01041e086bf14f21d3a159c0a301420264008800b0fe233dc4f0834d06a21c1420b82b28b93004400587d10b431aa40214587802210b468e800b002a161c40785a10932004400587e10abe224c40f8595145d1686008800b002a10b468e84990b0e203c2a787e10032157c44987f5103e1654379871d0fa1161e2a78011001600543f080190abe1fd440f858702ea292a2c4c0a10132028c24c86a10eae1fc43428677075a246a2c3c0a100a20134344868f116a133638e86f2885b012c02684cd028a035c21644cd8022002c3f0801500a2012c02681c10b0e17042e2858f099a14544078b7908721194400458783821264008800b0fc20054350854f0ac2157c3ea881f03e6202c05486cd102e2fcc56187e4885b1264216844993221fa2216c00b00a2013c025842d070609dc1218449124d10b619d801100161f8400a805100960134405842d028a035c5e187d5137215842c78b6f0a2a203a216c0110676028404c8205178610b22adc9910931) (ReplayFast.packedGroup 6 0x175418d88d507aa0372393c37b07aa0ccc06e4715844220fc6bf894c888308dc37683c084432594004822084c7106c1d2815d0c2d08864a6892512c223b403483ff11760c74262838707f2264419f886101ae089453987b9028612d43358b050882342a004c94d094a259400c8009107e259c51785a112c200442628881124a10144ba83ad04c61a643818e6317e20882131c06906360cfc11284b5046e098c25784410c7208843018b308e070dfc06e46c986fe01345a546b59852045e08b80aa8d530dfc6068c0705ea026c70545098a12355a174c10b138506b620f82e9035a032405541538d52054c0f5860084ab0cdc14982548d630a3416281648d5f042c1e583cd07bb141c1ee80488017002c38a432380160c8a0d9c00b036505e600581788d53002c3c3468f80161d3233bc00b0e510b2e00582ca8c37002c30d44c78016131a25ec00b09790bd600582f4807b002c01e41538016054a32ec00b1c690abe00582ae86e3002c1b844058016101232dc00b1ad119660058a6a8caf002c6fb4653801627ea1ffc00b07fd189600589c0823b002c08e4617801626a20d5c00b0355182e00589488c0f002c64f45df8016177a12ec00b04b918160058c028c07002c538460180161e3a218c00b086110de00584368913002c24445ff801627e22f9c00b12f910d600584348bdf002c49e447f801611fa2f6c00b122d032e00580ca8bcf002c49c45cd801617fa2e4c00b1269171e00589308b2f002c47c458b801626822c4c00b0f25161e005887a8a63002c42d43b18016201a055c00b01550e7e005897e83af159c374417d83ae05f2135c6bf0dca28241538531174105f618f833f044e0d045fa858b076209aa017c00b094e12cc03f815d02fa1e3c26b82cf130e0a2c1cf839d005e02aa2adc04517d515160708ca48a0b20cc00c87e08087141402145299686010a25dc4bb008514662e3804286cf0d9c0214515947a010a288c803008513566c08042899b359402144cb9a9a010a06ec0dd008513166888042896b284c02144a3975a010a1c6c38d00850dc61b88042880b1014021405b80b6010a24cc9b50085123e5b0804288d72a7c0214467974e010a232ce110085113e4f48042885b2d6c02144238f96010a201cc7b00850ffe65a804280c3018402143c78a8a010a1e0c4cb008501ae0358042823b047402143899bbe010a193cc9b00850bee695804285b333b402142b39402010a151cbaf00850a6650d804284c72844021425f978a010a12ec945008509665628042846f2324021421d9652010a102c2fb0085078e519804283032a3c02141678532010a0a0c2630085036e12e8042817f096402140a3889e010a050c65d0085026632b804280a31964021404f8bde010a026c25f0085012e302804280831804021401f8bda010a008c5e70085002e24c86a10ff6201402080110016036c00f87e9063a02fc026814100a208741a0833f0c2e035c01287d1009614640b387e50146028404c87fb100a010440f82131399012e24c801f0fd2013406d8141063a0cfc112840106aa013c02581c103ea103c1c48cb680a3013424c86a1003e1fa43fd88050082014430b882280a3014402784d482cf1c6c60c41418932007c3f480a301420264008800b0faa0fe44e6413f8622108209ac387083d047e2ab8236809b1fd424c801f0fd20c7406d804b0022002c026834101ae04d43ea81fb023e1f8209ac0a30142026407689cc817f126400f87e90022002c3f081350fea02fc1fc87d4826b004400589cb09321a8400f87e90ff6201402083af150a267c09a890b0336102205fc0bf01b607ec008800b0fc2126400f87e90096013408fcd7f0a521f72084c6d10de5031e3038042817f126400f8e7b0fd1007e04c80a30142007c4e640218c16010a00fc0db00a2013400f880f004200643ee85210a2a16a423588228043126435080db003e203c3fa802101ae02fc0638107865e0aca063c49900a20044005804d0212272a05fc80f00a20044005804d018e1f42010c7f50016004401087d501b607ec00f880f01420264028804d017e1f442d487550a2a06044c9851f09ea059c2a78191023e128a05fc7f50016004401087d50932036c00f86a10146028404c813f0fe2041c21183ad103e2c9406d880f00a2013405f413f81b6126440786a100a20134084c757017f163c05f410781b6007c4078051009a02fc01080db001600443ea81fb003e203c40081070702107a083c51f00a2012c02685cd08ca10e440d84f709c2282a010c0db003e203c0838021001633dc0b480fd0565041e025804d0a4208041c1814a8043007c40780db09321a84028804d0c32207c08387570b1e008429085148043126435080db003e186440f8721101e00840844107901e004400587d10b52041a084c49906aa01440268cf90a2a1db4411401f8022002c00f880b00320354084881f0022002c06d87d1145e1c6c37886f31bae15d41e041098022002c00f81091015047e25584dc8213036c400801909321fec40280410022002c08484cf0fa904263ee804b002201346028a40803f004419d800b023e1f542c48d1d003e035c64c8816803f1264271810b01b610042dc810909ee2ff4094812b016a007c0f187730f3610ea08fc11f0fba036c100804b009a0e0c0a180d709c6))) (q (q (ReplayFast.packedGroup 6 0x1a841e1816711ea15cc2dc83c51baa0b8c57482d1050b094c3c18bf882cf1b345f988ee812b03dc04980fb003214b44198847046a025442286cd0f5e331204ac0950c5603dc00c80fb10660b144c4882c812b03dc00c80fb106604544204093904e0064438406180c224ea047c51f0a25018648e892f0a6a20dc00c88e508e611c423780950126023c142866d02ea028c20b811d017e22cc234851f02ce251c10e85870a2613b421a80610a61059e35081670ab10a16142892e88d324bc0b389430abe30da21fc57b0ded0e56120836781f22c420b3c91d06ce059c44b4367872a176c47285a108a6251c1b388b2872b10fc49785db072a239221fc5db11ca24bc00c8837087e148c1428932809f013c05f846a887f176c472892f003220dc4a3847308e211bc04a8093011e17742ef83310f7a017c142866d0146144c10e84690b5a10fc29845df928e24bc2ee86cd0d32004449d45dd88e611c423780950126023c142866d014613b410e85310a2e24ea2edc167112e11cc238846f012a024c0478c2f048636140088ab90f790836352820c8173073c05c447d8d4e11f222fc6a708bd1766200865c8ae71a942b945b98d4a1d5a005c37b0015149e2dc85268b0b16e42c245838b72160a2eac5b90e55137e2dc84de8b6b16e42da45b38b7216ca004c5d90011174e2ee80088ba3176c00445cb8bc200220ffc1ff0011080e101800883d307a400441ed83da00220f7c1ef001115de2bb80088aeb15d4004420184020022290c5210011147e28f80088a4b149400445ab8ba6002226dc4db001116a62d580088b4f169c00445a58b4a00222c3c5a9001115f62be80088af715ec00441f583ea00220fcc1f9001115fe2bf80088ab7172c00445458ba20022283c71b0011130e38f800883f707ec00444c18e42002225fc0a5013617b20b3c92f0986247449d851702ce2f3c29886d10022130425f84d9126605d405186f30e3a0a8a0b3c91d1276145c261854f125e156c29881670c72251c11b8225174a20dc28385448ab7153c2ba8545986e002228bc63f04b1130e48e88e50a2e00242618837127614d626084bf125e136420289328a2f145c38d85348a2f145c29ac947004624ba28bc93b0a2e004448e81e3125e006441b85870bbe153c2bf8b1710b114c6009800f0f79145e48e84c1097e129428f8933197e24ba283c721123a01a41c382010eda22cc4e28323020614d4466446b82ea028c06344138216141a1e7c991067e009411643678776374a15cc63d08d5086e1e28366803b0ad425285451ada03840e78341025e0d144c8867d0642007410d855b0b2a2eac6838db9079d086e4878d3e8153079c30586011b6d016e15c85ee802b0c4c18580aa8013258400a88610012235405488ed00b6227c18f8b7f1299016e02d823f1bf20e046268c150e9905c61888998801302a44768009113e0cbc570896080130024054872711d9002610d80a911da016c18880090dbe05c433b865708260a2c10280a10e4505c600a886102e220fa10dc0a911da016c00a88610622086c33b8421107e0f540b8421b802a218405488ed00b60c4410d8a89083620fc1bd817181c205c210dc0a911da002436f899c802b016c05488ed02d2086c46a82c5002a14c428b889e8a63016c61e8df8802b016c162860b097a05ec3d380148a2f002402d88ed0622032c4a6421b8012262402d862b12c2083e11f823682d703d403f816a824f049c298818e8153253428b889f0e6620fc00485d500b624dc4848cdb081636a43d5877912c208fc38a80a90ada086c43040a9902224240048517113e0fec49b8cdb081636a43d587630f3612942008733107e02a42ea8b3914da03bc19f898b0416196c4ab82df041e22ea32dc43b16f1086e02d82c50436129420080a900120a842a786e10cb622ec18e899115ea03bc2788a1904591c564a6805b00121b7c3a98861058a086c00a805d00fe2b4c74482f48a2f17543998517107d1756004871511aa1afc2ea47158e2a016a166c2910c760b322eac6e50c561752126c33104620e041a7405b849a016c704889e849b09340048961002217e44a684390ada2d42126c77300b6227c61e894d00b6227c126883f00322c4447647778c9a00823b9c05b113e0cc4126883f12c2253400c8ae111d9093602d889f049a00244a680f710c215b45a688808aab02fc5a5424d92c2016c44f838504860d3c34a824d15722492144c3250aa9084e35c8325078a31944e18a81081637340d0405b84260a2402d88bb094a02a4492876d80d20ffa02dc289042622ec02d8961090e0e34034845080b7258402d8924820b0ccc0824289907e0024440893712122044144856f12991da614a80aa8427220457a822904251d7e1c38b1c8427002449b89091022084c4a6475580221a6215dc5ef0c020aec0ae861a8ea715b4374474d98a209361988014814f03e41264009814e002444f838513ce1d3447f40a7814e23b441f873380322532053c009113e361439980a70e9b002444f80f90029029e0538009113e0e046c28733187a05a44b08c5101f91cce004889f070223fa053c009113e029c4b042998c720a620a8c28102a11ca60278453066a1a6238ac23f12c1175611b8960841f0fac107422187620e92004c00911da2534110883f01d21c5445d837b0682) (ReplayFast.packedGroup 6 0x2b42df854f0cc619a408684fd075a1b4c10c827d07461a5434583370082097c228843309c6253c158c2451571086636986a10b2a02cc165824b1c9613f472882bf078a0eb437c82b109f21e2416883570d2a1a2c19783370082097c219867f09c6005c10c8a9b13fa226a1abc6d3074636d4347828b0c1102f605e85c08597093c1ac8cb10095077e3278b9512ee08ac2df856503bd0afe05983cb079a1654350810b07b9092e34083570a0508d61b78825128220b2059c5950d422eac3398a750cf619341ae8501049e112c02540b1816202cc2e140bd817a16fa0c4c595198505ee1dd8cc082f31b4c37a8bcd074502a61bd84c100161d3c0f780838c2e107202dc129078204aa017c2c5005e1f4403f84c6805f00bc15d805b02f2020c25c86dd02c2186c03c807f0c060882041c2c5010606440ae87d10072135c01682cf051612a406680aa80b700bc1628c5d097a05ec05487d1049625b2017c02f097a016c25984b90a7a14ec0c48659046a062a0c4c02f097a10040c483c880b7016c188861880b710041ec802f074e0afc02d402f82c200bc25c405b80b60b2c20083c8805f0b1401787d08c330b146d082ce8b9715e472644c7898e18ec4b643d9858a23d41d8807907ae182c1ec860107920e640b087d109ae12e21e4c2c511ea062c30d8b99114e172c25c85810791172e4f683c992e601944aa437d87aa2aac1be89de80e701cc4aa8ae5108e006447a8381118625b412183c9154a21a446e85cb01c6006447a8919104218644b984c10cbf365405c45cb95ca211c00c88f5079221a41c0896d0b961c7c4b945cb81c625b448c882100c21bc43798dd70c72153c25c8b6f017215d218bc617062e057411043c98702279c6aa8b9906a509c61fd8d8884770edc203417d843a234411d8955043a226c0be883b04e20eb41d788b706fe1c0c247894e84e310042038a8505fa352411283c9116e01341bf870d04e201743f043c9901206644a984c5129d05f610e889b101224045428225129e05f44fa89890c5608da11dc8d11136202448083b50d8a08ec45b894f094a12b432686fe8477129432f421d8476253c3c087410e460f2410e86b70b950f264a9833b0afa15dc1e488d10d7e172a10ec21d12aa08ec4a787810e821c8c4a986b90b9721f470f8952843b253c3c087410e46004411d85a11242090c0f182370bf212bc325861d043a1c3c22c84570b52172c0fcc1f901551c8e0b480610e451d06490894f04861db441d874110ba08ec57088e91a9226c23c1c0611b151e064a7824312421d041a5894f047624843b6883b10fa0e0450f88e88ee7158c2a982508ee30ec41d1476d8022090c1c28ab916961d5e05f87e08ddf15ec377475387ca165c30b820308491d3e2f3820300151d366b88af287670e0420e841f03de185a124c3b3192508ee124862b04750bc616782c9018206ba124c249047506be0d782f08477253c11d8236849309244a98641129d0926124898911a11d0634a83310e8109264a78249124200441c4874195721f8239dc6d90b421c4a39cc1ef040602aa399c143029a1514290841f07aa048a018c011048626cc0188b3285e30bc4055472f8d56161c389472b80ce09d2256c45309591c8e51886f2824f1b740b081268e4315d42bd82848e3f15b430c8b4d11ba32ec44445dd81da2762239c6d514f5104619786d317c236441d28411154911c63cd84f68793226c5aa832f0792090c1a843c9879231621e1c99509910f0605a85dc80c3018423983c10d9e1b44517828504b2238a030ca2f0786018412180231135018651783c30da608945428470803b018400e421380c2084a0c6c061031905460308150816f018405b44cf80c2133a05cc0610171066603081988cbf018432f426b80c209aa0bec06102f91676030859c89a70184269456f80c215ba38dc06117f51c560308ba08dd701844c546a580c22f6a342c061146d19b60308b7484a30184128465d80c237f20efc06103bd196e030877086130184184464780c2367a2f7c06119b917860308ce68bbf018467241a180c206822eec06117d1176e03089bc8ab301843d6447b80c211ea2a5c0610e5d152603087388a8701843d4453580c22c3a298c0610c8d144e030874e89ef01843d544c980c21cea258c06115451256030874088e3008c4684345867e0d1418f847088e711cc24a44ad809a126224ac3c107861b44367868d002600f42fa447388e60f0434684950bea10f44904495892a0f0434685f5087a225224ac3c107860894369868d092a03a42fa84b1095a2a1406b847115a220b224ac3c10d1a125434084f7087217d224ac3c3044a0d0a21fc4c1087d11ce12183c287831b3436886cf0d0a18fc3758013001e10cc1e0446f9a5a11ba238c8d101da213a237c85d08d31ec441243c38d1a2b0436886cf0d1a004c00782e3886217e2142cb710026003c22a423580f20ec20b3c41f084a0f7c30041158a86132207bc5490a961a6204ac0f70c56025407d880b022a23ba07bc0f7012a20bc04980fb10160b1446283310412035c0b388f30d7e23bc2f58bdf11560e8411a88f5050a30ac47589e3087210b2142c98f022908d634e8325078a0f0c6ea8ae90ae616e4171828482cf03dc04a882f012603ec40582c5118a08d410480d70f5e12545ef88ab064a)) (q (ReplayFast.packedGroup 6 0xf7c4ca840309e2157c2ab868309ee185430686fd170e163c25580090a4a21da201c095048e21ac06f87e301de21cc1ef873d0f3a069444486b918761b8c31686eb087631221efc095048e21ac0d2888906d621b435087e310e60c7411c824710d62a14437809501da212406b80e9104e008c43881f300ca063c0b0819504121f340408b870db636c41d8815d01560a541d18695006e00d42fc888284731ae461d80df01de102c66d8b3f0dd613c450c41a586d621b4123886b012a0c7419f80ed109203a441380df01de0dac436831d0d4221cc3f1840b1b52336c37584f70412082c10887631106241c5858011075a06940818b9f03c61a0c17a86bf10de1f34614838710e237b42f785db0bbe02b411c80aa87bb11c421d434f8caa363a194c6bb0d7a13da126c3291be1091e04a824701260e1406b8c6f1105091e4418381012a035c121834f049a1a543e682b110ed08e62d48a54812b0dac43683dd0606006c04a83811092091c1a9409587be0dac43688730fc621c4267884913221b9443586bf012a21bc11c888287ff042c585423990d60cbc11c835087bf0dac43688830c560f641eec99110d50f6600d8236879b018437943c980c21d521bec103089106b60d6841c85df204c19984190c160bbc1be4371865a132a1b5c36b10ee0dc41b1c04d06c50dae1b88453009a220c1bd848f06d50f061bf8453009a26b417d8d2e86e321f43808092847308e4636436988a6007c299436580c21bc4379857900df18e4638406d80de01b4192815086c70dec1ef85e70c2e2c9a13cc5070de507fe2258d3a822f018c026845306fe301c2e4869506d214a408b41ed8f0a14d20dec54319f9061e45082ff1129052615888a082370dfc1b1811b0d6627fc0a48403086505260f6836302361acc0ff851d037a061c1bf89ff02921f8424483710b6a1f5451a85c91396379c06b899f178505261b1811b06fe09e4614814884f301740f6837f04b609e20a4c18703da0eb40a48365182221721b2c37106c60d94291885686e30d8c1b28523030e046c6908371112907fe1b1837f0d2e07fa1b2c36306fe07fc0f6836302360dfc1b28c891cb5061e1b1837f0a42061c72d81ff809a2aca0c3c3630a4207b4359811b06fe061c64481ff06ca233a0f6c363023611920a4c36306fe1acc08d89ff04ba202c4718149007600e402e811b04ba0dfc3c8852311de357473985cd019211b45ac84a909be07b20a4c37f0d66046c4ff825d1016097408d837f00ba28ec0a44371865a13321b3c37f0d690d8e4ac82ff12450c2e1858e5686b3095c118827686af0174580414b80d214940a543038ada173a12ec37106fe0ffc031846704b90bfe034838c84e309c42b7417b8a1a1422095ca2f00c233ca094ca850492089c4ca81070c8d043626d8926820f0c0c17f84c8816b093c326851880530434412810b020e212c48583cd0796217408584e3158e03a44fe812b025200a405a8494820f041c433817b021a209408589c310a2213c154c32f15c2218a083c10d104a042c4e1884f01661b4c154885109821bcc2a78a3116de035c08342a9821a20941dd815982b2112c28a410d821a212c1ab8851070a279c1548e0d08a90d5e08682b7909608566c287d505520d9a0efc52516d50436059810d10ce077c0bd885083bf080454086331092176442e410d90ba1b7c09287df10a602cc35084e301aa214410084c10646213c2dc89c30ae6375413f8be3021a193c10a8bef04a603bc3bf41d393de04d2059c049063a1a8405880b3079616540e9895303be138c2ca84d91cf215742a8822b84561134639879f0d82150a115c6fb06ad074e350859518ea35da0e7c6a10166073c0e9883a839f08ac35080b10166074c42240498b2a0d6444980b3056e0eec0e780b109b201244798867108a2cb41b14359856e02c415fc6f913de0872024c6a10b2a35dc05984fd1ca21ae402480bd0ac6154c15f43578d06185422682cb8f4213da15fc44d0f3e150c30786e483a7165435741cf81620afc0e7856712a5073e15f86a1016216540e78d7712a5073e05983cd0b2a1a8472583cb017a17040e784fd1ca20eec0e9804987960f3402442bf8b2a02cc1e5856103bd0ade05888a50456226a125c30f0cad08ae05983cb079a16542af821989b202f402441df817a138c22f4189831e00cc0c840b181660f1415f83bb016208940ef86a10b2a392c27e8e510312086444741898b2a02cc1dd80b10d4213f472882bf078a08940ef822b1c9606244508225124e1e9418888830452089c23e894e831302cc1dd80b10d420f1415f822503be165427e8e510456092c00885f9046e18fc21c862b0c720624008892116aa2d2c158825f817e12220c4c6a109fa394405983cb0b2a138c26c8bff16f2117c2268551031213443cf8d050a85092e3508e4b070e274410cc8ef098a21c410c88e884571a84725882910821314413883b043308a4113847c83bf077c5528385070220ba0efc82d118a36146648b10816302cc1e583cd0b2a13f43508e51016231cc33d86c30d82140402480bd089a1e7c2a1822b093e363a058c6a10b2a02cc72584fd1ca20afc1e583cd077602c402481d389d2077a058c59501660f1433186690162074c15b8ace83a71a842ca80b304961bec32682cb06c2199c2e181d30162) (ReplayFast.packedGroup 6 0x1ba18ac31500dd049e2bc8126899b1b4c1d143298c6e2e3c19444638bb209c403740d9863a0cfc6758341044e0364231871503f1132e08181191216185c5ec41bd8d4a06a40de44c7831a12f62ec806e854b0a94037428b851601ba25dc71d05d5069e0d481a6858f0b1c03744ab8d8230fa24fc4e5173e1d9c29a421d843a226a239c4c3093d06de2a381b70e310ff66ea86ff049e1dda02cc059108220d4417827d86f6123a02cc841097620b4199852d108e0fac36684ab104a29a45f882af107627dc28d854f07fa0a5413e8473015620cc27084f308720162255c4ab105211bc690883a897712ac414831f08de1f6c418883b0682037c07781291a190c0634382490c8e0c0426444ab88de2f7c03784ab104a12ce0ea8ac289570ddc4818c1e893f1d4c1d944978bce1072237c46f0a0e130442384958a5a20ba247c36301b911be42083cd0f0611ba23cc2431be911be2ba857b1c2511965f9806e841f083c03743dd85a20f32013c40b0dce1ba45a885cf0d76126c01383dc830f061c445423f847e1e9222ec10b19e2125a220cbd500dd1066009800f0865104600c884087ab20f400c894a854b01844ed41c5847e01ba09ec1c50af604f20e2cc210afe27ca06ec48f01b9067e5a681c5033e15a444d41c58a5e387a0cfc88f19fe1f9c44882a504a2150c2a487bf0f7610440cf866d1522167c1ea419f833e066c0e28c1d0ae11046204840f077219b21eaccff0a861e7c35086330dca19ec2268500854b223c44887e7113a0a945a6877311221f9c3198a810dca229c35b86ab0b0e226c1828633054a101c2078cff1b52102c1d683b90e32176c3268d8e84a333ac15282510ac63672115c59518e60f54339867d0cf608ac28043498db2171c38c406b809a01aa187c01910510b8e5e1818a84f70fb41d1413988de0d02016c71d0d9a26ec6c281391a0212cc32982e30b4200b45888241061d00b6016834b04821b346c28604805b1c7420886cd0ca60b8c09c868b069210646c38cd5005a165c647827b0b121c4a20ccd01137612cc6c2830f8be61922171cd8504862b8464c869518a20b8a09cc71d082237e458c8a030272019c2cb42eb870e104432b83e3061e10720dcc41f084a26040dc82eb0155104620f842507ca185a1ebcd6d11ad0f562c98cb2877f07240ee8512872313cc27384e50dd50e3e35686ab11710dae030857f17e507e626986e5171e19f4114833e83d307a40fc4283863e1b141e28390839f073c41e4267933e235a025c61d0095098e13182ef129d098e4a788e90e3a2554260892100c20a0c326826704c6252c0ba80a3082e09a4220428380220acc256836484cf0044141889b00c21c744aa84c104c6252c15981750146105c08e82f70882093c13388b70c162f644834263816631cc45b86c504c623421b2c94b016622da177c061079a1f1c3c18a2685070e043a6426386f60bbc1ea833304c5012644580491139068e18f847905061b1c1c9838f03461172155c6c5043509f636d83be8497035c11cc01b16210866346801f0de2375c324420d8cee092c191409587ae0e92037c87d00de0254443409381b61d7a037c23906d621b410c886b063a21f4049887110e61f8c441806107f2264419f8d7f1092035c11288270f8e07cc106886f05f201bc1558b8684730dac436821910d60c7443e823916fe212211cc09310e2222443e8095110e1c741b24219843221f41b5886d04721064232809310e21c7444480b310e61f8c44180b900c221243e384110dea15e45c385e9092a21bc19283c50d8a0e3c2b9827d18451256049874710e110463f1823908320dac436809310e2119438e8889016621cc43e80b91092220c030887f0dda01bc276849510de05842084495864a0f14362839117a216e2232c23908320dac436887d10e61f8c1b2884908ab038c32f436586ca220a20cc883012621c4260846500c21bc211cc827003608e21c1c5250402053211cc09310e20e0c1a9834b01f208e20dbc1b70b65024e049821988aa221a049c219110618e4037887d06d621b420c886f004622242008093190e21ac1fc88490af205845c1847d092a1c2c3838498892b05846da891b0d2a100c29482f488fb093c6458907075a0e9a232c06f0aea0f3210cc87d0046222420c886f0da6086428386f08433106443786d30dea21f41b5886d08ca348442480231112106443786d30fc6153c2bc8581012e2e1c00f809908fa1a8418e84670032241c1db85310eca086223ec24f097508662d086a1036a0c7448382df075a08642c783de88e306d43988a83130627f2233cc5b07720d7a232c87d0802024c20c886f190e21aa04bc1dd012d115604a887c88330dac4368419110e1f8c0cc441986d621b420c8e0510920ebc19286a110fa0d74200809306d621b419288730fc6115419f820b0f160fec3964455994621aa224c019184a316c264875d0ec62e7c27984f5004e033c4ca80f104162a1220cc4190aea15ec5c3887d0046222444185070f05106620c8889004621f220cc507079a220a13cc57f04f1100e17c80f50c050f7e04c8718848f050c081890a84730cc43e641a589e21a0a04ac36b10da091c43586a1012a03b442480e9104e037c077831d01ae21cc3f181a51112008c35c887100ca30ec0f9818f032a08e4542886f02c2)))) (q (q (q (ReplayFast.packedGroup 6 0x1a1210ac0f312e625b40b28299040b03cc4b9896d00c21f1c0f9838703f60d5403988a70b9612e410280d7031e065417c815f0c2e106c1d68981048e0174043420581e625cc4b680610f8e12e40f9838700e6229c0fd89fd133e089446e8161080611f4110831709fd05960308465068e172a0a9c1fb00e60fe445340f380e6229c0fd831d06820cfc0128ceb0dbe049448c89ef040a23d41c38cdb02a6159c2b180290a9618943ac88dd156205942af80f282a71ba4504863302a62372102c1fb19d61a1c6f68c9519b636ac62241fd8abe009a0fdc92d03f6211c0fe88f5003225520fec96d04fa230a0fdc8c312da0bfc49641e1854a0b441b5419d83f600a6014885c82af2a14504826b054e08a4113855902ae1cf20b2c02513121afc00280d1045a0e4c3bc85e081cb0cc454c40b5856a03940fc40a78d561a6203bc69d17c500b6188806e8053218c01680a701d621440b2884f033a01dc4258c39109a00a42b98dd5016a217a0b2c02d014e03ac0fe40a7833a21a42d081e110a200644128205109e1b64431807710960cbc00880a70faa0a3429b8164840b067403b884b005a219c102898883c301dc42581e1109e08541c08472842b00b443386bf033a01dc42583a1040b18ac1ec8862833b00b44338ab1109e067400c81fd90a2078603b82a910950676016886710a620940fe808d040a2142046c633060a102c6d48cdb080e103c521854908f606743ba87cf03c202341a7420580ee0ada0fec02d00ee212c075821510a10696034804f0bfd01de016886710a61f7c03b886901d621440d281fd040a20920fec1a5005a219c03b886901d6214442987df01d2267c4278727109a0c744fe818d098e089418881c10e7204bc06d805304e90696016886700ee34644344077805a219c0d2882500ee069441280e9133e213c36c801910a20f6c2d084c30e261cbc2c7885f11261c9c42641a58df200b443388530fbe069442881fd040b080423141fd8df20694428825d109a0c74016886710a61f7c2af84c7141206340fe8657109e0c442cb80a104090696016886710a60fec3ef840b19b636a427b886308f61f3c3bc8271024a12940d283c1109a0c744c88af51bda0f3c07786430caa082c4838b0b0772127c2f785db0d06103c6c786e1004d0696016886707f61f7c4298271094a213c1a286bf133e0c7c50480250c860692102c28b040904e614580aa805b00b409c884d04361c9c428421b90c604e4426802d00320f044124139805a0e2c42987df02720064412823510960c7443184c500460cfc1fd8d8310d2089411385a1046e2654398862b0c7e18e44ba830513e637b41dc840f09920efc6c780ad0b4a19341a44139805a214409c820d0976130443480b110be218c10d824504661f5210dc01102ea08dc31c82a30146215a09cc02d10a20aa4425831d08d100b6427844910a200b409c884d08a60dec12e8863091e01aa09cc8690052217c0ba86c510c6004410d402d8d9a1c743798dd70e3a1b7c0168575027a1e0c431402d8b0a14ec132884d064a1c74175813910960e040164449909e214c3ef812b004621a422786f10dea141c2a784a3075e1122227c12b109e113c37684e5094700644128401109a0dfc251886289cb121427c444f8256008c43485a10032209442786df10a61f7c3798dd70a9e113c387871301320eb44f985750a7a112442685c9009a0dfc39480630faa0e34272855688931a84192835d06be37b4224444f804621a42d084010a76161409e85a90c3a113c00f81db0a5201341fa4235870a08d2321c2110e590da624684ef06d10ca611980bf04e907e60fc8cff171e0ca42f046418a4236d4303463d908a00644a94613906a006449043938c260e4a303c0130c0d0a3e2f8828f0c5118ee3798dd70f0615d45b84619915622dc00c882a8bbf177c30c87d2882310444a74607801e1412208c41111dd08fe367860682cb0a340b2406f847e01ba1abc35700dd0a86656806e84330a8410c447d854211f2185c30b00dd0dae1b5806e805f00bc03742f185e201ba0e3c2a1038d0b36166806e85730ae4037461b8d5201ba15dc2bb00dd054e0a9806e8c332f7403746158d6201ba307c2a11a91005600a806e82d705ac037416782ce01ba0b8c17100dd10b6216806e87370e6c037460b8ed601ba1c4c38900dd182615087428c0f365c037413f827e01ba1dec3bd00dd180648f806e8bbf285403745d99d1201ba16dc2db00dd0d1e1a3806e86b70d6c03745c39b7a01ba2cfc2a11b85164e328806e8b1334d403744c5898a01ba0bfc17f00dd15ee510806e826f04dc0374133826601ba2b8ce6d00dd0b16162806e8ad33174037456596e601ba2abca4700dd154e303806e8a8f2a2403745438c0201ba065c0cb00dd14ce15087048a5f2894037452196a601ba28dcb2300dd146655e806e8a1b28ac037450993ae01ba281c9dd00dd01e603c806e85870b0c03742bd857a01ba186c30d00dd0226150808885230a44037428f851e01ba280c2a10c9513c631e806e89d318ec03744e58542192203fc07f00dd0a36146806e86230c4403740878542021a18cc2a106310a6e150829a853b0a8414e439f85420e7a26bc64300dd134e322806e85930b2403742cf859e01ba268c64100dd08f611e806e845f08bc03743138626) (ReplayFast.packedGroup 6 0x4de4a5810b116d038607180e1113504d62d389aa821f02fc11140d599e623ba058c61311c502b61ea88ea814b211441887db04e1014644788df0fe609c4474402b866e00ac3f080ad005e0144011880a80a30cdc01580ad005e0144058832f0ff21f840fa80a5084e1e5413840a58802019405240b188fe17cc244816910ea04f415a8284815b014401583370d2202b413c8874815b0cdc01587e1065e1fe43ca842708620c6c0c6842d0fa5029615d80ca80a30cdc01587e100a20cdc01584270d2a02940fe8874814b10c41de87d280a30cdc015831b065e1fe419988550f2a109c0c6887500a200bc25d880b07f60592028c32f066e00ac3fc833310aa11fc2f9843309121a5c34586f9050a02c40f983870fb2132c28e85b5014a05fa015c69501ea04dc06a802b08063774131800f026a02b412882a7005e0e1c02e8051021e050c15881031c762562087c0f50f720142056c13501aa00ac09b840301ea377400780ad021e1e0c477410f8d221a2c08782d0826b03540158137080603d46ee800f0afe2e0c5e784c111dd01461c3805d0836050c0a686170232149a015c0d5015a04dc07a832f005606240288251048d014619b82050d221a2c05680510e3214cc07a81370056062409a832f01aa091c25f83a702c2060c00784a7032e105460780a10155065e19780d501ea04dc056802b03121a2c0288691048e0cdc10287190a6612fc30b841a80a303d409b80ad0056062409a80d5065e091c1c3805083131a5c53f81950102003a0bfc29b097d014607a805d03a6050c0a68545036500ae07a8137015a05fc01782290bc608a40cb813500a203d409b80d5065e1a4434a8629073a06240c58545005600d401b814d0bf6273c032894e8453065c06a88f3026e0e1c135892a832f04d407a8137015a05fc4f74135826e0c6c197820501aa03d409a819680a3081406a832f063601440cbc8df0fe6223c479818d11d1014602880f5026e04d6128813480a30cdc102853301ea04dc056817f0e4a12fc028848d090603d402b80751b62160c2d58733082a0332028c0510bd9035606a822d0aee15f40078333040a02b409b80f50d221a2c0cb8228845b0ccc1028697015a04dc07a868b0d2a29fc0ca8081006a00dc03a800f045a17ec30e8349053108b634b8a7f032a020400786910d1633cc114c10f005d035609b80d5080603d46ee800f080208a40178cf305a21e0a114c13701aa100c07a8ddd001e02b40bfc6910d16043e13283de81ab1004056813701ea1a443458695021e0354017410f99e6008c08740d584ca08a2056c333065e09d4200820501aa067c151831b015a253c173896a815b0c6c199820501aa0cbc13a8401033e0a8c15b80f5026e09943458695015a043e1588920815b0b9c40e8915045a03d4173881d0b1e05a409285870b521694091895d183a2b0c0878ded067e196c11280ad00ba05fc0558145001e156c2cc42e7894a163c3198a430b0e0b045578270858310ac26c8904856f1fac45688c1031a22da151c33304ea081414cc02f032f0c142008a910349035613a80f5026e100c6ee800f024a065c01780d505322f3c6794299805e10042bf821b85a20bbc679419781ea04dc2018ddd001e1a4434a826505321c241518197032a062c376839d0c51065e348827901ea04dc13a82050666100c6ee800f065e0c6c01a803700ea1d6c0558197042a2abc450833f0682253c45e890d01be086a151c0f5026e09942018ddd001e0a64384869104f21a5404e80a5052a137c2d986290dda18e40ca88e1124d09d609b80f5066609d415142b589822e0a128c25107610aa60c4818b0a7602042c142a784ca1c7414c4275870e017413a42a38546238a14cc69105310a8e34a82b111dd0a664c286f084eb05340a1850b19c509ae2928a5e84cb171c128c3971ae5091e4478de311e508a62ea8712840b01fc09b80f503160e7472781e1802a08f4163413785ea081409b81e103ea253c550896a83c304dc0f08228846b22dc4a9880912020942114c0f500ba09140bf82450a0208da0bfc081088504de0f98695026e23bc15888e2826f078409b81c1158504de348813702fe003a0cfc88b033e229210ac4a51835081603f820483c30bd434a81e10d16036c0ed4205847a17620fdc6b90741078602882f4834b22ac01188b682a718cc1d040f383ea00a2039c2e7015500be4aa802f108e07ec03982c080df134c21f402f8b6e01cc453802f03f60c74496806f11ea0e1c1f4838280df03cc037897303f620840cc88dd12aa01cc45381fb063a2464410878d068209c401480d70ad2153c01340f380de25cc01781fb123220840fa82010052133c47a406f92da00bc03780f309a2255431c863f097207ec03988a7063a054c182848511ba0d0420780d701da070417c802882a727241e640f380de018437a40918a460692037c02f03f601cc4538a2d07f22552017c95501e625cc4b6806100e6229c0a984390bba00a404881e102fe18040f98311005e05ac0378446812301cc45380f312e625b40fd815308721774014809100c22464410816511ea0e1c0f982050f8e2f3c2a784fb16f2035c4af87b909962e142234165863a08a419f415380e6229c0fd896d01e625cc18e89191042054c0148165042a23d4116c33f07f608a664a821b9bda)) (q (ReplayFast.packedGroup 6 0x9c03d84a51a4200a400c8003006a026c18e8aaf012e20c45fb8c35118e00ac06b854f00eb05f428d8074812f00240d380f1025634840148401000a153c04b84711bda144a002c46511ae1044162802b02fa001204dc09b005100d64ba8ac31b060c141fd8687035216f42dd8c35013a1fac25887370e7a0b943e1879d0ce200d431a843a813b129418e8aaf02c9001623288d7082200ac46b841100ea1f4c07a851a80070c84004807b1a4200a419f8227013600242528321067e082c1ae83ad1616069c108822706820014001812b00f6348401480190d0e37b42988c9101ae1be42c784a509c6164434187510c1a168438c80a1098a235c39f802b00ea0bd46d98e171bc9026e45e88a90ae22fb203dc58f0012129418f8a8500460fec3c5802f00f6026c5578301013a04a44ca820b00ae081a04ecc35115a16ec6c9409b894a1e2c1fd8249133e00641aa86ad00b2020408d84fd1c560c043b18995199e0caa040c0190d5a0164095899f01ae2a14112838b1a4200a4104822700fb0dfc08d861b0d2a01f43e9805d05b6066a03ec46515b20ef203dc009004600bc252899f01ae1e2c1fd8a85063e348401480190802211440e89150baa0c0409489950412082c4b5805711821ab41bf811b10ea188c27e813300ba0fc429382f50299015e1d7835c804300840138a39114900d65bc869b09e50086010888d001200644148485030d0086450802104ae009c26288a48043002401388a5025600644148401006a008445087c700fa0bd44f68b9d00ae154c28640578f8e0bd44f68b9d0bd212742a78bc10de200ac16880a7087217ec040807b0e16015a040c39f099901f609587c7003220a4015809d00fa171c078407d899a36d414a8b9c80f70e6414b82e280eb02ac2e3874a804300d40048019105200ac01388a5025601ec010809b02ba01d45f88cf30b8e00ba03dc009003220a4015812b013a01d4679802f0b8e133414987f880eb1f1c04382c50ff100860048019105200ac01388a5025602ac03c807b114200841d4816103061272010c0350ff2009c4528009003220a401584010bd60a5c04f8013043e0f741e682af00fa36d4093870b0e0e085444e83ad01ae0c145b7840d0b76344c01040578c5217c421b403580120064414802b004e229407a812700ae020401a8075006e2e743ad8cf3005e171c5f884cd02ba1da202bc00900ae03c6011802e80af002400c882901ea009c452802b024e04ac1fb8009003220a407a8027114a393c0e3800d005604ac13080570d5a0fac4fb8bf10a66189c14a81b701e202aa02bc027114a09840048019105203d472781c7005600340958057099a14cc3138295015603c40918d570292149a078c6ab0e3205ec34c40a796f213cc44e84e1014d015e44582150a9e002400c882901ea005c0b483ad0b8e015c0f1803f087213ec5bc84f30d02139c233835f01e20b4c08941e3848a22820e3c009003220a401580f5025615c4679802f02fa0bd42b582b904c1009e004855f186a009a08acd63020d02de18e84a51cf609ba004c94f1242004405b802f0b420ac408a81e316aa00240e341e39242253c00882b1016e00bc2d08099038f13543f04115929e248405b802f0a2e096421e84d70952071c41d806908da0e3411a8524801302dc01785a1129e087419380991242004415881e304361004240822f0c061a6408a853d05f61f8411b85f90712116422d84570a020ca418c80c3019227b40048257896600a2117c0b7005e16844a7821d064e026449080110562078c46882fb0fc208dc2fc845b06520bf447d88b71a621cd414e82bc843b24844a7801105621d5a10dc0b7005e1b644a7806112a61b5436b8b5511a2248412c862b1311066e185836682fb0a2c13d40cf8d5a0dfc117833504ae1c346bd8014816f253c10d80cf1ac202da067ccc1043502de40489010436033c0cd81c508021b7c37c872502fa04941d683bb116e12b410e80b70051087619985210c820bb426b85188337086c36f86f908021c9410e40cf84da14b205dc3bb152210244c88af51216241c05d80cf004a066c16a820b078509b6200821b0dbe1be4392817d0d721a741e088b707762a4433486fe8437253c10d83bb116e0eb44a9827511a21be419986d308a6144424387550a1e0da413c84ee843725d4151827511a2254c10d86d30802253c13681c505321c84189834711fa0b32151c27511a2254c10d86d30afe09b210dc9530546100437c821a854700a467984a105fa254c13a88d10802183c14cc6f90b12164c0e2857b05a21c8213cc011095a114c33080f705e60f9c1d5427592a6253c1da8975098909ae195890484cb161c0174263802a170a128c395070e14e2120c555124d06e61c381b9072a14e20dcc401138e09741c381fd040a1be44b584c1064606e40a58926840b0814014825d117a2284116c31d16fe253a102c1fd04ba22f4450838703e6249c10282299a32253a102c31d07d2077a0fec25d117a228418e8815121a00bc25d896b03fa07cc263894e83fb00a417584c3114212ec4b58567162e253a049c0930cad05de3488b0282a30904588406d864a01b40bb815083eb0c4416341d3832a00a20d9c95d016623020cbc57900510626281831115760b1a0bfc6890d261b141fe41418282076a09ec63d11e5) (ReplayFast.packedGroup 6 0x25ac4a9840512ba01a41c688c10d42086c29288a5063a012c479802302260d0406b80ed01e602dc0a281ff064d012e034838d11820e1c10083830296040c025824f1615012e5a58cd5046621d2000c96b002224ac235895d108a012c452804511e609f4460895302161a7c00884e301d22ff44f1897b08961134063879f02261e6428a843b07962c2c00083d08097004412184790bf208dc09e838104e609dc188845b0096140210dc92b12d6004410d846b12ba087c422869f008a23cc13e88c10166042c089832708962d244a9421f802211ac4ae8069071a26cc4608003016623cc089838705f62d2a10ec09710e9086e495896b017e0044158887484230114296410784ca041c017416582d6059405542098c0e2dc2103c105024e061a0fbc96b121a084c46b41f5891a058411083a9035a0a6c5eb818e83e70e1c0d384248347068c37b41f180f200a20f4c58f06f9026e146809b02c20ea20e6c1a30399079e34c8e630749017e02f80f50299079608b8702819b019c26d8079019904d60e0854d026a37a402341e389b603320eec0ab002a1caa0e6c19716e1064622580a312f623aa0b4c0f5101503f60b480fc820305a4080408982d20222042c169010900a60c880288327064c014418f831e00a20e4c57f0051071e2be8028838315dc01441b783ca00a20dac1e7005101e603c802880ff01fc01440f581ea00a207dc0fb005106160c28028835b07dc01441a983e200a20d3c1f30051068e2c0802882c30584014415f82be00a20aec15d0051066e37c82d0832b1be44f7418b8df21982017c70f005d061e389802e83071c44017417d8b5200ba0bdc4c3005d026604c802e82f30fb4017416d87de00ba0b5c3e5005d05961f1802e82930fc4017413387e600ba095c5ad005d0286050802e82530f6c017412787c200ba08bc3eb005d045638e802e8227168401741118dae00ba084c6d5005d041e355802e820b1ab401740f18db200ba06ec6a708b9034e23b81a280b72f1c02d40cf885e190a00ec045003902f6030863a814f10bc2f2406b80e201aa04fc6b90dfd00c61c28030813b006c0fa409b866e185204bc011176502061bb835880fb173417840218aea008203dc023001101d600488e880af1afc1d7831d094a015c1af80d314b501c608d848709fa114202bc05715620a1a02ec1e90051011e2d2802e808b0064004403580120064001846e8057141c017402786ea0cb41e981ad06d900862608108800f0c7c25281cd133d00166c183fb1ac60cfa001c009004e00842528003007e03c437c805d00f60014022800708ea11dc5fb88ad067a2f945618ded090a19743654007801201141fd82271b0608940958d210052100400380351642186445e88a90e8a00ac3e38bff12ea0c143438071075a36d40bc8bb90a9e18343ad843907210116022804716161faa003c4a5063e2abc094400580f6089402e8009004200fc078812b000634840148019000e00142e081c900ea026c040838b071e22f422087c706b60ce203ac4a50b8207240da85bf017a006418e8aaf0f1601d448383b7077e13243cc876305be2de4249843a80eb082c23883bf076e05b2002c021000600fc02e807b000e0024690802901e204ac200854f08ca0014252831f07f61e2c5578301132a082c02b88bc800f0024078812b1a4200a400c842b0fee001c4188bf7186a22b426c80d70a9e325403a88c706020ebc3b18113121501ee02e8009004200fc6908a8500f62bd404d4075805601d203dcd211b060fec57a88ad0fd6027403d405d8012008401f80f100060064356805900fa01742a785c115e2070406b837f023630740818117028501760048d21005201740788a8502561004002407d807e0084001807c810306d42df8c1d16de2de408880ef09262be203ec225012e0174004801901e21ab402c812b094a3484014837f0236033c27e8e4b183a0b040818a350102153c5b780d700f902061aa800901e2006404f899f0102184204fc401001203c469080290256001204bc05d001203c40958d21005210040e485c10a9e0924002405d8012006407886ad00b2025c02e809d83922b0a04bc4a51c96046a02ec01901e21ab402c805d0856136408d405d87f6360c00c80f10d5a01641aa8d2100f6089c398876100b901ee19f8321140a1cc43a48107081e101c0ee83bf05ba0ab201acc95006900fe00480270042000c20080eb005e01ec48a881d003221142528d21005200fc46d831f150a0c0412483fb0f161d8c4ca820b00ae230402ec111183a046a01fc02f0baa00ac51f82c5012e05f4640887505ea01fc11e805d0552393c0ca803f02c2098c257858280f7245440e8019108a360c1fd81650252230446d837f023628d40818c1c800700240108d210052009c00c84010b1e01ec0018845103a245446d80eb0baa00bc51f809712ea0fec1d681650e261ab4460409780560b1439d817d190221d41f782f500fe062c1cc81e0806b2bd434281150475000e0048019004203c400186ad00b2009c03d803512ea0eb41bf804d01ba041446b4035801200846908029003203c400186ad00b204ac013807b0b1e10040028581006a025c162833307d614842eb40978132342201ac5790d5a122c38c88d71a1232741f8828f05ea05ac4e540038012008407886f90256))) (q (q (ReplayFast.packedGroup 6 0x2e021800b0e4e002400b88a10086002c12e83d71081002e06a800a808722f400480171142010c16b8840808722f400b801d12d6002c10280171142243440a80bb11dd002e032804311de05ec005812702f60dec12e81ef0e72096c4f58177040e09940904043924e019400b88a1008a21041bf804d0d92089454288d7022e010a032c8bd002e228418e800900ca31fc4204065917a019400e896b0012243440a84ce8067262431b862f02ad00264a78017114200744b58009121a205413840098066005c001800880df08144204065803a25ac00b820511dd00ce004894f0066007468c896a8067253c4778009003a25ac00b88a100ca00cc57588d68067002400e896b129e157c00b88a101e204a401988410e7e2e9469182250c5612f418881ad036a04e416440338aca069c04d803280af02640c14009802e228402b8045108200744b5840100120354037808b11ae0c7c35f8081117a005c45080451082129440a811b09c61a0c1a080ef01be033c19f408b81e603c42b2809b011600ca04dc0f50fa500ce01981d2811707040e38de505221f4c1d3807f02ba0782037c40101aa01bc46b8081117a04cc0a480ab008a21041898b1e8103002400b88a1003a25ac4868815004101be20080d5008a2104079816d02f202ac03c8313021a1c5a02bc8ef033a253c477801d12d6005c25e88a080432bd402b80ef133d007600e88ef002e000c00b88a1003a23bc02288410042235c18f806f117a249c54986c8804300744778cf3008a2104010806f80de253c00b83f9114101be00e88ef19e607240158c2c804322f419981e4803b005c450890d102a008408a84c1003a005c450806f117a0974420872711ae022c4cf406f802e228418e806f0101022e09280170e7e2282041c61f0c3a0aca040c841070e020400b88a101ae03d44fe87d3044a0902040c8410042045426080b3070e069c4ac87b7124d01de19b809a80e705840f8802907620b0c1d34021802e2284486881500e601dc010801d803a210412e822d1179008601088bd06f6002c0d681b50bce020a010c07700e602cc4ac80210102249c10c8041814605d4063804101b618740c54081804213c42698de50da208d203bc94f002e228403b884101d2020445e872704cd020603b8841002e35fc450402781d2042c0138ad7112501de00b81fc80e7005c45081b90152210445e831d00df1ec44a7406d83922e0a006c00d053e0782031c1290305009e0748b6e804332a44a780211bca068c56e88d7002e228418f8b7e80431b44378401780de020403188ef004e25ac03984c107020ecc04588d701f2059405488bd04a221041d68d850042243440a80771bca1b3c4a786f301c6153c03680170fa501de037808100c623bc013896b00e613041c083b30116235c07c8165015222f435083ad121a12446eb8691069a035c4a78dd5050201dc255815503da094a037c02712d6018c47780730982008411f806f1bc9022e3698b830c122b72039c0730103018c4778d851aea05443e9407380c623bc48688150102253c039884101c62dbc49389590172047445e40818ac2253a013c027108201ce031825111dd009e03188ef0702009a01cc0f10226061a019c07f0fa5009e03188ef004e22f4493836306e1009e013823100662a9446b4027804e243440a803906a6035c6ba865f129d00e603980390fa501ce0198dd111ad009e01988d71ba2009c4f38d74804f018c477802702f600cc4868815129e1ae42b680e3165e18b431881c3023e13d4629853503961dbc097808b015e05ba019c02700c623bc019817b00e631944a740738d7e387c03188ef003608e41888d75017e09ca019c027162a018c47786bf0dbe0654558801b04720c444a783a10c560b3c0c2807902ca106a013c027045200ca013c0810066018c4778027117a041420e841f01922ac446b832f01e222bc0398770820b1a8403188ef121a0eb409488d70d7e0c9458a898919d60d7c31b81a0810300cc03188ef01020414094816511ae0c5458a81ad0849041603188ef083a107c1868543035606d458a88d7065e03c41d24027824e041401340818066018c4778081117a2c4c0b381b5035a150c24b40818066020446b89d3154902160d680aa8103243440a857300360d4c06b894f0f8236fc2af849b0cc900ce03188ef0102056c0198311084900ce03188ef033a080c0d7801b0472027403e8033096e02120adc41d083e0c3439c408180c623bc1d98081117a1b7c03188ef01f205941d881f7129d03e6101858c8103018c477808108a6009a040c0630e9e23ba031c4010822018c46b838502b62a92031c0f900c6121445e406388020354208832d020a0de4604823b080210441968c0901aa052409980ab00c602043e9423b957e1f4a117c0f102da08ba0a5c0f102f2052a07cc4010476104407c87d3070a182a11dc23b008a210211dc3850bbd08d637886f31bae13c40cb8de4845f05741d242218d2a2ecc5c4421f82fa185a10ec3370ff1086e02288ea820f004408982370a0202640848041020e11420a5c28b0745012e2258d3b028900064b580111256086c02588450002093c05f804d1182052c45283ff12ba147c0ff854102062c2a0ffc2b10869052e0258001017e24ac10e896a809724ac4b5804b136602fc10e404b9256) (ReplayFast.packedGroup 6 0xc7408a80610022375c0208139020a01246908920809304540308dd700261bcc0cb800e808300440b68013008234b41a04041802205b400983870081004e08a80611bae044c0bb86f300ca065c0318419002605442188269029500de0048037004d01060428657022600440b681af00d20104080814280830454030812302d606ec0c3403791361f9c448811500c2375c01b856108aa20a444a889b080200440b680c116f210e406a814b042e03e4244403780c205dc37981971739009e0048085004e22dc3f588c1006e222a01ec1af116100de0298040804f002401b803d042a38ac01380490002014e2af8c3504e1009e0428053008225743be80a9004e2112042c1130142036a029c8a5113a157c5bc84390305012645288910abe15bc6e68b510b9e1e6c2d8403d807a2a84000403d842a00f4024818b0c56014c3c6800080a700042af84bd1a46069c07488348093004415980a1000201063c68085097900f64528895029a093c0c2862b03020e84045867d16f500de4a9889b063a202448082150012044c01b894b007a2bd46758341004a07e412684eb049e112c0a8403d92420c444a588090802044c008802d10762ba409b8361049e0b84086815103b6014c225845b0c9a33ec0968413031207642de862b061219c201bc809120200dc06c80b5107500de18e818501e204245aa8921029a2e340454009806e002403a811b034a02cc01188eb0396238a004c0370012000c44780751a4200f407c80f5101500f60308155033604140e686f2806f00dc01dc3811b0a047c71881210862052a01bc009008200f40718105006e00ec4568bb90a56012445c81cb1161012634e85950d462ffc115844d0c9e0b2a01dc0410166068c08280e3002200ec69080491682065c49181a7070e05b40348a67010e19ac07c87d8810f021c055815f00510126690801102ea0aac0d78387152a232c0cb81190c2e027201dc4010126012201bc009007a068c08280e30082018401d882b11162ee40748d21032e267c4548161012a0c6c3018343044a00dc0a5403b801200f40d1810501c6010403080b3025601240db8b411a4203a40cb89fd133e08944698161012a052c3018037807600dc0c9412b807a072c02088951afe20d2020c89b06ca01040e58920816b06bc4904041916e0c74549815480130024020807b11e5010601f80750d7201041d0403f80ea00fc47988df0fe6223c35c8271074218ac0c240418c56046a004c041016a002208dce3102a900264958009023502d635c8041016a0e84319824b1a5102d615f804182d202d4000862b00221ae41d08041124102d605a81af025502d60b180b512a6211446088a501d227f41128154816b1ae40a98901101202d444d416382c6061431580f10212070c0fd8b54831706ac18881b90311058e0b1816986ca34640d94163891a062c095c92b1a32248208cc6dd09da2e8c0f581190b5e058c0df409d82d2097c095407382c201cc0d681b5076202720e5c0110081071e00881ab00822b2a05ac271016a20ea04ac1f502c202520e2c89b114a222c109888c83731dec167418b80220acc0a682f70022062c159415d80c206e20abc0610dea04740718306807b00440aa8157007a035206dc0db02b9070e0788109184106e60718105060d03de11180f7058600a20cac115032906de0e7882a816b33ac05a407f80fe074a035c45306ee01aa004c221001106c60ff8008835f10140044107820e0022038c071001102f605e800881cb039400441ab838a00220d4c27d001100b601680088347134400441a1898a00220cac2a5001106261cd8008830b083c0044183885a0022035c06b0011025e04b800883030a84004417f879a00220bcc3c9001105de3c1800880c301840044171895a00220b7c38d001100c6018800882db0ac400441698cf200220b3c5170011057624c800882b7121c0044011802200220a3c1470011055e0c0800882ab08dc0044151864e00220a6c4170011052e25a800882930d6c0044139995e0022097cccb001104ae1e38008824f0bec004412198a2002208fcc99001104765e7800882372b84004410d8a120022084c4e90011041631c800881ff17e400440f98466002207ac245001103c626b800881c718fc00440d58bea0022064c5f70011031e004845304fa0dec03540c580121ae41218a53046d00e6094803881832274049c09311290196379819700c902ee26e85d2815f05a405740b983a601fc28240af83a601fc405409d81560a2c1d3409393a2108c29180910076024a03ec0a3078a16e44e1817f03d1006e00d8311070205c4212812902ca01f406080c5013a18840c4401f8226007c04c81da8153069c452825d070e151c46083ad02ca241c127852f0aae21d204dc31103e5024e0348093029902160da80848127346c30b809280c703c40948063030e107c20e81b10b15022e08984ed0256028c28e40818206144203bc1a9036e02aa022c61702fa061a01cc17b0072087c022406f81fe074a032cdd70671015e1888044807305ec01c4045833a1082021c1130212015a00ec89d11a60e1465c8aa4802b03cc117814b002a02ac03c84db0e2d005e2378844801703c403b40098086005c00e896b114200240058ce900dd010e00e896b0012002c2b388ef03aa075c2e2866f081d)) (q (ReplayFast.packedGroup 6 0x1d41fc81a100ea044c030888f001a007418284e3080e103c1d683b703a2061c2c7845e802f018407186ee800f00140008009000e0654015811300c200440428dd70e72005c00d816b02ca185c0108139020a0ce42ba86f2804305b4044806703c5006e015811300c2061c0218047067100660278018802f00ac0308129008a1082004c215000a00040d0800900ea008c44780750046238c0d2831d00ea008c3f986df002205b4009800b118a0f143d88017012223ac271828306820344077827f050212ac053401396fe01d2005c01102da059c03081c9023a2e0c37a828502c2180c24483a501f209543fe81350d121352004c0050002001c2608009040208341c3800b1162001c49088cb064a2dfc44a400b802205b408081de8013001400084c100c2375c003801108de03840048139020a002c4458bb9133e15d45c188a88017001c070899111290026003846f01c2130410a80090016222c4cf8b171152153c5c1400b800e03844c8800b111a0ba4013400b89822b745c18575042d002607088b71322226a003c4c100c2072437940018002001c0088e3101fe00a400280070016002403a811b002238c407f84af0872004c2b68b79015a006c10480830161006e089811109da039400c80b08027002408d80111c6203fc25781130026140404c84d50162004471880ff012e10c2009c08500ba046c0088e3101fe12bc089814904120704009848901f601fa009c11b1c62004419880bf01ed002608d80111c6203fc257817b0702006c083866b00121402005c001018a001e009800b000e000400280210f1a22da010c3f9010a01d439c89211322035c696838703bd004e000800b00f6001c009807507f222aa009c00b000e004c490801587f222c2009c00b000e35840168c651a5a264445b400b912a22943f388911116001c00584cf111d002e44d856d169a226c016882901c20c0a004c1650085001e00280070012002c0098001112a085409280751162238c3ff88f7063a37b457a83fb132236a42058cdb037a009427b859d0f421d8c105844d09b20b7a009c00b000e02c2006c30f111d002e0028009000e05ec01c800b01362254000805512421ffc47b818c801700140048039000e002c44a8055000200e4019400b800a00e40bd808500ba0c440d5813f031605ac0b280f1021201e4163800d026207040374009800e002403d88e28013001c004892b1ac20e1c008831103560d5c56540098012001c002800b125601540ce8033097a2482005c011111620a444683c502b20aac0ba889c800f085400280070226021402e801300ea005400580550062149403481af0002008401b80508043015403a80210fd6325c45c84e3068203bc06f8683019e168a010c0750082008405b834102a2035c0254021901a241401088d280831fcc46288eb09c60d0407780df0512033c542403180aa186409e80750f6220bc41887db004220b2005c015010a0044018852500d206bc005800100ea085402880410fd622b4138404180ba0c7401bc1250682035c0a2808d020609aa005c0690a4a002c0b685fe8063005403a8619063a00c43d880a4806301d40058019002a186418e813d010a01742148031105e20f41a0840b0f16035c05c8da919b6153c2a58b5716f100c618e87b100e90066089801104ca028c0d8808e802b01d4008888f033e222c3f388a5003220a40cc888d002a05b410e4013800a001c042805d0082000401c80130c6600c402a803380661ec441887db031900ce480880900662342018c9891119004e0bd831100ae03340b24007800a00c401b807b1156237c3f988f3002623141e28051000d004e01b807b11e6091c10a801301e601441c480ae802701d40088211092a186409e88df0fe60c7435c818d002623ac0b681c7030900de03a80eb111d00c6002819d008200240188055006e22dc3d8882a806300c44454041833a0e1c292806900be17fc07c8554806f00dc000803d9ac212f201bc01111a220ec1e28d25129605d405182d88063223445288910802085401881c5005900c635c87e71122226c4148013004f01f444e401389c6042c44981591692166c1e5844d00b61e7c073867501b9002600280091ac20002004c19d0802061418880f102120004004818101962d52004c1c100e50016013800500260024089803100ea1584718814b08722de401b8619007a22e201bce31029610e400880750ac2018427984e101ca26dc218809711c638144654031804e0014009800902260cec01885fd0c3100c60088e3101fe10e40d080750d4200c400c848506de20b419789b706a213846334031888a238c4178075012e0102013c005002638c401380111c6203fc014c385006202fc2188097028d009e03a8011004e04f2002c01300ea0024001888f006e348400188e3010a000c4478215022600440b68167115601d4024882f035e23ac0028b79087205cc0a5400580ee0684455831d0fe6237c03a854f0aa2157408e8b71010e00a4462800507f61e2c2d184f7044e034a014c06102c2180c3028029031e03e405f80c30275012603a80418322054405f880a806f004c00188ab111e0c743f988df00ea0044479818d0356009e07f80c9087218ac2af8b4f0741004e01d8009004e00dc44588b7116200440b68d21002500de0048027006e) (q (ReplayFast.packedGroup 4 0xc196801506f238c41a5401580060004006c32d08a601340358377029a2ef2001c00100060016038806902dd000e00380b1000e01d4006813d000a0004001800b094a01d42298011009a056c00c844b015a38ac5a4842904e2040c0d5800f06e604cc0ee400f82da34c2001c00700ea003409e8001000620bc026814d0a7d002e229801101420502003c0c7000100161088007000a01d463288f2800b001c002892b18ca2482003c211000e23cc47180010422223c03a849501d21a744cf88c5066601340b8815b029a1934225821b013e00265a483ad0101001e003819d000a2254495803d1241001e00080c7007d00160d48001800a0004003803b00c20684718811b0296038c0828009022600ac042800b053a00542188097001e15d40238187131a053c05d40159c620044198810e80170cbc5c1857502b900260028001000e00ec0d2807500460044222846f0012231415582e902ea02b2004ce3100220cbc0978351012e03f40054007800a000400480070056005c08980610022021400a801b07ea26340a7817d005e026419c85750ba6174426e816d08c2122407c814a802b00ac0368075003a005444a401d805601b40d08075002e044c030801d111622ac0768305080e0d041d6831b030e010c0238306803b0064015806d0716) (ReplayFast.packedGroup 3 0xc00080050019000e0008005000e02c40018035000e223c00580751a42002401580bc8013001c0008003006a223c005804d029a02b4008815b001e112c0b8864d00ea1294009867d00121bfa005c00108a6000c02c80b100ea000c00084530022005400b800b003201340ad816d003e003c14e8179086a049c111401980c2114c0088333022e079c26682b30b3e053200bc4a500ea03a446f800300c21b7c00084530022005c0e4899f118a0ccc0bc815709c214ac2768ba917fa079c38d83ad0955005e03a80e900060004229899f118a0ccc0bc84e103362ea42a7817e802b01840d186f502aa153c6d240038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368967 : (runProg 6 (evenMask 217) (s2368967,get4 s2368967 0) p2368967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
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
  intro h28 h30 h44 h52 h56 h58 h60 h64 h73 h84 h94 h106 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2368967 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3916 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,Z803,Z1606,(R Z2641 u116 116)⟩,⟨⟨Z291,Z4010,Z291,Z291⟩,Z1028,(R u101 Z1891 101),(R u57 Z2928 57)⟩,⟨⟨(R (R Z491 u73 73) u106 106),(R Z4085 u106 106),(R (R Z491 u73 73) u106 106),(R (R Z491 u73 73) u106 106)⟩,(R u56 Z1191 56),(R (R Z2191 u44 44) u171 171),(R (R Z3234 u64 64) u191 191)⟩,⟨Z685,(R u84 Z1431 84),Z2375,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3937,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z856 65),(R Z1656 u94 94),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z327 71),(R Z4028 u50 50),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1076,(R u37 Z1914 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z541 u73 73),(R (R Z4105 u36 36) u106 106),(R Z541 u73 73),(R Z541 u73 73)⟩,(R u57 Z1244 57),Z2256,Z3306⟩,⟨(R u7 Z716 7),(R Z1494 u94 94),Z2408,Z3645⟩⟩,⟨⟨⟨Z88,(R Z3954 u50 50),Z88,Z88⟩,(R u84 Z904 84),Z1754,Z2797⟩,⟨⟨(R u71 Z362 71),Z4048,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1109,(R u37 (R u7 Z1973 7) 37),(R u57 Z3116 57)⟩,⟨⟨Z591,(R Z4123 u51 51),Z591,Z591⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u101 Z2311 101),Z3351⟩,⟨Z758,Z1564,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3753⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3973,(R u84 Z183 84),(R u84 Z183 84)⟩,Z958,Z1855,(R Z2856 u120 120)⟩,⟨⟨Z452,Z4066,Z452,Z452⟩,(R u7 Z1146 7),Z2064,Z3166⟩,⟨⟨Z635,(R Z4147 u50 50),Z635,Z635⟩,(R (R Z1365 u28 28) u155 155),Z2342,Z3424⟩,⟨Z780,Z1586,Z2487,Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3921 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z811,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2645 u116 116)⟩,⟨⟨(R Z298 u69 69),Z4016,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1049 u5 5),(R u101 Z1898 101),(R u121 Z2937 121)⟩,⟨⟨Z499,Z4089,Z499,Z499⟩,(R Z1203 u20 20),Z2197,Z3245⟩,⟨Z696,(R Z1443 u124 124),Z2379,Z3522⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3942,(R u1 Z45 1),(R u1 Z45 1)⟩,Z881,(R u37 (R u1 Z1666 1) 37),Z2748⟩,⟨⟨(R u71 Z332 71),Z4034,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1088,(R u101 Z1934 101),(R u121 Z3036 121)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z4109 u36 36) u51 51),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u57 Z1251 57),(R (R Z2275 u106 106) u124 124),(R (R Z3315 u120 120) u124 124)⟩,⟨(R u7 Z725 7),(R Z1498 u94 94),Z2414,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3961,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z908,(R Z1763 u106 106),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z368 71),Z4052,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1124 u94 94),(R u101 (R u71 Z1999 71) 101),(R u57 Z3124 57)⟩,⟨⟨Z596,Z4131,Z596,Z596⟩,Z1322,(R u101 Z2320 101),Z3375⟩,⟨Z768,Z1569,Z2464,Z3757⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3979,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z998 84),(R Z1868 u116 116),(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z456,(R Z4070 u106 106),Z456,Z456⟩,(R u71 Z1161 71),(R u57 Z2076 57),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z652,(R (R Z4153 u50 50) u51 51),Z652,Z652⟩,Z1388,Z2346,Z3443⟩,⟨Z788,Z1591,(R u121 Z2519 121),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z821 1),Z1639,(R u37 Z2706 37)⟩,⟨⟨(R u7 Z314 7),Z4020,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1058,Z1905,(R u121 Z2941 121)⟩,⟨⟨Z514,(R Z4093 u51 51),Z514,Z514⟩,(R u84 Z1219 84),Z2214,Z3259⟩,⟨(R Z702 u94 94),(R (R Z1470 u30 30) u157 157),Z2383,Z3609⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3946,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z892 84),(R u101 (R u65 Z1692 65) 101),(R u56 Z2767 56)⟩,⟨⟨(R u7 Z336 7),(R Z4038 u36 36),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1099 u150 150),(R u101 Z1938 101),(R u121 Z3040 121)⟩,⟨⟨Z575,(R Z4115 u106 106),Z575,Z575⟩,(R u121 Z1270 121),(R u37 Z2285 37),Z3319⟩,⟨(R u71 Z740 71),Z1555,Z2427,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3965,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z928,Z1813,(R u56 Z2815 56)⟩,⟨⟨(R u1 Z392 1),(R Z4056 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1129,(R u56 Z2031 56),(R u121 Z3137 121)⟩,⟨⟨Z602,(R (R Z4135 u51 51) u106 106),Z602,Z602⟩,(R (R Z1339 u94 94) u122 122),Z2330,Z3385⟩,⟨Z772,Z1577,Z2473,Z3854⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4002,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1017 84),(R u37 Z1879 37),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨Z461,(R Z4074 u51 51),Z461,Z461⟩,(R u71 Z1169 71),Z2124,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R (R Z675 u30 30) u142 142),(R Z4161 u51 51),(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,Z1392,Z2351,Z3469⟩,⟨Z795,Z1597,(R u121 Z2532 121),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3929 u51 51),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z833 u145 145),Z1652,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z319 71),Z4024,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1070 u69 69),(R u37 Z1910 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z526,Z4101,Z526,Z526⟩,(R Z1232 u120 120),Z2220,Z3263⟩,⟨(R u7 Z707 7),Z1487,Z2392,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3950,(R u65 Z69 65),(R u65 Z69 65)⟩,Z899,Z1712,Z2784⟩,⟨⟨(R u7 Z341 7),Z4042,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1103,Z1957,(R u57 Z3106 57)⟩,⟨⟨Z583,Z4119,Z583,Z583⟩,(R Z1282 u73 73),(R Z2299 u173 173),Z3324⟩,⟨(R u71 Z748 71),Z1559,Z2435,Z3745⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3969,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z947 84),Z1846,Z2845⟩,⟨⟨Z443,(R Z4060 u51 51),Z443,Z443⟩,(R u7 Z1139 7),Z2052,(R u121 Z3144 121)⟩,⟨⟨(R Z621 u5 5),(R Z4141 u50 50),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1358,Z2336,Z3412⟩,⟨Z776,Z1582,Z2483,Z3872⟩⟩,⟨⟨⟨Z287,Z4006,Z287,Z287⟩,(R (R u84 Z1021 84) u116 116),(R u37 Z1885 37),(R u57 Z2922 57)⟩,⟨⟨Z480,(R Z4080 u36 36),Z480,Z480⟩,(R u71 Z1175 71),(R (R Z2142 u58 58) u170 170),Z3211⟩,⟨Z679,Z1423,Z2365,Z3491⟩,⟨Z799,Z1602,(R (R Z2591 u116 116) u122 122),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3918,(R u1 Z10 1),(R u1 Z10 1)⟩,Z804,Z1614,(R Z2642 u116 116)⟩,⟨⟨Z293,(R Z4011 u50 50),Z293,Z293⟩,Z1032,(R u101 Z1892 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z493,(R Z4086 u106 106),Z493,Z493⟩,Z1196,(R (R Z2193 u44 44) u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨Z687,Z1432,(R Z2376 u106 106),Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3938,(R u1 Z42 1),(R u1 Z42 1)⟩,Z859,Z1657,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z328 71),(R Z4029 u51 51),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1077,(R u37 Z1915 37),(R u57 Z3011 57)⟩,⟨⟨(R Z545 u73 73),(R Z4106 u36 36),(R Z545 u73 73),(R Z545 u73 73)⟩,(R u57 Z1245 57),Z2258,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u7 Z719 7),(R Z1495 u94 94),Z2409,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3955 u51 51),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z905 84),Z1757,Z2798⟩,⟨⟨(R u71 Z363 71),Z4049,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1112,(R u37 (R u7 Z1974 7) 37),(R u57 Z3117 57)⟩,⟨⟨Z593,Z4128,Z593,Z593⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2313 101),Z3353⟩,⟨Z759,Z1565,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3754⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z3974 u50 50),(R u84 Z184 84),(R u84 Z184 84)⟩,Z961,(R Z1865 u116 116),(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z453,(R Z4067 u36 36),Z453,Z453⟩,(R u7 Z1148 7),(R u57 Z2067 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z641,(R Z4148 u51 51),Z641,Z641⟩,(R (R Z1366 u28 28) u155 155),Z2343,Z3425⟩,⟨Z782,Z1588,Z2488,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3922 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z814 1),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2646⟩,⟨⟨(R u7 Z304 7),Z4017,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,(R u101 Z1899 101),(R u121 Z2938 121)⟩,⟨⟨Z503,Z4090,Z503,Z503⟩,(R u84 Z1209 84),Z2203,Z3246⟩,⟨(R Z699 u94 94),Z1447,(R Z2380 u106 106),Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3943,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z885 u20 20),(R u37 (R u1 Z1672 1) 37),Z2753⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4035,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1089,(R u101 Z1935 101),(R u121 Z3037 121)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4112 u36 36),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u57 Z1253 57),Z2276,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u71 Z733 71),Z1499,Z2418,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3962,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z909,Z1765,(R Z2803 u120 120)⟩,⟨⟨(R u71 Z370 71),(R Z4053 u36 36),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1126 u94 94),(R u101 (R u71 Z2000 71) 101),Z3129⟩,⟨⟨Z597,(R Z4132 u106 106),Z597,Z597⟩,(R (R Z1336 u94 94) u122 122),(R u101 Z2322 101),Z3380⟩,⟨Z769,Z1571,Z2467,Z3774⟩⟩,⟨⟨⟨Z189,Z3999,Z189,Z189⟩,(R u84 Z1001 84),(R Z1869 u116 116),(R u56 Z2869 56)⟩,⟨⟨Z457,Z4071,Z457,Z457⟩,(R u71 Z1163 71),(R u57 Z2080 57),Z3192⟩,⟨⟨Z653,(R Z4156 u50 50),Z653,Z653⟩,Z1389,Z2347,Z3445⟩,⟨Z790,Z1592,(R u121 Z2523 121),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3926,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z823 1),Z1642,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z315 7),Z4021,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1060,(R u37 Z1906 37),(R u121 Z2942 121)⟩,⟨⟨Z515,(R Z4094 u51 51),Z515,Z515⟩,(R u84 Z1220 84),Z2217,Z3260⟩,⟨(R Z703 u94 94),(R (R Z1472 u30 30) u157 157),Z2385,Z3610⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3947,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z894 84),(R u101 (R u65 Z1698 65) 101),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z338 7),Z4039,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1100 u30 30) u150 150),(R u101 Z1939 101),(R u121 Z3041 121)⟩,⟨⟨Z576,Z4116,Z576,Z576⟩,(R u121 Z1274 121),(R u37 Z2290 37),Z3321⟩,⟨(R u71 Z742 71),Z1556,Z2430,Z3690⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,(R (R Z940 u20 20) u51 51),Z1814,Z2821⟩,⟨⟨(R u1 Z398 1),Z4057,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1132 7),(R Z2033 u36 36),(R u121 Z3138 121)⟩,⟨⟨Z605,(R Z4138 u106 106),Z605,Z605⟩,(R (R Z1340 u94 94) u122 122),Z2332,Z3386⟩,⟨Z773,Z1579,Z2475,Z3866⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4003,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R u84 Z1018 84) u116 116),(R u37 Z1880 37),(R u57 Z2919 57)⟩,⟨⟨Z462,Z4077,Z462,Z462⟩,(R u71 Z1171 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4167,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,Z1393,Z2353,Z3471⟩,⟨Z796,Z1598,Z2537,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3930 u51 51),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z840 65),(R Z1653 u94 94),(R Z2722 u181 181)⟩,⟨⟨(R u71 Z320 71),(R Z4025 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),(R u37 Z1911 37),Z2999⟩,⟨⟨Z529,Z4102,Z529,Z529⟩,Z1235,Z2221,Z3293⟩,⟨(R u7 Z710 7),Z1488,Z2401,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3951 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z901 84),(R (R Z1735 u36 36) u50 50),Z2786⟩,⟨⟨(R u7 Z342 7),Z4043,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1105,Z1958,(R u57 Z3110 57)⟩,⟨⟨Z586,(R Z4120 u50 50),Z586,Z586⟩,Z1288,(R u101 Z2304 101),Z3325⟩,⟨(R u71 Z749 71),Z1560,Z2439,Z3746⟩⟩,⟨⟨⟨Z180,Z3970,Z180,Z180⟩,(R u84 Z948 84),Z1848,Z2847⟩,⟨⟨Z444,Z4063,Z444,Z444⟩,(R u7 Z1141 7),Z2055,(R u121 Z3149 121)⟩,⟨⟨(R Z625 u5 5),(R Z4142 u51 51),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1362 u28 28) u155 155),Z2339,Z3413⟩,⟨Z777,Z1583,Z2484,Z3895⟩⟩,⟨⟨⟨Z288,Z4007,Z288,Z288⟩,(R (R u84 Z1022 84) u116 116),(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57)⟩,⟨⟨Z483,Z4082,Z483,Z483⟩,Z1177,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3226⟩,⟨Z680,(R u84 Z1425 84),Z2369,Z3493⟩,⟨Z800,Z1603,(R Z2592 u122 122),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3919,(R u1 Z15 1),(R u1 Z15 1)⟩,Z808,(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z2643 u116 116)⟩,⟨⟨(R Z295 u69 69),(R Z4012 u51 51),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1044 u5 5),(R u101 Z1895 101),(R u121 Z2935 121)⟩,⟨⟨Z496,Z4087,Z496,Z496⟩,(R u56 Z1197 56),(R (R Z2194 u44 44) u171 171),(R (R Z3236 u64 64) u191 191)⟩,⟨Z689,(R u84 Z1434 84),(R Z2377 u106 106),Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3939,(R u1 Z43 1),(R u1 Z43 1)⟩,Z864,(R Z1658 u94 94),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z330 71),Z4032,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1080,(R u101 Z1932 101),(R u57 Z3012 57)⟩,⟨⟨Z546,(R Z4107 u36 36),Z546,Z546⟩,(R u57 Z1248 57),Z2267,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u7 Z722 7),(R Z1496 u94 94),Z2411,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z906 84),(R Z1759 u106 106),Z2799⟩,⟨⟨(R u71 Z365 71),Z4050,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1121,(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57)⟩,⟨⟨Z594,Z4129,Z594,Z594⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u101 Z2316 101),Z3372⟩,⟨Z761,Z1566,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3755⟩⟩,⟨⟨⟨Z185,(R Z3975 u51 51),Z185,Z185⟩,Z969,Z1866,(R u56 Z2862 56)⟩,⟨⟨Z454,Z4068,Z454,Z454⟩,(R u7 Z1149 7),(R u57 Z2070 57),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4151,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1378,Z2344,Z3427⟩,⟨Z785,Z1589,(R (R Z2511 u50 50) u51 51),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3923,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z817 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2700⟩,⟨⟨(R u7 Z305 7),Z4018,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1054,(R u101 Z1901 101),(R u121 Z2939 121)⟩,⟨⟨Z509,(R Z4091 u50 50),Z509,Z509⟩,Z1210,Z2209,Z3247⟩,⟨Z700,(R (R Z1468 u30 30) u157 157),(R Z2381 u106 106),Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3944,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z887 u20 20) u50 50),(R u37 (R u1 Z1677 1) 37),(R u56 Z2755 56)⟩,⟨⟨Z334,Z4036,Z334,Z334⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1936 101),(R u121 Z3038 121)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4113 u36 36),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u121 Z1265 121),(R u37 Z2278 37),Z3317⟩,⟨(R u71 Z736 71),Z1553,Z2420,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3963,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z910,(R (R Z1788 u36 36) u51 51),Z2806⟩,⟨⟨Z386,Z4054,Z386,Z386⟩,(R Z1127 u94 94),Z2011,(R u121 Z3132 121)⟩,⟨⟨Z598,(R Z4133 u106 106),Z598,Z598⟩,(R (R Z1337 u94 94) u122 122),Z2325,Z3382⟩,⟨Z770,Z1572,Z2469,Z3823⟩⟩,⟨⟨⟨Z261,Z4000,Z261,Z261⟩,(R u84 Z1002 84),(R Z1870 u116 116),(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨Z459,Z4072,Z459,Z459⟩,(R u71 Z1165 71),(R u121 Z2102 121),Z3198⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z4157 u50 50),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,Z1390,Z2348,Z3446⟩,⟨Z791,Z1594,(R u121 Z2525 121),Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),(R Z3927 u50 50),(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,(R u1 Z827 1),Z1650,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z316 7),(R Z4022 u36 36),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1064,(R u37 Z1907 37),(R u121 Z2943 121)⟩,⟨⟨Z519,Z4099,Z519,Z519⟩,Z1222,Z2218,Z3261⟩,⟨(R Z704 u94 94),(R Z1473 u157 157),Z2388,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3948 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,Z895,(R u101 (R u65 Z1703 65) 101),(R u56 Z2769 56)⟩,⟨⟨(R u7 Z339 7),Z4040,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1101 u30 30) u150 150),(R u101 Z1940 101),(R Z3050 u124 124)⟩,⟨⟨Z579,Z4117,Z579,Z579⟩,(R u121 Z1276 121),(R u37 Z2291 37),Z3322⟩,⟨(R u71 Z745 71),Z1557,Z2432,Z3691⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3967,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u84 Z944 84),Z1817,(R Z2832 u51 51)⟩,⟨⟨(R u1 Z401 1),Z4058,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1135 7),Z2048,(R u121 Z3142 121)⟩,⟨⟨Z609,(R Z4139 u106 106),Z609,Z609⟩,Z1341,Z2333,Z3388⟩,⟨Z774,Z1580,Z2477,Z3868⟩⟩,⟨⟨⟨Z284,Z4004,Z284,Z284⟩,(R (R u84 Z1019 84) u116 116),(R u37 Z1882 37),(R u57 Z2920 57)⟩,⟨⟨Z477,Z4078,Z477,Z477⟩,(R u71 Z1172 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3209 u94 94) u122 122)⟩,⟨(R (R Z677 u30 30) u142 142),Z1421,Z2358,Z3472⟩,⟨Z797,Z1600,(R (R Z2588 u116 116) u122 122),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3935,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z843 65),(R Z1654 u94 94),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z321 71),Z4026,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1073 u69 69),(R u37 Z1912 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z538,(R Z4103 u36 36),Z538,Z538⟩,(R u57 Z1239 57),Z2222,Z3294⟩,⟨(R u7 Z713 7),Z1490,Z2404,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3952,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z902 84),Z1750,Z2788⟩,⟨⟨(R u7 Z343 7),(R Z4044 u50 50),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1106,(R u37 (R u7 Z1962 7) 37),(R u57 Z3111 57)⟩,⟨⟨Z587,(R Z4121 u50 50),Z587,Z587⟩,Z1296,(R u101 Z2307 101),Z3327⟩,⟨(R u71 Z751 71),Z1562,Z2444,Z3750⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z3971 u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z950 84),Z1851,Z2850⟩,⟨⟨Z446,Z4064,Z446,Z446⟩,(R u7 Z1143 7),(R Z2060 u120 120),(R u121 Z3150 121)⟩,⟨⟨Z628,Z4145,Z628,Z628⟩,(R (R Z1363 u28 28) u155 155),Z2340,Z3415⟩,⟨Z778,Z1584,Z2485,Z3896⟩⟩,⟨⟨⟨Z289,(R Z4008 u106 106),Z289,Z289⟩,Z1023,(R u101 Z1889 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z488 u73 73) u106 106),Z4083,(R (R Z488 u73 73) u106 106),(R (R Z488 u73 73) u106 106)⟩,Z1182,Z2170,(R (R Z3232 u64 64) u191 191)⟩,⟨Z682,Z1426,Z2370,Z3495⟩,⟨Z801,Z1604,(R (R Z2593 u116 116) u122 122),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3920,(R u1 Z16 1),(R u1 Z16 1)⟩,Z809,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2644 u116 116)⟩,⟨⟨(R Z296 u69 69),Z4015,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1046 u5 5),(R u101 Z1896 101),(R u121 Z2936 121)⟩,⟨⟨Z497,Z4088,Z497,Z497⟩,(R u56 Z1202 56),(R (R Z2195 u44 44) u171 171),Z3244⟩,⟨Z693,(R u84 Z1437 84),(R Z2378 u106 106),Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3941,(R u1 Z44 1),(R u1 Z44 1)⟩,Z869,Z1659,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z331 71),Z4033,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1083,(R u101 Z1933 101),(R u57 Z3015 57)⟩,⟨⟨Z547,(R (R Z4108 u36 36) u50 50),Z547,Z547⟩,(R u57 Z1250 57),(R (R Z2270 u106 106) u124 124),(R Z3313 u124 124)⟩,⟨(R u7 Z723 7),(R Z1497 u94 94),Z2412,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3959,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z907,(R Z1760 u106 106),(R Z2800 u120 120)⟩,⟨⟨(R u71 Z366 71),Z4051,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1123 u94 94),(R u101 (R u71 Z1997 71) 101),(R u57 Z3123 57)⟩,⟨⟨Z595,Z4130,Z595,Z595⟩,Z1317,(R u101 Z2317 101),Z3373⟩,⟨Z764,Z1568,Z2463,Z3756⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3978,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z997 84),(R Z1867 u116 116),(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z455,Z4069,Z455,Z455⟩,(R u71 Z1158 71),(R u57 Z2074 57),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4152,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1385,Z2345,Z3430⟩,⟨Z787,Z1590,(R u121 Z2516 121),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3924,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z819 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z306 7),Z4019,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1056,(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121)⟩,⟨⟨Z512,(R Z4092 u50 50),Z512,Z512⟩,(R u84 Z1213 84),Z2211,Z3258⟩,⟨(R Z701 u94 94),(R (R Z1469 u30 30) u157 157),Z2382,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3945,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z891 84),(R u37 (R u1 Z1678 1) 37),Z2762⟩,⟨⟨(R u7 Z335 7),Z4037,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1937 101),(R u121 Z3039 121)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4114 u106 106),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u121 Z1268 121),(R u37 Z2284 37),Z3318⟩,⟨(R u71 Z739 71),Z1554,Z2421,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3964,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z917,Z1799,(R u56 Z2808 56)⟩,⟨⟨(R u1 Z389 1),Z4055,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1128 u94 94),(R u56 Z2025 56),(R u121 Z3136 121)⟩,⟨⟨Z599,(R (R Z4134 u50 50) u106 106),Z599,Z599⟩,(R Z1338 u122 122),Z2329,Z3384⟩,⟨Z771,Z1574,Z2472,Z3824⟩⟩,⟨⟨⟨Z264,Z4001,Z264,Z264⟩,(R u84 Z1004 84),(R u37 Z1873 37),(R u56 Z2875 56)⟩,⟨⟨Z460,(R Z4073 u50 50),Z460,Z460⟩,(R u71 Z1167 71),(R (R Z2112 u73 73) u106 106),(R Z3205 u122 122)⟩,⟨⟨(R Z674 u142 142),(R Z4160 u51 51),(R Z674 u142 142),(R Z674 u142 142)⟩,Z1391,Z2349,Z3449⟩,⟨Z794,Z1595,(R u121 Z2529 121),Z3907⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3928 u50 50),Z35,Z35⟩,(R u1 Z830 1),Z1651,(R u37 Z2716 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4023,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1067,(R u37 Z1909 37),(R u121 Z2944 121)⟩,⟨⟨Z525,Z4100,Z525,Z525⟩,(R u84 Z1225 84),Z2219,Z3262⟩,⟨Z705,Z1485,Z2389,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3949,(R u65 Z68 65),(R u65 Z68 65)⟩,Z897,(R u101 (R u65 Z1704 65) 101),Z2773⟩,⟨⟨(R u7 Z340 7),(R Z4041 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1102 u30 30) u150 150),(R u101 Z1941 101),Z3105⟩,⟨⟨Z581,Z4118,Z581,Z581⟩,(R u121 Z1279 121),(R u37 Z2294 37),Z3323⟩,⟨(R u71 Z746 71),Z1558,Z2434,Z3742⟩⟩,⟨⟨⟨Z178,(R Z3968 u36 36),Z178,Z178⟩,(R u84 Z945 84),Z1845,Z2843⟩,⟨⟨Z440,(R Z4059 u50 50),Z440,Z440⟩,(R u7 Z1137 7),Z2050,(R u121 Z3143 121)⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,Z1353,Z2335,Z3390⟩,⟨Z775,Z1581,Z2480,Z3870⟩⟩,⟨⟨⟨Z285,(R Z4005 u36 36),Z285,Z285⟩,(R (R u84 Z1020 84) u116 116),(R u37 Z1883 37),(R u57 Z2921 57)⟩,⟨⟨Z478,(R Z4079 u36 36),Z478,Z478⟩,(R u71 Z1174 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R Z678 u30 30) u142 142),(R u84 Z1422 84),Z2359,Z3488⟩,⟨Z798,Z1601,(R (R Z2589 u116 116) u122 122),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3936,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z849 65),(R Z1655 u94 94),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z322 71),Z4027,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1075 u69 69),(R u37 Z1913 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z540 u73 73),(R Z4104 u36 36),(R Z540 u73 73),(R Z540 u73 73)⟩,(R u57 Z1242 57),Z2254,Z3300⟩,⟨(R u7 Z714 7),Z1493,Z2406,Z3644⟩⟩,⟨⟨⟨Z87,Z3953,Z87,Z87⟩,(R u84 Z903 84),Z1751,Z2796⟩,⟨⟨(R u7 Z344 7),(R Z4045 u51 51),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1108,(R u37 (R u7 Z1971 7) 37),(R u57 Z3112 57)⟩,⟨⟨Z588,(R Z4122 u51 51),Z588,Z588⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u101 Z2310 101),Z3328⟩,⟨Z754,Z1563,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3752⟩⟩,⟨⟨⟨Z182,Z3972,Z182,Z182⟩,(R u84 Z952 84),Z1853,(R Z2855 u120 120)⟩,⟨⟨Z450,Z4065,Z450,Z450⟩,(R u7 Z1145 7),(R Z2061 u120 120),Z3158⟩,⟨⟨Z629,Z4146,Z629,Z629⟩,(R (R Z1364 u28 28) u155 155),Z2341,Z3417⟩,⟨Z779,Z1585,Z2486,Z3897⟩⟩,⟨⟨⟨Z290,Z4009,Z290,Z290⟩,Z1025,(R u101 Z1890 101),(R u57 Z2926 57)⟩,⟨⟨(R (R Z490 u73 73) u106 106),Z4084,(R (R Z490 u73 73) u106 106),(R (R Z490 u73 73) u106 106)⟩,Z1184,Z2183,(R (R Z3233 u64 64) u191 191)⟩,⟨Z683,(R u84 Z1428 84),Z2371,Z3500⟩,⟨Z802,Z1605,Z2639,(R Z3915 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368967 ok2368967)
