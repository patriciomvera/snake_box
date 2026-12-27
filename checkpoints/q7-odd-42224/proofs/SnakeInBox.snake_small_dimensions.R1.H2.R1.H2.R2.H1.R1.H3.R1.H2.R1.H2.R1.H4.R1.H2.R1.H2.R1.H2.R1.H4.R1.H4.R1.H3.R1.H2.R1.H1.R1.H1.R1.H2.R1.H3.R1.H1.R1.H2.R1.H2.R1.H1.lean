import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2469965 : Store4 := (node (node (node (node (node (node (lf 17314365458) (lf 138549740404776) (lf 17314365458) (lf 17314365458)) (lf 1044931881915957384) (lf 5839151123) (lf 508966138500743216)) (node (node (lf 14026940557) (lf 15436734566) (lf 14026940557) (lf 14026940557)) (lf 62126769446953) (lf 16980353243) (lf 1144052860663447770)) (node (lf 972878685320454280) (lf 4362592311) (lf 1062977070778040516) (lf 3293449)) (node (lf 106113677893777) (lf 1035941177349128326) (lf 1941613) (lf 3309935))) (node (node (node (lf 1368199) (lf 13087719478) (lf 1368199) (lf 1368199)) (lf 59926672416811) (lf 1761367) (lf 974947)) (node (node (lf 14161240211) (lf 16913268860) (lf 14161240211) (lf 14161240211)) (lf 132504104607917) (lf 12913288357382577569822) (lf 1153060609606779068)) (node (lf 6241394717) (lf 106115691372703) (lf 9076870068535266394278) (lf 3244321)) (node (lf 15235113123) (lf 1925325) (lf 132507057873069) (lf 1835143))) (node (node (node (lf 756688309476966532) (lf 15033958464) (lf 756688309476966532) (lf 756688309476966532)) (lf 7449485359) (lf 9076798001593970114710) (lf 2023543)) (node (lf 10256777031044749778962) (lf 531458844581478422) (lf 123710025179297) (lf 140203773386943)) (node (lf 6375596055) (lf 106115691421857) (lf 7584161893) (lf 3342661)) (node (lf 56628540153895) (lf 14832771277) (lf 9298226494919463764140) (lf 15033630744))) (node (node (node (lf 1695889) (lf 647240) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 14967087323) (lf 16577650871)) (node (lf 2214797335) (lf 105565532897448) (lf 15504023779) (lf 141303419248833)) (node (lf 35736342749209) (lf 1630403) (lf 1925227) (lf 3244381)) (node (lf 6715398561535624495238) (lf 1827023) (lf 132507192058031) (lf 126454307012636)))) (node (node (node (node (lf 1597573) (lf 13087637548) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 1794259) (lf 141303419363561)) (node (node (lf 11879587985) (lf 16913129596) (lf 11879587985) (lf 11879587985)) (lf 91882494582086001678942224) (lf 16980386013) (lf 8389607516)) (node (lf 10404368998033204142098) (lf 35738356211759) (lf 129757943210180) (lf 3244303)) (node (lf 123705863905425) (lf 3837283095438648967176) (lf 68726792478765) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 117659958689846) (lf 40133852274697) (lf 40133852274697)) (lf 130304812884139) (lf 4353854988144777773126) (lf 67078128943186)) (node (node (lf 237587) (lf 138553766936676) (lf 237587) (lf 237587)) (lf 132503030800529) (lf 123710025162911) (lf 69826438225983)) (node (lf 8117414157133615939724) (lf 140200551833775) (lf 9076870067985174806694) (lf 3211559)) (node (lf 368675) (lf 1925315) (lf 139104396091621) (lf 16912539772))) (node (node (node (lf 95118293049477) (lf 138551351017536) (lf 95118293049477) (lf 95118293049477)) (lf 4228243495) (lf 5973401625) (lf 974903)) (node (lf 118207768879251) (lf 105015642742935) (lf 141302345441441) (lf 9445881521099197104318)) (node (lf 12819112095) (lf 141300197744817) (lf 7584161865) (lf 3195211)) (node (lf 10847144907794660253730) (lf 15906480325) (lf 69826572574823) (lf 138548666662936))) (node (node (node (lf 1695919) (lf 15301640264) (lf 1695919) (lf 1695919)) (lf 35737416622125) (lf 16846151899) (lf 8389615707)) (node (lf 2214797321) (lf 4161093658) (lf 15504007331) (lf 3162371)) (node (lf 35736342700049) (lf 55530505183301) (lf 7449960547) (lf 3244383)) (node (lf 3288670247) (lf 62127843385361) (lf 140203773452463) (lf 94569274638376)))) (node (node (node (node (lf 1597587) (lf 117659287601196) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 14564352197) (lf 132507057660081)) (node (node (lf 1204243) (lf 125358687682646) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 16980353229) (lf 139105067180253)) (node (lf 120407194820755) (lf 69823350956063) (lf 4353927054535982596166) (lf 3178773)) (node (lf 1335331) (lf 647245) (lf 68727060930605) (lf 11543830572))) (node (node (node (lf 1188989885655154697) (lf 131953610063926) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 1062952877965025450) (lf 122610110881991) (lf 2023603)) (node (node (lf 30238247673875) (lf 139653412798566) (lf 30238247673875) (lf 30238247673875)) (lf 12282388643) (lf 140202699579551) (lf 572024230268092478)) (node (lf 2214846491) (lf 1144019320927797406) (lf 57731273498697) (lf 3309867)) (node (lf 827433) (lf 5436448837) (lf 139104396091565) (lf 94568200896536))) (node (node (node (lf 918828892453732493) (lf 1695939) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702695) (lf 123709622509721) (lf 7986798679)) (node (lf 100615985488019) (lf 9076653869361651925142) (lf 9445746397716005126304) (lf 141304359002337)) (node (lf 14966579355) (lf 106115557105825) (lf 132506789404901) (lf 3342667)) (node (lf 127004935774371) (lf 8707854109071898083468) (lf 69826438291503) (lf 100066027552796))) (node (node (node (lf 3288473609) (lf 17046683720) (lf 3288473609) (lf 3288473609)) (lf 62126769446959) (lf 9224371956933029675162) (lf 1040507)) (node (lf 119307817394327) (lf 106115557073053) (lf 7315693667) (lf 3260675)) (node (lf 106113677910173) (lf 13758931077) (lf 16846266603) (lf 3228003)) (node (lf 97318121824393) (lf 123709085556881) (lf 9372022478413690945710) (lf 11274879016)))) (node (node (node (node (lf 13221601413) (lf 131952938975276) (lf 13221601413) (lf 13221601413)) (lf 128654538801323) (lf 14765719762) (lf 9445818464107209818288)) (node (node (lf 1812127763) (lf 139652339056726) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 1826911) (lf 141304224522429)) (node (lf 1286173) (lf 8523341871) (lf 131407277777063) (lf 3195163)) (node (lf 2886000675) (lf 1486246157188972620) (lf 68726792233005) (lf 1105992))) (node (node (node (lf 92919001325701) (lf 12885491776) (lf 92919001325701) (lf 92919001325701)) (lf 1433647) (lf 8191327264458147414166) (lf 1859795)) (node (lf 47832447000599) (lf 34638307581975) (lf 123710025212113) (lf 141304358756543)) (node (lf 2080595991) (lf 4362584096) (lf 62129454243881) (lf 3326257)) (node (lf 30239321546787) (lf 7315497029) (lf 130307497500845) (lf 10201137176))) (node (node (node (lf 1216014783430770704) (lf 15436636262) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12819226795) (lf 6376104027) (lf 17114783959)) (node (lf 7895918115861830975622) (lf 106115288719529) (lf 6913040483) (lf 141304358772929)) (node (lf 8191210140627843104918) (lf 9445602264933595480224) (lf 131957033582820) (lf 3162451)) (node (lf 100617059360931) (lf 778319) (lf 132507192090855) (lf 13892812828))) (node (node (node (lf 5436219409) (lf 1835215) (lf 5436219409) (lf 5436219409)) (lf 35737416605713) (lf 1567303803656044572) (lf 16980599019)) (node (lf 972865490711134344) (lf 105565801250972) (lf 486445941139456068) (lf 3350935)) (node (lf 123708011454623) (lf 56630687899719) (lf 16040943787) (lf 3309933)) (node (lf 128104447402121) (lf 1008921229322190992) (lf 508967238281003056) (lf 15033761832))))) (node (node (node (node (node (lf 1106053) (lf 139649252048936) (lf 1106053) (lf 1106053)) (lf 1044936279962468488) (lf 6107586579) (lf 132507192107241)) (node (node (lf 10805715081) (lf 16107044943) (lf 10805715081) (lf 10805715081)) (lf 62125695639569) (lf 14832853149) (lf 2072701)) (node (lf 1269787) (lf 4362592303) (lf 129757943210210) (lf 3326217)) (node (lf 123705863938193) (lf 44535120453641) (lf 68727060930667) (lf 3342703))) (node (node (node (lf 1630343) (lf 12214403126) (lf 1630343) (lf 1630343)) (lf 7315234859) (lf 52232641470535) (lf 1007715)) (node (node (lf 945853788618670227) (lf 17047486590) (lf 945853788618670227) (lf 945853788618670227)) (lf 132503030833297) (lf 123710025195735) (lf 1139548160517701820)) (node (lf 103914654638235) (lf 140200686117047) (lf 8781695141208057757862) (lf 3178789)) (node (lf 1017911383730471075) (lf 1794255) (lf 139104127639781) (lf 15301927012))) (node (node (node (lf 95117487743109) (lf 125357211287616) (lf 95117487743109) (lf 95117487743109)) (lf 3154468903) (lf 1777753) (lf 1040503)) (node (lf 10256777044239291965458) (lf 105015777091763) (lf 123710025113761) (lf 9445881521099734106334)) (node (lf 6375858207) (lf 141300197744829) (lf 62129454227529) (lf 3211591)) (node (lf 56628540137507) (lf 15906513101) (lf 1957999) (lf 125354526933016))) (node (node (node (lf 1302663) (lf 1695816) (lf 1302663) (lf 1302663)) (lf 8781505959783715651750) (lf 14832853203) (lf 2056315)) (node (lf 1677910025) (lf 105565532897432) (lf 15772459235) (lf 1157564759124345024)) (node (lf 18143888220177) (lf 1728707) (lf 7449976939) (lf 3277149)) (node (lf 8486285992611741450374) (lf 1958095) (lf 140203907735727) (lf 131951865233436)))) (node (node (node (node (lf 1204359) (lf 11543314476) (lf 1204359) (lf 1204359)) (lf 7181017131) (lf 1728659) (lf 132507192074449)) (node (node (lf 14027071633) (lf 17046683727) (lf 14027071633) (lf 14027071633)) (lf 91882494649641645491191824) (lf 15101304989) (lf 68727664902236)) (node (lf 87421711769747) (lf 35738356211743) (lf 1892455) (lf 3260687)) (node (lf 123708011454617) (lf 3837319124235667931144) (lf 68727060930661) (lf 10201653272))) (node (node (node (lf 40134926016521) (lf 15033876534) (lf 40134926016521) (lf 40134926016521)) (lf 130304007577741) (lf 4353854988144777773078) (lf 2056439)) (node (node (lf 237593) (lf 139653278580836) (lf 237593) (lf 237593)) (lf 132504104607889) (lf 140202833862815) (lf 572024230805094494)) (node (lf 990895282651873420) (lf 140200551833759) (lf 1908841) (lf 3227943)) (node (lf 827427) (lf 1925339) (lf 132507057823949) (lf 17046757502))) (node (node (node (lf 112711552966797) (lf 139650862661696) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 5973286937) (lf 8523800679)) (node (lf 100615985504407) (lf 135802505322647) (lf 9445746397716005191888) (lf 9445881518900173848766)) (node (lf 14966595743) (lf 141300197744801) (lf 7584161833) (lf 3244363)) (node (lf 10847144912193109418018) (lf 13758931085) (lf 62129856897071) (lf 139648178307096))) (node (node (node (lf 927837191354318982) (lf 15435874376) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695688749) (lf 14967070875) (lf 1024123)) (node (lf 5972959257) (lf 8187789354) (lf 15772442787) (lf 3195139)) (node (lf 10625473221738958618640) (lf 178125984563269) (lf 7449960491) (lf 3277151)) (node (lf 2751782921) (lf 12396576851988690042896) (lf 8855513644349823500462) (lf 100066832859176)))) (node (node (node (node (lf 1597603) (lf 15033794604) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 14832787653) (lf 9445818464107210014928)) (node (node (lf 188435) (lf 126458199326806) (lf 188435) (lf 188435)) (lf 106114751783081) (lf 14832738461) (lf 139105067180221)) (node (lf 86871888846994) (lf 4228309039) (lf 4353927054535982596134) (lf 3211543)) (node (lf 319523) (lf 745549) (lf 62129722466349) (lf 12214919222))) (node (node (node (lf 1188989886728896521) (lf 138550679928886) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 1062946280693907596) (lf 122610110881943) (lf 2056419)) (node (node (lf 47830433718291) (lf 138554572243056) (lf 47830433718291) (lf 47830433718291)) (lf 12282388627) (lf 8265145767599913156766) (lf 572022031244836926)) (node (lf 2214846487) (lf 1581121) (lf 57731273498665) (lf 3326251)) (node (lf 827437) (lf 6241787981) (lf 132507057627309) (lf 100065759117336))) (node (node (node (lf 918828892453707908) (lf 14362894422) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 15101272217) (lf 7986798647)) (node (lf 118209782145171) (lf 9076626847213796245654) (lf 9445746397715736690848) (lf 141304359002305)) (node (lf 12819095703) (lf 7121298999747529801888) (lf 128108608659625) (lf 3178833)) (node (lf 100617059377319) (lf 1695823) (lf 110620845065368920025317422) (lf 105563585773596))) (node (node (node (lf 5435957257) (lf 14362001487) (lf 5435957257) (lf 5435957257)) (lf 35737416605737) (lf 1810525) (lf 1007723)) (node (lf 119307280507017) (lf 139101174472877) (lf 6778806341) (lf 3285391)) (node (lf 123705863954589) (lf 15369543813) (lf 15906726059) (lf 3309923)) (node (lf 128104984289447) (lf 132505178579089) (lf 1974385) (lf 11274936360)))) (node (node (node (node (lf 107761535877253) (lf 138550008840236) (lf 107761535877253) (lf 107761535877253)) (lf 128654538793122) (lf 14497235140) (lf 9445818464106941382832)) (node (node (lf 10403111059) (lf 15302656100) (lf 10403111059) (lf 10403111059)) (lf 97318390276241) (lf 69825364451415) (lf 139104127525053)) (node (lf 2214830107) (lf 8523341855) (lf 128108608413863) (lf 3244315)) (node (lf 11476983971) (lf 1695949) (lf 110016382146554406048989228) (lf 1105999))) (node (node (node (lf 92919001391241) (lf 12885549120) (lf 92919001391241) (lf 92919001391241)) (lf 3288719403) (lf 9076798002144061571222) (lf 1859763)) (node (lf 47832446984211) (lf 64875347238950) (lf 123710025212065) (lf 140204578824415)) (node (lf 4228112411) (lf 4362469408) (lf 7047274569) (lf 3350935)) (node (lf 56627600613411) (lf 7315628109) (lf 139104127393965) (lf 10201194520))) (node (node (node (lf 1187975) (lf 16107724912) (lf 1187975) (lf 1187975)) (lf 16040452267) (lf 6241869907) (lf 17114783927)) (node (lf 7896026205551489900678) (lf 106115288719513) (lf 7181492323) (lf 141304224686305)) (node (lf 1318945) (lf 9445602264933327044768) (lf 128108541542568) (lf 3227987)) (node (lf 127005338427555) (lf 909391) (lf 140203907735787) (lf 117658213859356))) (node (node (node (lf 9731940489) (lf 15301640271) (lf 9731940489) (lf 9731940489)) (lf 62126769446957) (lf 15101305051) (lf 16980599003)) (node (lf 972878685320454294) (lf 138551351550124) (lf 128108474425541) (lf 3178761)) (node (lf 88521223381137) (lf 1468220762757857351) (lf 15772442795) (lf 3211631)) (node (lf 128105521160329) (lf 1080978823360118928) (lf 4169459615997977296944) (lf 125355600674856))))) (node (node (node (node (node (lf 1204357) (lf 100067101294636) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 1522266157846519826) (lf 141303419363565)) (node (node (lf 11879456905) (lf 16107823216) (lf 11879456905) (lf 11879456905)) (lf 62126769446929) (lf 139103053766813) (lf 68727664902236)) (node (lf 1946378259) (lf 4362592287) (lf 127558718603460) (lf 3162383)) (node (lf 123708011454621) (lf 3837319128084159971396) (lf 62129722712109) (lf 3252619))) (node (node (node (lf 1122313) (lf 12214460470) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 52232641470487) (lf 1007699)) (node (node (lf 1946361875) (lf 126459138850916) (lf 1946361875) (lf 1946361875)) (lf 106114751733905) (lf 140202833862875) (lf 1153060608667254972)) (node (lf 990879889489084556) (lf 140200686117039) (lf 9076843046387410583718) (lf 3195173)) (node (lf 3020234787) (lf 1925327) (lf 130307900350637) (lf 15436144742))) (node (node (node (lf 95118293082253) (lf 126456722931776) (lf 95118293082253) (lf 95118293082253)) (lf 4228243499) (lf 5973401673) (lf 974951)) (node (lf 87421443301523) (lf 105015777091735) (lf 123709890961617) (lf 9445881521099734106302)) (node (lf 10805829787) (lf 106115691389105) (lf 7047258185) (lf 3227975)) (node (lf 56628540203047) (lf 14027432077) (lf 62129856929895) (lf 126454038577176))) (node (node (node (lf 1433759) (lf 14362001480) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 16846135515) (lf 8523849851)) (node (lf 5972893719) (lf 101717040758936) (lf 15369789603) (lf 1157564758318907584)) (node (lf 35736342732825) (lf 1859779) (lf 7315742819) (lf 3342685)) (node (lf 8486322024707295297670) (lf 1712209) (lf 140203773485287) (lf 138548935098396)))) (node (node (node (node (lf 1335431) (lf 11543371820) (lf 1335431) (lf 1335431)) (lf 10994736874783114616866) (lf 14698602707) (lf 132507191877809)) (node (node (lf 14027202705) (lf 17047347326) (lf 14027202705) (lf 14027202705)) (lf 97318524526761) (lf 139103322218701) (lf 8389492828)) (node (lf 120407194837147) (lf 69823350956087) (lf 61029808365607) (lf 3293455)) (node (lf 123708011454609) (lf 3837319128084159971336) (lf 62129722662957) (lf 10470088732))) (node (node (node (lf 40134926082057) (lf 125356540198966) (lf 40134926082057) (lf 40134926082057)) (lf 130304812884109) (lf 4353827965996922093590) (lf 2023651)) (node (node (lf 151734483877906) (lf 131956831289446) (lf 151734483877906) (lf 151734483877906)) (lf 8855301943827497320592) (lf 140202699612375) (lf 572024230805094462)) (node (lf 990895282853224588) (lf 864796144030826654) (lf 62129454243941) (lf 3309863)) (node (lf 368681) (lf 1053962173398220994) (lf 132507057823917) (lf 85772107743256))) (node (node (node (lf 918820095555379332) (lf 1597512) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449600047) (lf 15101272279) (lf 8523800663)) (node (lf 118208171548823) (lf 7010591510958326464662) (lf 8302034753247350751392) (lf 9408965512754617893054)) (node (lf 10671579287) (lf 106115557171377) (lf 62129453998121) (lf 3260747)) (node (lf 96218610196643) (lf 15906611405) (lf 69826572574767) (lf 92369446043676))) (node (node (node (lf 1187857) (lf 16107044936) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 14698569883) (lf 8523833451)) (node (lf 396334361072549896) (lf 8187789338) (lf 8634112179769926238370) (lf 3227907)) (node (lf 10625612834976808796176) (lf 178127595208773) (lf 4501501009324950700074) (lf 3318163)) (node (lf 3288670217) (lf 12396716465226540220432) (lf 9372026984762365821102) (lf 105564391079976)))) (node (node (node (node (lf 873787397950718084) (lf 125355869110316) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361715875) (lf 14832836805) (lf 9445818464107210014896)) (node (node (lf 221203) (lf 131955757547606) (lf 221203) (lf 221203)) (lf 132503030849705) (lf 16980353181) (lf 141304224653533)) (node (lf 119857237680274) (lf 4228309023) (lf 4353900032388126785574) (lf 3227927)) (node (lf 352291) (lf 876621) (lf 68726792429645) (lf 12886007872))) (node (node (node (lf 84122371432581) (lf 139650191573046) (lf 84122371432581) (lf 84122371432581)) (lf 1062952877763674252) (lf 119311441649815) (lf 2056403)) (node (node (lf 30238650343447) (lf 139654083887216) (lf 30238650343447) (lf 30238650343447)) (lf 100067571941522) (lf 9371954918371161129118) (lf 141304358985951)) (node (lf 4228128799) (lf 35738356162593) (lf 7584161895) (lf 3178801)) (node (lf 1315106069726691362) (lf 7315529805) (lf 139104127590605) (lf 105563317338136))) (node (node (node (lf 253969) (lf 1835203) (lf 253969) (lf 253969)) (lf 16040468655) (lf 123159866687640) (lf 7986667575)) (node (lf 118209782210711) (lf 9076653869361651826838) (lf 9445746396616225063072) (lf 141304358904033)) (node (lf 14966579351) (lf 9445602264933595545776) (lf 132506789404841) (lf 3244369)) (node (lf 127005338443943) (lf 663631) (lf 110621361578709332567638062) (lf 13087506460))) (node (node (node (lf 3288604689) (lf 14362992726) (lf 3288604689) (lf 3288604689)) (lf 26941055115281) (lf 68725718605853) (lf 1007707)) (node (lf 119307817394313) (lf 139101174472861) (lf 7315726437) (lf 3293443)) (node (lf 106113677910169) (lf 1026932878448541828) (lf 16040943843) (lf 3342691)) (node (lf 101716168335497) (lf 132506252353681) (lf 62129856946225) (lf 13892911144)))) (node (node (node (node (lf 1122439) (lf 139649520484396) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 14765670596) (lf 9445818463007429755056)) (node (node (lf 12013723795) (lf 15436873830) (lf 12013723795) (lf 12013723795)) (lf 132503030833321) (lf 69825364418591) (lf 1153060609606910172)) (node (lf 51129505521691) (lf 69823216672815) (lf 131407143297191) (lf 3326235)) (node (lf 12013854883) (lf 1679555) (lf 132507057873125) (lf 1695879))) (node (node (node (lf 684626317392527492) (lf 13893107776) (lf 684626317392527492) (lf 684626317392527492)) (lf 3288719399) (lf 9076770979996205891734) (lf 1728691)) (node (lf 47832447049751) (lf 64875347238934) (lf 123710025179345) (lf 140204578824383)) (node (lf 6375596059) (lf 106115691421881) (lf 7047274537) (lf 3178821)) (node (lf 30239724216359) (lf 6241755149) (lf 8855504637150434525356) (lf 13892780056))) (node (node (node (lf 1302673) (lf 16913031292) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 6241869851) (lf 16577781975)) (node (lf 7896026205551422750854) (lf 101717107875993) (lf 6913024035) (lf 141304224686273)) (node (lf 18144022470681) (lf 9445602263833815416992) (lf 131957033582760) (lf 3342675)) (node (lf 127005875298467) (lf 1712335) (lf 132507192090799) (lf 15033663516))) (node (node (node (lf 10805715085) (lf 15302516836) (lf 10805715085) (lf 10805715085)) (lf 62125695672337) (lf 139103322218715) (lf 17114816747)) (node (lf 972878684850667656) (lf 138551150084252) (lf 130307497681093) (lf 3211529)) (node (lf 106113677893785) (lf 1468229559387799623) (lf 16846250155) (lf 3244399)) (node (lf 828759099802173576) (lf 1728595) (lf 508967238280806448) (lf 126455112319016))))) (node (node (node (node (node (lf 1335429) (lf 105564659515436) (lf 1335429) (lf 1335429)) (lf 1044936280432255112) (lf 1761491) (lf 132507192107217)) (node (node (lf 14026940553) (lf 16912449615) (lf 14026940553) (lf 14026940553)) (lf 91880723694654925561987088) (lf 15101305037) (lf 8389607532)) (node (lf 6107144219) (lf 8523358271) (lf 129757741859012) (lf 3211535)) (node (lf 106113677861009) (lf 3246987285079943315464) (lf 68726792478821) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 13893025846) (lf 22541666230281) (lf 22541666230281)) (lf 486415151055323148) (lf 52232641372183) (lf 811091)) (node (node (lf 204819) (lf 131956697071716) (lf 204819) (lf 204819)) (lf 132504104607913) (lf 140202833862871) (lf 2089087)) (node (lf 990895282853224602) (lf 140200686117023) (lf 9076870068535266164902) (lf 3227941)) (node (lf 335907) (lf 1794243) (lf 139104127639725) (lf 16107233392))) (node (node (node (lf 112710479126669) (lf 131954281152576) (lf 112710479126669) (lf 112710479126669)) (lf 7449468971) (lf 48934106505241) (lf 974935)) (node (lf 100615582834835) (lf 100617327796375) (lf 123709890961569) (lf 9445881521099733975230)) (node (lf 10805829783) (lf 106115691389089) (lf 7047258153) (lf 3342663)) (node (lf 10846928735012546469922) (lf 14832738501) (lf 69826572574827) (lf 131951596797976))) (node (node (node (lf 1695903) (lf 1835080) (lf 1695903) (lf 1695903)) (lf 26941189365801) (lf 14967070931) (lf 8389615723)) (node (lf 18143619768329) (lf 105565532782744) (lf 15772475619) (lf 1157563658807279808)) (node (lf 35736342732817) (lf 1613893) (lf 7315742763) (lf 3211615)) (node (lf 1384489) (lf 62127843418185) (lf 140203773485231) (lf 139648446742556)))) (node (node (node (node (lf 1335443) (lf 13892943916) (lf 1335443) (lf 1335443)) (lf 96218878664867) (lf 14430134419) (lf 132507057856721)) (node (node (lf 7674638256168252833928) (lf 15034138710) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783085) (lf 139103322218653) (lf 141304224768221)) (node (lf 120407060603027) (lf 69823350956079) (lf 61029808136231) (lf 3326223)) (node (lf 7084274890716363292816) (lf 3837319128084159954952) (lf 68727060930637) (lf 11275395112))) (node (node (node (lf 1188972293469110281) (lf 126456051843126) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 846773498580123788) (lf 4353854988144777674774) (lf 2023635)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 8855301943827497287824) (lf 140202699612319) (lf 572024230804963390)) (node (lf 1302559) (lf 1144019871287591070) (lf 7047274597) (lf 3326247)) (node (lf 6778363945) (lf 1679437) (lf 139104396091597) (lf 92369177608216))) (node (node (node (lf 918828891648401540) (lf 1597519) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702699) (lf 14564384921) (lf 8523800631)) (node (lf 118209782161559) (lf 9076653869361651925158) (lf 9445746397716005191840) (lf 141304359002353)) (node (lf 12819095707) (lf 106115557171361) (lf 7047028777) (lf 3293515)) (node (lf 100616656707747) (lf 15906480269) (lf 69826438324327) (lf 94568469331996))) (node (node (node (lf 2214731785) (lf 16912449608) (lf 2214731785) (lf 2214731785)) (lf 62125695688745) (lf 16846119067) (lf 8523833435)) (node (lf 88520954929289) (lf 8187625498) (lf 1876069) (lf 3252619)) (node (lf 88521357631641) (lf 15369609413) (lf 16040960235) (lf 3342687)) (node (lf 468400752277372936) (lf 132506252353741) (lf 9372026984762097385646) (lf 13087604776)))) (node (node (node (node (lf 13221568645) (lf 126455380754476) (lf 13221568645) (lf 13221568645)) (lf 95669055742114) (lf 120960776290500) (lf 8892402629997261095088)) (node (node (lf 679955) (lf 138552827412566) (lf 679955) (lf 679955)) (lf 132504104607919) (lf 139103053652125) (lf 141304224653501)) (node (lf 119857371898002) (lf 8523341879) (lf 4353927054535982366758) (lf 3277079)) (node (lf 811043) (lf 876635) (lf 68726792429613) (lf 1597575))) (node (node (node (lf 92918464454789) (lf 13087801408) (lf 92918464454789) (lf 92918464454789)) (lf 1062952877965025420) (lf 9076798002144061571270) (lf 2056371)) (node (node (lf 47830836387863) (lf 139654889193596) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 9371950412022486253726) (lf 141304358887615)) (node (lf 6375612447) (lf 4362584112) (lf 62129454243913) (lf 3244337)) (node (lf 1368103) (lf 6241755205) (lf 139104127590573) (lf 13087473688))) (node (node (node (lf 385055) (lf 15302418532) (lf 385055) (lf 385055)) (lf 11745452199) (lf 1794139) (lf 17114783975)) (node (lf 6715326495144419672198) (lf 9076653868811560468630) (lf 1859683) (lf 141304358904001)) (node (lf 14966841503) (lf 9445602264933595545760) (lf 132506789388457) (lf 3342673)) (node (lf 127005875314855) (lf 647239) (lf 110621361574202983892762670) (lf 10469572636))) (node (node (node (lf 5436088337) (lf 1835087) (lf 5436088337) (lf 5436088337)) (lf 62125695672361) (lf 68725718491165) (lf 17114833147)) (node (lf 828750302635278472) (lf 139100905906333) (lf 7315693637) (lf 3326211)) (node (lf 123705863954585) (lf 1630279) (lf 16846282987) (lf 3244397)) (node (lf 128105521160359) (lf 1080987069898670284) (lf 508967238281003088) (lf 117659019165736)))) (node (node (node (node (lf 1237127) (lf 105565330604086) (lf 1237127) (lf 1237127)) (lf 3288703019) (lf 14765719748) (lf 1007735)) (node (node (lf 12013756563) (lf 16107962480) (lf 12013756563) (lf 12013756563)) (lf 106114751766673) (lf 12913148743045081579550) (lf 1153060609606910140)) (node (lf 6241361947) (lf 106115691372719) (lf 9076870068535266394310) (lf 3178785)) (node (lf 15235080355) (lf 1794253) (lf 139104396091627) (lf 14362402902))) (node (node (node (lf 756683911430455428) (lf 117660629778496) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228259887) (lf 9076798002144061472918) (lf 1126035161941164210)) (node (lf 10256632915856673923090) (lf 64874877337622) (lf 141302345490649) (lf 140204578693311)) (node (lf 4228112407) (lf 106115691421873) (lf 57731273269289) (lf 3227973)) (node (lf 56628003282983) (lf 14027432133) (lf 9298240007368015970476) (lf 117657945423896))) (node (node (node (lf 1433745) (lf 17047249022) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 6376087579) (lf 16577781943)) (node (lf 1253401) (lf 106115288604825) (lf 13060772241828668530722) (lf 141304224555201)) (node (lf 35736342749213) (lf 1614019) (lf 131957033566376) (lf 3178845)) (node (lf 127005875364007) (lf 1695943) (lf 140203907735783) (lf 125354795368476))) (node (node (node (lf 11879456909) (lf 15435874383) (lf 11879456909) (lf 11879456909)) (lf 35737416572945) (lf 123709890977949) (lf 17114816731)) (node (lf 7969822190145161576584) (lf 1564735) (lf 130307766132933) (lf 3227913)) (node (lf 123705863938201) (lf 963883583311200390) (lf 9224444023324234498218) (lf 3285391)) (node (lf 1044936280432255142) (lf 6107619411) (lf 508967238012370992) (lf 131952670539816))))))
set_option maxRecDepth 524288 in
private def p2469965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x294e2d6850894a3017c02e8330949f1794362443f87c20f742694439887218bc21f4a4d836a1ca4392c7890e49292e0db82ba8e171dfc3854a49857210b2523c5df130227f24e4c643139129160d888149487191c3248828948316cc30c4a3f8bb6168430c4a3d85be0d7251dc2130afd28e6064843a946f160451ac4730d1928ce2398a0c946311cc4a0495185a20b3c0658950945f054c035446388c6118421b49c18c862702516c0af085528ae190831f00d528a61f183e1104e1fd444086c9144f0bfc45f4a258366288e0d687fa94431b6425c84ab12fe186250fc1ad0fd5287631a86c291cf239c2a7853b0ff9239e47387f0943706b43f64a19835a1eba496c2a51259285e194832b00d5285601d808e8d9706cc3e146c98d9618ac36445978b2e16444534a1383aa17a42904a11835a1fe2507c5910d1928363328688941713844fe4a09854e0d6a503c6650d5d28163c386e900011cfe3c2873e94071b1c17f82ba940308f42fc49ff815e10b237fc7850dfd27f632b85df0a3d27ee32b84e90c7d27e631585af0d3924de16c893693ef10f421f840d096927d624a89f3883a107c20384548ea31d441cc49f18b021a8a4f7c495083127b616881f505ad279e240847092630b4c168825d1261278e31e841a93bf18ac16749bf89b6137446649bb816a02c446b49598172195415e492986f2145239ac29f051e01aa143c2870e6a0162469c27b06751c1e3838058846b19dc4f388ab12521f2c446867910be234c4ac866313be0f2411a49298cee223433c885f11a6256449489e3115524a633b885f111a25644dd884b125226fa4f5c37913d3136428849298b7624a24eec18b13b926ee33b89e7137622aa4f3c677111a19e442f88d312b2278e31a89d586de10724ddc677137606c440149bb8cee19e442f888d12b2278c46987ab10be18dc31a862b083a0dc419c82ff060220d416e82cf05a227544dd49e581561f9a4f1c67710be22344ac89df06de22ac1e4867911a6198c4f187cb046b02ac0d9823493c719dc446867910be234c4ac815b13ba228a4efc677111a19e442f88d313bd276e31a89da93c306c445549df8c6a10724eec63508a6276e26a83bf082d27660a8811693af16ec4da49d5836e07440e788b1106a194c18082ba93a7093c10c49d183ae0b3a4e7c3cb0a0d27362a885029397034c16949c98c9220d23a5c74b0731271e0b28338938b033c21e4235903a08d43f349af813626ba4e1c2f50d49270632288b0937f06cc40e423585ee012c09582350206082417749bd82b60cea077c0ef03f926ee06380149373073c16749b786de141a3a6c7630de70e64379874c936b012c11b49b3837a0c4c15d49b184ae066c10d49af829a045a468c63309c6234434e49ad89c2154c28148e982ee23a24d5c0cf05a526a62c888c2934f154c0ff49a58902267a4d1c187054a0b7c1ad49a18b161a1a388c08900d502b600080ad0dd21e1c388499f881210724cec7d70a921f8a4cdc3730a092666066843a932f13842d18502932b1764273851e9327128c20684369323032c035498f8dc2062c26a498d82b60ce24c5c30d0d5d26262398688930f0a5403549858cca1a124c1c5df03ae14824c0c6330d89250e33b894292ff0aac14b806a92fb022412a806a92f71e2437549798cca1a1a4bbc5630ad213e24bac15108d612d2359c38b00e60e12358c6b30c3e1ac24b9c67105d525c60be817f108125be3278317057925b6239841c92d718cc351490b8da6242a4b4c4e50a05259e3a4839892cb129c32c86c692c70c5c4254961892a257e203841892bb05fc07c495b8c7210624acc6790cf60eb24abc49512ab0bd43504953864a0c9c035495183a601aa4a7c29d040d24a61798928929b16dc281494b8b52140a4a4c65b06560b424a3c3c9078e1a724a2c6770d39250e2ef86c4928319ac344493f839a080249ec1cf05620b4a49dc3230cb61b1249cc649057524de0e9892f925e0c7c49ac63105a924ce1298931829201aa497c31f059924b6149806a9257102420c49298d3e1a9433c88d2924f18e420d49258cb210ea38cc7890e31248e4918299053a211a491c807054e2062490c5b70d3d247e20580a2923b1b44420491b9086062c44d4919854e185248bc7f110d2155c4364915862e1aba489c05907321c1c3c4874892230b3c169815301b1243e2458418921b1254350490b8cee1a7a484c4890831241e1868336920b101c21e490382060bb2480c40b0c7d23fe27085530a4123f60a6809b01ad23ee0b2833a91f3126435548f7880e10ea47ac4950d4523ce0e0851291e3112443248ef880e10da476c60709a123ae205841891d3062403548e78a7a21aa472c2a702ea0d6a019c05900661c143c386fa91c7194c15f470f810e080237cc0590df21c3a470c19b03c9237e0bc818d00d522fe32988be91bb16b428148db87ea134246cc5570552081c043861c91af000402c86eb0f121c1a377c0010ddb1bbc37648d5881a1102469c48109220eb2468c47d091a0eb2467c05d00be0cb2466c00107321bb43c2874a9197122434e48c98b021a1a463c3f50552186a462c0010df21bda461c66b0d0d230602c82890e6b1c143c38734840b15540eb820487530ea400a48bf83820aea45ec1c50b96144a45dc88f088a219a45cc27b066d) (ReplayFast.packedGroup 6 0x72c0f74b23862a0af2590c8890026002400887ee955f19ec33c87bd00122aba58fc1ad0f612c762d4869c963719e433d8ab4963319e433d8abf96262afa58bcab50b5e211a58ac5b10b762c42589c5a90b6a2c4644280130012004400a4abf914e21f42d7801300122afa57cc5b115f12c3e40c85a910292c363f185a90fbd20de41b880696170bfc3624b0984ee0a044034b0785020cea557c7bd0cf219ec5574b05860e2c0e140833696031b4c36f88a2923b24744254aff95fa22d436d88a295fb1b44367889e95f70f541ed85fe95f316dc4534af786c60d9431f4af58dd61ca2579c6df0dba227a578c161060a0ce2577c26d06060cda576c5b70d452bae4bd80c295b319c40a08ad895d304d409b86ae95cf1c140b64ae587b60f643554ae38ce20c642e686ac92d725ac2834adf8fea2b7a570c5c30a412b7e004801300221dca56ec307159d2b4e1798ad295b7172432586aa95b30c6c3574ad78cf2168c3514ad5822e0492569c35d06ae0c8439a4ab5907a2ad2556c009155929160d68a44896b12d421e4311861e0c4437a4ad1904e004c00480110fa912d606a84b5086d2b3e3388a76959b09542f54acb860e0cda564c377070929de3258a76958f0f943004ac585e62b0e2d886a49583203c40c85af156700245594abf80221dfa55ac013002200243c648378d4219ec35285bb0b4e20f455a8013106d2af6057896e957710e421d8023081a103c0098362957312641bb8438956f15ac398c0010e62083255ac6a10d4a19e433d85bb00112ace00880130ee12ac61398336955f004c00887b6955b004c0088784955306f45544aab8ed6127a554c1b913752a9e32782ba91ef190447b8a42954b18d420c4aa3913606ac550c87711ad2a7e1fa86d509a92a76138858312252a6e1fa86d50c392a660db82bf015e07d607c81f501f52a5e3328a0706720cdc344813708b2127c03a86f90edd1cee39d88d6952b0a6416f835295270a84370835895231edc224878893cf223c22487c0932f208c22587b292cf1f2c225887091e3259c47887b892cf111422587be91c31f04225886690bf10e421d865d07012176271863e90b70f2c20e4859879a0f2420e48578d1a1a1c23a84770cce1d2a42ac6350835214e31e841c90a31f34293c1b10fbd148e291862d0a4d213e1af841c909b00640264723940a1bbc391874b0b2a06d241bc0110f1920862a98996802b1e9c00a48098f4220823f7c7a910111ede3c587b68fab1e4c3f7478d8f2a1f523c4c79f0f111e1e3d287868f0b1e343c2477f8f461dfa3bac7ab0ee91dce3c787728ee31e443b8476d8f321db23cec67b13cd0eb63ce83ac8e771e6c39d436180460d82302c2610c091e5e01088e086ff0f7c1bf438187be0e023aec79d0eb90df61eb837c86f70f5c1bd43ad8f2e0eb2009c0130759002600483ac802300441d6401590b60052410c8550029202642e80148f6f1edc00a47ef904200523eac83700291e2642980148f0f216400a47858faa00523bfc85700291dd642f80148ee71fbc00a4771901200523b6c84d00291d7642880148e77213c00a43a7874e00521b0c36100290d8e1b18014873b0e7400a435f86be00521b2c36500291ce639d87388e671cec399472f8e761cba38ec73b0e391c0e39d870287331db41cc40598eda0162000c76d00011c063b687008de31dfc37847598f0a1d62202c78508091cae3c2872a8e4f1e1439347158f0a1c523a2c7850e891d6e3c489668dd71e2437547098f0e1c2226fc77309bd1d663b884de8e9f1dd426f44058eb61012386c75d08091c263ac840487331d3c1cc40598e1a016237ac70900b1000637a80008de31bc400046058d6e15bc30285ec94430f84510495185ba25423a4c3db0e91277624389dc93b7121c4ed48d186ca234245ec6531179239616f88e49427195c50949e78812279a4a7c557129d17561ed85d48ba70f6c2e945d787b6175a24fc3d9093d12861ec84a087d70f541f543ed87aa0fb24bec3e312f900fe00e803e807b007401e43fb87ba0fea1fcc3dd07f10fde1ee83f681b3007c06c40dd803e037206bc01f01ad036e00f80da91c3095c47041e38042078a2f5c3e30bd5078601081e083cb00840f244b587c212d21bac35f06e917b61f185ec8bdf0f8c2f744ed86ca13b225bc3e1096d12ce1f084b286ff0d841bf45f187c617c21c0c3610701010600e804092eb0f844ba48fd803e23f253cc3e107ba29e2547c3230dae0d6a546c5c9151713642894a8986461b641ad4a878db22a1625384ce8e171c2c02c497b800225ec3894a838b861b32540c0b9057d29fe31685068dd71bac0004a7d806e07f253dc581046129e6266887894ef172435645478a8e152c4534a759206049a539c66b05d924ce044893294e313940d14a6f8c661482536c0d305a11ba600081b50dd21e1c391460d8956134430686c894d70a8c148806a8def000426f86f70e761dd238dc21303451bb608480010dda1c6a3a4c3990ba61d243c4877a94d3198406a82d094cf18dc3634a6588ca11843634a63803e00843d5865b05ad298631b82ce94bf033c21c4a5d8f5e06c43e14a5b87820f3430c4a5980da244a0cfc2ab07ea18620cec19f033a18fa52bc2e506b926be4d780f894ab127424d89128e3f1b5c2ef86148e0b016438287870e3d)) (q (ReplayFast.packedGroup 6 0x1a7a517c01d06ba0d5c1298085145d28e6253840f1471316e60f82cf034609641974c59834e1bba62bc5ab0b3a2c8262ac2db05a11c162538451099d05ae382816a98a7194c0e082be98a3178c30a4ae1836e2b82627c5b30b422c82626c2351897120434e4c4985be00ec07b4c018042008c2914bad87be0f8c2914655850a2eb2306c6e10c19171e1ed85c6858319541604a5587b229525cbc651172d2ebe0058c0094cf0b64533422f800e08ba337c66f175d30e64458912896b198425a4931983224c2614c2d918512e961378ba493d714b44f549b58b6626d2523c657148d29f614d8a7c980b1b5c6024c178cb6305a5e6c6591799271633089c4939b13844e64ac196262b025eac4531871272e33089ca925319844944b158b522f52589c5a716292c3e2d18b12923b2c0448e4af995f22c3a562c6dd15892ace4078ab297f300845fc484d879621321c0c023070130ee44680091875311e5f080dc988b020c01f4c438b4e1a7a620c301067130fe05481a704fe235a5dec1c1177930f623d8487002530ee446801300221dd261cc62f121d30de1df83fa986b0bdc2d386a4986714dc1bc8b97972e10b2618c62d0a0530be0eb865f16fd2e16330809a94cf299c5c28a2a985b0dcc283896b09c61204248800896ff154c5bf4c2b8b461a7a614c1d3052607fa488cc1912210dfe011837e94d328ac534806a955b2ab401e8202984f0bd424b86a4984b18f421b4a6786aa0d5c1498a66984713a40e885209253103c06984408a6314c426c892898430da44664c1f85a6054c167456d8b8a082c2b64c1d8566036260dc6c50d86055c2594c1593360dcc60a84e30926120c00443c7883610641e383749833007c01082d2855b07fc55682ac982f074c19482ce806f0a6c01b820693730ac44dc4c159336304e31c841c968f2d1c2164c1183521bba5ffc59112f1026e04d8bfe8ba3192c18785d10d59303e3328a76981b170c2fe4c0b907e09ec4084c09908a09ec40b4c07862e2b3a602c3250bc61b12546c64b151930061598a2b180201aa601c3e307c21b0a600c0d105a12ffe0a680d897fb129433f86c697f70ac40ee82d297f3146c1c04bf785620d82556c1ff010a080a4e5c2b3139524d63ec8aac859b24d4166498b8c86262a5fac407089a2422388c1450e212fce2db890a966319fc32c8b30943b0f7c1f083e30cb2287422049cf879e273a46ac3a70f120d8400f865911a92fbe0098bee97e3287c4024bef802200241d682b515ed2fb633385870d0d0b5616f82a5052628ac03580cb05a92fae0678661089e24125f2c65717c92ee623a8bb89323197c4c84be98bb624ea1b5ca050e7a0daa5f3c58b12f12f962f483250d892f8e16e80cb01fd2f86080814701f91cae39586f497bf02a43774bdd848208f42894bdb85a618f449249438d9e195c4a14bd783562f5a144c1b105112f660d586ee851306cc1444bd781521baa5eac55109c21402533c18114cd2f4e2ec84e70a4126d614e89b494cf05c4035497d8646196c1ab835514ce25f25e8c4d70a0d282e2a88a0a979f2ed43434bcd894e1b543614bcb8bbe195c36181570d892f260868470978f06a45d84bc58cce16243434bc38e96064c3774a9d850a163c54e47678ece12825e0c0b901da04d44ac4bbf837a06e446b4bb397661a225dec65315012d0e5a180ec97770c345534bb98cd21a225dbc15b01ed2ed631184f8976711cc20c4bb18e0e029c3754a67828e052c5334baf893619342e486aa974b14e45d24bab8b062eaa5d6c271153a244c5d5c6670d0d171e2e685c7122508be0248237045e15cc10d46b78d6e09841974ba9836e145a5d3c02b07d22e8a5d2c5cb0bfd02fe04980be974714dc1bc838c951b14b454649eb8c9a17244f54ba18c461a12533ca6705a12e7e158865f03ba0b5a4c0c6570bbe1b544c08528973b29dc311851093ef10e421e89f70c7a055c5344b9986f2145a336c66d17312e6e2038416973319bc4894b978c4e14425cac4e70c7d2e4e20d8b91802e03f25c7c48108312e3630e861304aa17c25c5c3790a212e264628740970f19ec24086a0970b06045c1c2a506b92e0613085ea96ff13842924b7d815e126442f4b7b8c7a10625bcc2351639252e2ab894a96ef19ac41946f1857e0aec378813f0e2e03025bac15b02012dce12e825f0d891d0e375874306f52dc63278b70930f0aa44c34b71861a0af25b7c4530c7a243a5b6c48707de13525b5c47b094a133a42ac855078e2a924c8c2db14560b3c16881df13212da61ff84011199290615882b306bd02ce05b80b311ad0b0605c82c087e70a8c1f98a4096cf19642298b65894e23ba5b1c2f106b92d862f386c496bf0a845aec2f106b12d6e17582ed0ace042438e875096b316443434b5790260bc43ee4b55862e22fa5a9c31506261bd25a8c5c30d552d3e43b8912969b01140964b4b86fa0e32098c305067204c41764b4984821d22591c0b516452d1e3138514968b176c33e86c296870ae40f74b4184da0c3c19b4b3f95de2bc459e8707014e069c37547798b360e643bc4b3d84fe2cee0b4833a9673229c44d86d511551d363a68478966f00b41c64b3587aa0f6c2fb4b33901a244a598c40d0c7d2cbe0d286ee8c1b0d64306897e965b05a437a4b2b89ca141a594c16106712c9e0c981ee964b) (ReplayFast.packedGroup 6 0x145c53b80af036e0ae417f882707470b64166406180c21fd2157c2ed066e04c4344845d0ca90786120866b03c2086e4d0887c83c3078444080610fea0f7c1f1855309c22eb464e851f036e075c32b8827193e22320f0c21b10fa0784335824106661a0c2f983e107c6191429a86870b02163c2c181310d120abc17f83010606209c32d86cd0c66141c431836707460cec34086e70d911a060ad847307a60f741f084cd08861a04489807700de0e3a340c45908b61c2443a83a586f210a21d1c2410b2201841e98285153a1c1c22d87250c5213740da42af8cd6090409883d305da0cdc22e8a9c843719ac4d0824083c3090456e888c80d30f4c19c82bd0576024c09980678326235a030c24100c2209c033883d06022c0a030c3a3074a241c030883d14521a0c3408ca70db221e2030ca29120e0e9403081e7048217cc0348333055e18cc33581e10d0e16042c5859110fa203c28185070aba32ac0ee875d04362f7e00c82329453019c41e824107c20f8c5818b0505fe28a44464067920e19ac65280670482241c1d183a507361a1c2c785831282069c2398bdf126a049c0c2887897bf241c1e98bb917bd3296661880f0482241c1e983a3074a0e6c1788935198a163c2c18ca4998b1a1c4834cc384822d644834cc18b1e32fe23b868c83c309044838bab01220f4c3358cbf12821a1c22e858f03c1019e08183a300ce045c0488cbf920e19ac1208c7305de0bb45d58195197b09143984cbb832a1cc265cccb910f1241e43c8cbb1112241c41e83a3074a0f741f0839b0f7a02ac49a8c9110f132ee483883d111232e636f843f88a610fa5c2c2cf170a0b3265ac2db02fa0d4a483c889120e32d441382ff195e0c1c446472b8e56072a65acb03048132be1f083e30cee28a632d86cc920f0adc44481e710f2241c44686d10cee28a2483c2410502241a656c2f70d4532965dc8c938152078662c874a8337066c0f04c89814e3162442c0af085d090643c8cb50f7a32b444483e307ba324c44282410c26185c13283d30dc232bc36a883d111a199465d880f1912283419d816502d2058419b890712f20c3c4138599197132266528c88997732d43de8cbb0896218a65dcc93110a0f741f182410c2e0a743fa8cad1112184c36a888d0cca1b8441e8caf196a1ef413283d3141a0cec4838b4112f22cf41dd816515d2209c65cc6f90eca1e0c23c8709072e116c22c887510c61aac21483790ba532de31a8440996b32b41f183dd1926221412086130c2e21e437086d508a62224446883d04ca0f741f08a0d067611cc0ad84cc99670c0419b4cb1818e0b4a64ec645193a2eb44404cad8482324c44283dd07c6185c30986dd0d9e223441e8ca984ca2b2a64ac6230a25300e0df81ee848332a4120888910f20f7464983e3110a1b6c30c8265192a300c565888c992b0f7464983e3110a1b6c30c82651913209c64a83369807196c6014241910a090440781b310fa155c0d687f4848332a4442894110f232bc120470987be0f842268ca28483322444689790482209c10e870908b20c1c50347098cca0eec44283df07a61c243de8beb10ea32b43a6877901521d7e0d588cc8e130eec1e980ab014e11e43a6875f0aca32b43848628992b0f841f182ff061a223436a86c894533254514424187a632244468665061a241c35786ad12f2283419c856304820eec22c8ae900ea244a657c64319321b544464cad8a5615942b1858710fa15444318b8b11013226649888507ba0f841f186d50c3232243644ca9992622141ee83e3107a32a43fa82a70c321b8443c4ca9907a324c44283dd07c632a443c4cab87be0f8c319862b0a5132961ef83e1088611246524ca98dc2186415081ad101d32661ef83e107c6190432186450c92191c4468881104e21d43648c99143a18cc1648528994f0f841f18ca6887f062c21f4bdf97be1d2a653c3230d91329643a8ca38cc223ba64ec6450c923272649c88519260e8c5898c71189d328604982be993f0c3415d4c9d9102075c4134c93901e324c1d183a5193706cc55f4c038cee1b3c6014c998cb6300a64bc0b1057d325632b8c02992731c44444c918dbe061424784d0991f0c344ac4c8984ca3222646c1b11149322e31082ba92f709542f646fb940a1bea05fc97b017d322617f8336990f2c0c42549b78b7226da642c7f90502227a641c5a50b72004a640c69f079a1a8263fc61f0d0d31f6093812b00fa013a553c317154d31ee01f80f898f30bdc2db867b0d4531d61df841e98e316044614c638c6e301253dc37310a50286050818510550f0e30d83c30c290286631812702060284562883316ee0a841778687041229ea050c0a118c6049c638883316ee040c639880498e320d436b880518c62de463a40a181420aac3538c7910661b746384c7998c6049c4028665020631ce17782230d0d31c6528835898df16044bc40a198c604b463883cb073e049c637811701421072638cc63025a013c6388c7298ef1bbc2cc874a98e7318c0968019024e31cc568846d083931d60d9882c98e7318c00281270756045a638cc63024e31be0a78c6f0dc220aa637c80506b20a9c50f4c6d8dae176c3644c6b8d5e09343554c69804e03b202cc0590f01319e016882298cb0d741ab82ab12a5318e5188495106531862ce850298bf19642594c5d8b3e))) (q (q (ReplayFast.packedGroup 6 0x1e4c2538875089a133a683ccab19a2341406b86d919f225942268aa498eb31d426a4ce78cfa339a682cd0101af341406b867f0cfa18d46688d07089a33bc20d4d0b80220052684c44d19de2e6a683cd0501ae19fc33e864719a233f42438d0501ae19fc33e8cff8c6a1306677841c81af32ac6688d0501be190426080d7090e33fa260ccab19a2341406f864109820c8c52180d7880e035a260c6470c8a1b64321864112ca2ff436386c51486224c67f84ab0bd20dbc68484c10156107468387da9a13105c1f8863d14c621d206bc44d094e249465286d912ca0c8c193832501ae21d404e8a8716d621742438a289a0f18f42058a6300d6011c56a43f1890e135420b83f10c7a298c0354d0599a2341432180ab0fce190c3238899089a18d44874d0599a2190c3238899138213844e48641080e113431f82b305621dd4681c3730835276e43a844d13b5340632189e099ff1b6432386450c82290c449832312762ff42f28cfc99d312346744cfd80120044009878899e700440048013101133466798cd101562142668cca719a233cc33b8cf719d933ce6798cc699f70f9430c4cf98c8e32ba679cca719a219f433f8cef0cee18d467a8cf299ef19f433f8cef19eb18d44b6c96d128133ce677811907361072668ccd1198d337605587dc99a3334432486470c8a037c320889d111e20ac27084070c7e0acc1588cdd101133be1b9836f075a0044009835e99c32d7c40b4cd1994e33846778cd099e31b5c2ef893a99df32ac66f80ab0a4d3396008801300121e1a670cca7195633846728ced81561f92672cce5195533ae2488ce98b6a2512672c6d30c921914672849109022af405589350fa2339e2f2893a99cb25142db81ad19c702ac3e74ce19142337e369895699bb25041b9847313e5335e272863e99ab0dbc2dc8508999f177c5e64cab9956333c32387f7089a2fd44008cd3880e2b4a655ccab0896334c41c4cab999e32ac6698647107e129c320844d11de0ddc41c802d0a9e02ac3e9848b101e0e2a669cccf1956334c66a8cd90c8e191466b8cae99b3101c2268ad299ab334c32486470c8a333c655864119aa3364668867717ea191c44a88cb0b62336e0d6881099b3335466b84a717ea20cc45788b3080e113427085510bbe249436482c90a41335e1bf88931416225266ac6d10daa22ca669c6490c8a0a042a58afb16060cec59e813501d2069c0f782490e5524460ee8910999f333c3fc4cd1836222a2667c61f1082029c0988b3d15de069c5504ccd80261db2665c4951579332617b8aec998f06c444d4cc58362210a58bc8470b3e2c5a4f8c2f713e1330e2a7854b10d932e63678b1c995f06c44484cab8c86329c3238899080e11346558ad3116d32ae321864717ea2262653c6431145329600f80230879327e47486c70d8a12c464ec5e300d525f64be893a9933007c01082cc990708d44864c7f9146123c3f34c65827e03b25d7cbaf116130f62708504985b02bc60ac1b717df0bfc1664baf8ca222625d6c09f08e12cee2ef852095f31f6c32887e095a7187c5d94abd81561f8255dca25148a1fa254ec6390826141a53cc5810a0528be281858118fd237627088dc8d1f1a3c552406180c228ba496c061125929ae0308c8294d301846324a6780c230f2388c0610e2128ae0308c2c85ab018416a4a2980c22fba50ec061175d285e0308a6893ef018460a499180c2299a4c3c06113ed25fe030899092a701844c3460d80c218324a8c06115a50026030800880230184008473580c21cd2499c0611575004e030801292630184515490180c224ca474c061142d237e030895291a301844a8488d80c229aa444c06112612206030897e90fb0184468487980c223a243ac06111bd01ae030806a907b290448048278b4e30ea407c367083d1fd600b83748f7b154c3de47d980c224b41a480d505991ef6270899b15591d76234863e887f2be440d85ad11650f8657580ec87bb187c4d043d3912216dc408439b8fca124c2418b2084831254240849112690786183833880c301840f088891932190c44686d110f101a613d8cb280c3018417f843f107a078444487f5060e21d4413406183c2222421f883d048228743ec84951172203c17b806107ba0f8419b833900d20a14138815b104e0e6c3de816110f21344368888d07a6198c53b888103ae32aa1e9c1e111120f4c576887d03562ec21cdc241087e20f419c815b03c2222450e87d9092a22e440782f7025a01243ae81e111120e6c552841f15da0dd250ec1e111120ce40ad81650f7a21e4229848914f1241e1428b3a80d3090421f8069107901ce03985fe91af0a1419d4875995e2232431c19505d11fd621f883d04820c04034c337050a09c4034443f887e078465c88888ebb114c43c472582fa2a5221fc7bd03c222241ee83e110f2324405587d887c7029c462421b8cd626820f0c879043622340f0883d0db20f8c21f87bc87c7086c44681e1107a329c41383e107c61b2417f8c9912b20af443a80af14391c2606e80fa8d03101c1efc6651765086e34088270482086c43a83df0cba2204332831714ed0f7e413840707be0f8455e84408d03086c43a870910f1086e33282410d02220410d866500c20f7c1f184e10aa6147c4648c308d03218c12085c90a6a190c33281e1107a018422283791866) (ReplayFast.packedGroup 6 0x1efc203851b17ea2b4c3e4451b81aa1f0225dc6470c86035432089c90f961eac44c80cf0a3612ec40182dd03ae35344e582d312020ac43ba8a2f807207f225dc643139203543e587ab0c8e2264067851b125e113c25d492f85b635240ef892e8977190c06a87cb0a3628bc3218647113227240678641080e10ec25d8418945f190c425851b02b628bc6808b07116928be321851b02b628bc45a8643160e212a28dc64301aa1f2c3238899089e272432180d50f96191c44c851b1383033c16d80fa8a37190c323889901aa1f2c4e486410a3622d44e08d4f1005270606787ab05ba075c2aa89c1190d353e3218d5113c1340632180d50f96191c44c89c9019e1eac3208d0110060b740eb85551382353a6a8c6430a3622d4517c55109c235443218a2f116d35462d489cc8a37190c323889901aa1f2c227851a990f272c16982b10ee9146e28d82ff0c8603543e58647113227240678c8710060b7407d4c878c86321a6a7c98714c60b4a28dc64301aa1f2c32388991392033c6a68803089e146a6a6c2dd03ae0b3228dc64313c2272432180d50f96191c44c8641114606b440e84e1019e101c5f5843b0946353428d82d71a06298a6a6ccd50a06169461d494999e2220431b80cb129129960eb82d481af19fc06b4a4f883610645328cee896319f4527408586b61b1c04284b100d503c60c3817501e201ac0ef82cc9a970dcc2834d49830e05d40354d4787ca0e3a58ac67f095a1b0a046c551162a184c30a8947011a0fe26a2c1d500d5350e22789609a8300443db4d3f81f60404066803b00d534f61848d3b84e20cda69cc17b00d534de04a80ac8eff002400880130efd34d62418cee9a67204c2d38cf29a6318dc31a82d10d7e10ea102c953040934be0eb82dd169201ac31d8d2b8bd23432692c495083d348e33e8cee9a43184c0468614983b0dfc5054baf8b6e141a541c67f19dd17f654185fc96f307742924b49983223a44684a6190ba33ba50bc2ff0b8627d624c86c8806b00d408049c180720b740eb82cd0d7a240407b48758aa6266a3ecc03901f919362b18b48886b2ebc325864d1125035e25686c681ab190406b843513ea191432480d50db21f6464f882f094e0c8c16c86c70d9226e431b867d1a46285a3ecc6490c82035c4fa80d5086a1b6406f87d9094e29846908b788fb31b643208c1d1485035632389f5086a035c32180df0c3e19043d589c9138222640eb87d91a5622ac22684071a4a22dc4d088b50aaa2f4c614887501aa2db42518c3a81ab155416c81d710be035449681fe9a570b640eb87bc8fb3272416c89c103ae191c44c87ab0666187c370891d0fb222d445b89a7134222aa50bcc17142e17ac43a82a5151d30760eb832305b2298416682cf09563072690c44d030a122c5434a6183ae0c8c16c8a610d8d27d64fa84351382327c2538641089a0e044774cd98cee1b4436149f593ea10d43248a4317ea33644194a6f8bbe29ba66cccd914851f56203899b0faa027431f8b3110aa19f45684a6f8aaa29ba686c37f0a5127d66958d2101ae075c21a89f5089a101c5698d0c9a5b101c22684a7124a034c477899b0e1e34b41b04d0d886a101c22680ab121e1f925e6c47b1a1927d6323861f13ea225a537ca6f179934b633f8a671a1134ae6908643116e190c3238899086a11343238cd3113134866928d2b05fe191c21a86d10cee035c5fa8489107e3484350889501561f6c45c82f7102134ae32384350da219dc320894312ca1b145fe88950b86179467e8ce9112215044658d298b0216ec60585f89a4f179427385289a4b190c323889917ea10d2691c00b00061e1a665c2f513212ae60578ab8994f168c2834c9f8c8a191c4494c0194f21a1a5bcc0ab0fa12d2e3a38b4a8d7b075c0ff44358c8a10d444e46218cfa217221ac6491056329c21a85df01ae155431080df0c3e19040eb85210a462384270837710ce226c2a281b310260a7434384f7040200941c544358c9220ac32080d7194e2de40eb84070c42187c44f89a11136154c2708b7f0e1e148431b86bd15a610d416b4b798c42191c65380d70c3e290c0eb89f596f222444d088950aaa177c4fa4b798c820dfc5bf470f8aa613844cd8d170c7d18863228ca70c86188438788af0d9e327c5bc8945114a16c46004c9f8c8a332a600c1b3102d1c3e324882b01ae329c69085550bbe300432081d70a4218cc45086cf193e0aa4387861a9a4315542ef8a4303ae27d61bf852293e31b3c35046218c8a345444e84070c92329c06b80df0c42190441588a1113e19dc433854901561f7424a89f506ce348444d81b309f227c44094d2183ae154c2708b7f13ee298c31f4d1f892233ca68ecd19114e15144364d1b876e0e1268cc5490a8221a268bc1d714c62dfa1cdc24107353456323888e9a270d9c4d24d118ace0bba683c1d300d53416677850499f312b44944cd1890a1a82655c49117ef120461d4a6385662fda06bc6430c8232ac06b88030c8a191c32487fd0fee1fac1918cd10db2129c5fe896519ce1b2456f89db8c6e17a453189da99a31fe406bccab0c82334406b8d050db2341c322864919f20c8c521882f094e11ec687cd0d0cfa17943614cf98db219045fe8cf9094e259433e8d0d890e1134533800900220d844774d079956334468286d91a0e0c8c19286491486)) (q (ReplayFast.packedGroup 6 0x3162444c661019e03f407d80831111334e24a82f7154a1a8a667c0cf0cc20e0448249c58c7a298c4e24caf835a2002656c77b0ba9081610288a2993f1004049842c983b064c28a487983fa0a341eec29b00d508164208205113a21e416e83dd015e033c06580f31839320e19c833700ea09a40b54c1d911e110c3d088670a760de42168b970c4e172428a889f036e254c0fe43dd913a0f74447844310ee0b74433853b06f22f6c3ee80a91726126c24e8bfb06720cdc0ad816701ee00941c6838b076226fc28a8bdd182b064c5504bfb85fe1aa45d482cc97e31bac39481c697b7037c5dbc11916f319c418382ed05d6065469b43dd87020b74330893d07ba202401c8b78972710a431286270d5e305428a4b7981ee2d060ad81e095a70de41c5484f86c6213a0bdc03b02f603da0b7c16f1a710f7615983dc950f0dec28b4a678366229252ecc991a0e0b3251cc98d01ed284e2d6888d046d27760d6881693b71a8c35085a90dc921d643b87f910ea1f74188c0a918b22d0418849c980de05aa4ccc67103c22bbc098816b060e01d419b49658fc225261bc87d68d6b1ad4350492984f20cea488c2611a19081642088a3040a1f743eac671060e078408d82ec840b228c3d0887710f2037c08c891106fe081444f8671060e078457187d492230b740eb80cf1396353428d82ff10120ce401c8bb692130bdc64148799082228c43b87f9168221e43ee80a918b20c4647b833b067209fc18848f782be059c37a4879914621d63fc8b4110ee037c08c8671060e07843eac131066e01d40b547498d421a8c35ac5b10dc9146e32f8bfa840b0b740eb865f0aaa149431d82d3183e03cc10244bb98d61d2435543f18ce20c1c17643dd881e034c0518975125103562748b78801f003c48840858c8a1924042882f01aa1f1464f80cd87022faa042c64901aa190425d808507e20f7452187b30fd61e4c25384510a3620c406682df0db2062c54384d307820fec02f8d3e8a37114425385df0aaa1b546678a6f118e1b2431a825d133201aa066c3dd0c9203344168a4301aa1ecc1f88451080e242428d40cd8c920f7425d80d50f6602143f583f109c2154c5098a430c82114451c84a70c92101c47b87d5019a1414196836f11aa21e21eec3f10976190435a81d710ea129c1ee80cf05ba11445ed43dd8c8212ec1f886b510ea075c53780d50f8e03544a487c312ca0f743e4496587e22fd443a49498c821ad41f888750976075c47f85e50aa6138469648758d6a0fc425d864701aa19043df82dd1292225443a83230db235344d18c99019634ba4a4c2dd03ae177c2aa86d51a1a231c31d8b4890eb191c35a81d70c820dfc5bf889110ea0f7444b487589760fc436886770c8e190435a81d701aa1efc1bf88650a92349c22984891196106431c84091a1a33f42e18d288d6b0fc404284bb0c8e03543d787f7019e129c22886b48a370f74419402f87161acc01743f187e2192441543f18a36190468a80cf07e20b740eb89cb05a618f4158861f819e113c5f58b9306c1103631d88751a2d0fc604287f881af12444be4085810a103425d80d70db2192406a864114861ecc253845103162a1c5b58d0e810b103425d80d70db2191c32180d50c820c8c5fe89c905b60214067896508a234c2042c40d09760c8c06a86430c8e035c04286d90c822ff44e482db1932062c1ad894919ce187c44b8cfd112a2684448818b0db20c8c5fe8ce708a627746778be50d8e12ac1f849c98db2339c19187bf12fa129c4b289db0d91035e042864901ae27244198a43089e334a4e4c0d7081a12ec19182db19323454067892f0e09262640d82f10fc91c16067844f01f5035e04281e701aa1f2406b8a5d19ee12ea06bc0d50976103432487b3010a1f2430f8cf10f8e26843e184e101aa19243d986470f7e187c32084070c7e0acc15887b706e6262420e40858c921c1406b808515a612ec33b840d0da6079c3248bf112430bcc490408589761034369867717ca190419180cf05b632646a4808501ed035e20680d501ae0bcc58f40d78e0a12ec20686d30cee192406a86410f660c8c67380d7190225f600480131a811c1625d840d0da619dc32380d514861efc19182db193225f41798cda881b1034382844d0e0a1034227851a92670d9c3594705881a191c06a87bf08a6345235fc4951959103625d86490c8e272435f840d107e24cc40f440d8d7e2724324840d15a612ec3828933894e033c35ac4071249103632489c9081a1afc38286b519a620ca46ac67d0cfe004a43cc63f0d9a2dbc2f281130026299c23846b58c8212ec35a8704907b17a419486cc8e0b191c6578647148612ec32084e106fe06b440887050cfa19fc41e470589c21c1441e84a50812340c31f82b10566235241eccef19fa16e4283470589c2349c2d2802103ba141c1b9883d0f11103635f89c90976192432086770da2307425386c30bca17a4206801f019e21e4382847d091a2b42206c4a70da2249421c840d004621e4382848d001224ca60ec647195e1afc25d86770da2232c3238ce9183a16dc2d18cfd112a302c4de8b6a990f101c20d46bf8d7e331a569c1b110591afe35f8d14949f0f941c246bf9392192432084bb0d6a20aa046c5a901191ad62038d0309c2033c5f5843b14c618fc33e86b50d7e293a4e4c0d50c8e) (ReplayFast.packedGroup 6 0x132c0a3838107ea35145374dcd9a7a22e419d830b02d22f1a6e5cbc50cd631cc4a080ab0d0e11742cc874c9b9316ac30e4dc78c760acc4cd83a69b8b075c4e8863b0a4934ee1818d3a92cb25943ed4dc3824a27642674dc18172225a69ac41b1a6a106249ec5a5127929b61598a6c845f017c14d822e9b7f06543774dbd92b6140a6ddc19508ba1bb2542c44d150923662d68557129e23642848373007936e667785068a0333bc280496592ca10ba6dbc0af1a4d36d6249848319e536ce2568cee9b630ecc3a64cb98cee32e25e4c0a718212d960c986e8962711345b244af895e2f22560cb131582167c40c4daf88d212da6d6c467096d2a7e54f8c9d8cb623a464e4dab99e6167c44f4b0f961e2afc2cf88a69b5312bc3634da78dea32244604da592b220ba019c07104e600ca6d1c5af1269368629a85129b3f0b9c1684d9d860220aa276c4ed0c7d15e62bc825b0bd52bde1d6801115ed342e33e867f001223546854c9d8daa1b1c36284ab1939366e2ca868c9b332b9433288869b2f123c36d8ac29b2b002c00187b69b270aec15e81c5038626ea6c8c40b0029363e13d87fe9adf18d433c867b1add363633c89da8c9b25e450683bb08b219326c5c979141a2f146c4c3bb0e99361e2cc85890ea1361603d81249b07095c20e45018b561402684cc8916592b862b1899389b6144242ec40713262174684464f8c9e2b826c0c1b7151935fe22e874c96eb19c45ba896e9afb18bc20c4d7b88b235e61ff842898c3138c6304d7781ba03e25f1c17717c535d61b9841e9ae709fc6a04d718b9214dc2884d6f99de105a6b6c257024935ae20c8d69883e10246774d6788ee1a221e3c039078d2d6e1dd8b5a9acb2a9c4b986ad049615ac0cc85d31aa31cbc3c14d318b2a13e22bdc897019e1f220d0c57b034213b257bc00900262bda0ccc67103322a9a4a6c5531299337e19c833700ea3542639c66b18e515b62c2856c8a67194c2994b498cb62d22007c65f001d2f0e33b8cde8b8f2f0c2e34d1f8c8e34c262dc2b118b530ce16e8d1e90eb0f5443a45cf8c96173a5cec64b17391c3e32f870e8c3f101c30f40f185b603c2545c651186515b6339856c9427000c50945338a662a2a43cc00d10f12d2616e8b4894cb197c532400f8562003a63ac48718e929be32c8a6e98f3021415f4a698dae29a2068c2b301a11ad617b86b48a63194429849f18cee27c2206c631081923762a888dc907b196c41e4c3d8aa630f2242c48518f1358e0c38c48936f13944db4bf385e62fca0cfc6e1033d349e04282bc93b712244ed4ce98da233a258ac65916291a3e34782348963195c2584c578cae349a06ac65f01a910fe277843e989f16c462749118b52315a12bc3cb1221066e12b819a929b13844a64d61807607f26afc54b03dd35762fc85ff076a0faa142c2851a83059c19d4b7196e2350419c49ab8cc226aa68bc1611a2d33de19b8339050a09c467b4d5b8b6a2aca666c011001233326acc6790cf624d26abc48d0b761a926aac5bb15a1354e17b86a49aa304dc0b54b2d82c22cb2592cb271649066617581990391353e01681ee893f1dbc24f4d418266019a068c0d10216028a43ec6db10f929561f38a549a7300ec0804d3785f21a82698c52906ee10b2697c03f01ed21f62d4887d129534b63548b969a5316443f14d1f9932234401d81890201274632f89d09a2f05a43834ae1954e2b843564d158b5a187260ac4971829343e12d85f09a0f16bc3524d018492144a61fc5bb156930562da86a28e071c0c3ab4405880a18a25ddc1b1035a1de254bc1b7004a080249ec4e30a051ad624b85bb0d45081610288a280cf0af4049833706720aec03a823d00cd19b661f833a840b1ad44508841040a20ac60a8a97113a199418687a1057a281c336888f084a18a426b893d0c5e2eca336c4070cd92a5e43b8665061a340415e8a070ba2109454b493d861a2eec35681b7127934061868629177614343564cf782be2f5a5cec5c91739262e0e882008d6b081441588410ce2305467b8841040a20ac186887701be04644b086b5111e204c4c5849d190533de3ee830d057a2eec19b83390126064c11e815f00ea2a8260ac30d089e223c15e8bbb017602f419b8339047a01d460a4acb84f62b2a653c4e3194d333e2038c25946210625c7c409171d2f5e5eb870697f7135c31449e98a5e27a25edc1b310852f0e1ed83d90d612df60d480ac96eb2df4357466d857a2df450345cf8b92173a2e3c5c70cda1ab2561c2f715852a2e0e08a8a968318c461249db8902347a4c3c9db15ae130631a867b0981244600c837490eb01dc0b54205840a228a3ecc1d3051a07f22e7c5130c462b6a102c875040a173c3ec8911130e2102488c1d70cbe1e8416e803900762d0406380cb101201ac48889b89683197c28d82d3056620224e5c9a1113d173e10289cb0fba173c66788ba8b9f2274420887710ea0b741028ccf111e219c054853b06f22e4c24d8b41004a0e2c1c683b1137e144428a85cf17852d065c983790a762d040578b970d522dd419c4b4197f626364c680fe93972f6c420498785ba2d04080493d8b863432488c4e912211f660eb865f05ba033c4c389cb127a1f641b04b938a760de44428b9299a70ff42144987819e261a43ac87510811ad617b849519a62a9435a4cdb8152)))) (q (q (q (ReplayFast.packedGroup 6 0x19342c78591108a205c09e8d290532141c119823106e60bc43f0804d17722962232cde711621d64456870d08461ff404286630c5618d431b863310fe1e9422b8465027a34a44a0868717662eac1dd85910886244c20e85031bb215ac03683670a5621ac41782ff07d223441c780290f89379e33f867d19c91d6621187fd0aae18cc281870d8cc62322211c1e711ce18cc64680850cc61a1c2c0850706ce140c0d381ad0d120eec23984ef03ce18ac31a863710fe1064521886b0aba110c45885f3027a34a421186290aca1d643bb859a8847069c0d683bb010a025c22d8c59118a1de437a870d0ac61acc21186aa9ba3105c5958ca7081237426d8c59117561a1c34686010cd236c26f2c59d0b56002265eca6b1655302643f8d970db616c43f088cb062208d2122c66b0d0e163c1574227866621fc40b8c09066e16445e488d30d0e1a343b08b2d0cd209141138478978f22c443f8677092a32e445689071992205c45c88d302c20c0c5e345438b16150c27c485d8c8a14ec1bc8a1689db195c276483b9082069c41d884710ba06b4403485d8362210c2d6885d0916079c65e89cd06ce211441c88e7089600b41c58379107e243e203844d121d20ee42e81ad107532f620e86390812317c283483b9092046441d8b6f928219ac5d580a70d0e163c3a6845d05de32f4176485d9092122c0d8884303ce046441d87b5035a069c403866b10ba17cc34385810b1e160c34480ad0e9a114c5b7841f12b6024404a84571aea2a941b785030f1a0bbc55a855d04121c6c28c857e90bb379442288390702122c3da866b1086021408c883b0d0e1a241dd80ad17aa114c5b78097154a18a442e8565107e1de422283791af53796403884311ba211a5a6c1831699378e335808512822fb434383bb0e9a13c46f0c45b0c51276623589d89bbf021433886288d7b155435e443d84de0a0c385440f881e032421e42cb86820b2c07d4ddd87820fe2698c62908020ffc5b48c211a61376e179869e81830afc15d813f018115ae694897305da1ab42b58195012a1cc26eccd29062e25bc55389730d5a024c0c98ab69baf004c0e685e7042a098a6a0cd3d198219541858d888cab2eac5dc8cc1122619546a04b618cfa2d826eac1b7127137462da8dcc9b9f338c3d8452d89b214b427c4c3f987e201a6e6c3ad00260024008835f06c6105a6e5c72d039127fe31e83fd13fe0b4a6c7c5cb037e145a015c02b1a570a0c0f74b75862e2dd262fc5b90b4a2ad261fc5a7187d10c6218837e842f34ac10b86c50d92019462f4d4f8a7e353a4cfc367133d285e05c8959172e285c217464d860e17d63328643140e1ab419b89790bea19325b8c30d16e12b8609a89c88d5f1a1c34483bb15c21de209ec31b05da04f43574cd98bf218042e58874970333645c08bfc81af120406b49938b8a264a6c4cbb9066e0ce40af865499b3129466c4d539826141a6a2c4f100d134b624a8d529a57096410b4d2986320bac12386ac9a2b155459dc65716753196696842e988f11345cd4879839e21e25e6c5571a29221632d86c50c6e221416b49838cb615544c14b958aaa27f2599cc4701f92ca600e8039109d2a160ea8d2a95070c0445f4a43883a1884541863e93cf09cc6c7498197da2f1440a40d1828e0362031c06301a20d7a276c67d172911a62598469075613b2492c40b0812045a460c45d1b11203633b86d105ee2432157c66b055d0886335868705d604c419b823b044223023b5c1891a9208122fec64706f214ec28a45c7826a31921dec3e707d2171a019c0330bfa201441586d5135220c2113c3bd044d17f601985fd124a19244088449017220343538a8516521b5440c89071a7a2eac385876b1a521a1c344858f1a8a2cca492c5fd0c9200cc35389e70daa37322fec0330bfa204c20386d5094e113440c8925015e20343248907165234f438382bf014e064c37545fd806617f44c0405987b601642ea45fd8daa1134253865912522f345948a4302b6372c2c886870d1a198c23984cd07ca22e417f83350bf9372e4418bc69487234c4418dd6806700cc521882a950b204c4f3c64901be279c5948bcd12522a12594c30b16512a1644780b91b9d24a60b48928948700cc409898186022f3419c887717922cb2034c0970c5100ce5218887103620cc0348897006605840b4895906122f1a034ca6f00d222ca019c8970892192405c888711a60cec0768339116609e413482ff06161bd401982bf06fe06dc4c088af06f2070c21684010ddd290e5428a431b9620344028811017211244ac82bf06120c2c0c98bb102d2241c6e84dcd9baa05840b48ddd0666225460588731b99372e6ec88251b95376652186a71bb205840b48ddb1bbb02e42248bcd1b9d376e4398bcd178d376652186a71bb202e4224833b04f209a419c830b1b9f373c1eb83d9085d37664398dd7867609e4134833906162f1a6eacbcd06760ce413d82790616220c44a80b90892373a6e9c30112b13746076833b067201c4184830b1181373e38586f90ed634a434486871b0e35161ff8459085534a63128669194b12842154bcd86122d161348336950b29bc5a288050602271c19c87cf02b6122c5424b45968a19ac3438591188220c25a2c15b02ca2a14239848b1a521a32537c44d094e101c4928659194a2c4c5a28bcd150a) (ReplayFast.packedGroup 6 0x22ba476c4bb0c9a22ba46dc5f90c0204d4126887491b32ee45d588d8901f155c63047c5913a2ac40d987fd114a22e445686d50552176c2ab859d0c291e1e023889d08a635d447587868c1b02a437788f68ba70bfc6db44bb8666011c44e84bb043a18342e9862b09122f5469b460d8976227436886db11622b2c45645d38976174c5338047113a1834697848d08a635ba306c8cb1139174e25d889d0ba622b4306870d14ce33a46f4470d87562e02306c4bb159622c22e9c4bb0b52299a25dc227116219dc44e86d1102e21fc25d88ad0ba616dc2d385bb114a339423e8b810cb61a8441782f7060233dc3f045d3844e22c433b889d0da2232a25dc227116219dc44e86d1102e16c446543d185223142113c307033f19c4042856a808f2274042870d008e2114173819f16c622ba0cfc7c5157a067c4568047108a1c3417182e7044e22943358a9a844f046443f8de2833f1f140558047108a089c10e8d96808f011c456819f115e365c44e819f008e22b43e280ab0fc2061424588af07a2049c0818c7287a30bc46f5419f8f8a227424486df178e205c0d980ab114a27544aa87e0808f2274023819f030a37c43f04047808e22c444e847309122834457419f808e22c438687c507a2224c0cf82d9105e11d605c896e833f0f44449819f0f8a22743708047116221fc5ac88af0cca28343438475093602ac3f08d8b19c111d61dd80471162199444e86e10be61f140428c6b0d56158c25d85d308ea1df43f08bc919c10f463e2889d0dc221ac225804711621c3422684d5099e0f9424c8345105e0b643fe88e7005a203c1c74345810a24520cfc89d0dc2011c45885f30e1a02143d282ff033e113426a83f5126220bc17281e70ce235920cfc2ff0f8a227437087a51126067c46d89311b49067e44983d10e1a0d1417f87c5008e227437087a502ae12dc1d5834d00d60fd40cf861b12b220bc16c87fd0ab606b42d6881687a30bfc3e2831f1b490d3613085f0808f2274370870d0f8a011c17f8323105e0b9453789591125011e44e87c5069a011c0c28abc869b22743d2848708f633942ed8c6d0c1a2882023c89d0dc2011c1a684a507a23394306c59d0b4237ba1e8c5ab0b6637ba1a6c8ed0d91011e386889d0f4a18341a686e1121e264425580471bce33942ed86c50c3218bc25e8418808f2274370870d0f8a1e941f7861d0c32178c03583d1008e2af21e8c3d1011e0dc40fd8040932322743708c6d09a20fbc672490f8f8a22743d284090cfe129436488db0bc601ac2578abc8e1b1c343fe87c510fe243c59f8844921f1c343fe8991115a1f1455e889d0dc21c343fe81ad102e0a844874b598ffa2d64649884496b322744c888ad035a302440b4991913a17cc5ac88af192621144c886d1160a22c2649c9dd178f227436f8d6105e6355c6974b59835a365a46cccc119251c363868845178e22bc5ad866b105e23645ac88ad14ce2a6e44e87a508ca155c32688b1193a0aa44648a9a91b32f1c45788d9115a365e3e2866b0156021443f86870d122eac2c7874d08b618a40cb8b6e91b31c344228bc7115e227432688b1102e1f1443f86d50156378c46c88a4978f1c34422889d010a2d8e5b186d10db622c445683070ce222e42b54b6393221f1444e80ab0fc2365c43e8dee93231f144568b6301561f845e38acb13212d8e45281b31323205c3e2808501561f8448488c1860e37f2386c7c5113a1c344608299157a243e0c28b6291831c340f387c5113a021443f87a5102e02ac05387e103521bac394890f11263814417899105ea22bc5e2866b128231cc46086869c0b256405c82bf06260722386c7c5157a227437086df115e1b644588665115a122c34385910e1a205a6b0c89d05e6310c6ab8d60953f32740c18a9e9ac335843504e038cb619dc19186d30d8d38064a088ae9bff19c46ec4dfd8ce215aa621c2f3188537e601d8df905662d226fdc2f315d9275631a89d51a5d33fe56b848519fe2bb26fcc65b05ba1e9401c803b0f0e23a44dc4a8f85b20a9c36b8a8f0cb6268c6a48c63169137de01c82069beb073c0ff4df3880e113c20c4405810a10124e1c4950b521b744e14df181561f126f7ca67102d37b63678944922b19c448a4deb8cd62d6440b4de98b463392634c5811309058e0b18c689ac311f46724d2f8cf619e46724cf5830a1b841ae4c918cb21b1261ac35d06ae0c844964c0185ba0ac40e78d61169105ee16e80c7056605ec5a449699aea23ac4b4878696b721fc08ec66b0602192415e82ed02620ce434386890132117408e8b5a970b04c40334b4d91be179c131470d8db222c4332870d05e206140938103105e296618b82ec8e1b0bc410e8185023221fc3d2848b169a049c5c2893102061f1454988ad0e1a1cd41ac86df0db222bc458866505de06545b7470d85e20614245812d0096049c0868ce50e1a22bc36f8c348e1b06143d282f1091604b4093804902161e1c0a88b4d12622a4c025866b0e1a29625c2c2db05e206145a6812d1262012465a87250e6a032c697470d8f4a24c415884530e1a0fec3fe855d1922323445784e518012966178848b030a04b40258b4d07f613323acc04902591c3616c81cf170915f65f388ac88cb11941b78cf488cb108c3fe80850cc618cc43f8de711621c343ac88ad08ca33942b0857d0d0e)) (q (ReplayFast.packedGroup 6 0x217433587a50d0e378c62b86570b021e8c5fe84e11b71007616980030016003421187850916089c02d895f0f3e00746ca80b91ba625bc3ca8775030a1b642678c7516d627646e1812705e2013a00ec01d003e2572211c22705a600740068003003e002c055878b08a603e40ad818b18821e321d6c3c507f50b4e006800300162022161c00d0006002c404800d0586365422587988587089c32480230f360034001800b05861e345b8877516ce1e7c22287988587110c00e801f031603e2113c793044e196c3d5800d0016000c16183470f190b0e3c982270cb61eac330879f0c8200843cd801f058604641d687a905a60b3417f8a0709361194178842288cb1e4c113865f008e0eb43d4865b0f5619c400f802105a60b3417f8a770f4e0b0c3208a070cc21e7c3d0849b02321e6c67a82a10847362c3c842d385a61e4c113865b0f560eb43d486710cc21e7c32f80470c8218bc006800300160b6416d878f1b2a14f409e8d29141a029c0d38473083a1cec1b3879907bb0de435942d38f26089c330800d0006002c54882db05a50eb6161800d0006002c17a83ad0dbe20221d6c2270c560034001800b0d42123c40442c38006002c00682c30f090b4e3c982270cc20034001800b09762a42161c3ad0f26003416d80ab1b29089e3c9800d0006002c16182d30eea0c8c64c82db1b2a089c0558784844f0b4c161800d0006002c3ba8bc3044d0b4e33882c3044e1e4c006800300160b4c16c82db0f1e3654055878505ea12540068003001606b40d8877119fe1e8a169c02300420034001801f00160b4c166863b0c6e0bfc1ee86dd06860d2c3d384231b2a02ac53b87850f4a23d430285288847007400f80f687bb007c01082d30c6e0034001800b12ae1e141d6c0ab0f0e1e2a161c00d0006002c3c682c3068f190c183867112e60cdc10f856a8587003400580030f1a089c3c98021003a007c3ba82c3059a0bfc21183370672365413281650f0a07f43d0880d0f1e2ac43c842c3801a000c0058775044e1e84368867711960b0c0d881ad0f4616dc3b842c3844e0034001800b0eea19dc368802311961e4c3c782dd1b2a02ac3c289090f2206cc3d18c2f19d221f42d1870d0759089e3d482270f2a0f743c98021003e0d1c16182cd05fe0c8c3d5801d003e15f423244bb803a007c22184bb01fd1e1e00e801f0afb03dc25dc18b0f411196042866b001a365450680ab014e0bac176813d1b750b0e31e866b0f261e6c006800300160b6416d82c30f1e36540558785035a2ecc0d3877105e211540c28b6f15261e9a1a3c7a9044e1e54335879300420034001801f00160b5c60c82ff068e0cf419182db0f56365450680ab08e629d43c2422787ba1ea4113866b0f3e00346ca800b00062a44344868708ca029c3c780ab0776191c3c980230f36378c3d18c2f008e1e641bc853b1af61d344df85630a2111963cd8b3e8847007400f8a38844f0034001800b10121ea40108793003e108c3c782dd059a0bfc113442388a619ac00e879b001a000c00f800b01f2056c0bf813115de19b43c243dd80460034001801f001624142268808844f007400f8453131903363e387ff112a2ef44184047913a033442283dd0dbe089c023818b09122f1c40b8b8f154a31d4672869d0b46299a1eec08507ba1ff421188ad008e2274066884503161b8425d8227099e1264435898f07ea06c44528d751be6106401f889307fa03e42228a2c87bb108c4568047113a033442286e10976089c4c783f5115e0a9c33583dc884722bc23284230be615f441787870ffa06b4646881710fe1f84458487f844e227402380cd108a062c36c8b6b18ea33942ae893c8fc302146ff4787844e227402380cd108a062c04287a503ce0b7c54c81fd118603ec01d85910b1602bc03582bf0472064c52681c88afb22bc23284230be6227402380cd108a062c16d8a89116215f445288af113a0334422804705b6062c54488b10cca17cc1138085141a230c23985810b221e1c1588969176615ac317855d05fe30ca232c465097711cc7004465915e089c44e8047019a21140c5808508ca22c433284bb0fc2376441747e1844e227402380cd108a062c16d87c5819603ea25dc8af113a033442280470316089c2328bff1161119636c84ab099d108e06688450f4a24b439a89dd0ff90f7644e8047019a21140c580850f4a079c16f835b05fe24c446f882f1aca22c2128c1f10599089e023845311390336023889d08a612ec457894108e612ec45780cd0ffa19ac43f8aef0262089c090866c844f089c45684bb115e2d6c41780cd0ffa108c02380df113a21fc3d287e113322a7c4584227897622bc5ad80cd0ffa1194335804701be21fc11382810a9609143438303060a160c32a833b10ea27242ff8b251aa2175a066c3dd008e227422984bb115e2d6c4178465102e011c44e87a5019a09421eec4bb115e2d6c41780471bf21934458425185ba2f8c101820704a20f72066c4bb115e03344528b5b105e21fc2ab88ad0c9a09144588303060a1f1432a87e0819b21ac25d88af0cd6011c042887f16b615144178687019a161c44981ab09e234c23e2c89d008e05fc16e8df90201119653388ed116212ec4578047113a1e945ad882f0cb6114c232890f115a1b5464e818916da2dac67285db16161f12487c4bb1352) (ReplayFast.packedGroup 6 0x306c0338beb0e9108be0d6881282cf0ccc04288a102ce12bc19688130dca1f744678205045e1f02467c495197227f2372c32d0be60ccc08c82f90f3e27c457e867718ba276a196c6e50fba0a742d885f306661e7c3538afd0cee37b462689db092228fc2ed806707f2017c02e832d119e1d22196cc1b0966196c19686c8919f32445f588ce8f3f0ccc042879e8dcb16c417b86bf0cf619e44da8cf2895f228419981670dca16c425788a3010a08143e0821d0156218e3ee86bf0cc60c1c2b544af8be62bf433b84ae8dcb28544098333010a21dc3728ded040a232c3e046e5942a0ccc04289db092a19e43ee86e50f3f08143a4c0ab0f811b962f98afd095f156c4fd422f90ee232a0b3c8a102ce218c3ee889f066626b429481d71442226c0d98813045e218c3ee889f02ce26b429481d71442226c0d9881305ee0ccc6968a650dc908be17b84950b4e16ec679867b081226943a484af04ae0dd4095822f08d61e7c0354a218ffa17a43d4881310ce16042e1827b0a9217e2431c167113e218c3fe8813050a22e40af83030352291a431c89f10ee226c67b80a9050a057c5334167913e29040b38a210fba057c4314a21892a25145104863913e0214142853515ba288405489ad046a218c32d82ff06061b1455085c30326065c28941679482227c19986e50cee059c40986bf0fba0a145328699015602a43e08df3111e057c43183031542064c0cb85fd10cd218e0af8285066e0ce4138811b10c62a820afc30502be0ce2532c6770d46276c44f86bf0fba0a1443b80a9135a299444d8cf7060a299e1818aa294cb196c33b86a3194e28ac54e89530c41059e44f827b11720cec09a81a902ce1f741818a4d02d201bc03b87c11a86219c44788bb1745293643b8bb102d5059e09a81670606291e0548aa09483227c29a88770b02290440981b304f622e444d833b0bf2180409a85a30b6a1714126807719e6115c48983e710cd29062c0889f0a6a08742db85bb113634cc26c8a2d9a2613e2510cadd114528562d489fd1025282e2308cf293fb06cc44d49fb88ca155436286c30c2a34840ab825311d20cb24fac52b0a5e18124eec93106b5262e191898a93ab168c4a2434985be0d2449689d181960b32458c5c90a6a0de45d488b0939b06dc0eb89c9954e20aa4d6c08510ee20ac6ce800a934f032c03549999056367445f49958cda336c47b42a5854a28524c8c52905ad263e20385590c7d000e0018c34931b000c665498b80062a3a4c1c00316991dae001876a82df000c0b7497f80062dd24b4c0031b8d213e001884e8f57000c3d54965800635224aec0031a7d1e8600187a081e3000c078492d800624b24aac00314d11c46001871085ab000c16a495380062902309c0030c2525460018952929b000c4a8473580061cd21afc00306bd0d960018364874f000c1d3436380060d8a1cec0030739217e001885e9263000c498490180062402474c00311d1237e00188de91a3000c468488d80062232440c003110101ae001806a928702ac3e3492f90ae02a46084929835a1ffa48ac489188d243e0e8851e91ff0bd424a895716321a92465c929119523b63358687128231cc22e8d86919706a45788bb106062d12050c81f0fa2028441843a980060ea446548e7800623743db8333073a0e9c1d486a70c86239c10248dd91ba25040018473109d239e22989db1b99237600183a90156232e1cd884e91630de429d85c9151602bc5f78b9c915f155429481d709c122164fa88848a17178c19286c8869b142c1a648ad8a162b32452c50b1a1d068628581a08af3142c2bc4047972a011a234c50b08d12276542804689db13b402346bd8d7a011a449c983008d21fe68a804690fb2cec023486b9b8a011a422c50b12c9193e3278046907b2654023482f9846011a410cd1f008d205e4e88046901b30bc02347fd929a011a3dec98b008d146e28d80468f572994023400f801e011a3d4c8ff008d10362068046811b023402347a791ba011a3d2c50b15f110d628584348f47353402347a1925e011a3cfc83d008d12c625880468f37339c023470f8e1e011a3ccccf1008d03c607880468f2f30f402340d581aa011a3cacd0d008d1e4e3de80468f232dfc023478f97ca011a3c5c50b17191e1e52380468e772e7c023471f97a6011a386c9cd008d197e4a180468cbb2f2c02346579416011a309c97f008d181638f80468be3142c47345ef93f6011a2f5c9fd008d17a64d680468bcb269c02345e19042011a0edc1db008d077e0ef804683ab0754023451d8a3a011a0e8c1d1008d07760ee80468bbf178402345198a32011a2ecc5e9008d15f62f280468abb176402344e989d2011a0ebc1d7008d156e32b80468ab3197402345558aaa011a2a9c553008d1546285855a8a53197c02345258a161e5a0f1c50b03c5148e28585ea83cb142c0f245218a52011a28fc523008d139e290804689c3149402344bb8a3e011a232c5df008d108e28585ee8703139c02342d389c2011a161c50b0be1089e285855880cf142c1c0405b8aa2011a011c50b0ab900862ce8612803f0b7c0fe401d854e155c30e400d86b20d5c14c82e48017019c69381330671000e00e8003001600342118785044e0b0c169802300421e6c229844d1b2a1e643cf80b91ba625644b7879505fe1dd45e186d90f52))) (q (q (ReplayFast.packedGroup 6 0x1a1c1dd858110ee242c2a9816f03fa00ec2bc8d9d055d05be322889f00a60ccc34a87c1040a19ac43e889b17561a242398687077616041e58877036e252c0e9857900da01741228131060619545a787dd08ae05bc022817b15a915e61998645040a300432d83cb169223a431d863705661b1428388090af22f7a4a5c82b1b3a0aea485c33303fe081c01d88cf986217a428186450c6618ec272820516922dcc0f2461780a619ac34a87c10d0e160419983cb10ee0a744678119010a378c44d894f0aae00ec0ff82050aae0a7466a85e90a060fe431d84e50c2e2d2412f81e4919f014c33586950f821a1c2c083cb109a228444d484d853a253c2ab8c610076294c0ff884d136208ca450c0530fba2ee433586890d0e0eec43b8bed0e961f740548bd890ff0acc658487d9396014a34accdd0d2a226c409c11900a621dc6f1469599ba037c2f0889f00a6241c43b866b048a2bc44a0869506062ec4372c45d0d670654177469580a62eac4838877048a2bc446183030b1e2d3a2f0c3cb0aae31842d68a530a0627dc6da8cef0c6618e431d84e506be10640878455123e10cc23845cd965e07bc01386f4898313a40e8887e895f10dc364806708c90fde0c38d3887bb25541aa818711bd0f2e409805310ee31cc4a08bc51186025422e81a918ed0d9631b8c54869709342ea4341966233ba117c4e506c9085e02d82d310f907e650688a28333156c23286c4803f00ec00f416785a618fa046c4650d85014e450808d02ce07e4240867b10262104042822f0ff2085c02986a30d3a0bd448e87dd0ce20d0405580a9171e26943e08ae3027a06cc221844f06ce226c0d4888f10ce17a41ee8aa080a7204c11787f91082085c1a5882b00a6110c5c74053908208bc1d587f91026085c1cf85f30b7a0d040cc83f710ce120422b808510ee06a44d28df306ce0dcc27f888f06fe014c1bc8993070a327c1f388cc80a719ec1d5839f10820f2c451891d1786156c3c7805312ca0a94242c8df1b5201aa1e5c2df0d4e27340ff897b0a3d06664098217068216043e081a9014e02ac37587dd0e522f0c45185cd062e301c0cc434b873e17cc1d585bd0812120433d808506962e3c4d2845506e613f4330835192a618fa1a5c2d90e1e219c20e879f06e613f444788bb12a618fc32d88b111450d062a48866842f120433d889f15e62c744fe41f9914202340b381f91082242c40982f5092a06cc44d8ad70982305467941f982ce204c04688a11422204c1e581f919de27f20fcc81303f2085a165c1d70bc9085e0d985e1113507e61e58813042e07e4415421790820b7c042879f06960b2c48e8af3042e223a165c41508260d4433c80850d3e27f420984150f3e223c16f84e31a06219c45d89530c7e196c16588a3134637741a088b1113d0d4616f85a30ade15cc34a869b078e000c5f08965125a0c7c0e9826286971e7c33c83a110820b7c25786e5111e19e4042869d123a085e45d88b110cd07e633c83a11026210437281f9095e085c34e434193460a9c47285dd0c3107e60428841079619e440986e5119e0d0424a87dd082a0d9c05481b3113606a4271894b0a061bbc44f81f9042f301c48e41f9810a219c33c881310ee1a7c60388a303f202bc15e82bf16a609f41f485ff0b86143c64888bb0d6507e64d183a105be03ec07e896506a207e42f38dd7042e260a1a0c41505be0bfc15e80af01f60d2c1a0869e8797204c24283ca919f14ec4334485890a276a372c5a313f917762ee806a84a3032c12880f68a5b0d4c34c835a8797204c1e5848519e512be5798dab0d3912160d98ca711350f2e409841d0c72102c1e5839d007206cc00d89cf11350f2e4fe85b51655059e046884111420bcc25781670ff21b944ed84850a5a18d433d8cf30b76107414c83cb046d14b642086e513b60bcc35086a3123a16ec67984af02ce1fe410e852d0fc220aa296c2f30d4616ec2c08aed05be0a64257889f134a226c1b3852d03ae07f401c8374890b228404686e513b6210417987c1119e1a8448e848512171d243ee48cf914219dc451848519b9173618e85cd140224e2242c8a1011a2104257889f0dca059c3fc829905e6275c679867b090a1afc44d85810a82233c516486389d2218a467c8a1011a1b9442082f3095e059c3fc829913ae33cc242889b0cf6227c0d5840913b6021426b84d915c6233c41582d903ae14a40fe863f0fea214a467caa712de07240588af490c714a4158863e8dcb210433c8c43123a169c33c86bf0fba12bc0b387f90ce21b923cfc06717d51b962d382f3053202ac3e08231041208444b28a9505fe0baa257c2f30dba16c45628d8d0d3d059e0f382f3043a021443b889f02ce242c45184af0cf21afc3ee8cc70ce22b8c055813d19b61f046ff86f51456329c49e882b00da254c0118612895f0bcc4ed86a30cf606c444d8cef12d5059e2db8cc6811b22840b387f9011a227c64281ad102621dc581833b026a06c444d85b70dca19e435f84ae8dcb21dc4ed84c1199212be3ee8aef1329023604685b10b522aea046c7f9011a08ba196c69f092a0be2046c7f9065a17cc25788a315fe19dc232808d198d12be35383330f3e1f7417b84950ff2261c663432d810a21dc117821d065a0c44431432d845e17cc4518aff0cee37b46968c4d13b61f742ed89990cb6) (ReplayFast.packedGroup 6 0x1cf403c838f06da0ee41db868c83d71914415801f0ff2070415f80af00ce113c4828659054504be00f87f903d6223c0fc81c1105604bc157c06717d62382097c01f0ff207e40e0882b03d6223c097886700ce00b45f587c0825f007c3fc82af03d614f40fc81c1037606fc447812f190e0abc0f5801f0ff214f40fc81bf03760704097888f105619840db840707960dcc4a9806717d624143e080d3015620243ee84e50e3634d2097c88f089e1f0405587dd025e08161e5816f113e16b428389f309c636d2097c88f10ce0d9c1c78415089e1f04053812f00aa01dc1f0412f80a6029c1f2882b06e6254c4478661080e0f2c0b7889f0b5a21dc5d88a05025e1d4c44683ed0c3a0ed427d89791486228a0fcc1eb111e07e432c86611392228a0fcc01f0ff207ac447820510ce113c3e082af0a7a19142218d4f04ca0f141bb840703f211041e883f90a26170c1ee43f9803e1fe40f5888f040a219c22787c1005a0abc29e80530886353c1e5816f113e16b426b862309ba141c1b3838f00f2024c502875307da0ed41d9868a87a307ac4478407003e1fe4157853d078a0ddc0fc844109320814433844f0f8219142218d4f04ca0f2c0b7889f0b5a0f742e1851311c6135c311882b0a0e0dcc20a895314860f421eec867003e1fe43e0802d079605bc44f85ad0c320f941c783670a0e27cc2718a5b141507e600f87f903d6223c1028867089e1f0401682af0a7a191402984431a9e09941e5816f113e16b421983dd0a26170c30c83e5071e0d9c28389f30c6611cc36181f887bb07ac447820510ce007c3fc844f0f8200b4157853d0c8a110c0578d4f04ca101c1e5816f113e16b426b8507057e0d9c1b9841510560e3c4a980d307ca290c31f88090c3215dc45282c304be29c2102c01f0ff20abc0f5853d078a0ddc322888f080e0f2c0b7889f0b5a219c10287c111c200b46a78265190e0d9c1b9838f07ca186430e85c309f6144c31183dd015e0afc415866112a61064231863f1a4612d21eec40710be241424c865907a31aac45143c58c8a219c00f87f9040a1f0401683cb02de227c15785ad11c2145c6a7838d0b86099467d420580ce07ac4478407055e05bc44f83cb17d6113c4158d03040a202415184e50b5a2cac32c83c511de176c6d943c5936e2cac58a88d5147633ba151caa7114508162278407081e03243188659123e25d442f41eb840a007c3fc81eb07a108161e28651055e108400f87f90a7a219c1bc88bb079605bc44f85ad0bfa145c26b86270b86141c1d2836709320e141f2861905420a8c42082050d9223a44a543d18ca20abc210801f0ff214f4433837911760f2c0b7889f0b5a13bc1c6838b07620d9c283836d09ae1cf42fe81bb193e28121e2c2af0842007c3fc853d10ce0de445d83cb02de227c2d687c108aa00b41c58367124e141a157c89b04c7007c114c1b10ff105ee2238ba282df007c3fc805310ee236400f87f900a6069c33580850796087443b86870b1e160c2f086890f8202b4239874d08b2024c04b8df3111e22ec21540f585360a3403540ef92ca074c0778936803f014c00f889f055e1f7433581e70796087443b86870b16163c2c1868917721d2c393866b023e1acc0da401f82de210415787dd01ea05ec00f861702de210415787dd07961d2436b829907ba061c01d822d040e183c047417b8c2e0f2c00f85a10b6633cc33f8485113605bc42086d7055e1f7414c88df03321d2416f83dd11ca08a4433806b0a16178c256817b04c5007e0b78841055e1f7400f80f585be1d2200fc3cb02de210430b801f01ea196415787dd05321d2446f86d706b623944b2850b0bc612cc30c839f07f1007e30b80f50cb2223c32d882b0ab619040b7884107960a64242889b13ea1b5c43388bb06f214c450b81b7003e1f0207ac0f502de21041e582990c2e1b5c15787dd01561f0416f898b134600ec41582ff1baa07f207ac61702de210436b82af0fba0f2c14c88df01561f04472806b0bc62d8430c80f5078a0fe207ac61702de210446f83d10aaa019c24286d7055e1f741e58299046626c405587c105be23941ad81fd00d600e407a820f0a16301440486370c6a103c23443d18c2e05bc42086d7055e1f741e5829907a2185430e85db0d2a237c03588e50e91121630b816f10821b5c1e582990b5a155c5298bcd07a2185461883bf0bb633cc24286958102021c11989b10401121633f84848c2f0abc3ee816f10820f2c30b8695113616b405587c105be213234ac2af1141185e451889f00a60abc3ee88c3177233045f38581113617a456783171056021443b80ab01521f044df879f10ce223c1bc8d708bc319ac343858f0b0625045b786e50e9915e615d82eb036e0824131425b8b5a155c118825b0c290abe02988c300a619ac15783cb02de21041788119053221dc2c08813113608c410485e105de227c344858f0b0635fa157c3cb02de210417889710e4a014c33582ff07960bc44a0847314e90916518812c83e7219c29d888f11762b4a005c085001505ee0db8531111d05be029866b0d2a1f0443b808502de0b744158d9d170905be02986830666185c37380530cd61a1c2c0861710fa226c0b783cb05360a3403582650d2a1f041998cb3066e20ac17f80cb059a07cc467416f80a61a543e0866b0c2e21f444d889f0d12)) (q (ReplayFast.packedGroup 6 0xbbc175813b012a1bb226fc9510c35134e0428d4517b101a60428068873314a4269406987321c2c26f80688fbb0eec2b186908e3f118c1e884d087c308e403541db8fba0fd42038d0300b6156424288eb173611ec1f0877519de01ac0ed871e8fbb016c23e80210f751f066308d048f770f5422a8c3a80431574010408d8ab602323d2cc7d10b604aa3a5c73f0a3d195619d81350b2217e43a5824d0ca91de62d38d548ed70f5422a8ad08ebf37cc4758b328377170c25d40538376014a0fcc1bb03f11d760dd88d8801706ec00545cd837617323adc1bb1b4d1d4e0dd8d408c1b06ec306411d837604723a8c1bb11d91d360dd88ca8e9706ec6d84749837624ba395c1bb0e5510f60dd843c8e7b06ec69846af83761aba39bc1bb1bc51c960dd8ae0844306ec110465583761952391c1bb1b111c860dd8d868e1706ec46647078376362a25ec1bb09791be60dd8cf68deb06ec68b46f383762cb2373c1bb19bd1b960dd8bd68dc306ec5dd466d837619b236fc1bb19050c460dd83108db706ec47b416b837605aa143c1bb050d1b660dd8c208dab06ec5df46d183762ec235ac1bb16d102ce0dd80b28d6706ec5a9469583762b9a348c1bb0ef1194e0dd874c8c9f06ec489439983760e62320c1bb0de5185e0dd875a8bd706ec3a845e183761be22b5c1bb0e1515360dd87068a7306ec554451f83761d2a285c1bb0de914060dd872289f706ec42b44f7837626ea26ac3d708f901562a9805489a7075c3d441398a921fc205fc139017d0e764b78317154e02bc17682eb036e040c10481a301460e72268cab50022004c00488e6899f19e433d8cef0c6a18cc20e86910a0d11be1ab835d06421cd2233c4670eb911b6236846f0c7d13362198a5e8683101c27682d30681132e0c580fa89930f5c1ea847e898f0fd446f408b890a022c23f44c584c611fc30384190c5e1b0a0ddc1bb10c1130e1ec86c2897f098c350414b88fe11f40a5818d00d622042ef861a897b194c6c944b98c962e4a25ac64b116112ce223885c895f19c4694413d8ce204f2019c1e7006512ae3d28844837f19440df44a9873e1402077c2df01dd0e9632883a4894f125467f44a58a72363a015c54d0055128e3258d7087ef0b7c1fb42a5830e0a92001c2d90005123e36b850a891b017c3b5448b8aae294a00fc4d3003d1226266801e890f134400f4485899e007a23fc4cb003d11f626a801e8313062400f418d831a007a0b9c173003d05de0bb801e82f305e400f447b8946007a234c47f003d118e23e801e88ab11ec00f4453898e007a0c5c18b003d1136226801e88a3132400f443388a2007a214c4bd003d105e262801e87eb0fd400f43f98986007a1f7c4b9003d0f86254801e87bb12ac00f43db894a007a1ecc4a7003d0f5e1f7801e87ab121c00f43d1891a007a1e5c6d5003d0f16245801e82ff05fc00f41838306007a1c8c48f003d0abe25f801e85471b8400f428b88a6007a131c489003d08a6368801e840b1b6400f4185830a007a0f9c6df003d07a636d801e837707cc2a4801f03d21fcc0dd83d707aa2cd42c085e910f6162c44384f717ea0e14222887283e7007c0f487f30376220c2aa81f31116119436a88c7040a0dfc2f5851f0c66075432e806a840b1b5453741f3810a07ca0f4c3d707aa153c0f587bb040a07a41c241f38ce22b920f4c08506ce0e441ec83d70452222c00f845303d210a420081b1034e07ca114c0851b32007c1ec83d708a62454244887319a6105a102c08507aa0f5c0f587bb0a9e110c222801f10e607a44458bf51b3107a604281bb10e6101c2ac84a710be02bc06788251a4e0afc17f8205110607a457d4205894e1b5425741eb8a9e07aa0f9cb8906d906ee00f81bb03e6222c31383d9010a019c43081bf10e6196458941f3810a06ec3118ae4837702140dd853b10c107ae2258b36837f11141d241bb87ae0f6c288416f915205b60d88800825f1afc35a882680af320435085a717ed014e3af8778803f007c02982291135015618b864e80a70f2c0b7889f0f4e014c097884100ae0154447816f003e1fe432288770cd606c40988aef034e06ec44d8a4d02d201bc056816d08022fea097c055025e014c0b7801f0ff2191444f83cb043a21dc15086d7114619940d38b55128204f4694856b105611cc17f81bb0fba2d5c65a87c113e62ec41b3802703e506ee4a088c307762ee408f8d11177505b61e5816f113e16b402a850706ce07ca02bc055111e05bc00f87f9113e0f2c420833b03da07a40d8889b0b5a219c0f985fd06ce2f4202ac12f00a605bc00f87f90c8a227c210840710ce019c0f582b70cc22fac15787c1005a01540db81bb00ae03b4057809308822bac24c85c7140e228c36b86b905ce0b3202bc01f0ff201540df806703d62fac3e0887700ae3424420405790ee014c00f87f902de04bc433806703d62fac3e0802d055e01540df80ab0fba14f4322889f06661b5c451866515d22b9c03b838f03620d9c102889a80ab007c3fc816f10ce019c0f58beb0f8200b46a782af056e10841e5821d10ee069c05580a718b21c8439b805500ea07e402b826d02d907e603a8737165a0a2a02ac0ed15d6015c02a85c706720a2a0f5c86700a6007c3fc853d0c8a20ac0e0826312720afc09f81eb0f8223840168d4f0162069c11f8a051542) (q (ReplayFast.packedGroup 6 0x11140c881a3041e19ac40e8b470d1210bc0e388c308b21cbc39044418c5e11042bd852d0831110622081f310dd110622281f30546110216ac64d109d005616e801505aa07f407782c701ed110645988b710de12d444b42d5802a0b744968175019603da00ac631002a07c416a4015807624c416e853905ba00ec49880ef06b60acc1588039002a1104102877488830acc15880390eda0f1c29b803b1262019c31e863105ba17943c480cf059a11040db84990b9d179629b808506f2111443343c785ba075c3d581fd0bca00ec30989310c7a1e8c07983c687db0b740fe80ef00762772075c41f186e0174043810101f223ac6f982db01b9003e0428333001e22cc13180eb109a20c41f687c70516228c3ac889510da11140d687ff083206cc4538d7511da00523acc3ed0f8e003c459875784c637ca1f6c74d01d703ac3e38819001e22cc05587e305ee0fb4560867b097e2bfc3a3c67106c50fb600788b304c61a8c352866315fe0d8e183885a86830bdc131867b134a12fc1ba84510eb103ae145800f1166098c0428b8f154a2b0443d88c115fd003e436800f01d614f40f3891912161f8c1b187c7089600b401181ad10320f1449e8cd516221024495841d089a0d9c569889481d7003c48583630f8e03ac465868712f219a433388b50d1a194c1d983b710da019c225838506f22254112c44d080e196441340eb801e232c2c0891909de003c48587e3078a0d8c3e38085014e193411286e90b3203aa112c3c5032213740c983410a2a11344368379112903ae1b187c7001e246404280a709de0f8c37486ef0e8e1d043ab8721044a0db4334833b066e1a240b480eb0de60384074845b08b20fb4126824908560e3c543464d86e6354a1a0cd910831003e461833306c6244c173890b0fc60f142c0884d106214a448c82d30c9a24a40078d4b0029003e158800f089a0d045cd492988160acc521464d8c9a22d248cc90b1231244e485891312331cdc453491398e217a2485c3631285232e29d886c86c70a2c465890b0ffe330c42688311252206448987e30622336c5dc88b509f6196c48c82d3125e0dbc1b989531a1618fc205841306c635a40ee871a925f336c27d85810a0d2466042886d00ce2fac44a84450d7e0de428f891587720ed41c2491385160f146ba88eb083e256c495801519de254c38d893d00460772485ca31119621b41458333010a35d447584191be6213c44a844511da047441848f7831205dc03548ed8c5e0b7407a81cf06f227fa465c8a71a3a06cc39b81ab11952396205836291c3087417c48d9831201aa46bc65907b2121404586c30292179c03548cf84f209a428548cd8d1a13ec23986ef0516064420c88eb1aea0d8a465c2ad0595231e0db8c78917712dc24348b1873e0f5c2438157096d229634383b906d91b9e37384750f59228e145826311d51b9e37387e50c920c5c4618973044637f2373c89b0f9a037c45187e303d21b9c0c582df054e0d7455382f3036e1f3c0d981ff0aae1f7a373c6490fa60c3425786e69147037c131828b11461f4c1868d3d0dcf1b9c1a248a3831607cc24284990689228618685f4913f3164285489b835a1f82447c401017610aa41dc83b0fa51b5614989648c8311cc63445fb85a6140a2ebc55300b61ffa29cc2a303160d6a1cac30d0015041e16c81f30006041c0bc892d06a90df616c82a706fa0a8c1aa437d8546041a0dec641155506e61b3828b078a107a0aec2a31231009e41a88710a96009c0e08d4f18f222340de40278a96037c4b38871004e06c40ae40278a96037c4b38871005a06e4013853903de06f60d3826f09ed06e601680ed1a4e31e4053813503721b541f180771695057601680b9178203b463c80a7037a06e437788c50daa1df43a0828300ee0e3c1b683950772175c2fd4027817202c42a580270506223459381c1118a1d1c438837d07d207aa052c539014a03b40ae86d480af08d402b869e911b009c695436b83d20dac11a84950d390dae2d485b1103a06cc45542558d060952165c6870c46199c33484f90d1a02a41db86d906d5095645b81b304aa0ab62ca85870b162ee4054805284ab22dc0d588710a8a1a1c31186670cd213e405486d881eb14a40eb83990aa60b2c2068c1f04aa254407a82ac8e0b199c34386bf8aca158c42b411b899e046c0f48557163a3184655460d8b86215a08dc8b5099e183440e85b70ffa1afc3f380ab02be0a1405487cb02361e7c181889910e215343758197032617f2306c27b0676056c19b874d06061f2c0d4870510e2021444c837f088a2034306888b86f2221e64f80ac9107092c02c487d8c2e32b243dc2630d3921de1368309066d21ce15882b30ee9219e2e48b97173a30b428b48618e9e18a242ecbd90de6235c285485b85d60cdc19c80a70476065437786f290af14ec5c5484d8602002a08dc337067209c408d86db1b7e0ba232ac655066d11fe24c83e508fd060e0c1806a8c0b0f6c04645c18c0a11941e1861b0b820fd446f84b0908b01b425e484187a21a72083c931031a000a082c105020e1c2a415c32b07ba1b1a413c3d9086d20964468618902705e40c6806a9013133c58e426787ea007a0d2c1c11a9e0694133827509ed1fe60c2835888d306142348486844332cc19c807504411fce32c83d90d8d02560d386e10ace) (ReplayFast.packedGroup 6 0xc141818b3d1912142a0fcc339066e322413681f88397201c1568b090a962c1c58181350a6e07bc593824903960e2659e86d08397202c15688071612152c29b8b0303de09245938b07026a17cc296881503ce0adc2b986eb0dde1ca42a686db039601dc66c80230bfe1604287850906ce0e222b9c7b1100e0ab45818b090a9614dc0f78249036e2c1c09a80a90f9e15cc40e865b02d601dc1e2828b0bfe37cc4ad85c310220dfc2908445174515ce0db816b00ee0f1414585ff1be610644ad85c30b920dfc31785208a6f201c1568b0700de2c0c09a8aef0a16316407480a90e4914b60d882ac8a2311345cd4501958221ea236c5110a2a092c0e340f7814e03da17dc81d03d216a46758c4d15650ab63f4808505f61ec401b842108da206c156881510160dfc222850110190ab63358737055a1a1a236c7e905f611b2280c379193e132e5b2807e891b0c0c372446d8f62098c1458aa50f62201c236881d091a1f543e7448d976e201a236c8a30516098c16e8229097e0be44f7832f02fe18f44ec81011b0a2d2217dc2fb100e11b40538af10356010c17f83070606207442e865b0cee08a443d86c707b62b02021caf1014e271c42d867506720cdc0b486d10dda010a236c2fb04c6201c40a846d102a021405580a715e21ba40ca885b06720cdc6fe82e90cea2074084871902d232e42a68271103111b626782ff060e207432d822910f61b1c1ed83fe85f7206c17d866b0d0e160405587cf0d1211cc0538737102a1ba43268191032a1dc4177840b02061e92200c379172d0ffe2d18d5a87e30a2c265432f82fe0a2c1e28484858f081416342c985460b1e409835a8553034c127c44d120908ee151855707ea186c30e856f069908e61ad8355030a0bf20a6c14d08e108ae1318486844f04f4285420388da11c20f8c2290d4103ce1ed8463090d00e601d803905ba2d24474863d12a60b34079841a83430d9c527411b8c7a18bc46840ef8c2e1d9a021c23b05d100de0778037019e0b742198043138a26ac0e981d701fe01ac0ab806714bd03fe01d818901fd010e021803681df00dc067879f0f45010e06782dd0072113c07e4037806e010c44a81f10aa9010e11581a10cb60b7407781d710fe010c31d82b1113a1e2453e88e900d6032c3d1404383420b7432d887f00862d2460f8a7d10f21e22077c5f3006e080c1134037806e06845a4803b05ba0624077403785ba0acc1588789023600dc115c22b1021046e1bf81a10cb6005441f82dd11d2046c435422b840606cc448420386fe20340f8c1a1002a046c41f41a18342005441f889901be2de20d0c015107e1f5444c411b8f3e1a9c028804305ba0a2c5f080430516046c0d0800e808700e401d80430f11068600a82dd0202056c0c4833b00d61f64605411b85ba25441278789007207f408081d311b104463228379088a10b42008645168e2e5c12580f783262fc203ec24b17e1014600d82b300a22d2403e80c70566024400a82dd056e079c3cf891f113201fc0db8193059a2fc40a78239065d01fe2fe853109ba1ba203ec2b300a22d2404882dd036622ac0d488c50ea2046c45b40518c8a00ec06382dd00a2123407b40518076031c15982dd0cb601f4168401b8036005441c80c705660b7402888710cb62d24168803b00fb0bfc51c40518566031c48f8103002a0fc441c401b834221c400d803900761db4021c2b11691006e02182dd00a2074c0e7876d003601ac1458be0803701fc1b9801b00fa03ba03fc22710d200dc0884051834221c432d804305ba07f4101822700a21db415889b914e22d24480829b13a615cc3108b2b08220402028c04305ba080c11381fd034221c41b9801b00fe2d2431d88530a0e273c239822b1282014424a886e8343005441c804315ba21b2021c015107219140f385f303e2245c021876d0342093e1588c0105522d22021c015107217cc0f381f1122e155c3228043034321c40d988c080870b7401c81b310160a740fe81d30c8a028c127879f036e136428981e700860a2c07e404390ca170c405865b09b202bc06582c7059201ac021801b06ce0dc427c89770356160411981a10a5a1264215840108ce0ffc280800910de19f41e5887a8a5b196c366867d1361093e01c82dd08862f8446c810083e30b740f8803b0552081a0f8c2dd03e2032c0bb828b01f507c616e895103e104460d9880a8147005416e852b0a6a14ec297886d107221a412780a302221db46fb826512a2032c4de80f6822314ec2978869018e0acc295853510da028c16e891f01ee05144a88206814700e4127876d018e0acc01d82dd123e028c4f68a5d0c5a04443e040a380760b74051814f03e307fc0e9806a8147031c15982dd12a207c460f814f0c5e028a127c2dd0562073c5388df5049e0a746308218888312dc230893107ea11f221ac32113a10fb625b848887bf062c29c82a304ce24c21a4cb4711062e5a128c18b01df0a2c080401581de005416e825107da0d6c49882c91ac5094600a80ef00060b74496833f04a103be36a80ee802b0a2c00a81d306910f1e22283790a7619145a3434992ca0b741fb89a701f5005615b83c7002a0b744d5834903fe14ac0fe803900762d2449888d10c5a0b3405780c701de032c03580df0516110421a862f07bd10d611c843503ce2264438877506f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140038217056a1044276462b8516107a2ecc019109a2012143c4ef008e20646f9837f1022006440289eb050e14060f98807061a00640058804850f0a2c552841f10f6085e20c862f0c722e3c00c894715660dd42b780170a4212ec3af81f70abd011e02385f303d20a2c5528b8f0a01011e00c88050c9237cc408881b050e205420a85450bb220740d581b10fd20dfc06f828b12b6107c1b38217008e1f3c1bc80a90df600ba2ecc1ab0a8a19944bc8bed09e21cf229bc499037d0a1e40d84150a6e1f3c143821710390a1e00c8805072a0a2c4038d7511d60a8c3b88191050d14de6f9837f0be614dc02d828b0832107c495862f06de20f45594537803220142778df310221054324853b06f214dc5dc8705122a1a422e0c1e9101115d620f83670a86188c4d0441588861114408895f04c6206c20a881d08e6098c506881a882b1114408844b0f62110c00c880507b219644778067082a081408e8806882b0f6420a85d90afa23dc24283d508aa2aca20ac65907b22c54361867d10aa2aca127c3cb08ca1554364878707b20dfa10bc119003220141e283cb042e202c03383b905fe24e46938193015e024c12780ad096620421dcc40d082a2a940c981970fe60ee220ac019100a19242068aa50fe62044259888a881b0064402844d0516204425987b0842f0f2c2ad8465042e0bfc0cc86c90c6618dc31a8aa514862aec2188046842f0f2c2f98019100a1a0c49c8d27036e064c0498217015a2aec06f8033124615540ff85c105c50ee62fe8810849f196412742ad817225642598c7904920722143c3c502320064402864901be0cbc6f980ad0932223c40841cb8cce19a428f41758bf20a1c2fb4167817231e2069c6490a7a23ca04ac4cf0d4101a626781668033072c00c82ff033e207200cc01900d2206c40c809501a605d416d87b11576270c671417581a61fa440c81e9012a0ab444081750f6206c447f8ce282eb02540ba828b0f890ab60f4809506b60d5417a87cf0156062c3d840d3903207a404a8015131a373a034c0191032025419980691246025416c8683054608e2034c0690396207400c8abb103216043f4870d09de034c042880b00ce0ab44088beb0f62112c016840d076a166c6448776876b0ee41da838e881b19842038665010a158c3558499089a10da156c44506f21afc48a8691093635e2069c54f101501a60e58979103900660e5881d0032206c0348be7102901a60e5881d0032206c33280d300d218bc294866115b6204424d82ac850f01e414342ad903625044618bab17660eec329828b0559034e40d863d05660ac43b8837312d901a62068085103a01a42f985750b92034c0db85170a26135c31f84070829034e2e4809500d20b3c16b82db11861604315840701a6173c3b8840386e6100a315c7b1015e20442248a8b101515d6277881d012a0b4c31f898f07fa102c408862b05b61ec4224857505ae02bc06c882100ca17b42b08ddf032e0f8c3a7457588160b4c2ba462b85a618fc20582cf0aeb07743b8837318de141a206c0950a9614d43f4852903ae0b6420682ce8033072c40e8069012a15d400c45cf8562335a2bac26303e6255c34e87cf07fe02ac20487b107570a2c20c435183e612fa0fcc1f30d4100660e5881d1576205404280190a5219842e484d903f1006604a80150f620b6440a80690be626e41a8863d05661dc405587cf05ea125447a885310b200642de812d02560eac0b8811680d3025431b862b00d2133c40a8abb05b20d4640b8d81059d01a633186350c6617cc042881b06a21fa4571821b1282230c5d98bab102a069c2c0858f0a06008c034845d05160bbc3d8852d814e1cc21a8c62b0c6e14b20e5c1cb06a2025400a87b11032196c191857510362f0c6714575812a0b644dc86830cd614b4159877113421a2440a847314f514b640d866b012a0b644dc80150f62079c0428817059e14d434381b70b02162c053881512821ba4239819705aa1454536841590160de440843518a5a072c40c87e9012a0d4420a881b0cd6086c34388150b02138c2818023040a1e6a20ac67d012a0c8c369893b096215d42b78abb0046140a1a8c8190cb61a9c04a8ab3081219fc20a86d3090231342de841d09fa0dcc1a844158812115c32d8085103619ac0d88687102a163c2c185730a3e2ecc1b98c59082a254c04b8bfb148514b60e583a1073e206404a82050a5a20546758cef0af7206c2b9c66b0d0e160420145679772336c5d5851e8a6f02ac05488cd0f6114b6296821b103514b604a8bc303621f3c3f48015055b02ac3d841cb855a072a287c6d7091e204c24342fb8dae1aec1ee88810c31072e04a832d1566072c40d82fb102a33bc2d58403928211cc6a942fb812a0bec3cc8633112606c43f4432d8dae19f45f442fb89b2072c40d85f3075e19ac04286870b0e18a404b894108b6014a156c65b012a0c8c36b867f07b61b1a0e5c0950dae17cc19186a7010a19dc701865f1276170c2ed82fb102a13640e584ad03f3204442b880a83972b044208ab2812b07e40e5852d055a2054196850f128219ac34387b108e637cc40888190b020eec40581a7012a1c34056840308b206fa287c66b1282230c5dc84770d22159c08f82ee865b0cb440c41f983960ab40fc8806865b206c21f84cf03d20cb440441f983f2) (ReplayFast.packedGroup 6 0x2abc2dd821681af098c06b87b5062608d43e5869d13aa169c3d140d78f6a0c4c11a87cb0d961f1c06b869d0d4216043d2897d07b61eac00c85b705ee1f0c3d6848d850a1be40af848c8f5709ec46988b902b60bfc24386c907ca30323d2c5b50b761e8e10b87c28417025410580d68d9707a43cc87cb06261ed41318ac500322024365479b835a00623ccc2630cee07a458e87c30ee207a433b887a84430c0411047938ee221ea306c3790e9507de1bc832309de136430683c3110a15440fb81d3058d17d62d981af00310fce1f980188ba3167c2d784d0861f19942e8830f0be91e1e0f48b1c8ee316c410b476d95da00623b3c66108291d7e203837e86271f545bc42e98b5a0062121c3131272090c1744759912206c43fb46a384c61a8a3a5c64513d11d162488dec8e63155c61843618026002400883608e5b077c035471998ce1faa384c5910bf11c0616f86ec8adb136c2b646fb8c8a3252376c18b040a0d6a36fc33704f22f1436f85e117721c8465f85ea8dcb0de422286490c46189452485fc8db31134131895e8dab253400c46d383ae1e4a342c0af01f90a8615080188bef23a4363447f8cca1a142fb86ab08e611fa366c7450a15197616f865d12ca0c94149835484a70d5c1ae8a5102a6094c03546b18bd60644462469985e600622c3c7df0b0e086c3f245878fbe161c339c2f3042d161e2c387de8cbb0d5c1ae83271259161e2c387e70da619dc0d980190d42310c12045878b0e1f4437387db0bb31924143458783660064179810689e308740fc44ed86d627921c6c74b06d900a6014838d00ee03b205ec6ef017a142a259c87b0cf219ec2688234882b113447743c98fee2fac3d743b9889a1efa1d7c24d1a010ea612481c685f311b401787010e590bae32e855b08ca15544fd892d0c29060e2678391199105ce0b9818280570be4015869905d500ae01582ad05ee1f4c055841905161ed2015c83905f2133c27786390c7a102c20483a90d3a0ab410e82f71a961f4c3c681e9015206444db8847156a1bbc38d81b712721ba401586b287532a7417cc5b7055903f607d8c4501f90bae267887a855b0be40fcc04703f20bd441c41f9892a011c00c8839055a133c0fc42af8ce22962156c1b310d1082e33c8c2a83e31254197817f0516228c4ec8d6d1a49011e24a8019008e0bd40f887b505162e3c552820b108e2c5c0f4887a84171ed41458495083e2a945c78d43107e228c08c86830366210c6ba8cef0752168c22281ad032221ec3f6891d0bd217240568093151507c600c804705ea021424a8119089606b40d987ed1086170442385490352029c1f186eb0e821ca40f8883f06fe0abc09d821f06f217a44068697103e02e4156896f109504ee1cb820b0ce60bbc175813b0dd90abe421836706da329c4d283af1569087e1c2838b07ce038c35a842c83e311344b04047892a006402381f115ae2f6a0f8c3b9121a23d424a83c9077224340f8884b03d2211c47a8581092a006455a8b8f0812190c2a4828b055e1ed423881030ce204f457182ef0352087c36883cf87d218021e4c3c9079e107c228812c8773133c421821783660062023c49503e60d4404a86350cf219ec02381b30efd011e24a88590d4900ce29a85c90c922e7415e8ab90d61006610b881b146213b440e83b90ab6202c2ec88070032201402387b1040a00cc33e84b10afa0bfc361895907b220421dcc4ed103a17644038205042e206c518880b09da207402387b101560ee2206c1ab0cd21b621dcc019100a011c3d884b310221054019840d077219f446b4217901613b440e85d9100e2f0c3e780ab0f62098c10b44d38cca25e42c38595141a134c2788de10a3d1aee35a86288d2b162c2a08bce8cbf23dc244464d880e113420c462b917a07141848c8a806300c46af45bd866a002a2bdc6f9050a34f418586e4822f001408b45438c6a133c6c141f1872207c2280cdb701f502960768b2313660afc0528694882310ac0a184a08067104440d80470f6200cc40a8501103226044d080a70c4619a40d586d90a85140600c88050822206c02387b10c9200cc40a85450be614042ca8587014e2f642788053039615d6314845b0d11140640d88150f621404343868d076e2ed2280c81b13021a1c34680ab0cd2194a208c0470f620064402864901561f3c42688071786207418b895910220a1e203844d12fd00ce20880330af6006440280470f6202ac3e78bc3050d00ce6778033082113b600c87e110090ffe47e885e8067006440280470f6224ac226881107fe156c5de87e9081a081440382290066206a1ffc0470f6224ac22688110cfe0f6c00c880512b2374c17f8807040a1b1a023c28b07fe105402382171be635d420f88eb06de0064402881b103213b40c5817f100e1d4c3e744ed80321dc40c888191022037c20884ed07f601740438d7689db00644028649091211f424c8205111e201c3a980ac8823006440287e110390ffe0238819042e206c40a828b0ae90eae3af803f00ba062438442b581d611f210bc217102a133c00c8805056a20741458b8f07fe140434e42b58756085c40a8019100a10241ff89450da60a1e42688068377160427f84fd037617da10bc047103215246f9837f003213bc143881d0cee176440386d3128a16043158367128e13e41ba85bd09b2)) (q (ReplayFast.packedGroup 6 0xccc0fc821511660bd40c281f3072202541ae88a70366248a10ac215030a0f1445a81f90232091400c831505e220c40938103055d0c56199801912460bc41a9812d008a24c210ac37b1786085445942458cd6230c34485890b3231cc22e8652842b085419783eb0f8d0856199821503f2006449182f106a6237c0228244842b003c0c2884683f30dec19983c103f208740f982f5062a2b0410a43c191660cbc3e383c100320fae3a881a907c50f061bd82d910620cbc3e3829905e20f140c2812702061bc44ac82af05fe22d41028358865f0cbc16f837b801e211a197c28b001e211c0be80fb015e003c42380151062349c4b782ff116a0814376892d07ba0cba18ac67b19a10bce00f848507820fea15fc4cf1241085617a8c270d3e19e433d8b10839b13ac0e682150345092e125824d127109d640f80370fd907b62e48030834b2e4407e407381561f22013c8bf05fe19240e082bf154e2a0c01885c3004e01cc13a81ed034a09be05587ca834b192415f8aa7034a1b241ec826f050702ac06b427585fe1ed406988490172069433b87f3107d07b60f681a50d920f641218bc304df37043e441ed916e1f9c0f9823512ad01ce01381c1117e2a9c54180310b8601cc13781ed116e1f9c0f98c7f05ea02544f041ed8062170c54181c1154e22fc013807304de062c17f81a50d9206b41ee801903da1cd43f282f306b109be17f80d30fa621240d283910cee1b241ed869d035a30fa039c0270c92070415f80af117e2a9c54180310b8614f40d8826f01a6212442181a50cee01ca137c1ad003206c417f81c103ce062c02b81a50d920f7439a835905e622a466d828b0d6603e4036802503de0a0c21f85ac80af22dc0f982f300ad069648e8205109104161118593020a0bba013c649038200c401380df154e26cc0d281a7079d06963ae843c804f192445f831505fe070415f8aa7136600c429e826f0f96034c01387e7177210f45d5888d198230e2013c2b7034a009c45a41a5830a0a8c4388b5f034a0062137c1c1057e02bc45f831505fe2a9c4d98a830b860fac21e8533192e02e41bd826f00322f142e6827500b114ce3da826f163d10f63358bb90d0e1a242b1847710f90fae2e181c10b8a26a400c83eb0f6a1d7413743eb9352006405780b9111a0dec1378bb91982193a1bdc83f0627101c226865907b210ea137c2050d920f641ee873504860bc43fc42438f5a02e43ed41ed8e6a2d72069c30112c502d60d38242806302d4018842101a501ce01584be80630dec29983130a7a070401881ef04ee0a0413783d280630c4c05a80df038214f432481ed0a2e01cc2ff838300621c0c6ae43d38032225c448883f07a6133c0f98dda86f70c4c1bd81c10a7a192428b80b501be07b403985f90bfe163c1c183eb0e0600c2039c28300e50dee05a853d0382037c18988bf0c92238c09f81ef087a1c5c1bd853d03820c4c0f7826f84de22fc471813f0506142c05d8c5886270c4c2c680b501a7037c0e0864901a61374121458d8b1a1e6a2d6c03f002e249c6a5458d816a192429e81c11732163441c818b0d9a14cc43485ad0516079c63c88bf01a602bc05d84d718b2352c359806d18f5163629e81c1117e0c2c37d80b501be0c24344858d024219b2366c53d0c9207045cc886c8d9716942dc8b108627070429e86490626225c5cc886e8d2723dc26a43138d262d5445a800f0a66229c189879a8d27070455386931132070429e8649173221c2349c6930d9616c400c85a9038214f43248b99035e21a2365c1e9046a21ea349c0b503d208d40f4828b10f613142cf85af07b633f2225ccbd00310dee04980c0862722cc5f9884685e70bcc3cd40e5889e19640338904816b0c4c5de8313016a02c427781c10a7a192464b88e301a6145c45f862309ba0394225874281cb070434987430a7a03940168079071e23143a088a4816b1b2c29e831303822234324837b192e238c6a780b504de227a1bdc53d038222343248c9701a6145c47184dd0d260dec05a826f0d991b2e05886cb04c6133c3c386f18c9a2252365c89700ce08945aa88b681630c4c058853311521bc445381e90382034c55386ca8de3034c0e0853d0c92145c26e81c10c92325c15f80b90d2619240e082bf09ba09bc14184f68d97070429e864909b222ac64582bf0a2e0bfc05780b906ee22443f9865907b232da349cd4f0e85039607180e1168608fc27b40b18626070429e81b1117e314c05a80b101c603840728b4301a61bec0d68689047e316426d86870776142c3bb888d0b350c4e18985330f850c4e18987c90b1a1d742c6831309de1f2406981ad19b62ee431184db09f6359c348458d98a6024c06984dd01590f3e65080ac862714cc3e188bf035a0c5c54180190f962fcc3da424399421bc2105cdfb0031035e10580d6842f24c41aa420b845207cc3e581c986261ed209ec3db1c05035e13180d70d961f1c0e4869d0d4a133c11a82f505e61f0c3d680190b1a04f20e4c26301ae021436587c704160bd417986930f5a006410b87cb0ce61f0c2da85a312fa0f6c1e78e03035a1ecc0d480a90c9a26943ce86eb0f7e1ee4478836702061bf4394802f04860de42ad81c914050f3e2a487b8842f160436587c7027b0214257813d035202a437587b90a9a152413e83ce8417098c10586a10f86) (ReplayFast.packedGroup 6 0xbfc10c80e70fc500e60b287cd0fa6075c01c87e30aaa0a742dc81ff0fbe0b743d687470fce224c31980b50e6e1f9201cc1650f9a1f4c0f787df0f9a08643f283470fce00e406b80a715e234ec42e40d58a52035210cc58b13422fb434a868d0cd207f61db865283df17a42e281998b02059e46187e482cb1f4c0f388510b721f8c14087d702ca00b46af80a716062c1c62c82490de505963e981e710a20b4c0a081e710a2069c05680910f0a352c2c082e90fc60a0458188db160d05063e981410f9a06b40d887df02ca16e43f1416583621f7c0d685b1160a21343f387d111aa077415885ef03f2102449a41418fa605043f183470fce05942ad81d103220dfc3c8884d0fbe1f440d982b100721eb40538af100860c0c42e41658322108442687d1006e1eb4578890700860c0c368414189d21f4c0a087d1115e0594210837e82cb1f4c0a087d109821f9c01b87470f59050626083950fcd035606a87d081df190c57140e7879611940cc84b10d9219fc49a83dd07220f5c38140d58ab615643f386e70fb502d60f4832f05d500e60eb82dd169200e414d81fc80ab1b9c3ed85590ce21f342c382d300a902ce42687d2814b09b4601407b8cb620aa02ec14101dd01663228c590062070445f877d016a0d2c2b485fc809f1a2434686670dc1008601087a31155008606f8021106a013c425805910060a9c16c879b126208ec369405993ca013c42581ad04b5013e010883501be259c438816709da22dc03d815b0be605a40b081650fce013c401802d00ba144444c841d0c72102420580590eea379428340598a9e00b40c8844b04e62ac45e281ef04921cac02c80b308010176438854f06ce0e2c1bb837310e2153c326889906f2016c16985290976035441e84e10bbe1dd4472806319de06dc035877903de09cc022404f804220d42ab807b02ce13b445b85f3009e304c282404f86ce193406f8967010a05840b4887111320dfc406853b06f21c141c580e70691008606f807b056e0084425816902c205943f3804f1006155c4fb82e301c2231c556404f9096069c43b86d08043192406f896710e2059c03d815b06660a8c0108803005a153c027889901722ef402d82d304fe12a461d8409083a0d9c1c780770149013e226851108fa0d9c6a340218546192406f896710e2059c03d82a70aae11a405587e704b60084053880f182203a40708c3b0ed2193469384571132171c1bc84a1085d008605587e704b6155c4fb82a3056e059c03d815b01be013c02f805d07ea11f42438021089a10c425b889901b611ac05c82190b5a1dd40e88a710c621e422d6c91f0c62231c3c8404f8aae27dc15182a708d200f402787bd0eea239420c8779089a1074092810b0bb909fe2ce870c82cf0f144f2410d8aba057203dc7a3115609fc2d6884b054606b440182a70aae11a406f80ab0fce0f140c289f70c9a22640868125009e017c02e83f500f6121c30e861b1b5a36bc2ce82c30e1e080441a81b702cd11a61eb8dc8821b155c4fb8469021a042c3ba84e50f8111a61e2864d0aae27dc0c282a70546249420e85dd08d6043c234877507ea01ac01e893e8bbb155c15184b719de121c2ce83f50bba05723cdc2a70aae0b6461482c88b5b1d3413fc7a3115621c42d6884b067602ac3f383c50c9a226419c823f014e0ba42f98dd315e21d6c386827f01ee01fa2d6c7a31156279412dc0df078a061415082a305e20d742d6879b024e01140a7893100d6096c17247a381561f9c1b58737116d1e6e0c282f102591e1e226845512bd1de608781248883001401f810087bf062c3e288810a7211041ef4745806e20a23a1c6a7189a1d1439a47418cee0cbc43d453f8a7e2e2a144c0610ffd01d6042852f09b20cdc19c8bdd00ea0a22289c34b0752144a39ac0130e691cf63eb87db0fa2136429780850dca1cf2275c4eb042615fa39ac01100121b2e46e87b6857f16cc2814019857e006202bc05700310ab63658018843b08741564239843a08e2023c21d008d1c6e3ec80188307060c00c47178ef20062381c82500310d061a08018825f04bc00c446f88de006212dc25b0031129e2538018801b003400c46fb93ae0062378cbaf00311bb662f801883f307e400c46cd979a0062336c93d0031122e24580188b9b2b0c00c45c58ffa00622dfca13003116ee48480188b731e9c00c45b7989e00622d9ca6b003116c64db80188b5b2d7c00c45a7843a29122d2ca950031168639a80188b272b1400c458d929e0062022c045003108461088018841f083c00c429185220062147c28f00310a3614680188427084c00c4563843a16fa116c22d003114ce2d380188987169400c40498092006217bc2f700310a6614c8018809f08740274219843a0862119c2330031012e0258018887b16e400c43fb8b760062118c231003108de11b801885fb087417e43c18b4200621c8c5b300310cbe2d88018862b16dc00c429b8536006214ec29d00310a7e14f801885e30bc400c42af8cb2130a04ac5991822072a030c06110620dec00a87c7012a02ac3f1406186f602543f180ab0f8e0b7c1f880af00c208144b788b480c30dec04a87e301561f1c0c582df04a20c5445983f105160fdc03082fd05320d6c46f88b51282047c157431583160a2c13181f305690856219848483f313ac38d409586f6))) (q (q (ReplayFast.packedGroup 6 0xe2028c03f100622dc41a801510960354455866b006e1084042887106fe1114406868908e61a1c2c0828b0832014447682d481ab095439b407791ee040407d803b134d01be0558038807f00fc03782190f9501be01f80d5106a06b40d888ab00720614140833b02b6060c45b806f11861604201406f90e6037c0d3806f0eea0244056406f830a0a042a58b0305fe06ec06f81db00d6032c39d806f1132198416b81b71abe009422780f880df02140d3828106762c0c09a803902d601bc03b818319b2357c2ff88b70b1e160c286866b0d7505ae577816a83b707641078a7083770a0406f806d15de0cec0b5cb03026a05aa0c2c9e1116a061401c887105d20dac45b808505160f143268419113235a4222870d0ac2039e4a08379026500fe41a80d50072212c01f88b7109613c417a84a713c100fe01c807b0f9605f416d81e704a20f1414583f116f62224065828b078a107c00b892b007e12dc043848880f7079c0428021014e22d40d681b1175622ac33588c3191225042c781a70a3e231403d845b10c103564f0883501aa22dc0738165116906162a7887081cf20d44f080e71096057e66d8b0715de1b6a09ec3e70bfd039e06a88b703e606b400c40d58eba095445588b500421f2c06a884b05b6250423982a303160a2c1ef879f03b503565778d7319b6057c28540b3830600e202ac1850071013e3e48959112d00e602a87df007206c43e64039809e1f8c02a85870071024e12585f9047a08fc49c404f80aa1f7c01c804f0fca19cc01c87e50dba024c34f86a10b3e0e6a049c0390fca1b7433c8d590736341a027c04f0fce01543ef80758c86134a027c039009e1f4432480930f9a01d417f832511be204c15e80af18920c4c12140758072024c3e682a7009e1f4432487010f5a01d424c83d90fb6090c224842f1292093a03ac0390dae01543ef86c90b8611943a5807512921f6a049c0550a4d013e01c832d012603543e680b30fca0e6c09e804e81ab196c19182d90592318c60b40b380720cb405983db126a0f5c32d80550fbe035460285f505f5035605983d90fb6191c01c832d07b624d41ea868301260c8c36b80550fbe204c1ac84d505fa110c3eb81f701cd02ce04980390646015424782c705b22142049c03900aa1f7c15082a7035e1f3203ac0670449015603a87e50166090401c85c10fc6024c02a856d0fae15240d48085099e025c36c85b50fb624d44a48445134a327c1b3821f0159015603a87e50166090401c81ef0b821f8c04981ad0f9a1f5c2a484cf01aa17a43cb869719de10245c7870f08861f4402a87e70f1e06ec1f2881301e506ee1b38ac9037507be03a87e5099e0d4401c40b380ea1f9426785a30072025e0f9887a812701d43f2803903e6006203dcbab0be615cc46189410b1e194c01184570cda33ba03ac075010a01ec3f387d700ce14ec11287db12921c142228133128101ee506847312f201d404287d70a7619343ed86bf088a25240994075810a13bc33588c3128216041dd84730e1a17a432687d70fc61f343ed84451756069c32986b508b218a421580930ded00e601c809700f5013e36789450b3e368a01cc0970fbe02cc5f6803909b214bc0f7804f09f207f4346404f816607bc04b87df0fa62fb401c84d90a5e19142c585950fc6194c2f58617141a1a24027872f0e721dec3f3866300ea0f2c0d582ff0a261fcc15b873c83df025c3ef803909b21914072c6690ae902ce3e980970fbe00e426c852f0fca0d1c3f38677028216041fd853309f2344c49a40978fa602cc3e6803903de1f441a381a70fce08643d680ad01ca024c04b87db0c8a1f5c4a48445085908660d38aef15e20e22072c0cf01c907be32281c10016314c18481a7079e2cf427b419983820f3a05ac1930e1502ce05987d1016a00e43e983470fce07bc05a81990c72138c20e85730735066637881990a0d07be0f3836f06e6254c0f7840911ca24d40e781f883df0dcc4a980670fae196c277862119de19fc2e7863f0f0a135c04886e9032617f467c87da826f09ec32a405d80ba10b2099cd7b0ca60ecc68d40b58fa604dc0998337016a2f2418186f2816b02d43f187ad035a0a2c3e681ef07aa1154407893483df155c6ba88eb0f0a139449587c082cf2f242854137816a1f8c0b287e50fa60ce419d830504d209e42f0875082671f4c13987cd016a1f8c0b287e5007216f419a87d102ce058409981370f5a00dc3cf87d7088a12aa0b3c269119e2f2436f416584c6170205ac7d3007214d413d833b0caa056c3f284cf016a23843514141845221ea05ac5350b02168c2da85f90c0224d42e483e50fce08a407940398fa6050401c81ad035206cc3e687df0bd2154c169858113361f5c3c280910dde02d413d88b90a920cec30085f9026a01dc126850a816b00e40a081a903661f7c16981ad0f9a154c4cd8785012223142f48b0d0ea21f9203dc1b30fbd00e601c807b0fbe16e44ce407b82ca1f9c01c807b09de150442887e302ce19dc05a4165868e1f4a03dc52b0b0213d42fd87de807305943e68085007218ec03d87e5047607bc3e887df09a608643f388930fc501ee01c863d0c6e05043e980b30fa20acc3c283470fce098c114841d0d3a01ec1b88533022624d41ed879c807300e405987d084771f4c0b287cd114207bc00587e70fbe) (ReplayFast.packedGroup 6 0x110c00a87f1128201d446181ad10d216046fe82ff08e60b6c00a8d531aea2a945bd81a508322394065817f1ad207e427581d9084607720fbc47b07fe11c20f8c0df02ca23c20f7c375083d02d65d580a70d121a3431186690b1e02d428a418389ba30720b2c0ab028f06143264141842215fa046c47b0429020e04681ef03d2023433d808301ae255c037408383d202342318809073e12cc1978bdb0106034e1a38020811b07a4131814704ca034c0ad808d01ae01bc2e6833b09e1023606981470106008404685d103d2098c352816503e223dc470829081a7020c010808d0ba207a443d86630c66098c25989f907ae02c40a0847d090e0a2c2268499086212dc06b88b102aa034c4578d9e81a700840c18521036e0d8c06941838042190c5a840d3907e207c06982c0828f07a40418021011a1744131887b0cc612cc1eb81410c8618642e185df0292035c0a388f9090d051e2ef817300dd036e0a3864d01b505261458692828b20bc487855906fd05060f4814104c620220a0c083004202340f4814109a21c7c2d783d70f16154443d8663028a17342788149058632a430c4149810600840f485af07ae190c14a86190b860c1c356414583d2023404180210282134438f85af0d4a21ec31a864d07ae1e2c2a888e1053a1864161805f00ca023404181e908320a2c0c788ba828307a41d0859f09650236046859f024719e404b40f3831628f2058c6370d3902360f480b107a220240468c270072164c1eb8a2503d2020c153861d0c3215541a6828305be14e2058c08d0112035c07381e904c61a92046c5f30ee22afa044c26305163732041c5f303fa07dc197808307b6326a041c263010607a428784c70161020e33b81410ee216bc2d4808303fa19dc0f4877f07b61312041c1fd01060f6c0fb85af05161cd2041c67703d2020c1fa808d05160222058c6c90c0e2512046c65b0bed02263cc81e90cee020c20b8b1d07ea0f5c04681fd0162170c15786c30d9218bc0a087410c22183c091814f00d6097417181ff0eb2060c5de80888163020c1eb81fd0e6a07a433b8417163a0fd404681410e821e7430386110c1e1b240a7806b04ba0b8c0ff8183016202260d7882c810707f433b81e901e61b1c364862f0bc6020c035808908a623dc0a289f9024711c439a408983d208aa041c1e9045619dc07981e90d8e1b242f1865b08a623dc0448083163a2514197860305c6081c51240f3851607f40f487430246017c0f481fd0b5e0cbc39a80f302e619dc47084be824707f433b81e9097e098c0a0828b090e16bc0a4818f02461e7439a41fd8b3e07de33b814083770b7c1498352837306cc454419990761fb20c1c1b30ff503f606380fc82ff220429c412f88aa2b7a095c6050041035626b84d9115d02460d6828880f720dc1e88463163630fc34f405782fe00e2025c8e5083100fe1788038804300840d88803007e13bc02b804b0f9500fe01080d5116d008645580570f9600fc010807b116e133c0c182630072082c4258301138d01ee01080570f9600fc05380ab00720f143268899017231e40c9807b0dd1008602b87cb004222d401f8085012222dc2c880a7035202ac37780390ed20f1432689671132256405c86870c4a19a4208409184c6015c3e58021116a00fc0d480ab0c9a00e444c84f112b2241c18583090da10166267876c80af04ac40181ad00b204ac401812f00ae212a02cc8710256200c01f81b11156069c0d680df010a024445a85b9033202a402c40918256200c01f81a7036222ac0d680df010a1d7401c80ad079e02440db828b078a35d420f892b16f61dd40fc8cee8257087c44c81b9115606ec09581fd0be61b8c16f828b03ee22dc01f808501f62a64438837f015e111461283fd0c5e10b41bc8790843f04ac1458ccf116d07f60dc88ab03ce0a242ab812b116e07f401c80a90516233440785810f7636f20fec1e7051206e4455828b078a203c6b541b9837604ac45b81e704aa00e40dc869505120a8c0fe41bb825622dc0dd81e7051207dc145812f10962504107c473056907de09588b7007e05fc0c580390ea6212a0ddc12b116e06ec0bf803904aa22ac0bb8951051607da0ddc28b037607f6097884a83ef155c234880f0f7624ac61d41bb85be0a9c1ad82ff0a0200fa095c12b15fe079c14481bb115608d43c9412b83760a2c34788ab007e07dc42581b30af604ac01c41f78ce60d420ddc1bb0b4616d461d81ef85162e3a0ddc263099e1a7448e812f909a00fa095c68f13de102409740e785ea01ba028c80d0ebe1c3a01fc03f02561f2c0738051100620d40dd81ef109626344f241ef899e21ec3a68314837704ac3e5805101ce247403787cb0e9a060a095c05101ce00fc4018835010a005401b82630516228c4388d75088a1dd4476841881eb0b7400a80f481cf22ac028803f100620d40d980e70f960b7400a82630516228c03b841912b6074c38d862f18b62ca2073c03f00a2200c025c0ab007222ac0d982f704c6039c02586fb025a04ac146871081cf039c09786791875039e1a08b8e80a300fc45b80510f9600841448871014e2eac07388ab0d2a10344d040e7837600e401f8803106a0f14073880d0c9a0dfa073c1bb007e01443e58021051222dc4b38bab10e2152401c83c5010a19340738898837701441374185878a)) (q (ReplayFast.packedGroup 6 0xa960798083055e04a41fa822d05490abe16082af00d50e4e2aa825500420bec1f7815709bd055603c8363025609540aa438780f20e1a1c4c253049e1dfa1c3c23f00410cfe151818b051a24c419083f5003e11844e08308863f24c418f833f07ea0b0c30d436b847e0a34180436384aa18cc129824f02ab0d8425d414d82aa05320bec2df02fa0d72193c2f5064e1a921a4c8470106212219ac407089a09a442f4039808a00e2109c0450259016610987b50156016441d42138692084c19a8849108e01e433288c9198a084c38688468693084c1a4884703621c34421434d8516061420c4349869215c42c08213108e079c1a68ab5072216ac512434d866a21244bc82528693160410988470362210c2d5859d156a211c19a884912f204aa19ac083108d016619581b1035a210c17b805884270a2c1098849035a06c4421875d030a0cc419a88eb16f62a946ba8cef0dda1e342fd834389d614640fc42138516228c131841916f606c40d6884300b235a46ba802b0f1a207c0ee821314e10d061bc844707150ce622a892a866b06944954331830a107a197c5c305e10cb61c082d500421484134837e85fb0f04381418f8b86183413941198232063a094c11905f9013608c804c8227046408941158232045201cc129007104960928038824f049c01c42f785ee00e20b8c1710071011602280388093012401c4181830200e20bec17d00710cae24a803885eb0bd401c4329892600e2193c4970071042e0858038821f043c01c43258d4e0cc2191c6a70dc50c4e353842285871a9c161430f8d4e17b2184c6a7096d0086361802086031b1c01042fb8d8a0082178c6c900410bae1ee8020840b081401042d58afa0082163c5e700410b061938020855f0c9401042ad8652008214dc32b00410a4e2568020851b0c8c01042838d72008213fc5e3004109e62ed802084e7119401042718d820082137c6d7004109562ad802084a719fc010424f8cfa0082123c659004108fe32d8020847719dc01041058b0a0412115c445097108a611d847c844b190c35540fd8c5e27fa002c00501f908661a1822a842b03d4369420b8c8e1afa0f0c65110ad061e267818683bf194429f407785ba01da05fc6650d59026604c80be819b018406641cf856225a2051c0a30be1065e14e86cc832b138c10a417389de082a0b4c2e90e61058617482ac82130b6c21a40e18d322622040c081075901be31783ef08521062031c247156d010e0b98038801f1d34021806301c2003c03780a709de21bc3a381650042225c2dc84cb01c2010c033806f00c621bc01681df02120f140f8843f044a225c1bc838b06ce354a084c06319da01be070800f0086170424a806e81c3038410c810881c307c4042890700c622e419b833902d209c40b085e10ede1d1c42d816501c2189433a8ca5112d04263a6804300c605a4400819502c2241c1838301060604220cac06311a605a440088d3060a010c0b4833b04e2241c03181e10602042601088330cb621bc05380850da2059444b837f03262a0403f883303ae1e42076c58f0ca5030e12a894080c7010c0318bab04a602ac461858f0ca62502038c3db0041010e3a680ab02d2010c45480a70cd62bc410c894111861ba41dd819505de117423c81090e3a1d92021c19702d207c413980a715e208640b781ab0dd6010c389872905fe0c0418181c70dea1b4442e833b00e2003c07680c310de01fc12741978e8e00820b4c0df01a7034c06b826f00dd059e1148020827f02a438540e9874212a2072c4dd1b41038e292823280f30f2c01040638156029c199837b010a037c0b2807902b605a40b080e901c20fac2dc80e30dde15cc0c8819706e61b2c461813f01ca1bbc0c8837311ca064c63c819700720f1402985610cce33bc34484050ef211e41e380450ec6208c2b5806307c104fe1dd894081c7058404280df11e209cc3b486f3061e038c343868d0c4a19a40e584a1076e0ecc21588650a760e3a071c7770ed21d8407184a1027e072c23c8688827f0eec34486250856219429d83b481c70e4c1cb859a80f3037c0b288f106760ce411f807901da01c4578816680f30ce406f833306f60594478833b047e09941bf80ab007204fc071816700da2cf413c807905d215cc1b38373007a09fc14185570b1a080428182e303a6073c31c806300d50a0e3fb87f106f20e1a13fc65701a5059e0b3875a84e701bc08c873684df1a9c11485ba84db32ec177426987b20082129c2530e9a0c0c1cb866b010a1a2422e845b0c520bbc0cb852c84b71ccc3a7425591860eec32942538cd6216a126c5970e910906199891b002a0b7c12082430d4e22a40f9825307e1090e00a882d04820b7c199891b01e6229c4bc859107e2174c2d240f3854e0a8c07942418042081432e423d8c6e277a023c0ab008e00e211dc22907d908d6204828b08aa1062096c12d007108ae498833f07ea187210fc03905e2049a10ac4c31a95066e0cd857e84172c3c48888b283fb232438641df8a9e330c0ecc08310dd06962418038830f21ec2da85a3011100d62948015002e25940c381df0c2618ec31e852109c2340c2ef855e802f0b6c01a81010c26005c4f1407580ea208c22181a50fc206cc506897910d211cc2c0859112b6245c28141a5835a01d43f0882280eb07c43dc86a7010a) (ReplayFast.packedGroup 6 0xb7415b81e70072229c68e8cc10e460bfc40b82d1015e0442126c0b1115218f4612424585d6121a106c82d04b60834421806f049a0a9c122424d807202c412688a884b70834421806f05320916421820500de00e405587c305be246c110c28b06b60fdc157420d816222a403781e7041a17cc110420d816222a401c8753114d05ae3e180ab007104c616d853880df00e405587c30ff602c4454828b02620ccc48d80390eba229c518806e82631fec42180b1115200e46b98cdb0cd604c4577850a82a3033c19a412b816222a4139812a807300e405882451151041611f820500aa0a3416c835b054e24b4175830105e2040631b824f115a205a07cc395108503c605c895906f20d2c5cb4087854e1554043406f840a11f424284d5154a0fd403780710efe0abc1844087840a03c2040c2c10b4100e604083470102003c3e1818505162dec05888a90cd6015c01c8085167201e40438105047e03e43fd854705022c0c343833b060a0c0c392858310ea357c5938941018617fc22e845b05de18a4106850d04b503e616e8d3911a1021e00787c300ae0a0c244810505360ab4035808701f20b14080410581620b32040c039108600fc02a82050546061404087c302a20c64082816a84db0a6416c835282d702c445488a70cca25e4053858304d9054605888a914e6041608181268103210c02a803f01b900e601c800f0f86015c0c2828b0662121423e8aa5077e0414040882d068e003c3e182eb00e21dfc11f82fb04f20b1c453806b00ee01b43fd816b160d041601c800f0f86015c0c2828b090a11f4040882d068e055c02b8071055a01ac0228087135e0492040c0b11152047401cc843007e01540c2803906b20a842d08127025a054404084868073210c02a8185007e00e44168213126100e64218055030a00e417f803f010a03743e18959050e224206ec1850516037201cc2ff016222a4335803f055e240c01c40b18106229c68c80b110860d1c193882d047e0ad404188a704f6059c11d800f067622e417f8303060a06a417d85c30bfe17e443483e707d221d42c281050cea193a193c0b1109a210a15ac2b50162210c1a3823b001e1f0c0b382630516228c43d853307f61dfc204807108e205de242817702250ad617b80b110860d1c00787c30106059c02b832b0d4a14cc1fd877f048301c42438081025902c60f980b10106090417a869b0246062c14582b484830dc419982410f860c9c0238868864f0c9c05843718ff606b40588699064f14cc1fd8b870efd0236231818b0119048e05587c28163048c1c4877f09221a7411d86630c6a18cc352869901620c9c05587c3083a28941b88015073a20b21c4c67b18950dde038836a837306e423e436984e2121a1b0c48706d2186219fc35907f21862155c5350b921c22078c2730c360f0c1fa80f085230bfc2178b9709320cba10bc46f02e206042d08216841306345c14149855a0b3a095c2ab068e003c3e180790256198c1c4868907ae0e44239861905220522095c0790a520824010812b06c20bac3bf83f300d508261c0855d0ac217cc1e0857f1282230c335820907760bbc22e8690864b104c1b9895314c103c612a8273055e0d8c078431d80f209a41cb82f106ee170c3a58272861309e417d42cd91520aae08e882c84c3003c41f419b84aa0b54127819b0a41096616982550bf6158c16a824f097600441bf4035855609bc1ad40178c260ac415987ef006a0a2c00b40f184e609bc17d40358c260ac415987ef12621e8407880cf06fe00d20d1c28d040a0d6a07bc00f1091034606888a903461f240d98347109202ac070817e81a303dc0d187c9010a22a40f383471092225c12c8833015606cc0eb82d9053203846fe82ff102e0b341a982b301a109660538959017206ac18e8c790002372a0d1c08511520d1c4248015034503de04288a901ee068e41981b31bfd05fe0c2844d00aa037207bc0851152079c1a38849056e00543e480ab036612bc07080f7151a0df445940dd81ba0cc20a9c41d0832095c0a9415d86561a8c3528aa50a86054e228812c81bb095c096401f83160a8c0b982a7002a0b7c1ad801f003a155c1fa841702ba0abc13081530649007e145818b05460b7c153835b003e03740a9c15301f5007e0c582a305be0a9c1ad801f02ae054c203885e803f020c4548015106619240c582a305be0a9c1ad8173003e0fbc1fa806b055e098412e82590c2a28bc338855509b2019c314843916820ff406484370fde18b40d1401f82fe22040c582a302e6007c30c826904c20c9206ec18b054622041ad80830372037419f8832837305cc00f861908c20c2413840dd856e062c1fa81b901f6110406e41b9910205cc151818b06b60fd403582610c2a020c12c825d07ae0d742ab8a2f03720384026823282e7020c22a83690be605cc45481b30b6d0da6320800880b301643f64361847e0ab417d4009801217cc51b845502e50176129824f199900260418455001228dc2db81af1151004613482470041002622a8079079a16042398369078216dc3bf83610012004c0088ccd15be0e5c3c485450d16198c31186250cce19a427c805d04e60e4a1b4c0830b0211cc0d9868d11510176323844506f20da402e81be872f09a41238414858700c43d94207900200c4419403b84c20b0c103803b055d)))) (q (q (q (ReplayFast.packedGroup 6 0x259401a810900d5046600787b282030fec0a640e18d3e2e1c58b40818c72101c3ca406f824a020411d806f040a1a6425f408180de081404080e101ff0a3416c80a303460a9c49682eb05e204041b540e1807206cc070812f00de020408c8205053206e41ad818b00e5038601c806f0102046409780e1055e0bfc419818f00e610cc6db80fe831f20cc44b8959023e04aa070c205055e08240d980e0825f0464419803900de020416f87c9025e02ac10281b3031b0a640dc412f80de0bfc08c808105be1f243248959112e06bc15e4119810201bc01c8119025e0b6405181a305320a9c0c68060825f0464040806f040a04bc03082a7031e0b2429c835b00ca09fc02a82f107f208e410282a70c320bc403882fd03f5063e01c8081025e018408c81b300de0b7c15382050372063c409834f04fe0bc419f8071078207ee1c880ab12f9063e03780390cd6085c18e806f054e08140dc82df03f6063c17841fb80de021c3228039054e0b7c102800d037212640fd827f01561efc3d987b90af20de429882b9085d07ee175806f05be0a9c102806b07ea07ec0c7c03901561efc0c787b883f71c0c30d822d03f6023a10bc2df010e084e033839711e104be08c808100de00e4121812e831b08142a0816f84ca05ba097c541040a04bc132829902df24b417582f10b861c22097c1b30371046608c8039036601bc1028081055e04bc0c682ff02de0fd40c2848682df00e4030858b020504be03782af01020814097820902de04a4109411f831a047a109c16f00de0abc102808104e201c413482c1051a0bfc01c8213048601841fa80dd07e60bf44ac8cfc842701bc01c821304ad047e145811e84270b0449682af040a0fd430c83f305fa0a944be4119823200e20b7c06f055e0814040812f041200e40d9803e825f01bc0408039025e02ac01c806f067a0abc0c681b3030a084a097c33d05be09c4157818d0cd6268403081b3025d047e16f8d38820719ac176868b0206047c239821e810302040b741af815e0cd2040c039036602040378205022e054414482a1035e078c0378205055e06341fa848706c205cc13985510c3906be037815105120a8410281af03c702ac0dc41af80e20bac10282af04e20fd41f982fd15bd054610d803881bb0fd4038827107e60bf456840d982a206e2040c0dd007202040d787ae81030374040806f040a078c3f5814901b1078e2d380dd810201bc08b80dc8213032c08481e30562315206ec2050fd61ebc11f828d05b6062c06e41b980aa00fc1ac41ab906209e43b54081824a02020b6c2c1110205da040c039010205b20acc255049e0b5417d412f854208141ac82c102b20aba040c08100de081401c81170f5e090c0c5828b05120a840bb818903560bc42428279025d06ae0378205031201c456f824f036209e46be82fa83130f5426a41778316081416082af07ea062413481b882b30fd41f982fd06c201c44be4081856e02020a8c2650b4217e4175832e829308140c582db051a04a41ab412385d6056206dc44d01b503760d185a105d6032c1b2836a81b709a419a80db090903660c2805505160b6c198847d04a20efc3fa408180de015401f820501b20b94006808106b90366037805501b903561508a5681a7093c291407d85b6085a037c03902460364037823b02ce020c43d80610b0201f4069827b01aa23ec06b40d581060184131828b04f61504469815b158e11f2069c0d3011308ec0b3887b07f614cc044407d8476059c25f81b305ed01be06c800f007201bc3e481190e6d01be01c81b301b2048c0bb803903ce01bc41982dd006e05440a4848d00c20a74437837f01aa06ac35e85fd03c202a403e414985ba0a2c0c2807716f605220bbc84d01b101be01c811900dd0226044807102ee1e720c4c18904cd096e426883281b300e40d980d8829308fc0a442578486018206cc2411092059c11d80d910f630fc038879d02ee093605587b482ef098c14588a302ed090601c81190481090e2c5854103560b2a0a4c1d30291090639b80388247049401c81170fda048c12088010476059c04182890df215ec17f87eb10f608fc29983fb060201c456f42418072048c08cc11901522f645dc8bed0a3d08365dc813e829b14cc56f411988ee366a045c269066a101c22684c900221cd41298455029a121404581188023093c13c8010836309e417583ef05f905e631a80108247048c08b87ed001e1eba0b5c37f033504ae06b87c88247048c092c1b30071048e0378057022e20040b3808306560bdc352853307f6090456f4117836200e206cc23b02ce0bdc25f40b184aa093c196406f80720a2c198836700de1a541bd406f85160cc40c2805700f21354242825706ea0bac0388117024900e606c8039016201bc4218015024501be1a3806e81631fec0d68039024602c4454803900de1fec188884301b20b6c3ae88a7054214e407cc2ff033d036601c8123016222a4416803900de03e406c812b0252090a095ca2301b301bc3f0882c81470a3410282d9002a08fc0bc881303a624dc167823d05660dac13480d880df083403780a3108600540b540a3816222a401c80a30223250408f8c72814701bc106823f016222a401c800f0f8600dc145808510d2093408885f3177204ac05183790cd61aba088c0b1115221a400787c3006e) (ReplayFast.packedGroup 6 0x40208ec04f020e0604171837b023a07f43a9805883fb095416782d504ba2ab416481d104a6102408d845500e22eb41d3411d809e060417181fd047604743da423b801e01620fec185059e0b5412e82cb155a0b240e88253081201c41af810f08e1060608380db1286044c0b8c0ab0eba1eba089c20504aa0b3c16a82c904a6102408d845500e20c0423882c1013f027c08940db840a09541678185029a036c172837f05aa0974165817109c207441af416b84e60c6a07dc2c914620b3c20f8419050e08ec203816a809f013c07d8833072a212207dc0c5009e03ea0a2cbff06f503ee07d8145103e1994411812703fa0dea093c549026d03ee0a2881f059e049c0f780fb12f20c442c082cd0fd505161a282d51142016207dc28b059e0d340c282350c7a18d4472829b05920c641a140c5809e0724007884903020162027c04f060a0d1c41980c505aa32ba062c235010a062c14582cf05d209040f782870ade06b440082df1532051407d81ff0fde031449643478fc220ca18dc2d5059e0b34120856f0406158a182c10b009e0c144bc859101210c161458665059e03ac09381ef015208d45068bb917660a1c23b88e50ac21ac209cccc302720a22164c241057a0a1a085c9790b020b22027c04f021608464bc85810b220ba40d683048217013c0838665059e0604108810b068a14ac464819103360d9c1a387e10f66208c4cb8719033e03bc18d838f07d21b421a3c7e110610d1633288c905d104e666181388423283423b89430ace04b605587ae824f31bc0cd410b807e0d141a381ef04760d7c0c28055024e04b4087810b008a0a1c2d0806b042208c21a3c2cf18e2066a1a2c03f059e0af4120828703de0d7c0d2810f00aa049a0c0cc6f059905c616582d5057a0a1c14c82cf04ba00fc0d2810f024e05c40c0803d00d607541004325850e1cd410f819a803f0c9400f433f94f2007a117c22f003d02ce059801e83fb07f400f40e981d2007a0c3c187003d06560ca801e867b29ec00f40f581ea007a00ec01d003d0cbe407801e80a3014400f432d88d2007a194c79b003d076e0ed801e81a303441e94315862a007a193c5c5003d006600c801e82d305a400f431d9a96007a0b0c161003d0c662d9801e857f0afc00f43178b82007a034c069003d0c3e068838c805700ac00f4309899e007a182c5d7003d0c0e1cc801e85fb03443ee42f78f82007a176c0d10dd10ba62fd801e836b03440da42d58aa6007a169c7a9003d0b46406801e859f0b4c00f42cd8bd2007a02dc05b003d0b2e3cb801e85931c3400f42c79ba2007a162c0d10d5d065e0cb801e857b19b400f41cf839e007a15ac48b003d0a966ba801e853735a400f42978b7e007a149cd03003d0a1e677801e850716c400f427f9862007a13dcad7003d09c6068869084cf29fc00f425d9336007a12cc58d003d095e2ce801e84a3130c00f42438b46007a120c505003d08ee27f801e847303441b6422d8b56007a10fc43d003d085e2da801e842b13f400f420386de007a0f7c373003d0766281801e8337141c00f417f8a12007a0aec4e5003d055e271801e82a70ba400f41518aae007a0a5c7c50b41026e0fc830f0a4101be102825306ed0126326803f00aa049c096809b00920114498873b109e0acc0374125803e0b6410a40b1803e0b4c28385fb19de066c5fc80b081d7062c145803f030a049c47589d901d6122208dc25300e2115420482028203007c1698100822f007c12a82d300b603a4139883d02a9041e2dc801e8043007c169805b01d20954139826f06c612ec010837f05261f02080c50506de0962068c4ef003d001600a82db089e033c002851b0c3d031e1a38848817b0ca40d2897c8177170c381407b8316005416d880103e61b52037c99102161cb2032c0bb0179017e0ec886c803f045c037805f003e0d1c3f64039818e0fc200fc05f003e01bc092806500722002032c69903e6098c5c381010d4900e633289a10071017e00f807b01a200e40a5806f0be634741a3815100de0d1c42482630516041c41c8039006e27ac03b8419154a14a40eb805f00ca046c43d86b701010546037803901de19c441c8643103e0c5c2ec896f068a20fc56c8425088a126c2138629077a13cc1c24107824a24ac61f40d1803e00e40a580d080f701bc1a3815101a22124131812b024a02ac17b807b02ba054c2048c3e809f013c41940d180de190c09280d10d3207cc0838263170e1a946ff871682a3054400f414b97ce01ba086c217103d007e12082890106049403783470692200415082a3021a0a2c0c582df003e0624242835b08fa055c1fa806b04ba28bc0f7410d810601bc3e4822d106605fc0868475112d04362aa8125089a052c3c3821f0b6e04320a5c2a307aa0f5c0a5421f81061e1c590417f824a00e404187c9106601bc321886f043e07c426c817f112e02e41bc81e112b21aa4217417f815605fa116c12506fa087e055803e8437170c05f404f862e1764027421788ea176441f40f381e6020c09441af815607220a6c03f029a0a7c0d785a0841300fc13782a10299030613f861480ff01fc06041fb84aa0e0416a84e683670bfc42282ae80fb00fc03e417d807e0a640be41af855e05c41ab418f8d6612f20a6c35506ba0604157412f81561ee2084c29706b500d616d828d047e)) (q (ReplayFast.packedGroup 6 0x7fc01d835f080e15dc0ce4007800a0a2415082a300ce001c0f888f10f5e03a40b4832d082a0cbc23d897c800f001406d8289025e14ec09680050542054c15180e9056a065c30a832d06ce0f941fa838f004a096410082d90a4a097c0f28233000e013206dc28905420a8c07c81b881b306146f940d5800a164433282ab14ee2b6c4c2826b04fa050c22c85e1093d034e197803a807b0a8c0cb83f501d205f40c689310079033e0028c5900621df412585d4804f009c00240cb84120b94074803c8193301c41140c7800a0e9431381de818331bc05ec15d03b102c605587b2807b0014153803f02a60ad411b81ef04620114292803d0401027e05587be8127024c0ba404f83160b6c1468149047e01bc0d1828f053e168450e804e813b135c19f409b84ee0aaa04bc205051a06e414785a105d60dac06982f081130014400883305ca07b404e4085980e20ca01ac005051a0b6c00a803504de0422040c881018201aa02dc41d0c5e107442986390c6a1024472831d032a087c57b404f822a032c091404b815604aa024c309042e210201cc1f306120cac17a86a080430a8c06a4005809200141848021009614a401c804f010a098c14588a30106061c152813903e6059c1bd805b0d4608744f388e70562077443180810b860cec0ad83370bfe0bfc1f282d7019608a2042c021059e2fac2278407131e0a4c531406986120362027c52906121024240886300d20acc19e83a680970014010804f0516059c025406d909a208a027c005009e01b4042802111460a2c13182e1010f0a941d54085810a016c1664085846a0082036c0210eae001202dc2170486134202ccb010516062c028c017030d013e0028021051607cc025c339030d012600280b30042022402580050092036c3ea80b2809700140598021011200141938049062a0c2404280830d460dec015830716060042024c00500270c541848096802337fc3f54005800a004400980490072013c1bd89a9195d012612a82cf04e6016c25d837f0042113c0244013809e004401c8107002601641bd804b02be2002025c04b05020cec0908940809719ac010828b059e1a1c05485810d120bb418e84730322012a009c02105160cc41a681ef12a6004a027c011000a008416d828d051601bc102818b02b20d6c14383310292008416d814a80230014027801100da021c02c825b00b201441bd4087800a013c00882550042021c47b831b03aa0b4a043c2cf05aa097401080110516095418d81fd04820b4c417837f06be03240fa406d800a013c0438caf00220602028c1ad024e1fc2027c00500420144419828b009e213442482050316005c058821f04a22c82028c00500420b3c145804f046a03ea008c05b0021013e010828b059e0b5419c82c8802f01c422a8484800b013c0028017007232bc08581448093016c16785290042033c203843b0526271423382f6807303d40104017800a031c010804f059e0a2c4bc8581063a027c519801308310016010804f002a001440081ad009e008400a80051002005c0368643020e22cc07780eb19b6089a002c21118de013c0108005020e0dfc167831d05b6027c01c809a8043008402480bd01ae003c06d8b01051a056400c830900a221ec1bb8217035a2b7a06dc30900a2016206cc21704862bda05ec0d9017a286402480e7004102f606c87c9021a31c43d78049004214a4167831d013e041c00987c70c7e1d741278253017a0a1c20e40d98092008400780d901b60164073c16b0605036e06c802101b60084092804900de0a34102815901ce06b456f822d0201039e010804900de0a34102815901cd036600780d900b204360248021059e075c16a805103f6094c19240d980920084146812500de08140ac80e70b02087c0b08adf1642152c3ae80d881cf0a1c167819a818b0a1c0cd40138812239414181dd03f2004a024c0210092035c062830900a20472062c30900a20c54007809700b1012601080c50f92072409287af035a072409287af020e1f1c3ae8048818b00840628211001e212406dc125195d031601080db001e031442440db801e021401080c5107201640f38303020e0b4416682890b860c8c1bf85810a92113423f40c5815601260c28048813714a4167819b06be076c0ee809a813f254c0cd4021818a095416780210612035c0b384bf10f6085c121800f00560bd4514807102360c043ce814f013d006658080188043031401087c9001e212406d81ad010e200206dc0210f92003c42480ab01b50316062810d01ae045c0a880e7143d054606b8263061214440a8800f050e090c13d80970439045e06b826306120b2c1668243050e05440738119022d039e0aa80e712b20c3402340e786120984073835082ab11d44324151881211340fb411d801e06b402387f0822f011c411402b8056207a086c3150612035c0598097021a0c1c4e341138a9e00b41c540218d060082074c15100c1004616780e904e601e408b815500220dfa04ec2050299008602780210232207c04e8087143d027608c881f020e036c41881130eba1faa010c04f023a0084171809d00b2003c50c409d84aa0b3c16a825d155a09040e8820311ca0d7c0fe837f0a3a0cd41b1809d0c7d07f616a8255059e045c18d84ba804304740278021030306b4080c9a90511021e10282d5010e) (ReplayFast.packedGroup 6 0xcb4008803300ce00740098397000a14ec05581a90f7e02a41bc86eb065e1bf44be802f08aa267a009c0e90512015400480128067084c0024009854e08140044013800a06a4144853b01d21a0c322802711e2004c41487b316ee0de4053813b0dd604cc394868b013a11b2009c005040a03a4153832d004e23c40d480550a7619140098379193e30443be813b01e202b2009c027030a0cbc67e807104a6004a013c00500ce0e5a00ec0070f72208c097802680130abc1fa801d0c3600241b44027800a01541538205065a01740d98185065e3334038801385e20c04243860704fd00461448007040a0a8400887af00260a340f14013800e0a2400887af0156032a008c153040a03a40cb816907ea0abc04082eb060218cc0ec4007800e004401e81ad000a009c2e481e70c8a019c199801310de081c16d86710bca1aac06884990999009e0d680131166001415080130c8a009c41981310ce200ca01ec0050022001c01e809b007a1d7406a403b800a179401d403d835a00f45dc8a0d08ee25e41388561141a11cc145829b083100f600286650c8a03ac002803f06660a8c150804d0372289c0504011800e004401081ad000a04ac0f8853d0c8a004c4378041015600f2020c005005a17241bc817b018e2e9c4c984a514a900f6199814701a100860d681e7002622cc15182a10096015401f81b900420c8449883f5008a023c14b80408023001c01e875d000a004401e866515b6126c3328689175603b44bc403d800e06b40028011084223c4003853d0cca191401e89790d122ee41dd8271058a0bf41058565017e1aac3dc83af19b6127421381630a1500f60028011084223c400381e70cca191401e8185009a21b43e3802306f20304089836700b5013615182a1006606e201ec005007e015401080cc802300143328011181e2b6c0a1894111862eac22c858f0379004600381ad002200f444a8943028d00f600286650c8a019c15182a1006606e45dc809f12f202ac50682fd07721aac24c8ca28067054c15182ff064224c435683f5017500460038011113620c2008c00505460a840cf82ff03722ee4506897901560bf41614007800a191400880070066172429a803d009a1fc42228379151601cc5ce404d80660054026844500e9013600282df002a14d42e4818b0c8a01340f9807506f219bc54584a3173a264c28b84dd05fe0ae41d4835b0e52099409e861680eb0324002404d800a1724437883306f22a2c5ce82b90a2d00f6008800700662ffc01e4033800a191414480830066200407482a7002a0b7c29c883305fe292c0ff4033800a0a2401e8645009a1fc42228379141a35ec019404d854603a415382df0a720bfc002864512f2160410d8614807b00140c58013007a01ec00285350b921914332804d0fe211141bc8a77151601ce28b82b90fd60b6c25a404d809a111403a404d800a005433285350b92037c53b8adb05fe126c2d2803f1756330428f873f0dfe1c9c11c807310460de4017403d80260a2401e8801000a0a2401e87f106f211142f886450cca25046bd82c4807b00141508153054603a40cb803d002a0b7c6fb832d07ea07fc02680e2800f004404680070256024c05888008127001421088f10b9204ac04980af016302ac01c40af800a21bc41982d90969024e00280b901562a2c01c886e800f02345ff8006811b00140038011084223c432282890106023440087f10f5e19944bc83790d1216242cc8d7b0156194a046c00501061084478864501d20a9c06d808d0256017c41980b90a760de46328958811b001415186450cca25e42c086150b861aac24d803392f216645e28a0d035204fc3294007800a004421088f10c8a0ccc00980070b9214d401988010fe21ebc05f83790cde2a2c0f089930a2e02e405b84dd0492071c0ba80858e52163c30b4033800a004421088f1000e191400985350b9200cc095886f06f22a2c5ce8517015e02e417f81b7074620ca019c0050022001c2e4866515b6126c0198bab1982147c39380730162001421088f105b212d40974073800a19140da81c301c900ce002866515b6127424d85c90c8a14d405f82ff00aa00fc136803310460de44c980c2806700142e485350666024c2c1858f0ca62832008c005002201cc01987f7180e1d12019c0ef000a2ffc042806717d602344198033100102360f9808d030d00ce00282df0866062c01982ff12ba19340dd82630251021600280391002005404240ef800a004c077807b80f60212077c0d50077001433285c90c8a02fc56d8bb91756330401d40d58be603aa039c01100e603bc06a8897013e00e2077c09f000a0ccc0688c0f05fe1fdc02a803f04da301c4144073802201cc0a38bff009501ce0a3801300e6039e33280d38d1211cc32640118512020c151801101ce034c14480830866036407986811001039e00882890546020c07380d3912e1fdc07482a701a5039e0088289028e04b407482a70106039c03940db85460ca406d837c81cf0a8c06940db800a0c7c12b821881a7001432286650d1225e45e283bb0b0218542e182250d5a116401dc1430379004600282890546054c1508007031600443fb80e905be1854069835a802300140c580df05120a8c3228067086600ec1e4801080770014150815300ce03a415a816905be18546fb840f06b6))) (q (q (ReplayFast.packedGroup 6 0x19140038015003a14d45d58cc100ce1ee41cb8012803b00040028015004a1914003837b00f200cc3dc808b0a761efc1bc801d17721ebc1628cdb0396245427d4025800a001c059801100ce00cc1cb80150f721efc00283790c8a230c4a0820b077635ec329401d856a06840cb401180221f2200ac00f00070004126800100061ed40038005000214d4322806703e220e41cb883f06f2264c0998015008e00045078848802b001400085350c8a02cc05a8848801309e41278386800700043da80ab0002001400387b5002a211c03c81f11072019c1cb883f0006207c0048001030a001c11f87b5108e07c4074801d045a095c39a82530812073c31f8215083900760008005030a20e40338397107e0de429d807902fe0d9c1c283e50c3a0a544a880430489006600f815703350056000824d000202cc0cc8001108e054c00380e9056a0af40ec81ef050e18cc31c822f034a043c0388470801b0004184821d0d45001e00081af0002001c00681c9001e00260008a1a800f00040038061001a07240078bff0022011c004400d800202cc0e4800d0002003c0cc400d800a00040e480b30022001c1bd81e700ce07c4004800f0002001432585c90a6a1994112849914ee003415b876704c219bc1bc81e11326145c09984dd1742092404281c6801b0004002881f01a6098405c8a8a800f00040e4800700220c5c0d7832a800f000400681c9002a0b9c0078001000a192c004853b0cca1fb4016816504c20de4115834103d6126c00c80070e0d006600285f30589005600081c9001a000400281f10c96002429d8019141a2f14239864d04c20de400a4019800200142f980e9001214ec0338153056a05a414e80bd06ce07bc0ec835f09ae0aa41308341152e17f2006c00103920034008800f00020c242f9802b03d20382008c00101ed003600081c9001a039c1308011191e0462008c001000a207c5de87ec801b001400081c903e2002429d82e30c9600341308379002228345e28015815604ca008c005056a09641b3802506810036000816503910026000800f1071001e1d88bc517720c3a001c0050a7619141bc895901720a42000c0070002000c02c8009040a00540278caf00f90026102818b006a1a0c027818100f9000e0028001000e019c006800900220e5c0014011800e00340048833143e0062001c18b040a0044002886f040e200444b85c30382000a004c0070002003400e82df001217cc0c5820513460d6c49682eb05160bca008c28b00a10026002820500ce017c0048011002e20cc0418830802f00140e080310b86000c00b8269048e10cc0bc8436802f225c041889480230a240418800801b0014000818b000e081400885f3001a008c00b85910d1a0a2c1074017831608141458017057a0b24010c287124d0036010801d000a0b7c29a800c80430b7c0c582050532088200ec11f055d00460048011143e002400881ad05120074145816c803b00142f881ad0fe2062c102864500ce0e5c1458189002e1fdc56f8379088a095c13c824f05e2000c17d81a909320714133842f12660192008c18b040a004416082af0b42007441880dd07ea009c1b0401d800a004416085a105fe22fc144828b02ed00460c58205002200744118831054200842e18027093209a44148445018d009e14581ab090900860a982f10c3201c417583f507ae2b44010806a803b00140e080310b860bc4038826905d6058400e886d0006225200ec70307ea0f5c035801d000633f4010c157049e050200ec05d199a055c0a040118012062c102828902a60a2c00b818915be09e4127819509d60bc43b981b111d500260c5820501d20b7c0308009141100360c5820502de0d6a001c0050c8a0aec2fe82ff0c4e14dc1784001800e000c0958001001a17cc008801d016232ba00ec0ab0079004610280fe801b0004001800700420a24041801d10010006001812b01560014001812b000e00cc033803910de20cc29d8001014e06a41cb86ef112e063c1bc80b9005100060038003025600e4419800d000208140c68088801b06cc0024001800a000c095803910de14ec00388330066019c45980cb014e0e5c0d48897027600043c080f08007001c1028683001a009c00880a3000604a40174011802205c4013c00d002217cc0038105007a06b4013403d812e0012017c28d040a0a6405182d906b5003600280110a6a001c3228067001a33045d58397025e02ac009c7bf06f2060c106400d802226a402a8007040a053401f82e5001a0a6417f82af008a08dc2c081028023001c0088013005e06b44a180050066069c322806f056e08140338161025e02ac1cb866b013e02a41bc803d0932031c217806301320bba01ec28d05e20dac13c8633018900be0028007002600440f3802f00460244002828d040a06e42d082eb05e20af4456402f851a08140d682a10371004e003801103ce0b940d68005040a019c0a680ab01521ee43d980cf072e070426d85fd013d0046003801100261ebc01780ab004f00143f887af006619142f880270fee0de415b80a70cd606a446286eb02761ca4099846d0d16189c3908223037e117c177402f800a004400987af000e00cc2f880a70fe2019c3f580ab03520f8c3c18397027603c43fb40138512001c009801d851a0ca2009c00505120a9c003820501d2) (ReplayFast.packedGroup 5 0x256c31780690016008c0ec400b800200140018263046a0a2c20f828701060dec0c38167083218bc5bd806911460a944278309001a07341898acb09d5001e002800d000e17cc29a800b100204dc518800f8006001411a828b11d60a944ad8023057e213a005c003000a001c29a8645046a0a2c005801b001e0f540088b21106600dc03b82dd088a0de40e985e501fa093c11f801f083500460018013000a0614239801b00ce14d43228bab14661a245dc8cc1072e188c18787450bfa11141bc819305f1003e0028003003608d414588eb054a193420f841916f6213c3a28367050e0ff42228379070a06fc0e683e50932197a005c0050026019c00680070a6a1914315800f10de0e5400583970616225c22283790306327c37580ad050a1532007c00d000e003c3a98184801f0014001800d056e08d4322828b11d60a9420f8b7b109e0a1c0e688f7153207e4093806c800f0004002801306f6019c01088010be21fc400787eb0792004400a8473000e061200ac00305160a9400a4011800600040028379088a0dec1458153002200540c28a35177202a4105891500a50056001828b11d600a40c8884e801f0004002800d0be219143f88067056e0e5400582e1072e00743fb81111772003a006c003000a00540f3828b046a00640418263054a10645bd895b004623943178069001a0afa00cc0010006001411a801503ce212400c85f30eba06b41a6863900460b2200cc005000600044248235002a14f41bd80671072009c40f8beb107e069c014847302e60f545068ab5047e093c00c4029800600141bc8445046a0a2c20f841906ce0a1c1fe83850ac206fc1f2849900121224506849b00ae11dc09f4027800200540f382b705c200940b980050006079c1458c5300221a12012c003051623ac3268086803b000c14580d9069a06142058086802b00043f6801500060004145826311460a943c682c7046a2dec14381cd04f601dc01540158002000c002801d046a0a2c42480150fda19140108bab19822ee428f87150e4e009440f827500ee0b74222837903a600ec07e823f055a106420d823d003d009600280130c8a04440da80a9038601fa010c00106f603a4001823505160cbc01082f6803b000c000800500260a2c00a864501b20d340c28331107e102c152835f088a0de40c888868037000c002801b1045005600088388027037c001401183de249c18e400f86f21b941624003802600440888002800f02a434480950d19000e00280130c8a000c003800f00ce00cc3dc83970f7e0de464f8b7c80230044001800f01ad004e0008007002600440b38049062a12ca009c005004a)) (q (ReplayFast.packedGroup 2 0x60008003000a001c11a800d06f6019c005818507aa28c402f8311164201e400b8833001206b40d8400b8002000c1bd800703ce08d414588eb054a2a9420f8b7b12b6213c143800b035a000c12b828b03b60afc27588f70c12182c23e400b80020b8401240078006001411a828b000e020c131841916f6) (q (ReplayFast.packedGroup 1 0x1a40ec4001800a001c29e800d0c8a00041408009030a0a1419d8337026a336c3aa850b0b962e9425280a507063572004c007000217cc0f381ad001d) (ReplayFast.packedGroup 0 0x500060a2c11a800703ce0004041826308322dec4ad80230c5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469965 : (runProg 6 (evenMask 217) (s2469965,get4 s2469965 0) p2469965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h26 h28 h29 h30 h33 h48 h58 h60 h64 h90 h93 h100 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2469965 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z3997,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,(R Z1019 u82 82),(R u57 Z2080 57),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z364 71),Z4123,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1200,(R u106 Z2361 106),(R Z3155 u93 93)⟩,⟨(R Z598 u74 74),(R u29 Z1554 29),(R Z2588 u122 122),Z3357⟩,⟨Z798,(R Z1814 u100 100),Z2753,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4037,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1080,Z2170,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z431 65),(R Z4151 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1223,(R Z2406 u48 48),(R Z3207 u122 122)⟩,⟨(R u10 Z665 10),Z1585,Z2642,Z3471⟩,⟨(R u65 Z856 65),(R u101 Z1892 101),Z2783,(R Z3926 u48 48)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4072 u48 48),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u7 Z1139 7),Z2222,Z2999⟩,⟨(R Z515 u3 3),(R (R Z1366 u28 28) u155 155),Z2468,Z3257⟩,⟨(R u7 Z723 7),Z1635,(R u60 Z2658 60),Z3641⟩,⟨Z926,(R u101 Z1933 101),Z2804,(R Z3953 u48 48)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4103 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1175 71),(R u101 Z2304 101),(R u121 Z3041 121)⟩,⟨(R u10 Z547 10),(R (R Z1442 u90 90) u124 124),(R u121 Z2516 121),Z3310⟩,⟨Z764,(R u101 (R u65 Z1698 65) 101),Z2700,Z3745⟩,⟨Z964,(R u101 (R u71 Z1999 71) 101),Z2839,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1023,(R u121 (R u106 Z2096 106) 121),Z2890⟩,⟨⟨(R u71 Z368 71),Z4129,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1205,(R u106 Z2367 106),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z621 u5 5),Z1558,(R (R Z2593 u82 82) u122 122),Z3385⟩,⟨Z802,(R Z1841 u164 164),Z2762,Z3868⟩⟩,⟨⟨⟨Z159,Z4042,Z159,Z159⟩,Z1111,(R Z2191 u171 171),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185)⟩,⟨⟨(R u26 (R u10 Z446 10) 26),Z4156,(R u26 (R u10 Z446 10) 26),(R u26 (R u10 Z446 10) 26)⟩,Z1227,Z2415,Z3231⟩,⟨Z702,Z1597,Z2646,Z3500⟩,⟨(R u26 (R u18 Z869 18) 26),(R u101 Z1899 101),Z2790,Z3936⟩⟩,⟨⟨⟨Z290,Z4077,Z290,Z290⟩,(R u7 Z1146 7),(R u60 Z2233 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z523,Z1384,Z2480,Z3261⟩,⟨(R u71 Z739 71),Z1641,(R u60 Z2664 60),Z3663⟩,⟨(R Z940 u3 3),(R u101 Z1937 101),Z2811,Z3958⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4108 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1184,(R u101 Z2316 101),(R u57 Z3111 57)⟩,⟨(R u10 Z557 10),(R (R (R u29 (R Z1468 u25 25) 29) u30 30) u157 157),(R u121 Z2529 121),Z3317⟩,⟨Z775,Z1724,(R u37 Z2712 37),Z3753⟩,⟨(R u18 Z971 18),Z2030,Z2850,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1053,(R u106 Z2145 106),Z2901⟩,⟨⟨Z387,Z4141,Z387,Z387⟩,Z1212,(R u106 Z2372 106),Z3192⟩,⟨Z638,Z1563,(R Z2615 u179 179),Z3412⟩,⟨Z811,(R u37 Z1873 37),Z2768,Z3902⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4046,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R Z1124 u82 82),Z2201,(R u121 Z2938 121)⟩,⟨⟨Z496,Z4161,Z496,Z496⟩,(R u121 Z1276 121),Z2427,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z707 7),(R Z1605 u93 93),Z2650,Z3524⟩,⟨(R u26 (R u18 Z879 18) 26),(R u37 Z1906 37),Z2794,Z3941⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4084,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u71 Z1161 71),Z2256,(R u57 Z3013 57)⟩,⟨Z531,Z1390,Z2485,Z3293⟩,⟨(R u71 Z746 71),Z1646,Z2674,Z3670⟩,⟨Z947,Z1957,Z2824,Z3963⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4113 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1191,Z2325,(R u57 (R u29 Z3118 29) 57)⟩,⟨Z579,Z1540,(R u18 Z2548 18),Z3323⟩,⟨Z787,(R u106 Z1756 106),(R u101 Z2734 101),Z3769⟩,⟨Z1002,Z2052,Z2858,(R Z3987 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4013,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1073 u69 69) u93 93),(R (R u106 (R Z2166 u74 74) 106) u122 122),Z2909⟩,⟨⟨(R u1 Z398 1),Z4146,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1219,Z2382,Z3200⟩,⟨Z652,(R u29 Z1568 29),Z2627,Z3443⟩,⟨(R u1 Z823 1),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2773,(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z181,(R Z4067 u100 100),Z181,Z181⟩,Z1129,Z2218,(R u121 Z2942 121)⟩,⟨Z503,Z1358,Z2463,Z3247⟩,⟨(R u7 Z716 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2654,Z3551⟩,⟨Z919,(R u37 Z1911 37),Z2798,(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4094,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1169 71),(R u37 Z2278 37),(R u121 Z3037 121)⟩,⟨Z541,Z1425,(R u57 Z2490 57),Z3300⟩,⟨Z754,Z1656,(R (R Z2694 u100 100) u124 124),Z3697⟩,⟨Z954,(R u37 (R u7 Z1973 7) 37),Z2833,Z3970⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4119 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1196,(R (R Z2351 u42 42) u48 48),(R u121 Z3136 121)⟩,⟨(R Z594 u74 74),(R (R Z1547 u90 90) u93 93),(R (R Z2562 u58 58) u178 178),Z3328⟩,⟨Z794,Z1773,(R u101 Z2742 101),Z3816⟩,⟨Z1006,(R Z2059 u100 100),(R (R Z2881 u64 64) u184 184),(R Z3992 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1020 u82 82),(R u57 Z2083 57),Z2886⟩,⟨⟨(R u71 Z365 71),Z4124,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1201,(R u106 Z2362 106),Z3158⟩,⟨Z599,(R u29 Z1555 29),(R (R Z2589 u82 82) u122 122),Z3359⟩,⟨Z799,Z1825,Z2755,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4038 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u18 Z1083 18),Z2181,(R u57 Z2923 57)⟩,⟨⟨(R Z436 u74 74),(R Z4152 u48 48),(R Z436 u74 74),(R Z436 u74 74)⟩,Z1224,Z2409,(R Z3209 u122 122)⟩,⟨Z681,Z1586,Z2643,Z3488⟩,⟨(R Z859 u82 82),(R u101 Z1895 101),Z2784,Z3928⟩⟩,⟨⟨⟨Z285,Z4073,Z285,Z285⟩,(R u7 Z1141 7),Z2223,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z519 u3 3),Z1368,Z2470,Z3258⟩,⟨(R u7 Z725 7),Z1636,Z2659,Z3644⟩,⟨Z932,(R u101 Z1934 101),Z2806,Z3954⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4104 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1177,(R u101 Z2307 101),Z3105⟩,⟨(R u10 Z548 10),(R (R Z1443 u90 90) u124 124),(R u121 Z2519 121),(R Z3312 u124 124)⟩,⟨Z769,(R u101 (R u65 Z1703 65) 101),(R u37 Z2703 37),Z3746⟩,⟨Z966,(R u101 (R u71 Z2000 71) 101),Z2841,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4005 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u29 Z1032 29),(R u121 (R u106 Z2100 106) 121),Z2891⟩,⟨⟨(R u71 Z369 71),Z4130,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1206,(R u106 Z2368 106),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z626,Z1559,Z2594,Z3386⟩,⟨Z803,(R Z1842 u164 164),Z2764,Z3896⟩⟩,⟨⟨⟨Z160,(R Z4043 u48 48),Z160,Z160⟩,Z1118,(R Z2193 u171 171),(R u121 Z2935 121)⟩,⟨⟨(R u26 (R u10 Z452 10) 26),Z4157,(R u26 (R u10 Z452 10) 26),(R u26 (R u10 Z452 10) 26)⟩,Z1228,Z2418,(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z703 u74 74),Z1598,Z2647,Z3501⟩,⟨(R u26 (R u18 Z873 18) 26),(R u101 Z1901 101),Z2791,Z3938⟩⟩,⟨⟨⟨Z293,Z4078,Z293,Z293⟩,(R u7 Z1148 7),(R u60 Z2243 60),(R u57 Z3010 57)⟩,⟨Z525,Z1386,Z2482,Z3262⟩,⟨(R u71 Z740 71),Z1642,(R u60 Z2665 60),Z3665⟩,⟨(R Z943 u3 3),(R u101 Z1938 101),Z2813,Z3959⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4109 u100 100),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1186,(R u101 Z2317 101),(R u57 (R u29 Z3112 29) 57)⟩,⟨(R u10 Z559 10),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u157 157),(R u121 Z2532 121),Z3319⟩,⟨(R Z780 u48 48),(R (R (R Z1734 u2 2) u33 33) u42 42),(R u37 Z2716 37),Z3754⟩,⟨(R u18 Z973 18),(R Z2033 u48 48),Z2855,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4010 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1056,(R u106 Z2148 106),Z2906⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z4142,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,Z1213,(R u106 Z2373 106),Z3193⟩,⟨(R (R Z646 u69 69) u93 93),(R u29 Z1564 29),(R Z2616 u179 179),Z3424⟩,⟨(R u18 (R u1 Z814 1) 18),(R u37 Z1875 37),Z2769,Z3906⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4048,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R Z1125 u82 82),Z2203,(R u121 Z2939 121)⟩,⟨⟨Z497,Z4163,Z497,Z497⟩,(R u121 Z1277 121),Z2430,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z710 7),Z1606,Z2651,Z3525⟩,⟨(R u26 (R u18 Z882 18) 26),(R u37 Z1907 37),Z2795,Z3943⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4088,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1163 71),(R u106 Z2262 106),(R u57 Z3014 57)⟩,⟨Z535,Z1391,Z2486,Z3294⟩,⟨(R u71 Z748 71),Z1653,Z2677,Z3689⟩,⟨Z948,Z1958,Z2829,Z3965⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4116,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1193,Z2329,(R u57 (R u29 Z3123 29) 57)⟩,⟨Z581,Z1541,(R u18 Z2551 18),Z3324⟩,⟨Z788,(R u106 Z1758 106),(R u101 Z2736 101),Z3773⟩,⟨Z1003,Z2053,Z2859,Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4015,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,(R (R Z1075 u69 69) u93 93),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z2910⟩,⟨⟨(R u65 Z424 65),(R Z4147 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1220,Z2394,Z3204⟩,⟨(R u10 Z653 10),(R u29 Z1569 29),Z2630,Z3445⟩,⟨(R u65 Z849 65),(R u101 Z1889 101),Z2776,Z3919⟩⟩,⟨⟨⟨Z184,Z4068,Z184,Z184⟩,(R u7 Z1132 7),Z2219,(R u121 Z2943 121)⟩,⟨Z509,(R (R (R Z1363 u25 25) u28 28) u155 155),Z2465,Z3251⟩,⟨(R u7 Z719 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 Z2655 60),Z3613⟩,⟨Z921,(R u37 Z1913 37),Z2799,Z3949⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4096,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1171 71),(R u37 Z2281 37),(R u121 Z3038 121)⟩,⟨Z544,Z1426,(R u57 Z2499 57),Z3304⟩,⟨Z758,Z1657,(R (R Z2697 u100 100) u124 124),Z3701⟩,⟨Z956,(R u37 (R u7 Z1974 7) 37),Z2834,Z3972⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4120,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1197,(R u106 Z2356 106),(R u121 Z3137 121)⟩,⟨(R Z595 u74 74),(R (R Z1548 u90 90) u93 93),Z2570,Z3351⟩,⟨Z795,(R (R Z1787 u3 3) u33 33),(R u101 Z2745 101),Z3820⟩,⟨Z1016,(R Z2060 u100 100),(R Z2882 u184 184),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4000,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1021,(R (R Z2086 u33 33) u42 42),Z2887⟩,⟨⟨(R u71 Z366 71),Z4125,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1202,Z2365,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u29 Z605 29),(R u29 Z1556 29),(R (R Z2591 u82 82) u122 122),Z3382⟩,⟨Z800,(R Z1839 u164 164),Z2757,Z3854⟩⟩,⟨⟨⟨Z141,Z4039,Z141,Z141⟩,(R u18 Z1089 18),Z2183,(R u57 Z2924 57)⟩,⟨⟨(R u10 Z441 10),Z4153,(R u10 Z441 10),(R u10 Z441 10)⟩,Z1225,Z2411,(R Z3210 u122 122)⟩,⟨(R Z700 u74 74),Z1588,Z2644,Z3489⟩,⟨(R u18 Z865 18),(R u101 Z1896 101),Z2786,Z3930⟩⟩,⟨⟨⟨Z287,Z4074,Z287,Z287⟩,(R u7 Z1143 7),(R u60 Z2231 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z520,Z1373,Z2472,Z3259⟩,⟨(R u71 Z733 71),Z1637,(R u60 Z2661 60),Z3645⟩,⟨Z935,(R u101 Z1935 101),Z2807,Z3955⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4106 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,(R u101 Z2310 101),(R u57 Z3106 57)⟩,⟨(R u10 Z550 10),(R (R Z1444 u90 90) u124 124),(R u121 Z2523 121),(R Z3315 u124 124)⟩,⟨Z770,(R u101 (R u65 Z1704 65) 101),(R u37 Z2706 37),Z3749⟩,⟨Z969,Z2011,Z2843,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1046 u5 5),(R u121 Z2102 121),Z2895⟩,⟨⟨(R u71 Z370 71),Z4131,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1209,Z2369,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z629,Z1560,Z2607,Z3388⟩,⟨Z804,(R Z1843 u164 164),Z2766,Z3898⟩⟩,⟨⟨⟨Z161,Z4044,Z161,Z161⟩,Z1122,(R Z2194 u171 171),(R u121 Z2936 121)⟩,⟨⟨(R (R u10 (R Z462 u2 2) 10) u42 42),Z4158,(R (R u10 (R Z462 u2 2) 10) u42 42),(R (R u10 (R Z462 u2 2) 10) u42 42)⟩,Z1232,Z2420,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z704 u74 74),(R Z1600 u93 93),Z2648,Z3505⟩,⟨(R u26 (R u18 Z875 18) 26),(R u101 (R Z1904 u69 69) 101),Z2792,Z3939⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4080 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1149 7),(R u106 Z2250 106),(R u57 Z3011 57)⟩,⟨Z526,Z1388,Z2483,Z3263⟩,⟨(R u71 Z742 71),Z1643,Z2666,Z3666⟩,⟨Z944,(R u101 Z1939 101),Z2815,Z3960⟩⟩,⟨⟨⟨Z334,(R Z4110 u100 100),Z334,Z334⟩,Z1187,(R u101 Z2320 101),(R u57 Z3116 57)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u157 157),Z2537,Z3321⟩,⟨(R Z782 u48 48),(R (R (R Z1737 u2 2) u33 33) u42 42),(R Z2722 u181 181),Z3756⟩,⟨(R u18 Z982 18),(R Z2035 u48 48),Z2856,Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1062,(R u106 Z2154 106),Z2907⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z4143,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,Z1215,(R u106 Z2374 106),Z3198⟩,⟨(R (R Z650 u69 69) u93 93),(R u29 Z1565 29),(R Z2618 u179 179),Z3425⟩,⟨(R u18 (R u1 Z817 1) 18),(R u37 Z1876 37),Z2770,Z3910⟩⟩,⟨⟨⟨Z178,Z4049,Z178,Z178⟩,(R Z1127 u82 82),Z2205,(R u121 Z2940 121)⟩,⟨⟨Z499,Z4164,Z499,Z499⟩,(R (R Z1282 u90 90) u93 93),Z2432,Z3240⟩,⟨(R u7 Z713 7),Z1614,(R u60 Z2652 60),Z3545⟩,⟨(R u18 (R Z887 u2 2) 18),(R u37 Z1908 37),Z2796,Z3945⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4090 u48 48),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1165 71),(R (R Z2274 u100 100) u124 124),(R u57 Z3015 57)⟩,⟨Z538,Z1392,Z2487,Z3298⟩,⟨(R u71 Z749 71),Z1654,Z2680,Z3691⟩,⟨Z950,(R u37 (R u7 Z1962 7) 37),Z2830,Z3967⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4117,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1194,Z2339,(R u57 (R u29 Z3124 29) 57)⟩,⟨Z590,Z1542,(R u18 Z2554 18),Z3325⟩,⟨Z790,(R Z1761 u100 100),(R u101 Z2738 101),Z3774⟩,⟨Z1004,Z2057,Z2863,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4016,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1076,(R (R u106 (R Z2168 u74 74) 106) u122 122),Z2911⟩,⟨⟨(R u65 Z427 65),(R Z4148 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1221,Z2401,(R Z3205 u122 122)⟩,⟨Z656,Z1571,Z2639,Z3449⟩,⟨(R u65 Z851 65),(R u101 Z1890 101),Z2780,Z3920⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4069,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1135 7),Z2220,(R u121 Z2944 121)⟩,⟨Z512,(R (R (R Z1364 u25 25) u28 28) u155 155),Z2466,Z3252⟩,⟨(R u7 Z720 7),Z1633,(R u60 Z2656 60),Z3632⟩,⟨Z922,(R u37 Z1914 37),Z2802,Z3950⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4100,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),(R u37 Z2285 37),(R u121 Z3039 121)⟩,⟨Z545,Z1428,(R u57 Z2503 57),Z3305⟩,⟨Z759,Z1658,(R (R Z2698 u100 100) u124 124),Z3706⟩,⟨Z958,(R u101 (R u71 Z1988 71) 101),Z2836,(R Z3973 u48 48)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4121,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1198,Z2358,(R u121 Z3142 121)⟩,⟨(R Z596 u74 74),(R (R Z1551 u90 90) u93 93),Z2573,Z3352⟩,⟨Z796,(R (R Z1791 u3 3) u33 33),(R u101 Z2746 101),Z3821⟩,⟨(R Z1017 u82 82),Z2064,(R (R Z2883 u64 64) u184 184),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1022 u82 82),(R u121 (R u106 Z2093 106) 121),Z2888⟩,⟨⟨(R u71 Z367 71),Z4128,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1203,(R u106 Z2366 106),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u29 Z609 29),(R u29 Z1557 29),(R (R Z2592 u82 82) u122 122),Z3384⟩,⟨Z801,(R Z1840 u164 164),Z2758,Z3866⟩⟩,⟨⟨⟨Z158,Z4040,Z158,Z158⟩,(R (R Z1100 u30 30) u150 150),Z2188,(R u57 Z2926 57)⟩,⟨⟨(R u26 (R u10 Z443 10) 26),Z4154,(R u26 (R u10 Z443 10) 26),(R u26 (R u10 Z443 10) 26)⟩,Z1226,Z2414,Z3211⟩,⟨(R Z701 u74 74),Z1589,Z2645,Z3491⟩,⟨(R u26 (R u18 Z866 18) 26),(R u101 Z1898 101),Z2788,Z3932⟩⟩,⟨⟨⟨Z288,Z4075,Z288,Z288⟩,(R u7 Z1145 7),Z2232,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z522,Z1381,Z2474,Z3260⟩,⟨(R u71 Z736 71),Z1638,(R u60 Z2662 60),Z3651⟩,⟨(R Z938 u3 3),(R u101 Z1936 101),Z2808,Z3956⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4107 u48 48) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1183,(R u101 Z2313 101),(R u57 Z3110 57)⟩,⟨Z551,(R (R Z1446 u90 90) u124 124),(R u121 Z2525 121),(R Z3316 u124 124)⟩,⟨Z772,Z1712,(R u37 Z2710 37),Z3752⟩,⟨Z970,Z2023,Z2847,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1050,(R u121 Z2106 121),Z2897⟩,⟨⟨Z386,(R Z4140 u48 48),Z386,Z386⟩,Z1210,Z2371,Z3187⟩,⟨Z632,Z1562,Z2613,Z3390⟩,⟨Z805,(R Z1844 u164 164),Z2767,Z3900⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4045,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R Z1123 u82 82),(R Z2195 u171 171),(R u121 Z2937 121)⟩,⟨⟨Z493,Z4160,Z493,Z493⟩,Z1233,Z2424,(R (R Z3234 u64 64) u191 191)⟩,⟨Z705,(R Z1603 u93 93),(R u60 Z2649 60),Z3506⟩,⟨(R u18 Z877 18),Z1905,Z2793,Z3940⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4083,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1158 71),(R u106 Z2253 106),(R u57 Z3012 57)⟩,⟨Z529,Z1389,Z2484,Z3292⟩,⟨(R u71 Z745 71),Z1644,(R u60 Z2667 60),Z3668⟩,⟨Z945,(R u101 Z1941 101),Z2817,Z3961⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4112 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1189,(R u101 Z2322 101),(R u57 Z3117 57)⟩,⟨Z577,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u157 157),Z2541,Z3322⟩,⟨Z785,(R u106 Z1755 106),(R u101 Z2729 101),Z3757⟩,⟨(R (R Z995 u28 28) u148 148),Z2051,Z2857,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4012,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1070 u69 69) u93 93),(R (R u106 Z2164 106) u122 122),Z2908⟩,⟨⟨(R u10 (R u1 Z396 1) 10),Z4145,(R u10 (R u1 Z396 1) 10),(R u10 (R u1 Z396 1) 10)⟩,Z1217,Z2375,Z3199⟩,⟨(R (R Z651 u69 69) u93 93),(R u29 Z1566 29),(R Z2619 u179 179),Z3427⟩,⟨(R u18 (R u1 Z821 1) 18),(R u37 Z1885 37),Z2771,Z3914⟩⟩,⟨⟨⟨Z179,Z4066,Z179,Z179⟩,(R Z1128 u82 82),Z2217,(R u121 Z2941 121)⟩,⟨⟨Z500,Z4167,Z500,Z500⟩,Z1341,Z2434,Z3246⟩,⟨(R u7 Z714 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2653,Z3547⟩,⟨Z917,(R u37 Z1910 37),Z2797,Z3947⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4092,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1167 71),Z2276,(R u121 Z3036 121)⟩,⟨Z540,Z1393,Z2488,Z3299⟩,⟨(R u71 Z751 71),Z1655,Z2686,Z3696⟩,⟨Z952,(R u37 (R u7 Z1971 7) 37),Z2832,(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4118 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1195,Z2349,(R u121 Z3132 121)⟩,⟨(R Z593 u74 74),Z1546,(R u18 Z2560 18),Z3327⟩,⟨Z791,Z1765,(R u101 Z2740 101),Z3813⟩,⟨Z1005,(R Z2058 u100 100),(R (R Z2880 u64 64) u184 184),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4035,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u18 Z1077 18),(R (R u106 (R Z2169 u74 74) 106) u122 122),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z430 65),(R Z4149 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1222,(R Z2404 u48 48),(R Z3206 u122 122)⟩,⟨(R u10 Z659 10),Z1584,Z2641,Z3469⟩,⟨(R u65 Z853 65),(R u101 Z1891 101),Z2781,Z3924⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4071,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u7 Z1137 7),Z2221,(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z514 u3 3),(R (R (R Z1365 u25 25) u28 28) u155 155),Z2467,Z3253⟩,⟨(R u7 Z722 7),Z1634,Z2657,Z3635⟩,⟨Z924,(R u101 Z1932 101),Z2803,Z3952⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4102,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),(R u37 Z2291 37),(R u121 Z3040 121)⟩,⟨Z546,Z1437,(R Z2511 u33 33),Z3306⟩,⟨Z761,(R u101 (R u65 Z1692 65) 101),(R (R Z2699 u100 100) u124 124),Z3742⟩,⟨Z961,(R u101 (R u71 Z1997 71) 101),Z2837,Z3974⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4122,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1199,Z2359,(R u121 Z3143 121)⟩,⟨Z597,Z1553,Z2579,Z3353⟩,⟨Z797,(R Z1813 u100 100),Z2748,Z3823⟩,⟨(R Z1018 u82 82),(R u57 Z2076 57),(R (R Z2884 u64 64) u184 184),Z3995⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469965 ok2469965)
