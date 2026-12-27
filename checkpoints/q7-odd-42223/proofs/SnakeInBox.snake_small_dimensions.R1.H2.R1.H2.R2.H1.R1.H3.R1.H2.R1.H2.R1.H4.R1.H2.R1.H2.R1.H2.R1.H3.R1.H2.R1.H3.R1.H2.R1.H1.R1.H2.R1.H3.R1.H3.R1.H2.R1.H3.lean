import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2480834 : Store4 := (node (node (node (node (node (lf 286739) (lf 468400752277356552) (lf 6107619411) (lf 16846250171)) (node (lf 5436219409) (lf 12282405043) (lf 14698569883) (lf 3178821)) (node (lf 18143619768329) (lf 1564735) (lf 4353927054535982596166) (lf 17046929534)) (node (lf 88521223381137) (lf 15503909063) (lf 17248886961) (lf 15436734566))) (node (node (lf 4630683653) (lf 128654538793122) (lf 9003002018649834406084) (lf 140204578824415)) (node (lf 3025491222364862709779) (lf 9002839869819446395028) (lf 8523604059) (lf 3244399)) (node (lf 7969822190145161576584) (lf 96111964126363120197550110) (lf 15638257893) (lf 13087703092)) (node (lf 29139809902627) (lf 1044953874766020744) (lf 549504032302579762) (lf 29139809902627))) (node (node (lf 1188963496839159812) (lf 7449468967) (lf 8191327264458147414166) (lf 3326211)) (node (lf 117108257235091) (lf 9076653869361651925158) (lf 6913040483) (lf 1695879)) (node (lf 14832345229) (lf 140200551833759) (lf 16040943843) (lf 126456051843126)) (node (lf 125906229469349) (lf 5436448837) (lf 9224480056518695862450) (lf 125906229469349))) (node (node (lf 1216014783430770704) (lf 12953460911) (lf 119311441764505) (lf 3326229)) (node (lf 30238650343447) (lf 864792845495894168) (lf 468429893160960036) (lf 117657945423896)) (node (lf 14966579355) (lf 1613893) (lf 13503516619794991923246) (lf 125357211287616)) (node (lf 127004935774371) (lf 663631) (lf 17114783959) (lf 127004935774371)))) (node (node (node (lf 1335429) (lf 101716168335497) (lf 14295916691) (lf 999532)) (node (lf 14026940553) (lf 12550856883) (lf 6241869909) (lf 3342663)) (node (lf 396334361072549896) (lf 69823350956091) (lf 9076870068535266394310) (lf 105564391079976)) (node (lf 864779649745617040) (lf 15637995717) (lf 1153052362329948336) (lf 125358553464916))) (node (node (lf 11074117765) (lf 7315218469) (lf 9003002017000365523092) (lf 9445881521099197104318)) (node (lf 1220629) (lf 279253416822489110) (lf 140202699612375) (lf 3252619)) (node (lf 87421711769747) (lf 140200686117051) (lf 15638257833) (lf 117659824472116)) (node (lf 2751766533) (lf 876623) (lf 2007251) (lf 2751766533))) (node (node (lf 10268778629) (lf 16040452267) (lf 1777753) (lf 3227913)) (node (lf 86321931657349) (lf 9076653868811560468630) (lf 15504023779) (lf 15436144742)) (node (lf 4228128799) (lf 35738356162593) (lf 7315742821) (lf 12482895930)) (node (lf 1026913085091496068) (lf 7315497029) (lf 2023543) (lf 1026913085091496068))) (node (node (lf 1695889) (lf 12953460881) (lf 1794139) (lf 3326231)) (node (lf 87421443301523) (lf 549473243359494170) (lf 130307497435301) (lf 11275567144)) (node (lf 8191210140627843104918) (lf 1459221259950268420) (lf 17114718439) (lf 1695939)) (node (lf 100617059360931) (lf 1712335) (lf 16577650871) (lf 100617059360931)))) (node (node (node (lf 1335443) (lf 8560081976655523119240) (lf 1744981) (lf 2089087)) (node (lf 7674638256168252833928) (lf 12550824083) (lf 761941) (lf 3260747)) (node (lf 88520954929289) (lf 69823350956079) (lf 9076870068535266164902) (lf 116559507521576)) (node (lf 11208532131) (lf 14564335813) (lf 974931) (lf 126458199326806))) (node (node (lf 7231862348606289805445) (lf 59376849469452) (lf 47834326425623) (lf 17249059008)) (node (lf 29138736029701) (lf 531458844581478422) (lf 1144036915530023070) (lf 1278087)) (node (lf 120407060603027) (lf 140200686117039) (lf 1908905) (lf 102266795671606)) (node (lf 3557072901) (lf 1794253) (lf 2023635) (lf 3557072901))) (node (node (lf 11342585993) (lf 4362477615) (lf 729175) (lf 3211535)) (node (lf 117108257235077) (lf 106115288719529) (lf 15504007331) (lf 98966247473176)) (node (lf 4228112407) (lf 4362469408) (lf 893029) (lf 125356808634426)) (node (lf 30239724216359) (lf 14832771277) (lf 974903) (lf 30239724216359))) (node (node (lf 1695919) (lf 3959857203) (lf 6241869851) (lf 3178785)) (node (lf 118208171548823) (lf 12953542837) (lf 9003056068993060733092) (lf 12886179904)) (node (lf 4362346527) (lf 15369674949) (lf 9372022478413690945710) (lf 15436636262)) (node (lf 8486285992611741450374) (lf 1712209) (lf 1007707) (lf 8486285992611741450374)))) (node (node (node (lf 872488965) (lf 1400875) (lf 119311307530437) (lf 572024230804963390)) (node (lf 3422724115) (lf 29140413874196) (lf 121510330736797) (lf 3342673)) (node (lf 6789122479188201341064) (lf 69823216705591) (lf 57731273498665) (lf 139649252048936)) (node (lf 15235080355) (lf 1044953874766020804) (lf 1007667) (lf 139653412798566))) (node (node (lf 1630343) (lf 4228259887) (lf 4353854988144777674774) (lf 3227907)) (node (lf 10182981044251920580612) (lf 100617327796375) (lf 51683221241888) (lf 12483354682)) (node (lf 10537361549) (lf 140200551866551) (lf 7315742763) (lf 13893025846)) (node (lf 99517145063587) (lf 1794243) (lf 2056371) (lf 99517145063587))) (node (node (lf 253969) (lf 4362477585) (lf 5973385241) (lf 3326223)) (node (lf 117110136348821) (lf 106115288703129) (lf 59930162520101) (lf 13087473688)) (node (lf 12819112095) (lf 1614019) (lf 130307833233612) (lf 12885549120)) (node (lf 56628540203047) (lf 13758931085) (lf 7986798679) (lf 56628540203047))) (node (node (lf 3288473609) (lf 3691405347) (lf 16846135515) (lf 3244351)) (node (lf 118209782210711) (lf 12886425780) (lf 61029942616135) (lf 14228357204)) (node (lf 4362346513) (lf 125908377182341) (lf 17248936145) (lf 14362001487)) (node (lf 216195324652584968) (lf 1712273) (lf 8523833403) (lf 216195324652584968))))) (node (node (node (node (lf 141839281831940) (lf 97318121824421) (lf 5839151123) (lf 16846119099)) (node (lf 11879456909) (lf 12550840499) (lf 16846119067) (lf 3227973)) (node (lf 18143619751945) (lf 35738356244535) (lf 4353927054535982596134) (lf 98967321215016)) (node (lf 106113677893785) (lf 8486466157489704943750) (lf 1153052362330144976) (lf 17046683727))) (node (node (lf 4630814725) (lf 128655344124075) (lf 8117540287063797563540) (lf 9445881521099734106334)) (node (lf 10134659219) (lf 1499191) (lf 8523604055) (lf 3285391)) (node (lf 7969822190145161560200) (lf 96114251527134608856825886) (lf 128108608659625) (lf 12080242740)) (node (lf 3557072931) (lf 1044953874766004360) (lf 2023669) (lf 3557072931))) (node (node (lf 1188972292932182020) (lf 7449600047) (lf 9076798002144061571222) (lf 3350935)) (node (lf 99516339626131) (lf 9076653869361651925142) (lf 7181475939) (lf 14228185172)) (node (lf 8117288054694580748428) (lf 7084410014100092207262) (lf 16846282987) (lf 139650191573046)) (node (lf 125905424130181) (lf 6241787981) (lf 16443547861) (lf 125905424130181))) (node (node (lf 1187975) (lf 106114751733905) (lf 14564384921) (lf 3211543)) (node (lf 47832447000599) (lf 864792845361676440) (lf 486444291670442020) (lf 125354526933016)) (node (lf 12819095703) (lf 55531042086981) (lf 13503584176538449985582) (lf 126456722931776)) (node (lf 100617059377319) (lf 647239) (lf 17114783927) (lf 100617059377319)))) (node (node (node (lf 1597573) (lf 101716705222821) (lf 14698602707) (lf 999516)) (node (lf 11879587985) (lf 12282388643) (lf 761947) (lf 3162443)) (node (lf 396334361072533512) (lf 35738356211759) (lf 9076870068535266394278) (lf 13087604776)) (node (lf 2617548835) (lf 13356277897) (lf 1153052362061512880) (lf 126458065109076))) (node (node (lf 11074183301) (lf 7315267621) (lf 9003002018649834291348) (lf 9445881518900173848766)) (node (lf 29138736029715) (lf 531458844581576742) (lf 140202699612319) (lf 3187075)) (node (lf 102815008792731) (lf 106115691372719) (lf 1908965) (lf 125356405981236)) (node (lf 6778331173) (lf 1486246157188972620) (lf 2007219) (lf 6778331173))) (node (node (lf 11342520453) (lf 12819226791) (lf 5973401685) (lf 3178765)) (node (lf 99516339658901) (lf 106115288719541) (lf 15772459235) (lf 17046757502)) (node (lf 6375612447) (lf 4362584112) (lf 7315742821) (lf 13893058618)) (node (lf 1368103) (lf 7315628109) (lf 1040503) (lf 1368103))) (node (node (lf 1302663) (lf 864788446912512144) (lf 6376104027) (lf 3195163)) (node (lf 100615582834835) (lf 549471593488007194) (lf 9003074085041039229124) (lf 12080873524)) (node (lf 1318945) (lf 14295867589) (lf 17114718383) (lf 14228676692)) (node (lf 127005875298467) (lf 1695943) (lf 2056315) (lf 127005875298467)))) (node (node (node (lf 1597587) (lf 8560118005452542083208) (lf 414379549934633028) (lf 69827243663423)) (node (lf 1204243) (lf 1482805) (lf 761933) (lf 3293515)) (node (lf 119307817394327) (lf 69823350956063) (lf 9076870067985174806694) (lf 117659019165736)) (node (lf 11476967587) (lf 15638143173) (lf 974899) (lf 139652339056726))) (node (node (lf 1122439) (lf 1433647) (lf 4353854988144777773126) (lf 3162371)) (node (lf 46730922074117) (lf 105015777091735) (lf 6376103969) (lf 11275395112)) (node (lf 102815008776339) (lf 140200686117023) (lf 1925227) (lf 105565330604086)) (node (lf 6778429477) (lf 1925325) (lf 2023603) (lf 6778429477))) (node (node (lf 11342651529) (lf 35737416622121) (lf 5973401625) (lf 3244303)) (node (lf 117110136316053) (lf 106115288719513) (lf 15772442787) (lf 100065759117336)) (node (lf 6375858207) (lf 12953575601) (lf 893005) (lf 126456320278586)) (node (lf 56628003282983) (lf 15906513101) (lf 8523800679) (lf 56628003282983))) (node (node (lf 927837191354318982) (lf 3557187619) (lf 6376087579) (lf 3227943)) (node (lf 118209782161559) (lf 12953542813) (lf 9003074083391570215076) (lf 1597596)) (node (lf 35736342700049) (lf 14295801989) (lf 17248936173) (lf 17047249022)) (node (lf 8486322024707295297670) (lf 1513254010252525584) (lf 1007675) (lf 8486322024707295297670)))) (node (node (node (lf 1409359877) (lf 3959775267) (lf 121510330785989) (lf 572024230268092478)) (node (lf 5570207763) (lf 3557064724) (lf 121510666272924) (lf 3318163)) (node (lf 7969714099905612644488) (lf 69823216705567) (lf 7047274537) (lf 100067638165556)) (node (lf 8338730055520019054755) (lf 972891882010476680) (lf 811091) (lf 8338730055520019054755))) (node (node (lf 1122313) (lf 7449485359) (lf 122610110881991) (lf 3252619)) (node (lf 10182981059645083369476) (lf 105015642742935) (lf 51682952740896) (lf 12886007872)) (node (lf 10805813397) (lf 140200551866543) (lf 7449960547) (lf 116560447045686)) (node (lf 125905424130211) (lf 1925315) (lf 1859795) (lf 125905424130211))) (node (node (lf 647185) (lf 35737416572945) (lf 5973385241) (lf 3178773)) (node (lf 117110136283269) (lf 101716973658265) (lf 59930162274341) (lf 10201194520)) (node (lf 14966595743) (lf 1630403) (lf 1957999) (lf 13893107776)) (node (lf 10847144907794660253730) (lf 15906611405) (lf 7986798647) (lf 10847144907794660253730))) (node (node (lf 5435957257) (lf 3691405331) (lf 14967070931) (lf 3277119)) (node (lf 6715326495144419672198) (lf 12886425756) (lf 57731273252903) (lf 14362574934)) (node (lf 10625612834976808763408) (lf 8412670172895966150788) (lf 17248919785) (lf 15301640271)) (node (lf 468400752277372964) (lf 1728595) (lf 17114816747) (lf 468400752277372964))))) (node (node (node (node (lf 1106053) (lf 92919941079177) (lf 14430150867) (lf 8255283293)) (node (lf 10805715081) (lf 12148170915) (lf 9224371956933029675162) (lf 3211591)) (node (lf 396334361072549908) (lf 35738356244527) (lf 4353900032388126785574) (lf 100066832859176)) (node (lf 106113677861009) (lf 14027382981) (lf 1153052362330144944) (lf 17047347326))) (node (node (lf 10000343173) (lf 3288686629) (lf 9003002018649834406036) (lf 9445881521099734106302)) (node (lf 10403111059) (lf 34638307680295) (lf 6376054815) (lf 3309935)) (node (lf 1270064574955216914) (lf 96114251522628260181950494) (lf 1908967) (lf 13893009460)) (node (lf 55528894275619) (lf 647245) (lf 2056437) (lf 55528894275619))) (node (node (lf 9731907717) (lf 11879702695) (lf 9076770979996205891734) (lf 3178761)) (node (lf 117108525670547) (lf 9076626847213796245654) (lf 7181492323) (lf 14362402902)) (node (lf 1302559) (lf 9371810785588751483038) (lf 9224444023324234498218) (lf 105565599039546)) (node (lf 125906229436549) (lf 7315529805) (lf 16443547829) (lf 125906229436549))) (node (node (lf 1302673) (lf 12953460905) (lf 14564368537) (lf 3227927)) (node (lf 47832447049751) (lf 1531963) (lf 486445941139210276) (lf 126454038577176)) (node (lf 14966579351) (lf 55531042021381) (lf 16040943847) (lf 139650862661696)) (node (lf 127005338443943) (lf 778319) (lf 16577781975) (lf 127005338443943)))) (node (node (node (lf 1204359) (lf 6789194545579406164104) (lf 14430134419) (lf 8188166236)) (node (lf 14027071633) (lf 12282388627) (lf 6241869909) (lf 3195211)) (node (lf 101715094462613) (lf 35738356211743) (lf 8781695141208057757862) (lf 11274936360)) (node (lf 2885984291) (lf 15638143175) (lf 1153051262549885104) (lf 139652204838996))) (node (node (lf 13221666949) (lf 26391097933836) (lf 1761367) (lf 9408965512754617893054)) (node (lf 46730922074131) (lf 531458844581576726) (lf 140202699579551) (lf 3219847)) (node (lf 120407194837147) (lf 106115691372703) (lf 15638241449) (lf 126455917625396)) (node (lf 29139809902597) (lf 1695949) (lf 2056439) (lf 29139809902597))) (node (node (lf 92919001391241) (lf 16040452263) (lf 5973401685) (lf 3195149)) (node (lf 117108525703317) (lf 101717107974313) (lf 15369789603) (lf 10470227992)) (node (lf 2080595991) (lf 4362584096) (lf 893035) (lf 116560715481146)) (node (lf 30239321546787) (lf 7315496973) (lf 974951) (lf 30239321546787))) (node (node (lf 1433735) (lf 1466419) (lf 6241869907) (lf 3244315)) (node (lf 118207768879251) (lf 16845889723) (lf 9003074085041039229092) (lf 12215091254)) (node (lf 35736342749209) (lf 15369609413) (lf 140203773485287) (lf 14362894422)) (node (lf 127005875364007) (lf 1827023) (lf 1040507) (lf 127005875364007)))) (node (node (node (lf 1597603) (lf 8560118009301034123400) (lf 414379549934632980) (lf 572024230805094494)) (node (lf 1543675923) (lf 3557179428) (lf 6241820749) (lf 3342667)) (node (lf 119307280507017) (lf 34638576148527) (lf 1908841) (lf 125355600674856)) (node (lf 12013838499) (lf 14564237449) (lf 1007715) (lf 126459138850916))) (node (node (lf 1237127) (lf 3288719403) (lf 4353854988144777773078) (lf 3187075)) (node (lf 46732801155093) (lf 101717107859607) (lf 6241853473) (lf 12080701492)) (node (lf 981886983952621714) (lf 105015911309487) (lf 7449976939) (lf 13087719478)) (node (lf 6778298373) (lf 1794255) (lf 2056419) (lf 6778298373))) (node (node (lf 6198790635083801870468) (lf 4362477609) (lf 5973401625) (lf 3260687)) (node (lf 99516339626117) (lf 101717107875993) (lf 8634112179769926238370) (lf 102264782405656)) (node (lf 10805829787) (lf 17248559281) (lf 15906726117) (lf 139650460008506)) (node (lf 56628540153895) (lf 14832738501) (lf 8523800663) (lf 56628540153895))) (node (node (lf 1187857) (lf 3557187603) (lf 14967087323) (lf 3326247)) (node (lf 100615985488019) (lf 12550840477) (lf 9003074085041038983332) (lf 1278031)) (node (lf 2214797329) (lf 15369543813) (lf 17248936169) (lf 14227767375)) (node (lf 1384489) (lf 1712333) (lf 8523833451) (lf 1384489)))) (node (node (node (lf 2483101701) (lf 102816082649251) (lf 117112149942421) (lf 572022031244836926)) (node (lf 1812127763) (lf 12416622757) (lf 1826911) (lf 3309923)) (node (lf 7969822190145161576596) (lf 69823216672815) (lf 7047258153) (lf 102266661453876)) (node (lf 1351717) (lf 1044949476048404616) (lf 811059) (lf 1351717))) (node (node (lf 22541666164741) (lf 4228243499) (lf 122609976533143) (lf 3260675)) (node (lf 86321931657363) (lf 135801968320663) (lf 50583441113120) (lf 1597575)) (node (lf 14832378013) (lf 140200551866527) (lf 7449960491) (lf 117659958689846)) (node (lf 125906229436579) (lf 1925339) (lf 1859763) (lf 125906229436579))) (node (node (lf 647199) (lf 106114751783081) (lf 729113) (lf 3227925)) (node (lf 1237015) (lf 106115288604825) (lf 486445941139456068) (lf 13892780056)) (node (lf 10671579287) (lf 1728707) (lf 69826438324327) (lf 116561118134336)) (node (lf 96218610196643) (lf 15906480269) (lf 7986667575) (lf 96218610196643))) (node (node (lf 3288604689) (lf 3959840803) (lf 16846151899) (lf 3326271)) (node (lf 7895918115861830975622) (lf 12483723420) (lf 61029808365639) (lf 15302099044)) (node (lf 88521357631641) (lf 1630279) (lf 17248919761) (lf 15302516836)) (node (lf 468396903785332744) (lf 5839167571) (lf 17114816731) (lf 468396903785332744))))) (node (node (node (node (lf 1204357) (lf 128104447402149) (lf 14698586323) (lf 8188166236)) (node (lf 11879456905) (lf 12148170899) (lf 1810525) (lf 3227975)) (node (lf 396330512580509704) (lf 35738356244511) (lf 4353927053985891008550) (lf 102265856147496)) (node (lf 864779649745649808) (lf 14564253893) (lf 1071986469257216176) (lf 117661971955796))) (node (node (lf 11074084997) (lf 7315267627) (lf 9002984002601856041108) (lf 9445881521099733975230)) (node (lf 7748434236364146507923) (lf 34638307680279) (lf 8523603999) (lf 3342703)) (node (lf 1270064576834289691) (lf 106115691405495) (lf 15638257833) (lf 116560312827956)) (node (lf 3557105701) (lf 745551) (lf 2007267) (lf 3557105701))) (node (node (lf 92919001325701) (lf 12819243183) (lf 9076798002144061472918) (lf 3211529)) (node (lf 117110136283283) (lf 9076653869361651826838) (lf 13060772241828668530722) (lf 15301927012)) (node (lf 2214846491) (lf 1581121) (lf 1941613) (lf 13087752250)) (node (lf 810740302977712260) (lf 6241755205) (lf 16443416757) (lf 810740302977712260))) (node (node (lf 1433745) (lf 11879653521) (lf 119311374647448) (lf 3277079)) (node (lf 10256632915856673923090) (lf 549473243359494186) (lf 125909316706469) (lf 139648178307096)) (node (lf 14966841503) (lf 1459212463857246212) (lf 17114718443) (lf 1597519)) (node (lf 127005875314855) (lf 909391) (lf 16577781943) (lf 127005875314855)))) (node (node (node (lf 1335431) (lf 8560118009301034123428) (lf 14698569875) (lf 884828)) (node (lf 14027202705) (lf 12550824099) (lf 6241820749) (lf 3244363)) (node (lf 119307280507029) (lf 69823350956087) (lf 9076843046387410583718) (lf 13892911144)) (node (lf 2886000675) (lf 14564253833) (lf 1007735) (lf 125358687682646))) (node (node (lf 13221798021) (lf 59376849469476) (lf 52232641470535) (lf 17249067201)) (node (lf 46732801122323) (lf 531454995955236886) (lf 1004422578034032798) (lf 10201653272)) (node (lf 102814874558611) (lf 140200686117047) (lf 15638241449) (lf 139650057355316)) (node (lf 55528894308389) (lf 1679555) (lf 2023651) (lf 55528894308389))) (node (node (lf 10268844169) (lf 1450033) (lf 48934106603545) (lf 3162383)) (node (lf 99516071190661) (lf 101717107974297) (lf 15772475619) (lf 92369177608216)) (node (lf 6375596059) (lf 35738289045536) (lf 7315693645) (lf 117660227125306)) (node (lf 56627600613411) (lf 14027432133) (lf 974935) (lf 56627600613411))) (node (node (lf 1433759) (lf 3691421747) (lf 8255152219) (lf 3326235)) (node (lf 100615985504407) (lf 9224227823600260169882) (lf 8707908163813707907236) (lf 12483526714)) (node (lf 2214846489) (lf 13758931077) (lf 140203773452463) (lf 15302418532)) (node (lf 6715398561535624495238) (lf 1958095) (lf 1007723) (lf 6715398561535624495238)))) (node (node (node (lf 873787397950718084) (lf 8560118009301034107016) (lf 396363501956268052) (lf 572024230805094462)) (node (lf 1812111379) (lf 3557179412) (lf 121510733455517) (lf 3178833)) (node (lf 119309428072601) (lf 34638576148511) (lf 7047274597) (lf 126455112319016)) (node (lf 15235063971) (lf 15638143113) (lf 1007699) (lf 139653278580836))) (node (node (lf 1368199) (lf 3288719399) (lf 4353827965996922093590) (lf 3195139)) (node (lf 46732801122309) (lf 105015642841239) (lf 51683221241936) (lf 12214919222)) (node (lf 10805813403) (lf 105015911309471) (lf 7315742819) (lf 12214460470)) (node (lf 55528894275589) (lf 1925327) (lf 2056403) (lf 55528894275589))) (node (node (lf 1207006482650996740) (lf 3288670225) (lf 729173) (lf 3293455)) (node (lf 117108525670533) (lf 106115288703145) (lf 1876069) (lf 105563317338136)) (node (lf 10805829783) (lf 9445602264933327044768) (lf 15906676941) (lf 13087801408)) (node (lf 56628540137507) (lf 15906480325) (lf 8523800631) (lf 56628540137507))) (node (node (lf 2214731785) (lf 3959873587) (lf 14832853203) (lf 3211583)) (node (lf 118209782145171) (lf 12953493661) (lf 1892455) (lf 1695900)) (node (lf 4362346521) (lf 125908377247941) (lf 16040927409) (lf 14228774996)) (node (lf 26940786663461) (lf 14027432081) (lf 8523833435) (lf 26940786663461)))) (node (node (node (lf 2483200005) (lf 102266259726498) (lf 121510330671253) (lf 141304358887615)) (node (lf 3422740499) (lf 12148056213) (lf 6376087639) (lf 3211631)) (node (lf 7969822186296669536392) (lf 69823216672799) (lf 15638257893) (lf 105565196386356)) (node (lf 2751766563) (lf 1044953874094915720) (lf 679987) (lf 2751766563))) (node (node (lf 22541666230281) (lf 4228243495) (lf 9076798002144061571270) (lf 3285391)) (node (lf 99516071190675) (lf 7010591510958326464662) (lf 1859683) (lf 1105999)) (node (lf 14832345237) (lf 140200551833775) (lf 16040960235) (lf 125356540198966)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 1728691) (lf 99517145063557))) (node (node (lf 647215) (lf 11879702697) (lf 14564384981) (lf 3277077)) (node (lf 30238247673875) (lf 864792845495992488) (lf 486445941139456036) (lf 116558433779736)) (node (lf 12819095707) (lf 1859779) (lf 69826438291503) (lf 117660629778496)) (node (lf 100616656707747) (lf 1695823) (lf 17114783975) (lf 100616656707747))) (node (node (lf 5436088337) (lf 3959840787) (lf 14967070875) (lf 3350935)) (node (lf 1253401) (lf 12886376604) (lf 61029808136231) (lf 15436316774)) (node (lf 106113677910169) (lf 179227241070663) (lf 17248919729) (lf 15435874383)) (node (lf 468400752277372936) (lf 5704933395) (lf 17114816699) (lf 468400752277372936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10823cdc4510e79 0x11443c3479d86e2 0x114422e86e08f3f 0x10d42cf82ac8f43) (w 0x394252830d0f47 0x38c229843681cb 0x167415547a58bba 0x5a3d3c1d50a06)) (q (w 0x79c10a43bb8776 0x17f41df47a98a4e 0x17cc30447ab8bf6 0xc32186408f5b) (w 0x85c0c881f28c83 0x151c30447af842a 0x18e4354868e8f63 0xa5a3d9c0030756))) (q (q (w 0x9c414a47b584de 0x18e631d86388f6f 0x1ab4328463b8006 0x1ee600180610c6e) (w 0x99c10b80890b19 0x6ac26f47bb8a5a 0x1efe20785c08f7b 0xd323ddc1c10f75)) (q (w 0x9c414b47c182ee 0x1f160d782948f87 0x1eba3d3c5db0f4d 0xccc1328073009a) (w 0x1824113834a8f5f 0xb743d7422785ce 0x1f1e0ce82948f5f 0xa523e4c1d50555)))) (q (q (q (w 0x69c14a47cb8366 0x18432186588f9b 0x151c243860e8c87 0x140c2ce82ae8cb3) (w 0x1aac32247cf8bb6 0x1f4603080430c9e 0x10923d7c32f0f5d 0x10fa3e9c0c10812)) (q (w 0x75428147d5880a 0x1f6625184b88faf 0x1f6e26485230a15 0x13c23eec4050889) (w 0x3f23efc5bb0832 0x1f8616082c502c6 0xeac32886ad0d19 0xc6430c47e380c2))) (q (q (w 0x1f9e26985c08fcb 0x14bc16d81c10425 0x34c232811e8fd3 0x1d1c35c80168fd7) (w 0x1fbe20480a68fdb 0x1ca3f8c0c1002d 0x5a3f9c6c30eee 0x30408f476b8ed6)) (q (w 0x31c3f747f588ca 0x19ae356866a8fef 0x105a3fcc3810a1d 0x109a3fdc44d07fa) (w 0x170c2dd84cd0fe2 0xe7c1e7837a8fe3 0x101c21247fd8742 0x200612e80728fff))))) (q (q (q (q (w 0x200e12e81e30429 0x1ca402c32b057d 0x2026123880782b2 0x202e0ef828b057d) (w 0xcac406c5b3058d 0xa62402c1e3100a 0xd6c1cf480f84de 0x204e00b881186b2)) (q (w 0x205619785e30c49 0x205e260851709c1 0x20660ef828b0589 0x206e2e1837109e1) (w 0x20763b188170ec1 0x109a40fc5f30c15 0x154430448218812 0x1112412c5ed1047))) (q (q (w 0xbba413c3810bca 0x79c10948298bfe 0x178c1a082c29057 0x20be26484ea905b) (w 0x1ca418c1bb0425 0x77c162483383c6 0x8540c88216906b 0x109241cc531106f)) (q (w 0x33408d483b8b76 0x1544307483d88ca 0x78c19a82be907f 0x210e25186189083) (w 0xa6a422c3190ec9 0xcf403948478036 0x178c161433b8676 0x21260e082a0867b)))) (q (q (q (w 0x13b2425c68d0755 0x4bc3f7484d899a 0x213e1388298825f 0x852428c37109d5) (w 0x121c21448538496 0x215e2cc860a90ab 0x21662eb83190559 0x216e2c985990c31)) (q (w 0x186a42ec5f905cd 0x10d230dc61d0b1e 0x11fc258461d87fa 0x14ec26e485f82c2) (w 0x17b430448618a6a 0x2196294838290c7 0x1112433c4c109bd 0xeaa434c0f30702))) (q (q (w 0x1a0231ac6350d16 0x1a2e1b4868b0d56 0x1ca435c3f900e5 0x142a130c26904c2) (w 0xe7a436c56903ce 0x109a437c04906e6 0x79c287487181a2 0x21d626584ea90e7)) (q (w 0x97c03948778aaa 0x21ee0b5834c90f3 0x13c243ec40b087d 0x21fe2e181c306f2) (w 0x13241b8852109e1 0x18cc355865a9103 0x84a441c0030172 0x1a8c33d48858386)))))) (q (q (q (q (q (w 0x18419288878caa 0x98c16e83569113 0x1654304488b830a 0x148c107488d89be) (w 0x1f262ed87c8911f 0x17941c085210a1d 0x9c43e648918992 0x18342ca84de9127)) (q (w 0x225e1ba84f0912b 0xaaa44cc15d0269 0x1a4218ac1d1062a 0x80231fc3ab0c7e) (w 0x77c16041a98352 0x226e298858c8d23 0xd42088c1110419 0x6743db489d82d6))) (q (q (w 0x228605a8416913f 0xb0a451c52309d9 0x1e62452c0f305aa 0xc0416048a78b9a) (w 0x22ae07982c29153 0x80244cc0a51131 0x12cc08248ad8076 0x22c60798444915f)) (q (w 0x1d0a347c68f0755 0x3dc16248b38ba2 0x22de0658700916b 0x22e613b83030f91) (w 0x13ca45dc51f09d9 0x14ac27543d987b2 0xff420a48bd86da 0x23060f382c0917f)))) (q (q (q (w 0x9dc461c3030555 0x1a5c355864e918b 0x1c02463c3f300c2 0x6cc3db48c981b2) (w 0x233612a83509197 0xab2328c65100c1 0x1052467c0e30bba 0x6bc40748d18b3e)) (q (w 0x2356137829491a7 0x105246bc5970829 0x14c1cf48d98922 0x18362cc860c91b7) (w 0x108e21185a90855 0x171c15085bf084d 0xb0c12588068857 0x72c1644807858a))) (q (q (w 0x237e2a3860e91bb 0x12c234ac6950755 0x238622284470816 0x1422402c2d11009) (w 0x1922471c5df0ad2 0x14c10a46498d52 0x1a0e354868291cb 0x18ce35586330005)) (q (w 0x21ca473c5ed0c31 0xa5a439c5a30b4e 0x14410a48e990ae 0x234414b48eb84ce) (w 0x1eaa468c45b016a 0x1ca3a3c5ff0e8e 0x9941ab46b98d72 0x23b626488e28f57))))) (q (q (q (q (w 0xa5a477c5ed0c15 0x12c44248f18b26 0x23ce42b87cc910b 0x23d60f2856f0a15) (w 0x13ba47bc3fd086d 0x104a277c4f50b4e 0x23e630584f58b2e 0x23ee1f783e90b15)) (q (w 0x18a631585ad0c51 0x18ae19f834100e5 0x1b52400c2631001 0x69c46a48fd9126) (w 0xd641ad839891ff 0x1cc417986ec9203 0x6cc0d387149207 0x18363068294920b))) (q (q (w 0x1e0431483010f91 0xfbc1f687390e1e 0x9bc13889028f03 0xcac0394903852a) (w 0xf441cc432b865a 0x37421a43d187aa 0x229e2e588a6920f 0x11de23b8475087d)) (q (w 0x2426180855b0c2d 0x16341ed853f077d 0x3ac08c490b8b16 0x243e054829a921b) (w 0xb0c16080ef1065 0x244624388ee9067 0x104a489c1af0531 0x2352209c3fd089a)))) (q (q (q (w 0x9bc3e24915833a 0x14942b4858a922f 0xdee1ac837a9233 0xaaa480c9011215) (w 0x128c3a7490b84de 0x174439e491b8eaa 0x172c459491d8b9e 0x195635186549167)) (q (w 0x221e191888700c1 0xeaa48fc03b0235 0xe04223468b8d16 0x16c422349218bca) (w 0x1aac33844418882 0x5ee030817b0c9e 0x1ed2223c3290c51 0x207c3a24671816a))) (q (q (w 0x249605a81049247 0x207a493c0530245 0x1d2c35c4929890e 0xd401b82be8d73) (w 0x24ae35c80730512 0xb22496c8ef0ea9 0xd401b86cb0bc6 0x17a407c82c2925f)) (q (w 0x1a34356869e9263 0x1862346c3ab0ac2 0x18e4336469f893a 0x207a31cc1250006) (w 0x3dc161466d8922 0x24d62f686069267 0xa5a49bc59d09bd 0x22c4044939816a))))))) (q (q (q (q (q (q (w 0x24ee24886069013 0xa49ec49d0c59 0x168c27946378c6e 0x17fc316493f8b5e) (w 0x195403049418bc6 0x236e1c088da8cab 0x250e1fe80e30869 0x25162f283810a11)) (q (w 0x140a4a3c8d70c15 0xfb442f49498982 0x15c61f7857090bf 0x12ba1c1c35b0705) (w 0xd7c26a44af87da 0x12c61f684b089ab 0x7ca3cfc4570f3d 0xdc0f741f3806e))) (q (q (w 0x7c601b81f083df 0x3f207dc03501f5 0xcc02a40fd806a 0x22062e1888080ab) (w 0x15824a0c3391281 0xf841f9456187ce 0x158e1f3856287e7 0x200a3f4c0530fd1)) (q (w 0x9dc42c480385a2 0x2106144884090b3 0x219a432c35b10c9 0x119443748678a2e) (w 0x23d62ef88f490df 0x250a475c53111d5 0x20443fe4943889e 0x1fc61af87f08ffb)))) (q (q (q (w 0x1a32408c44d117d 0x1774072468d87ce 0x240647d890081cb 0xa419c2d51065) (w 0x194c03040038c7a 0x193e32780608c7b 0xeaa030c65700c1 0x1a7426343ab8d26)) (q (w 0x193e355864e898f 0x18da326c6ad0c99 0x1ab442546378d5a 0x195e35486868ca7) (w 0x199232ec6a90cb9 0x1aa433946658d52 0xe35180028ce7 0xeaa030c69b00c1))) (q (q (w 0x19fc33043ab8d36 0x19a633f86688cc3 0x19d2337c67f0cdd 0x19fc33e46758cfe) (w 0xd7e1af80168cfb 0x5a1acc359002d 0xd7400b43af875e 0xd6e1ad801686bb)) (q (w 0x5a1dcc3b9002d 0x1da400b467f8ece 0x1a4e38580168d0f 0x5a34dc773002d) (w 0x1bcc00b469d8ede 0x1aa63b880168d47 0x5a355c76d002d 0x1d5c00b46ad8e42))))) (q (q (q (q (w 0x1c2e39a80168de7 0xefa00bc6d9002d 0x2c1df40138026 0x5600a83be8017) (w 0xdfa1dfc6bd077d 0x1b04343437f87c6 0xe0e1f583828d0f 0x19fa1adc03906b5)) (q (w 0x1b041df467f8d7e 0x1af61f58864877f 0x1a6a349c6b30d25 0x1b1c34e469b8d96) (w 0x1a8e35886a28d3b 0x1aaa354c6c90d51 0x1b0c3b546ab8d8a 0x1ab635a86ac8d63))) (q (q (w 0x1c2a360c6bb0de5 0x1abc00b46c38d6e 0x1b662ee8942802f 0x10a2379c3310f5d) (w 0x4c358470b86b2 0x14342d785108e43 0x1cd613782ac8a1b 0x1d5e2d585bf0851)) (q (w 0x1d9e2d285b7084d 0x10240748133014d 0x170c27940e98522 0x229c0f5869a8267) (w 0x9d431d47698b96 0x170c3ce476b84e6 0xa2419c88288edb 0x170c26585c08edf)))) (q (q (q (w 0x1dce22e80168ee3 0x1ca3cec45d0dcd 0x3a408c8841009a 0x20ea074c0c101d6) (w 0x19fc3dc47af8b4e 0x15b426785449053 0x46c104811c9077 0x8260e582af01ba)) (q (w 0x212e2d285b70849 0x21962ef856d0a11 0x1c824a1c5d70555 0x4c3514721802a) (w 0x4c3f6494b802a 0x9541a5494d802a 0x4c00586c0929f 0x2c3564951802a))) (q (q (w 0x1f8a4a9c0150026 0x2532250c4a1094e 0x65c2e0494d8016 0x14642608504832f) (w 0xdfa4aac5db03aa 0x210a4abc63d0cae 0x123c34a48438baa 0x210c39e49598912)) (q (w 0x25762fc884292b7 0x10fa4afc24b03e1 0x1b0a07cc0f90962 0x1ce400a800b0026) (w 0x254e392895292c3 0x258e2fc83091085 0x25961f986350d2d 0x259e260851909bd)))))) (q (q (q (q (q (w 0x25a618883130c79 0x25ae1be855b0a11 0x252a07cc0f90889 0x1d6c4a8494b8016) (w 0x1c86005872092a3 0x12ea4b6c31b0c31 0xfcc25d496f87e2 0x54009869292e3)) (q (w 0x156c28549738016 0x25ce387897292eb 0x25b62fc84a712d9 0x25de1f383e50c29) (w 0x25e60a4814b0c31 0x25ee12983050695 0x25f60b683070699 0x25fe20a83c7082d))) (q (q (w 0x260601e80230401 0x12ea3fdc3690ff5 0x17024c1c3e107ca 0x253a4c2c35d06be) (w 0xc0446e49878612 0x26260a8810491bb 0xb0a4c5c17706a1 0x18724c6c43501ba)) (q (w 0x95c100461d8b9e 0x1c863bb8720931f 0xa04165832f0585 0x62c0ff49918bc6) (w 0xf3402b49938402 0x67c10d822f045a 0x13ce26684f2932b 0x265e0cf81cd03f5)))) (q (q (q (w 0x18ec0d4c03d0351 0xc241a64997932e 0x22ee26488ba9333 0x1b0a4c0c98106d1) (w 0xf9425b499b850e 0x40c4c9499d87c2 0x5360a682e89327 0xd4219ec32f0679)) (q (w 0x182a4cfc25b02e6 0x133436049a18922 0x26962a686089347 0xc2447349a78be6) (w 0x269c24586949353 0x182430586430796 0x1d744bd897d133e 0x1be24d3c7750be6))) (q (q (w 0x19b44d389ab85ee 0x26b629a87e2934f 0x19444d7c1a10c6d 0x26ce29a88629363) (w 0x194405580b1135d 0x25f44cf87c3052a 0x1c9a4d7c27112f6 0x269c4dac66d1126)) (q (w 0x26de24888ee934f 0x269c4dcc66d0dbd 0x13440f5850a934f 0x124430749bb8bce) (w 0x94c188834a937b 0x270612a898a937f 0x18cc450868106d1 0x6bc2cf8275092a))))) (q (q (q (q (w 0x24e447481ad0342 0x1c7405a845b0536 0xc5613b83149143 0xba24e1c23b0d19) (w 0x15443d64147828e 0x9fc1ff85a0938b 0x35406186b0938f 0x272e11482009393)) (q (w 0x9fc05082eb0202 0x26564ca86368203 0x40417581031395 0x11c40d4899504fe) (w 0x9543f1835108da 0x182c1e586510a9a 0x193c32585f30c12 0x25f43ba899f12f6))) (q (q (w 0x19b44d5866d0eba 0xc1c0a3834c8203 0x26d408089b8828f 0x9fe24e88e68203) (w 0x105a236c4c30f79 0x67c4c0864107fe 0x8fc0ff81fb0206 0x1a540b686810fc6)) (q (w 0xd441a581a90c6a 0x125412a854d0aa2 0x1d243058609091a 0x1d3422d8745133e) (w 0x8c20cfc1010daa 0x5b402b87e3047a 0x9541a8834b0352 0x9544c983508463)))) (q (q (q (w 0x18d4325823087ff 0x267c3a4860f092a 0x1a541ff86408463 0x10541e48021015a) (w 0x17c4118860511f2 0x1d140cf85970bde 0x1b543a6845b0e92 0xbdc377419f8202)) (q (w 0x2284080819f0463 0x406080874d0daa 0x160a0cfc38111c5 0x16a427543ff870a) (w 0x103c14385c0882f 0x25343a3835b0987 0x155c2aa81c5037a 0x104c1b084eb09e2))) (q (q (w 0x177c47183810e9e 0x24b42e284c90e96 0x1244479464b8922 0x1d4c32588a08e8f) (w 0x269c3a686d50ea2 0x40428a851d0a36 0x192e18c895c8203 0x209a227c44f117d)) (q (w 0x182a450c0f7081a 0x19bc34a48bf891a 0xb9c1748539024a 0x14e6174809d024b) (w 0x1ef2337c24d03dd 0x25ac30a47bd8aa2 0x1852496c5d50866 0x18624b5c5d50946)))))))) (q (q (q (q (q (q (q (w 0x17b44c0c30f0bae 0x169c2dd84269327 0x170c1b884f1132b 0x269e07182b0933f) (w 0x26d613c827b0c6d 0x26e6145828d06b1 0x272e2f480f30fb9 0x100620084030f65)) (q (w 0x273614082cf0589 0x22a2236c54b08d9 0x6b44d8454b8396 0x273e1b0839a9363) (w 0x2746137830f0559 0xa6243cc26710f1 0x5c41a64299836e 0x1cc24eac30d13a7))) (q (q (w 0x119421349d78be6 0x276e264850e93b3 0x259a4eec177069d 0x167c21a4967835e) (w 0x38c22988cf13bf 0x21c61b9887093c3 0x14024f1c4cf0b81 0x17dc3f149e58b36)) (q (w 0x27a6202842093cf 0x10ca4f5c09f01cd 0x17d44f349ed87fa 0x16fc0b3893093cf) (w 0x2386220844511c2 0x10fc0b280a301f5 0x7ac16440fb888a 0x10aa0b2c28b0bce)))) (q (q (q (w 0x121c30549ef81a6 0x92c0b3834493e3 0x39a125c443058a 0xac10949f3812a) (w 0xff446c49f5804a 0x27e61b0842893ef 0x108c487c19d121d 0xa524fdc3711102)) (q (w 0x2ac14b4937926e 0x194431e86370ed6 0x27fe058876a93fb 0x1092500c29b052a) (w 0x1372501c0a9090e 0x5e41a84a058b2a 0x1f8a504c25b140f 0x27541858a0b82f2))) (q (q (w 0x182a506c34b06a2 0x7dc14a4a0f8966 0x122c34741f78556 0x182c30483cb1423) (w 0x28562f8860a9427 0x16c42134a178916 0x285650a8a0c9433 0x7de13781f70695)) (q (w 0x286e18785d71215 0x18da1e0c3c10fc5 0x2b608380ad0166 0x12e2059c9b50ca1) (w 0x116622c8a1d8922 0x141406e837d0889 0x280c3054a1f855e 0x121c4fc4a03852e))))) (q (q (q (q (w 0x7440e687b893f3 0x122c24986529443 0x289624987e29447 0x289e2f885530fc5) (w 0x28a6305860f0bde 0x1a544d2c5ef1349 0x190c514848b0926 0x1d12514c30b061a)) (q (w 0x4b424242318462 0x1ec03b84ba825b 0x188c0b386249457 0x2832516c5690bbe) (w 0x2852517c48b0926 0x182c30785ef0aa6 0x214250ac9a5145e 0xe044e548518b86))) (q (q (w 0x281650286089397 0x21aa476c51f11d9 0x142a435c919145a 0x83a48cc565099e) (w 0x251216bc26505ae 0x18ea517c565099e 0x16743e24a31834a 0x2040a9863c9467)) (q (w 0x28d611c84bd0972 0x48c08f815710f1 0x28de16a81e7042a 0x28e60918157023d) (w 0x28ee16a80ef0241 0x20aa51ec30f11cd 0xcc4312482b85aa 0x1a041b34a3f8ade)))) (q (q (q (w 0x166430446818c66 0x29060d98551052a 0x1f7251fc5df147d 0x290e07985e908c2) (w 0xb1a522c0eb0fe9 0x974195807301de 0x24da163c2dd04c6 0x182249bc5510366)) (q (w 0xf62523c5ef0a92 0x1a7c24243d987ba 0x26821eec3fb0b2e 0x144234fc8d90b2e) (w 0x14462f285290702 0x29260f785e703e1 0x252a15fc80d057d 0xd6c28746f78dee))) (q (q (w 0x203626481c30376 0x84a45ac28d1169 0xd6a043c20f010e 0x94090494b8516) (w 0x7ac1624a4b823a 0x11942114a4d8516 0xe342894a4f819a 0x57407e438d8a16)) (q (w 0x63411a87b882bb 0x8d60bc834905ce 0x85a528c051042d 0x14fc2b84a5380a6) (w 0xcc01b82148a7f 0x108406383588ae3 0xe041cf4a55884a 0x6e40df869a94af)))))) (q (q (q (q (q (w 0x296e0e1821694b3 0x157c30b4a5d8096 0xcaa2e9c5d30622 0x15c4160821500a2) (w 0x296052815c8ae3 0x57602583750739 0x297e20480a30851 0x35c530c5bb0851)) (q (w 0xa2c3484a6390fe 0x83c01382148d23 0x299e0ce82a094cb 0x29a60f1833f0581) (w 0x29ae01a80370589 0x132c24c84970015 0x298e43f837914c6 0x29b60dc81bf06b9))) (q (q (w 0x102453685bf0541 0x17fc19c862494df 0x29ce2f6861494e3 0x58e16281630581) (w 0x142a53aca471425 0x10fa53bc4d103c2 0x28c1af4a798b7e 0x29ee2108425005a)) (q (w 0xa240f183350581 0xcac498807294fb 0x1f8653587e094ff 0x276a53fc5bd14fd) (w 0x31435649db8a46 0x14bc43a4a8181ae 0x14a42b8487586e2 0x15c62de85af03ce)))) (q (q (q (w 0x1fe2442c52f1109 0x15c60f385290ae2 0x143c131825d14fd 0x179c0f383810ae2) (w 0x279421b42638a52 0x1fe624888d08ae3 0x152468c371084d 0x6c44149e58112)) (q (w 0x33c0df82a094ff 0xfc01e80b29507 0xc140bc863c807b 0xe0a059c34b06a2) (w 0xe435e43838072 0x25363a5894c8d7b 0x20ea432c4cf10c9 0x3644e4483b8bf6))) (q (q (w 0x28be2928a2e9393 0x22ca45ac5e91169 0x113430e47698ed2 0x18762ab88bc889b) (w 0x29a2458c5e91161 0x14bc52e48bd8bc6 0x576297815c94bb 0x22fa43ac5c310e9)) (q (w 0x170c53148bf8be2 0x2036291880c94c7 0x201a434c46310d1 0x17a407c480794d6) (w 0x29a637a87e281f3 0x29524fbc44b13ed 0x16ec53d4a558b8e 0x98e168826294f7))))) (q (q (q (q (w 0x12822b8c5d90ae1 0xb5407444a187ca 0x17662ee89a681d3 0x1e8a4d3c5dd13c1) (w 0x16441ee47a38bba 0x16462938a3687bb 0x14324f0c9831469 0x21a251ac0370072)) (q (w 0x169c53d48698bd2 0x3a600680e8946f 0x21441b884651329 0x105e2dd8416932b) (w 0x27424bac1cb12e9 0x93c45649d18bae 0x151c1b0858d0746 0x13040d7896709c2))) (q (q (w 0xb4c16148ad8a32 0x205451f81ee92cf 0x143428485b509a2 0x68431d41ef8bbe) (w 0x27fc53a4a7b835a 0x183a4ffc29b052a 0x2a1e2a78a858926 0x27fc0d785990529)) (q (w 0x1ef2544c775035e 0x121c49a4a8b8a32 0x126424b8960951b 0x2a462aa84ec951f) (w 0x1a92549c5550265 0xfc0844a9580c2 0x90c30a4a9782ea 0xa144cd4a998c32)))) (q (q (q (w 0x2a6e2a388629337 0x182254ec5511275 0xbac14a82298452 0x14ac20b42eb84e2) (w 0x161254fc5c30852 0x1d5a1e9c58b07a6 0xfec20a4aa186f2 0x2a9605a84149547)) (q (w 0x10240628a8f0851 0x250e18c8942954f 0x1832554c58f0c11 0x35c213460d890e) (w 0x9bc4674aab86e6 0x2abe2f68842955b 0x1ca2558c0af0c6d 0x4341604ab38baa))) (q (q (w 0x4362f381eb02ca 0x59615885930551 0xaa63ca81af0e59 0xac60b18a7d00e5) (w 0x250a55ac8630f09 0x37c157494384ee 0xfbc2234ab784f6 0x18bc55a444787da)) (q (w 0x14b413288fa956b 0x2ae61ef8a1491f7 0x289255dc3010695 0x18244d285f113aa) (w 0x2ae412882590c1e 0x6cc4334a2587be 0x14b40e082d6957b 0x151c55a88fa85af))))))) (q (q (q (q (q (q (w 0x2504512873891f7 0x18243c285f3129a 0xfb41d683ef10c6 0x1d6c2a383b5076e) (w 0xedc1d6855911f6 0x289612c87e291f7 0xaba47dc8fb0e1d 0x25043c24ab5812a)) (q (w 0xfbc2f985ed129a 0xed41db83ed075a 0x1ce413b8780957f 0x111c314874b065e) (w 0x218c3c288ed0c5e 0x7d41f583ed07de 0x2afc50a873887d7 0x1d6c12a83df0c12))) (q (q (w 0x156447d854707d6 0x1bda1efc3b7075a 0xed41db83ad05ee 0xbcc449874a87d7) (w 0xeb41f586f70e4a 0xa6a1f5c3b5076e 0xfac3ad4447834e 0x1566218850487d7)) (q (w 0x1c3a3a5c55110cd 0x9aa1f5c3eb0a62 0x1a4412877d0a5a 0x5923c0c34700e2) (w 0x1e042c448fb83aa 0xfa41f786110c62 0x1e061f5834707be 0x285621483930849)))) (q (q (q (w 0x1bda560c1790c85 0xeb4181894d05ea 0x1c3c4a783b5076e 0x2b0e1f587390a62) (w 0x121c37b80d91429 0xeb44d087770c16 0x169455f83b5076e 0xc044a743ad8b6e)) (q (w 0x178c1d6862d076b 0x1e14298870f1586 0xfac1f683ef0f02 0xede1278aba875b) (w 0x27fa1f5c52b0ef9 0x1dac14a470f835e 0x1e16010876a8f03 0x2c4085801d0535))) (q (q (w 0x1c9452083ea9577 0x96450343ad875a 0x1c962f488aa87d7 0x1a1c455c0eb0589) (w 0xa040df81b90406 0x2a743bb4687859e 0xa842e285c70efa 0x9ac17d80cb0d0e)) (q (w 0x1c40348281059e 0x250417c8355157e 0xfbc1aa86310bc6 0x93c55c406987da) (w 0x9ae1aa875a80e3 0x161c034873900e2 0xfa41ef83ad0b06 0xb3c150406987de))))) (q (q (q (q (w 0x93c4c540718502 0x160c2c386dd04d6 0xfbc1f483df075a 0x37421c406980d2) (w 0x714204835c84d7 0x29ec34742f9837a 0x10140698426875b 0xfa60c587b887bf)) (q (w 0xfb605580b10c81 0xfbe2f482891149 0x28da343c3030695 0x1f5407c803508ea) (w 0x16ec1c0845f104e 0xa2416246dd89a2 0x12ea3adc0dd0e73 0x108a1e1c4b90786))) (q (q (w 0x117c3b6477786e2 0x190605586408efb 0x8523dcc47d0b81 0x1092452c089011e) (w 0x21ca016c421005a 0x223a439c5290702 0xd84211488f901a 0xfdc1d144e389c6)) (q (w 0x295a022c04506de 0x1ca025c04b06de 0x1a4379407380d2 0x986034826086df) (w 0x24aa1d1c069100d 0x1a441943f780d2 0xcee034833a8de7 0x2022315c0690c55)))) (q (q (q (w 0x1a4195480780d2 0x5603480148657 0x4a074c06901d1 0x1a4005401380d2) (w 0x202603488788017 0x23822c8c0690b21 0x1a4435483380d2 0x21e60348a6290d7)) (q (w 0x2002163c069058d 0x1a4131480180d2 0x1a603482b084c7 0x13b2158c4050ef9) (w 0xd6421048e18a8e 0x163c2c98a029257 0x295e2b4850a940f 0x2382531c1310909))) (q (q (w 0x8e44fe48e1833a 0x2ae6180834c953b 0x1e2255fc1510211 0xafa544c7111512) (w 0x2d44784ac3806e 0x2b0e01a8ac2958b 0x1ca544c7f91511 0x189c31284ad0ad6)) (q (w 0xe42224ac78c56 0x1c3c3cb4ac9806a 0x1f5407c84750eda 0x1e0c2c785c9080a) (w 0x1e4c45383811166 0x1e323b6c5cb0b9e 0x20cc06e876d124a 0x229c45985c90702)))))) (q (q (q (q (q (w 0x3fc3ce85cf0f26 0x1db62e5876502ee 0x1e323cec5931225 0x1e4c22f87f98ff2) (w 0x1c643b685cb0b9e 0x3fc14982e30b96 0x1db63e2878e85c7 0x2142489c2a90529)) (q (w 0x163c29084c90f62 0x121c05488e8924b 0x2b363be84271597 0x24943c8840508be) (w 0x170c2e785cd06e2 0x2b4614485c0959f 0xe7c1cc8aab13c9 0xdc4290845f0702))) (q (q (w 0x2b424f2c4050b86 0x151c45d4aab8bfe 0x2b4614a8aa9033a 0x1e3a569c3730845) (w 0x281a387c7790e1e 0x163c387840508be 0x14940cf4a078b9e 0x2b5629288e2833f)) (q (w 0x281c2d3819f0e1d 0x1e520cfc5cf0b1e 0xa4c154877f13fe 0xaa40cf82e28553) (w 0x67e567858f0b9a 0x1c5c2c985c315a1 0x28c453a42a98b9a 0x2c4055870f93fe)))) (q (q (q (w 0xaa438a89ff852e 0x163c2c9819f0e1a 0x1e1c1c088ec833f 0x164c49c82a98f16) (w 0x173c2e6819f05c6 0x160a0cfc19f1512 0x2402171c5690a4a 0x7ba480c26907f2)) (q (w 0x18bc1c085690a4a 0x1da40548ad283df 0x1e5c28784970f3a 0x279429288a101f2) (w 0x172436e845f0702 0x101407f88a71166 0x172c38085cf0f26 0x205207cc5cb0f1a))) (q (q (w 0x15a440a46dd8ada 0x240456347698c5e 0x117c3be852b1592 0x18bc31384a9080a) (w 0x541ac479d865e 0xddc1df88158026 0x1e743c8490186f2 0x67c2e489250e82)) (q (w 0x3e42e885cf0b9a 0xfce1f984b68f3b 0x67a0f7c1ef033d 0x147449b49e58ed2) (w 0x17444f2873f140f 0x164c489879d01f2 0x1e763ce85cd0526 0x1e743c587690e75))))) (q (q (q (q (w 0x3e42e885cd033e 0x279600581c68f3b 0x1f0c40f80a910a9 0x1d4c42ac5b70b4a) (w 0x17fc2e68901124a 0x3e43ce85fd0bf6 0x173c2c9876c924b 0x164c3e241ef83de)) (q (w 0x24940f780f88edb 0x7bc3b6879483df 0x1d320f7c5cd124a 0x17fc0f787c59126) (w 0x3e656280f90f3a 0x2c00980150d55 0x1b762fd86dc83df 0x21541eb83cf0b11))) (q (q (w 0x24bc383897304c2 0x16e42ff85fd095a 0x15a43b486dd0c52 0x1c5c56287110c5e) (w 0xcbc2e787130b9a 0x1c640cf85d10e0a 0x252a07cc5cb01f2 0x180c111419f851a)) (q (w 0x66c27882491202 0x150c07b835b101a 0x21fc0cf85c10a16 0x3e40f389db0a46) (w 0x229c26485c31166 0x173c3c984050b92 0x2ae416442238b96 0x5dc43f819f0446)))) (q (q (q (w 0x79c29189db0eca 0x13242e480f91166 0x172c3fc85cb114e 0x163c2c989fe8447) (w 0x172c11187970f06 0x229c2e7879304c6 0x3e42e586cb1166 0x92648084f08447)) (q (w 0x208a131c1e300e5 0x159c31645438b1e 0x67c4ed45678bf6 0xa24164458983ce) (w 0x16242e046dd8672 0x1e7629184c910fe 0x1fe621283870851 0x1fe424b849903dd))) (q (q (w 0x143428585a70b76 0x149c2b480a91232 0x24740f386fb11e2 0x173c11180f90b92) (w 0x2614025800a83df 0x12a431085bd09a2 0x2b2421f850f10ca 0x22841c085290a22)) (q (w 0x79c202845f10e6 0x88c07c81ef0b92 0x20ec148821e8097 0x87e2fd87710aaa) (w 0x240421d85fd14c5 0x87c5478aa7084a 0x23d428581e10d86 0x101426488ed10f2))))))))) (q (q (q (q (q (q (q (q (w 0x1cfc2e185690a4e 0x2a405880ab0e1e 0x12c39b86ed11e2 0x3e42c785c903de) (w 0x2b32025c5d10446 0x170c202845f06e2 0x7bc2a1879483df 0x7be2e785cd0f22)) (q (w 0x7ba10fc5fb0ee1 0x132452b404b8096 0x29940cf41ef8a46 0x10ee2de81e70a1e) (w 0x164c14a88e10c11 0x173c3c845438b1e 0x2b1439d46218b9a 0x1e22361c5d10096))) (q (q (w 0x2c4055870f03de 0x79c562877511e2 0x88c07c858f0b92 0x1e2a07cc6c30096) (w 0x173402580f9158a 0x3e62b485108097 0x149c0f7c5690a19 0x144c35e850a8447)) (q (w 0x1af629a89c28a23 0x1b0e1a588dd03f1 0x47c403802b0419 0x462387c0471496) (w 0xb1421d89f5100e 0x11c16a81e7057e 0x1d942eb8732900f 0x21ce0c081229077)))) (q (q (q (w 0x8d246ec04f00e5 0x13c439423582e2 0x2386033818690e7 0x1bca418c1df1061) (w 0x24c2478ca6b0c56 0x143a47ac0730c56 0x17f4480492583d6 0x160c04785849263)) (q (w 0x15be2b785109297 0xb5447880730b7a 0x20243d4497383ce 0x270e2c789a08f53) (w 0x1ca4fac4971201 0x4c00b49ff8302 0x20e04181429497 0x5fe0c2817f00e5))) (q (q (w 0x6160f382c70429 0xafa163c0ef1059 0xb12531c2d503ce 0x29d64198a65833e) (w 0x1a6a4edca6513b5 0x299645a82c50516 0x1e322a1c5c30a85 0x13242e585431386)) (q (w 0x201c4ed45438a3e 0x1e5a4edc2d503ce 0x201c53a476d8eda 0x150c3b64a758a4e) (w 0x201c53245438b96 0x1b2c16a81e70a4e 0x150c38c476d81e6 0x1b9c45985c90eda))))) (q (q (q (q (w 0x172c2e787930096 0x1cc022800a8a87 0x7b40f584ad06ba 0x2484432840b006e) (w 0x21a445085211122 0x1f32022c0f30702 0x17f400a476d8b26 0x5452548918bf6)) (q (w 0x25c11a48a18016 0x14a444f882a846b 0x118c022489f80a6 0x79c4428588808b) (w 0x1429388068b13 0x21f2442c6c1100f 0xe841e789610952 0x14c29488db10ca))) (q (q (w 0x1ea243ec4630702 0x2b0c0778973009a 0xb542a185c914c6 0x173c370876d0e26) (w 0x227c3a749218096 0x1b842a189210672 0x173c3b687130096 0x1c442028868913f)) (q (w 0x1db402586cf1386 0x3e42a14921913e 0x3e649081e7113e 0x2474369887d0e09) (w 0x174402585c901f2 0x1e2a07cc76d0a86 0x17342c78acf1342 0x164c38b891301f2)))) (q (q (q (w 0x150e2e680f90526 0x3440cf88350d51 0x290c02987f5023e 0x164e16a80f308c2) (w 0x150c2c989c30f15 0x12c37285d10e82 0x173407c85c90c42 0x12c559872e8097)) (q (w 0x31c06d898481f3 0x9c017839c8a87 0x1db626889248c43 0x20d624b849912a5) (w 0x8020a6c14d0a71 0xe8a29cc19d04aa 0x4ba08bc1170302 0x1ac2097c28901d6))) (q (q (w 0x1aaa43ec0bd0192 0x185244fc0bd0192 0x1c42489ca990d1a 0x4543d4491d936e) (w 0x179c526492182c6 0x6845588650924b 0x21f24b0c179035a 0x6b411a4973819a)) (q (w 0x1edc3e182e90696 0x9c42fc83091332 0x1c4a525c7750e9a 0x258c3944a4d92c6) (w 0x2a2629a891294cb 0x128c4b5848b0926 0x2a3e2f688ef10c6 0x239a525ca4b0e21)))))) (q (q (q (q (q (w 0x2a9e18489990966 0x2ac637d89630ddd 0x122c24985350d19 0x255e1f189569567) (w 0xa5a562c4a313d9 0x27e4f980e7013e 0x7e24e9c31313a5 0x18cc11f86450082)) (q (w 0x9cc13a8889016e 0x69c3e6834b0536 0x29ca563c89304aa 0x26fc47788631566) (w 0x26dc3c387110946 0xf241d682949567 0x17bc2f883ad815e 0x23a447c88570c1e))) (q (q (w 0x1c643c684911342 0x118c27b8ab30f06 0x1682559c44908ca 0x210c29d831313d6) (w 0x194a29dc5f512d6 0x27ae25c83c30912 0x5c40bc89bf12ad 0x1a24334853b13d6)) (q (w 0x2b14226837f0d0a 0x1ca439384a307fa 0x2acc391872f0e06 0xa8c07f846308ca) (w 0x28229dc4f70892 0x44c08b40a1824e 0x14ec4db8764822f 0x6b40d08882824f)))) (q (q (q (w 0x167c2018297052a 0x19542f68a988d13 0x1d72559c09f0cce 0x14ec0938ac988ca) (w 0x1ce45358920824f 0xb540f385e70512 0xd2c13688a88a77 0x8540ce824f052a)) (q (w 0x179c02985291056 0x1442566c2d503ce 0xc042ad82c10b7a 0x79c2f388430c2a) (w 0x2b340934acf8946 0x165c483873895a3 0x128c4b18acf0e3a 0x201c35649078e52))) (q (q (w 0x179c07988b5124a 0x2022403c2d503ce 0x1ab2569ca6b02c6 0x201c4834ad78192) (w 0x179c2248ad10e5e 0x201e09382d503ce 0x3cc45a89251109 0x221616a81e70bce)) (q (w 0x2b3a29dc53b024d 0x1d7c29d87450bf2 0x1d9409382d5110a 0x1d6c3a24127900e) (w 0x2b3c2cb85f9086a 0x1d7c25181e70bce 0x1d6e33687548a77 0x1d42403c78d05ea))))) (q (q (q (q (w 0x2216412878f12c6 0x17b455789a10f0d 0x1d3406e844c916b 0xc24161891b0e9e) (w 0x179c17a88b50602 0x118c23282cf0502 0x119440348b5824e 0x1d72403c127116a)) (q (w 0x20943b048b5936e 0x2b4623288b4920f 0x201e4038ad98eca 0x2b6e05f80cf0d45) (w 0x201c56ec9b70df1 0x2b7e403870108c2 0xa042f383b50585 0x1c4a570c127059e))) (q (q (w 0xb0c1808ae1155e 0x2b7c16782810bce 0x26945344adf824e 0x1d447784930916) (w 0xc0416081ed00e6 0x29ac4a789d3137e 0x2b8616785e70502 0x1bec571c4a30899)) (q (w 0x2b843744ae58df2 0x201c0938adf01de 0x10a256fc8070e02 0x2b7c3784ae1805e) (w 0x24844e64807900e 0xb3c535880703ce 0x49e2f381270502 0x15f62bf857d0121)))) (q (q (q (w 0x27cc0bc866512d1 0x128c408844d0972 0x23722bfc99d0626 0x96c4b248078066) (w 0x20461a783c30976 0x27ca46ec25906a1 0x279c32a897f0cce 0x1f0c2e989608cab)) (q (w 0x17e43db896d1332 0x1de43c387910e9e 0x5e432a46678e52 0x2934383492182e2) (w 0x24841f1881092c3 0x186c2fa85f70abe 0xf8c1fe84a31086 0x9cc13a8a7e8abf))) (q (q (w 0x69c3e6829b0402 0x258c38e45f784aa 0x5e40e988889023 0x69c46681fb02e2) (w 0x146c12a8893129e 0x25ac27e85a09243 0x279e50588cc92ff 0xeb43074a0b934a)) (q (w 0x16642f785f10826 0x1e4c4d0849111d2 0x27a1d6c9b70f06 0x10d42ae86530cc6) (w 0x274c4b584930916 0x17b447784a30d12 0x11943c587870eea 0xeb422482a301fe))))))) (q (q (q (q (q (q (w 0x1e32474c12708c6 0xeb44748a4d88ca 0x199404f43ad88c6 0x1c42332ca13013f) (w 0xeb438c89b708ca 0x11844db8726875b 0x29fe248857e91d3 0x2abc53f84650e4d)) (q (w 0xeb439788e90e52 0xeb622482a301fe 0x12dc4bc807f02f5 0x2b62474ca990972) (w 0x257c16143ad875a 0xd3253fc2890e72 0x2b7e4738ad98966 0x3cc161830111de))) (q (q (w 0xeb416782810bd2 0x124c2458a0a95cf 0x17b42e988ef13a6 0x49c57387790f22) (w 0x124c24589e695cf 0x1dd453988ef0aba 0x26fc4e984650f16 0x49c4db8ae70946)) (q (w 0x279c208891c93cf 0x1c1c17a86e895cf 0x2bae389896315d3 0xeb4573871108c2) (w 0x257c4e649e793ce 0x2b9e17a86f092bf 0x279c5684aed8e8a 0x17cc17a875493cf)))) (q (q (q (w 0x2b4624887010c16 0x279c52689e7075a 0x26a64d48752875b 0x98e5618263057d) (w 0x1c724f3c8eb00e5 0xcdc4f34a4d94ca 0x279e42081df1016 0x4624ffc17d13fd)) (q (w 0x1c2a532c04d0302 0x8d41a5470b86ba 0xc242fc82e91332 0xa5c14a801f04e2) (w 0x25bc2c1423584e2 0x151c3f1853102f2 0x274c431855b0aba 0x124c2458a730ba6))) (q (q (w 0x1dd425185ed11de 0x118c23287870f16 0xeb409386310892 0x15744b5496f936e) (w 0x4640be807295df 0x11c0648af194ca 0x1b0405e8af095e7 0xafc0f186bb15e6)) (q (w 0x14c47383011016 0x2bc64b783ad05aa 0x1bc257ac1cb057d 0x1d7a578c96f15e2) (w 0x3740798ac9089a 0x1d7a564c96f15e2 0x25bc56484a308c6 0x239c180826292df))))) (q (q (q (q (w 0x6fc3554ac982fa 0x6fc3584af18372 0x258c3a64af78372 0x2bee06586f095f3) (w 0x83257ec3371015 0x23841a24aff9012 0x2ae413148e182b2 0x299408c816b02fa)) (q (w 0xfe4379426385aa 0x85c15d82b90c42 0x14c16a8809042a 0x1886365853101de) (w 0xc041a5824f1071 0xb54310869b0d22 0x1d94029826301d6 0x14c440482148c43))) (q (q (w 0x3bc31082bd0d96 0x14c3b282d504c6 0x1a6c4f3875484c7 0x43c06480bd0f86) (w 0xb5438082630152 0xeb423183830d96 0x1e32093c96f024e 0x49c397846515a2)) (q (w 0x67c458412792de 0x27c4b442638b7e 0x1fea04fc31304b6 0x1a3c334868313e6) (w 0x13fc30a85f512b2 0x8040ff81af035a 0x123c28d83e30946 0x2bbc3f1425b8912)))) (q (q (q (w 0x122412d8a2b0caa 0xc442bf809f091e 0x11341fe855f0626 0x27e56283e30946) (w 0x247a12dc0a9088d 0x233436182bd82d6 0x8021d6c255034e 0x9540d388cd057a)) (q (w 0x1bea15ec1270a36 0x3fc2fb448988a2 0x1a2421a448f8a36 0x123e4db848e8abf) (w 0x2094243877d0e29 0x23422bfc40511de 0x20425d46158b86 0x1f8c0bc83510c43))) (q (q (w 0x174c53989d30aba 0x114447784930916 0x1c4a32ac5ed0946 0x1c4438686550afe) (w 0x1ba2247c9b7091e 0x1854395457f819a 0xb240e585050982 0x110c24e88e70602)) (q (w 0x17a43ee840506fa 0x19a632a87288a0b 0x1c8c14481270a0a 0x1c0c28d89b70e4e) (w 0x19a2282c2cf091e 0x123c391850501e6 0x3343754505859e 0x123c39385050cd3)))))) (q (q (q (q (q (w 0x46a247c9b7059e 0x11d41c584b102b6 0x10142218425084e 0x22b21c5c5e90fba) (w 0x108c3a88389070a 0x170c4778487154e 0xe162f487dd0716 0x25dc55386550e9d)) (q (w 0xe12282c5ed11de 0x49c525850501e6 0x101413f8442870b 0x1c4c361c5e901e6) (w 0x1c1c38886550612 0x49c31883850e1a 0x1ca21c2c48f136e 0x1c7418489630d86))) (q (q (w 0xb3c09383850e4e 0x1bba1c2c48f136e 0x2a452580cd0f86 0x15fe2bf87108c63) (w 0x19a631886690e4d 0x26dc167848f070a 0x123e1e48680870b 0xe2a340c52b1329)) (q (w 0x170c483438b81e6 0x25e44b846c38716 0x1a5c33d832100b2 0x124c24586350c7e) (w 0x25ac54c88e90aba 0x1d7c2518451155e 0x49c15180ff0d86 0x1d742f682e50eb2)))) (q (q (q (w 0xc861c289b700b3 0x6bc21183710ec1 0x9c440f8295090e 0x1d7409383210e8a) (w 0x1c24167871f136e 0x3343784321870a 0xe143ae83210c6b 0x2141d14321936e)) (q (w 0x3cc1c2c11f023a 0x1240cf46978bd2 0x3cc4198697023e 0x27c33346c38bd2) (w 0x3fc22b86c312c2 0xa4c27b81270546 0x1b0c394409f9496 0x199e093871d12c6))) (q (q (w 0x26dc3ba86550f0d 0x1fee14486970efb 0x27e0938321013e 0x26dc41ccaf90f0d) (w 0x49c33382810d2e 0xc8409387fb013e 0x201c43d8120813f 0x29fc0f48301066e)) (q (w 0x17a407987390586 0x49c3be828909ee 0x18c439346678642 0x18c40658adc8c63) (w 0x27e04f8667136e 0x3fc2fbc5f70e51 0x157a318c51b0822 0x104407f82bd01ba))))) (q (q (q (q (w 0xa2434b86310946 0x1c8c32a42bd824e 0xa2434b8631057a 0x11442fb42bd824e) (w 0x1a5c20880ff057a 0xaf628d81270512 0x157e37d86f50ca9 0xa2434b82bd05ea)) (q (w 0x1c3432a42bd824e 0x1a5c04f82bd0e26 0xaf609383210512 0x9fa2fbc4c11515) (w 0x101416184430602 0x157c14485e901e6 0xaf40668321024e 0x16ac34b427f813e))) (q (q (w 0xc8409385050716 0xb0a15ec27f013e 0x3cc20282630496 0x3340688ab10bd2) (w 0x27c1908127057a 0x5ac50e409f84fe 0x114422680dd023a 0x16414486970ebe)) (q (w 0xa2434b875f0946 0x16604f81270642 0x39c0b589eb0cc5 0x3742ae89c7023a) (w 0x2b14226896b09fa 0x17e407f845712da 0x224c38f40e78946 0x2084360424b8e8a)))) (q (q (q (w 0x171c0e281bd06e2 0xfec2d8898c84c7 0x205c1808361084e 0x674131876112ba) (w 0x92c14085c70542 0x128c07384510eba 0x1643a286c30ebe 0x1d6419081270546)) (q (w 0x1c7a02cc09f0e12 0x1c2402c8afb04b6 0xf2c5054059813e 0x274c4df809f8916) (w 0x1382073c86311de 0x3cc1d6424b9466 0x96e14481270bd2 0x96e12d877901cd))) (q (q (w 0x27e431809f11dd 0x96e12d872301cd 0x1a2429a86650869 0x17b44318a7313a6) (w 0x128c3bf872d136e 0x3744ef426388a2 0x114425183ad0f9a 0xa8c13185e70512)) (q (w 0x1c8c04f426381fe 0x17b45578a990626 0x128c02c812704c6 0xbd437c409f84b6) (w 0x124c0bc8a6884b7 0x23bc46689a50916 0x27c4e989bf05ea 0x98e5258726813f)))))))) (q (q (q (q (q (q (q (w 0x110c24e89cb1351 0x98c2f480f3080a 0x27c02c8127136e 0x2824559843484c7) (w 0x246c3a784510d12 0x17b44778977154e 0x98c52689d3136e 0x98e04f82a301fe)) (q (w 0x221453581bd0e15 0x109401785b10812 0x20e42e384230542 0xa044db88ef090e) (w 0x98c14082cf0d2e 0x1c5204fc09f024e 0x101421285c31482 0x26dc4778711090e))) (q (q (w 0x98e04f8703024e 0x1641318a8f0e25 0x1a5c5754263813e 0x27c1318281059e) (w 0x26dc3c5409f824e 0x26dc3ba80e684c7 0x4341808ade81cf 0x30437f86a311de)) (q (w 0xa2407380cd01a2 0x39c4db866881cf 0xd6a073c09f00b2 0x179c0798833124a) (w 0x3744928ada821b 0x34c37f810d15ca 0xb3c05f80cb019e 0x27c02c812701ce)))) (q (q (q (w 0x27c4db857e81cf 0x39e45a809f81ce 0x124c2f689a51225 0x128c22888e90916) (w 0x3fc2f689cb0ebe 0x4363b18759024e 0x39a13fc1510869 0x16604f8059021a)) (q (w 0x2fc04fc0cf06b5 0x3cc34b8833124a 0x39e16782810bce 0x4362f6849111d1) (w 0xe8215ec0f31065 0x2f408f432187f2 0x1ce41a2438b81d6 0xdc035806d1586))) (q (q (w 0x3241ad43ad806a 0x3cc36182bd1032 0x2341d1444385aa 0x204c4dc80eb0242) (w 0x20c41d0839f06ea 0x23602982d50a5e 0x141639c88e1057d 0xc822afc8371025)) (q (w 0x4ec09043218a62 0xcc08f413b823e 0xdc4297839e8aff 0x157a331c0530c63) (w 0x14c298880910de 0x1b0c05e84428abf 0x3cc53a444385aa 0x19960f385e705aa))))) (q (q (q (q (w 0x2a406e85050239 0x16642cb8297086a 0xeb433281e7159e 0x49c02c82d50bce) (w 0xa2445445058946 0x1de411a874f069a 0x1bac2288504846b 0x203441545058df6)) (q (w 0x199e0f385e70a46 0x128c21a8597159d 0x4840c08ac88cd3 0x1a2616a84a300a6) (w 0x19943af84510a75 0x1fd4068835a8a77 0x20640298add0e73 0x3cc36182bd0886))) (q (q (w 0x16416a81270bd2 0x1fd64db87868efb 0x206408f89b710f9 0xf8c32a47fb85aa) (w 0x14c3fd80dd0872 0x1fee3fa84a304c6 0x16ac2df89b9084d 0x47453280470746)) (q (w 0x20ae06682d5023e 0x3ac1c182d50abd 0xeb43fd882b01de 0x1df402c82d5024e) (w 0xb54093813a8ff7 0x1dd432a413b80b2 0x3742518263089a 0x14c3be87f50276)))) (q (q (q (w 0x2444212413b80b2 0x16c409d80cd04c7 0x4ee09387fb0b46 0x47c51c80350abd) (w 0x1e7c06680530716 0x16416a81270276 0x24aa09dc77d0706 0x202c24385a30b62)) (q (w 0xc0425c8ac30586 0x5ac14b88e704da 0x48405480d10182 0x231a3fdc2d5023e) (w 0x61c25d83c300ea 0xa5c054812302d6 0x10d421c859f07c6 0xb543fd80dd01de))) (q (q (w 0x239c188831315ba 0x14c37d84a30dd6 0x49c3be813b0912 0x26dc358407580b2) (w 0x2494162870f051a 0x79c2f382d514c6 0x4ec06e86688277 0x4ee16a879f0fea)) (q (w 0x1ebc539855b0a21 0x23bc11a84870966 0x19a40f385e70e52 0x29f44cc874e846b) (w 0x21cc091807302d6 0x3bc11a845100a6 0xb54066882b01ba 0x1994282813b0bce)))))) (q (q (q (q (q (w 0x49c03a85e7075a 0x110a03ac05905aa 0x128c086413b8bd2 0x157c3ae410d88a2) (w 0x1a2407580ef021a 0x3fc09d83830ebe 0x1d6402c82d5024e 0x1aec29d86f10d76)) (q (w 0x16416a812700ea 0xe2c51c855e80eb 0x28ea086c38300a6 0x202413380ef0746) (w 0x3ac08f423585aa 0x206404f438b817e 0xb5407986c3057a 0x1ff40df8216813f))) (q (q (w 0xa0416a8531046a 0xeb404f8383011a 0x16416a80750716 0xdc1ac409f824e) (w 0xb543f4883106ea 0xb541c5839f0ffa 0x17a41c18a830a62 0x1d4140809f0b46)) (q (w 0x27e093805905aa 0x6e45368359084d 0x47c1508a83006a 0x1ea211ac0d30b8e) (w 0x179c0f383ad02c6 0x49c1c58235013e 0x1d4140805905aa 0x8d202cc05900a6)))) (q (q (q (w 0xa0416a80530716 0x9d4057829680eb 0xaf6075869a813f 0x1e0c15189210f31) (w 0xe2e02c87650e32 0x23345048171158d 0x110e4bd89b0875b 0x1e0c15180ff0759)) (q (w 0xeb602c87650e32 0x12f4244c3f10735 0x289a282c12302d6 0x183c30589a502e2) (w 0x7fc11f88cd1412 0x141401d82550696 0xe0c248841306c2 0x1e0c06586c30f26))) (q (q (w 0x1e6428d82cf08ae 0x1222282c7010e32 0x5ac21b84bd06fa 0xd8408f812301ba) (w 0x154c2f8868a8913 0x183c30589a50aa2 0x124420980210f06 0x1e4c22b83fd11b2)) (q (w 0xeb4397850501ce 0x39e02c8765024e 0x104c20a80a90911 0xb5424883fd08ae) (w 0x39c380813b0f26 0x39c0298059024e 0x2652073c0590f1a 0x33429089fb0cb2))))) (q (q (q (q (w 0x9d4010848e875b 0xa6c27084df04e6 0x14740d78a33052a 0x104409383ad0f2e) (w 0xe2c380805901ce 0x16439780590e32 0xeb651186508717 0x14164d284898c16)) (q (w 0x28241a8817112f6 0xbd43aa85f304aa 0x1c641c587010f06 0x220a1c5c0590eca) (w 0x432290c01f0316 0x33416a86cb0276 0xe2c03a872f159a 0x1643b2812701ce))) (q (q (w 0x1cc202cc0590e02 0x39e187830905ea 0x43618783090e61 0x49e0e281bd0d25) (w 0x140a09dc9b70e75 0x1d121c5c5a10c26 0x1f4310450385ea 0x157e0c8866e8a77)) (q (w 0x104c309c3cb09c9 0xc3c09d462186c6 0x247445a894f00b2 0x10d44e98ab28cb3) (w 0x19a625189928ccb 0x1c7a337c7050e26 0x119432c468985ea 0x1a2e0b88ac08cb3)))) (q (q (q (w 0x4ea361c5b314f1 0x714354413b80b2 0x12cc51e470f837a 0x4ec18788ef069a) (w 0x1ff4017839e8277 0x4ee09d88b48e27 0x1efa3bec1d51291 0xdd4277479f8522)) (q (w 0x1fd62e182628f7f 0xa5414d878509c1 0x28cc30485491426 0x1fd439f851d035e) (w 0x1cdc2f686ed019a 0x7de18781f68f0b 0x26023fdc4050f0a 0x17b418788ef15b2))) (q (q (w 0x19643fd87050ffb 0x19923fdc0590276 0x1e6c50483fb0946 0x3fc39b87850e7a) (w 0x1643fd866f03ee 0x98a0fbc13b0cb2 0x1c6c06982638b8e 0x196402c87fd080a)) (q (w 0x2aba332c13b03ee 0x1cf438d86ed01ce 0x19a6334872881cf 0x7dc33287fd01cd) (w 0x101450140e780b2 0x199648b876083ef 0x17b413781f70b86 0x7dc131871e83ef))))))) (q (q (q (q (q (q (w 0x3343848733080a 0x1a241b8866483ef 0xc6424387450846 0x128c2288aaf11d2) (w 0x3342f681f70ebe 0x1d6409d865901fe 0x16407387090e66 0xa52073c0e70de2)) (q (w 0x19420fbc76b0346 0x47a131c63707d6 0xb6c05f80ed00a6 0x196604084bc87d7) (w 0x274446a80950a41 0x148613782971436 0x249a332c1b311a9 0x8d2337c2db01a6))) (q (q (w 0x218a11ac2db00a6 0x124c245896b1512 0x17b447784a30caa 0x148432ac7370e7a) (w 0x1486230841101fe 0x118429086690e35 0x1fd4520873e8a43 0x1ff420286ed019a)) (q (w 0x148609d80590a42 0x16429087fd0e35 0x14843fe86548a43 0x21c41ad452180b2) (w 0xfac11a82850d86 0xf5409e849b08ea 0x101421384250cde 0x8d62e380d308c2)))) (q (q (q (w 0x256a1eac5c714dd 0x17b437682f5021a 0x16429082350ffa 0x1d82086c13b01ce) (w 0x126e1b883eb8f96 0xfaa290c405084e 0x9bc3af85210b86 0x108a1f5c4650c6a)) (q (w 0x114447484870936 0x18d423283eb0946 0x17b4137875901fe 0x434399813b0e3e) (w 0xc6457643eb80b2 0xfac11a875f155e 0x16409d810d0e66 0x2fc15040e781ce))) (q (q (w 0x8dc1f4410d850e 0xd2c1a6890b00fa 0x8d60d182628277 0x1a6a131c0d10fe1) (w 0x109a1f4c0bf019e 0xbe61b8888105f2 0xfae3aa82f50e01 0x126e11585531419)) (q (w 0x7c39a80950275 0x26945128a0c8277 0x17c424d452193aa 0x2354305860f0bde) (w 0xc2c290449b8f06 0x275446a813b0c6b 0x122c1378783052e 0x1643a1849b0926))))) (q (q (q (q (w 0x148224dc0e70eca 0x19a6506865584a2 0x183c2f785f10aa6 0x1643a187830c16) (w 0x1a1a337c0e70eca 0x1e0c17a87550caa 0x19bc249848b0e02 0x1643a1849b0e5e)) (q (w 0x1b7a02cc0e70eca 0x184a073c45d08ae 0x191c021449b878e 0x28ac08446138c6e) (w 0x19be4d28a248cab 0x190c250869907e5 0x58e0b18afe87e7 0x181a250c1d10079))) (q (q (w 0x1524303454f8a9e 0x1a6629882108d13 0x185a361c1bd1099 0x19423c2c94312ea) (w 0x944337479b82e6 0x1f2e2f388c08cdf 0x2b5a093c1c1024d 0x294403947f5817a)) (q (w 0x29a3fdc5311012 0x83a07ac0f50252 0x14c440487fb03c6 0xb9c0c781da8253) (w 0x83e0b6879a831f 0xab22a7c4950a9d 0x9d414b479b936a 0x20ae026820c8ffb)))) (q (q (q (w 0x1db2419c2811335 0x178c36e476d8bce 0x1b0e2e286c28dbb 0x242a3fac0cb0fe9) (w 0x12c39a48398096 0x213601a8a368e6b 0x162243dc5e31555 0x170c3ef45898b66)) (q (w 0x21f616d8a828fbf 0x21c2190c0510641 0x314097487188ca 0x3d614680f4825f) (w 0x236a2c9c5e90b25 0x16cc21d488588c6 0x22a616a88f08877 0x1df2456c5d51589))) (q (q (w 0x1457945198a32 0x1a653580688efb 0x276a2a1c5c70a85 0x179c3ce48b18a46) (w 0xbe62e182f88f3b 0x58a0c2c2d10309 0x115c34f416394d6 0xfce4ce83f28d3f)) (q (w 0x22a2442c5291109 0x112c45648a98bc6 0x14662ed8518915b 0x22c2034c28900d1) (w 0x170c3ce48b18bce 0xbae2f982ea8f3b 0x8d20c2c5e70309 0x63c4a142358362)))))) (q (q (q (q (q (w 0xb120c7c2770bf2 0x544c248b58322 0xb343e548c18016 0x158433a86a6918f) (w 0x185c120853d031e 0x63e13b894310ba 0x14f605385b10745 0x19d636a82f50d99)) (q (w 0xa822a5c54b03f5 0x492067c0cf038a 0x31c00b41258796 0x11ac3f146a781b6) (w 0x236e0d187b291a3 0x1db4470c02f06b1 0x132428f88bb09d6 0x206c131899e8edb))) (q (q (w 0x23a61b8852f04c7 0x1a8a478c4cb1521 0xb452a490781b6 0x175e2eb87849217) (w 0x17023c2c6031201 0x155c27549178c06 0x247e30087709237 0x24862a9854d0d29)) (q (w 0x126421449278916 0xf2c23586bc9257 0x13ba235c86311de 0x134448544ef8aae) (w 0x944cf46bd8b76 0xe640448055004e 0x269a012c371073e 0x114c3ec40558946)))) (q (q (q (w 0x92e0d7824a8113 0xd1c02c89b70dbd 0x5a1ccc5cb0c22 0x1e22229c00d000a) (w 0x13ba3ecc9b7104a 0x7dc31d436d86da 0x13be0d8829a83ef 0x4a2485c2f50dd9)) (q (w 0x7740cd4949859a 0x9f410d885c8337 0x86e2f6897683bb 0x172c10d866f06a1) (w 0x9f64778495091a 0x269413e81730fc5 0x86c477848d092a 0x9f618883130b96))) (q (q (w 0x123424a823b1359 0x17b447788630c2e 0x5b41a5807d0436 0x1f62e5827d069a) (w 0x23e42f783c90c7d 0x5b645f860b0c1e 0x19ba11dc23906a1 0xf24337427d892a)) (q (w 0x22fc13e88f90c1e 0x19da13ec45b061a 0xda2246c3250ca6 0x414347801b0d06) (w 0x123447c81510212 0x124430785530aa2 0x116c17288bf134a 0x8ec1a8807d04fa))))) (q (q (q (q (w 0x9f62a9860e8477 0x5dc11d448d892a 0x12562e789ec8477 0x116c31fc1771305) (w 0x17bc1e0423b8476 0x22fc30588f90102 0x124422d84bd1316 0x1cc4185830d02ee)) (q (w 0x18b2040c23b0e92 0x19b404043c18ad2 0xc940b6867a8103 0x1f6248845b00fa) (w 0x8e403e815308b1 0x8ec3a481771316 0x1de203ec0810546 0x1f2040c3e313da))) (q (q (w 0x208c38a407d8cda 0x8ee3bc87e282db 0x2622192c8bf0f65 0xf9404044598292) (w 0xefc00988c08103 0x135626a85c088b7 0x182a03ec07d0f81 0xb34359467b8bd6)) (q (w 0x160a4acc28114d6 0xb024adc5570a56 0x1441ce49618672 0x226e1fc889a80a3) (w 0x258e3ca85c50e59 0x26124b4c94f0e31 0x12ac096496f837a 0x12ae0db8a30825b)))) (q (q (q (w 0x25c614b80ab03ed 0x1664347848b0c15 0x25c24bac2951402 0x17c4509476b8ed6) (w 0x8ac3db49718d1e 0x25de2a887888457 0x88a4c0c5b10851 0x240448d498983ce)) (q (w 0x63423886389237 0x24ce1468932831b 0x263621389f50849 0xd4412c8a290f81) (w 0x8ac3d6499382ee 0x14164be85048457 0x264e03e87751325 0xce44998af71291))) (q (q (w 0x22f447a80650bc6 0x272247ac2cd0502 0x70429682a10d86 0x1be42a389770b8a) (w 0x23d43a685f30c12 0x1f414082cd12b2 0x122c46d48f58bc6 0x12e44ba80b10156)) (q (w 0x5dc0a984590786 0x1dac05887c291b7 0x269446d863d1112 0xd4412c82510f82) (w 0xfda46dc45d02ee 0xc0444481450642 0x17cc4be8488828b 0xc044638383028a)))))))))) (q (q (q (q (w 0xd4412c82510f82 0x23d445e89a508ce 0x236c3938281059a 0x1dd44c9873b02ee) (w 0x516308807d01fe 0xc2c190c2510695 0x9dc181822687ef 0x6c450042278be6)) (q (w 0x26c2d044898ed6 0x9644c18a288ed7 0x11743e0817706a2 0x5ce0b988dc91eb) (w 0x242c39889d70a09 0x262c12882590e6e 0x23d439b88db0e36 0x2a542b145058c22))) (q (q (w 0x52455f48dd87ce 0x25260bf80589217 0x6560c881950581 0x12bc23e83bd09a9) (w 0x13562fe848488fb 0x13542b3c5670025 0x85415d81e708fa 0x22c042839306d6)) (q (w 0x1fbc07a80f70312 0x6e421284290e16 0x4f44ff83d5037e 0x22f44ac82a1026e) (w 0xa042e381f5059a 0x21606c82f70bc6 0xa8409e8ae10391 0x18b2045c0d90b8e)))) (q (q (w 0xacc2fd85c10a82 0xa042e387ef0026 0x17dc34940f78bc6 0x3da159c6a90d3a) (w 0xacc07a847d09aa 0xdac1b985e30502 0xace06c85c70852 0x135407b83bf06b1)) (q (w 0x7ba07bc5c70852 0xd640f7c7ef056a 0x3dc0ad818900c6 0xe4c1b582b310ca) (w 0x109421487f906e6 0xbdc2e38137027a 0x21404582cf01b2 0x8b8502)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220454363217924),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,729666712316706840),(18,70126147119328881896915096),(22,9003002018649834406021),(30,193135270740314107678650736649),(34,9408879935014305194137),(37,974901),(40,8560226107788530884753),(42,572004985593061401),(44,139650862882934),(48,1824000733125787664),(52,74355837817346209709605008),(56,9002835366218879410324),(57,95668115996806),(58,7969952807180618244249),(62,5704785945),(64,963835197349601359),(65,66497450946868960168149137),(66,631418336666399207710734426269),(67,8560118005452542083217),(68,572007736049664025),(69,42373767284936545892159515886603215005),(70,609135718301465285956023296134),(79,5704687635),(80,5719862362221961777611530613981203),(82,117658147291287),(86,118780208786918950998032392),(89,14610172622886987497502),(103,73752924434039987816833157),(114,396364600326938655),(115,14228324441),(116,64382199801014222205427859),(122,7748456757111532191891),(124,139652339499127),(125,609131789255712101706524459157),(126,963857191877664914),(128,116560716038185),(134,9002839869818506780819),(136,455615133428830169469295992983),(139,74356944617484283339317401),(146,20272937948650816109852659321869156370),(147,1031423831544315944),(148,6789226070776663490694),(150,77078245363381793302241437),(151,7859155249146438557843),(153,8707894651364685938852),(157,2393517471524357842078643035291669),(162,9408794333625968820249),(163,549474892626935839),(166,2474723869777776980333808287367191),(174,1031438677166071941),(177,609122116668419432823647404168),(178,34088551759894),(182,125355600855080),(185,4362280977),(189,23576414872910430543740944),(191,869290396399902854),(194,574474000815766656490729963654),(198,28109111892680148032569348),(199,314473646569875838660472397864),(202,9076653869361651818659),(203,75566940622992358264578211),(205,68310876637340193592213667),(207,109413689352324),(212,468400752277266437),(238,69823149596707),(247,347126566556999036041881940402089141371027),(248,1035923583082487970),(249,1035927981531652258),(251,218256615030788),(260,4381418948600595886251992049705010),(263,14462598670296438546457),(269,8523792463),(271,77078097856988695796269234),(273,1148544911861424294),(275,4362559543),(276,8187633701),(277,3959857201),(280,102266728611898),(282,23576451797930922649829394),(285,529870376669163829950157144080),(292,604185469892033728732838142116),(293,468429891147571241),(301,116560783384660),(304,106114751643782),(305,574473397201542199399748411526),(309,5571448186699267104838),(318,753741),(319,35666780062882019517390879),(332,454892702778163205),(340,9408870918461617520724),(344,125908847091925),(345,190834665398543753406673294194641337668745838634180762),(350,76773541783527192697798782),(351,855785096552431766),(355,9408668240540568117401),(363,1031430429688012966),(369,1153061708178972880),(373,3959857178),(380,69823915664425223462224006),(394,531457195314110505),(400,4362584111),(402,32039670517602758412091396),(405,869299743725060230),(413,1148522920890466438),(414,9408708773487305965718),(428,887298196832829572),(429,109412279795844),(430,950348591616016516),(431,1022406185653944452),(438,127558718431396),(439,631419546219453162339865665670),(445,1026937276964839556),(447,21878325319),(449,15436792007),(450,609131788111892360949530804372),(453,2576158204948905274243567503949862),(454,9076870067985174962342),(460,116556755902488),(465,74355727132375418508853392),(469,1824016129241759820),(470,3911128621275811135504),(471,923326993851793540),(474,12818325545),(475,12819243073),(476,986377388634980484),(477,1058434982672908420),(479,128657491853447),(480,9408965512754148131006),(481,51682952716320),(488,1044956624082018502),(489,1153052362061488304),(490,64383085249239957564981382),(492,9003042556543501631629),(494,75565981279679744934830142),(495,73752444958323253211209881),(500,9371761230047717007486),(501,139650124464186),(502,1842001386934575125),(503,7932955738440927092889),(505,314468809907303645611802476560),(507,4362526767),(511,9445804952208547569861),(512,32039744327098153717481476),(521,50583374045252),(523,1062977070777917636),(529,990910679573102740),(533,65289853454972069885542548),(541,70126220762173494709846185),(544,999917878962077846),(545,1582188899123548771359143726563344),(547,3557105684),(550,51682885672982),(551,414379000178352148),(553,89070643503128),(556,396351403905458196),(557,75566940623005555088785586),(565,572018182417276977),(566,58830852235305),(571,9076793500193768792262),(574,40878710347850789170580213204874707102),(580,26642653209),(582,696397),(583,4021768548372814381060),(586,423386749323616326),(589,468429892825489444),(592,193135270740291588581002256393),(597,1787984580960362514),(599,122610177982622),(600,139652943790238),(609,75566940623001157109194899),(611,14905446649199623692322),(618,9408839397670125191322),(625,544758907138806078456575311908),(631,3556933637),(633,9003074083389556687011),(634,553993337607725124),(641,864790644794064954),(642,140199946887193),(646,1071984270166769830),(648,74357719596934553090203814),(652,495452590638030889),(656,3320765255824458571822),(668,743151117483188232),(669,51682952486929),(670,3732416506929425325266455986593936),(671,1144045712898310318),(673,619044376439724661944037318790),(677,4989928379747691700900711121625124),(679,67076987985997),(684,292185285143130405016711774231),(687,1076460377775333541),(688,1648378493627318318),(689,1648386740300103726),(691,77078097798435852722356371),(695,631423777496863933121885970598),(696,33249297426088779860983830),(702,9482693894969058492552),(703,7969822186296669536391),(708,8523427187535832834217),(712,571993586896374400416123781254),(713,69521167687160209939308646),(745,572024229798092847),(747,4990047236500343923828955613192247),(748,391847256132993049),(763,6913040425),(774,121503283060772),(777,1475892658180773191684),(778,1031443076219551892),(781,69826371108926),(782,134155788370125),(784,3837377678728411848740),(788,1153061708313116862),(789,1148522920622030982),(792,8449581680389763965064),(793,213857293451268),(794,3320765255824458637367),(795,216056316706820),(796,3320567072149536391172),(797,218255339962372),(798,1783468336479453200),(799,48383813754905),(800,15089675361768039424004),(801,1842015131635269648),(804,3252489),(805,69824827318327),(806,3219725),(807,1751943139087859728),(808,1765453937969971216),(809,1769972933713313868),(810,3468384220218468253713),(811,3252551),(812,414379547518304273),(814,3252501),(816,3350805),(817,8449581680389763965081),(818,6778445877),(819,69823915515782244624121992),(820,3911115110478942576695),(821,3219739),(822,696379),(823,3320765255824458522654),(824,46732935602201),(825,3252519),(826,99516003336216),(829,2056284),(830,3350847),(831,89070240825423),(832,1062975420436258964),(833,3252549),(835,35738087776304),(836,67077390770268),(837,1842015132910469153),(838,4095654622005155168302),(839,1783483732595425356),(840,9076653869361651851427),(842,1837526928123871308),(843,65289927187904619238072468),(844,792726454291169416),(845,1144003375592931454),(846,1026909785281298532),(847,696340),(849,89070912028804),(851,7859128216003466666008),(852,1035916984536039526),(853,963859390498111574),(854,810737003167514676),(856,954852191243370580),(860,837765198806908986),(862,604184563013161039129321316486),(864,864780198695960640),(865,1062977070777671843),(876,423386199433338905),(878,1148520721598955670),(889,609123930057148854766536884358),(891,128657491853468),(901,604181237950387018668943917188),(903,8486533697737938059366),(905,70126110225840184721973384),(912,1053962173800874068),(914,7932955736791659724953),(922,34088551882774),(924,527422607584229311295924641928),(931,5704687657),(933,6913040420),(939,990909029164671124),(941,139650460008533),(947,1130522268021588116),(948,1148555359436677303),(949,4501537032620585689107),(950,604186074318050032504494243974),(951,1148520721598988442),(952,75566940582470409327886514),(953,729666712316706905),(955,1031445275444158612),(958,55617007930405251917725829),(960,218256615178244),(962,9261319493223376789691),(973,14499672300780288917508),(974,75566387153117803982545065),(975,75566940623001157109244051),(976,14362542169),(977,3468384250457521315862),(978,391858252256043033),(979,4058752127206357917737),(980,69822255308815611099938950),(981,9445602264933326987424),(982,884795),(983,1022438076189417620),(984,1941626),(985,32039854985043495507607556),(986,3691421716),(987,3959857188),(988,74357940935343790536409266),(989,77379960349964539975245969),(990,57181383442473),(991,1062977070777532549),(992,4362584089),(993,3959857172),(994,954865381221507113),(995,11073396786),(996,463904850171019305),(997,8523251547150365376681),(998,3557179433),(999,4058752127205888016406),(1000,23575750763100529028571140),(1001,9003002018649833939091),(1002,9076798002144061595846),(1003,35667370430758769427669033),(1004,15302557823),(1005,9076870067985375895718),(1006,9076770979996407218326),(1007,8560320693827207323812),(1008,609131183648982553635815882898),(1009,32039854985043496313012240),(1010,4686022498754260066359),(1011,75566940623006104307515555),(1012,1031423831812915353),(1013,7859141737247776358536),(1014,837758600931737658),(1015,7859114700806403817619),(1016,567045152502920110435027959940),(1017,954858789118541908),(1018,729669461565677620),(1019,7859128224799693914259),(1020,9003002017000365547668),(1021,6789185538380017156230),(1022,3556933651),(1023,9003002020299303198868),(1024,869292046204256390),(1025,8560158545546373832840),(1026,869295345141883030),(1027,95668116070537),(1028,97318121750662),(1029,7010591510957722460310),(1030,74357461333478982599090322),(1031,30240126828564),(1032,6862999513177707257908),(1033,70125667260751747770007684),(1034,8634058123378244501636),(1035,56631627382820),(1036,9076626847213192241302),(1037,1044961022799683748),(1038,8486529200179114410020),(1039,753723),(1040,9002984002600916123795),(1041,999525),(1042,1040485),(1043,1040450275608510614),(1044,3286111874179291240596150509764612),(1045,55617081717386495296479377),(1046,9408668240540568117398),(1047,9003074085041173471428),(1048,70126146975197199200444552),(1049,99517815881782),(1050,8634071639123788275764),(1051,8560118009301034098824),(1052,34088551882790),(1053,1144019870683160640),(1054,7859033637662579933320),(1055,827484),(1056,6899911046515867852950),(1057,69827176357950),(1058,9371810715761507786807),(1059,29139474128901),(1060,73752924434039987816964244),(1061,1130524467246309524),(1062,8375812720143709257879),(1063,32439150084116),(1064,1062977070778040533),(1065,70124745022643749386526856),(1066,1130520617612173365),(1067,753715),(1068,69822948237334),(1069,69825297104947),(1070,571991241496346666),(1071,17047478427),(1072,499958389490360388),(1073,1040492),(1074,1148547113166889158),(1075,59380540940324),(1076,1040449725516931225),(1077,77380661420840771300737158),(1078,77078097843478997297979561),(1079,1044952224827121797),(1080,1098995421160874117),(1081,7969822188495894118545),(1082,1062978720045375657),(1083,1099007517265797316),(1084,8560320691625230835845),(1085,9408938480159858057399),(1086,9002826357370692771973),(1087,8560320698775009304709),(1088,127008962683044),(1089,3099206139966084235268),(1090,1040449724577292441),(1091,311984466314865314643757482000),(1092,311984466277949306299178270736),(1093,9445602264932320223377),(1094,59380608049188),(1095,609136323243927384943985213586),(1096,140204578537635),(1097,3959857193),(1098,486445941139406884),(1099,9003056068993060470917),(1100,119859250946199),(1101,1153051258791469201),(1102,10805059632),(1103,7895936133009253769302),(1104,1053962173263577112),(1105,73753182900152593737392292),(1106,8560230603689764896913),(1107,17047535735),(1108,9408663734191557648528),(1109,74355727132375418844422291),(1110,69824827531334),(1111,3505300257150349787156),(1112,69823915515782244624154758),(1113,17047142519),(1114,74355727132375418777395350),(1115,1144013821423296638),(1116,463906499706937385),(1117,1099008066954502308),(1118,9408668240540568248489),(1119,745557),(1120,5071211541165355067697819817230470),(1121,4353724367810517680166),(1122,531460494117494822),(1123,8523251546600475345065),(1124,1144031415488389246),(1125,6778478645),(1126,4362412064),(1127,391847256133091353),(1128,262472003748162185986954215440),(1129,454893802491289620),(1130,3691421732),(1131,553993337607725076),(1132,48384216547348),(1133,4648930823083494121497),(1134,4649079464410648657936),(1135,1941596),(1136,887299847174111366),(1137,1148545463832297670),(1138,8560118009301034123417),(1139,69826907979838),(1140,69218973125737003147796614),(1141,101166412513425),(1142,140203236565190),(1143,1040476),(1144,1099007517265797284),(1145,6174449705),(1146,4362526745),(1147,4353827965997123420182),(1148,50583441154116),(1149,463904850170945558),(1150,837753097131728920),(1151,3691421737),(1152,1053968221517553861),(1153,106115086327844),(1154,125355600289829),(1155,7859128216003735101586),(1156,1076465322825826422),(1157,396351403905458184),(1158,55617339931263982684496008),(1159,11074183221),(1160,1810559),(1161,314473646569893875051563532364),(1162,11073413173),(1163,74357940935341590908985522),(1164,1108014716520554662),(1165,604185469892033728732838142157),(1166,116559507873832),(1167,74357608907455764484284594),(1168,224307687669838),(1169,105565599268928),(1170,1040432681274597526),(1171,224307687694414),(1172,1810491),(1173,73752334255336414770339988),(1174,40878466961410817424006821977403351122),(1175,855784546460819582),(1176,9408970009756571443397),(1177,9076766462650938220691),(1178,8523710556),(1179,6980149301),(1180,46732801359897),(1181,8188166229),(1182,9408965512754617630815),(1183,1112518865702125732),(1184,1148548761762881719),(1185,69822948237350),(1186,1071984270166999255),(1187,50583441154068),(1188,9371729704300569477238),(1189,1153052362330144913),(1190,1053962173263855674),(1191,4362584105),(1192,1053962173263904832),(1193,1053962173263806516),(1194,463926291654434857),(1195,459406197741830160),(1196,1107986125794893864),(1197,1153052361860186317),(1198,69824827342907),(1199,4990042272649342409390900605296790),(1200,77078097640791172657332390),(1201,1103508359388889140),(1202,3911115112128344326160),(1203,74356059205296692592320662),(1204,1144006672785088574),(1205,69827176546391),(1206,69826907693087),(1207,41543364945225076192129859464639594628),(1208,217710416478284),(1209,729669461565677652),(1212,572024230804463647),(1213,35738087710761),(1214,35738087579673),(1215,314473646569880356005538750514),(1216,9113790571682171748500),(1217,5906227232),(1218,619044377583409274917980520580),(1219,69823350923305),(1220,1148544911861538985),(1221,4362469401),(1222,604185469781294710348062105748),(1223,468396903650959368),(1224,1148524020133961878),(1227,119989724767243647712436242),(1230,6174736463),(1231,8560320693277451124884),(1232,999509),(1233,8449631208437302984768),(1234,107),(1235,423386197889835033),(1237,116561186037844),(1239,2877984841913619259417),(1241,8523735147),(1242,216057726263300),(1243,1040469),(1244,887309743919513732),(1245,1071984270166646947),(1246,884821),(1248,4362412057),(1249,974933),(1250,827451),(1252,815240603533221972),(1254,9076622342513851834518),(1255,972891882009985093),(1257,8523358239),(1258,4362526751),(1259,102266796204086),(1260,9002970490152766611604),(1262,35738289045529),(1264,14610235685926422847520),(1265,75566940623006105717063858),(1266,70730204146705235390537890),(1268,9003002018649968648388),(1271,65289853454972069885542553),(1272,1810554),(1275,5839167508),(1276,9002970490149544894533),(1278,193134666092882810383789850628),(1279,783714856385847430),(1280,218256615178265),(1282,59380608049220),(1283,6778429481),(1284,4362412049),(1286,32039854985043497588285488),(1287,8188059681),(1288,1783483732796751948),(1289,217711490449486),(1290,9003060567644013478036),(1291,91),(1292,9113790569483148492948),(1295,334873742567327676045287082691137768931366),(1296,193135270371347694958948777988),(1300,351316509291110416),(1302,1153061709118496927),(1303,15772475607),(1306,130857454854279),(1309,65288746528717261757423752),(1311,9445881521098727104687),(1312,827445),(1313,968391031162069145),(1314,7859141738347287961736),(1315,876645),(1316,1112484776747786402),(1319,990909029164490905),(1321,8560118009301034107033),(1323,9408947490659057287334),(1324,9371761233896812986494),(1325,70126146975193350909526149),(1326,1031425481550143621),(1327,9003002016999425630355),(1328,9003033546046249140372),(1330,55616823408919120069165201),(1331,9002839869819446263845),(1332,47152018080079915230937104),(1333,1107986675685277831),(1336,9445881518900173562039),(1337,69826908110942),(1339,9076870068535265927331),(1341,1787958191875989522),(1342,9076640358562769789097),(1344,7859123712404174839860),(1346,884813),(1347,827469),(1350,14832099436),(1353,8671001163217266835620),(1355,396339308874874897),(1356,572024230804963375),(1357,1941631),(1358,1582183945549855294934464673742852),(1359,8707894648066151055508),(1360,8449599694786998206597),(1361,950310104816328724),(1362,3394597273064513642521),(1364,974956),(1366,391847256133115929),(1367,8523538494),(1370,4353679326865300561939),(1371,531454995149824019),(1373,396345906414428165),(1374,59380540940341),(1377,104465954168967),(1381,14832279605),(1385,74355727132375419582750886),(1386,140203236540614),(1393,69824827531286),(1395,105565667106880),(1396,99517077078056),(1398,105565263495226),(1400,7896021708000048857174),(1402,855785096552300583),(1406,56524071293054690513903766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480834,get4 s2480834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6207bc5fb13c5 0x1d8209bc06b01ea 0xd6a0adc745138a 0x62644081bd038a) (w 0xad631685750c4d 0x65a2bac4750851 0x20fc3a841979122 0xbd4349c60b0be6)) (q (w 0x145c34e4975890e 0x19ec22d49778d52 0xa042e38975043e 0x126424b84870bc6) (w 0x1a4c0e2896e92eb 0x121c06c82a114d6 0x25d42db840905ea 0x25be2f185c70502))) (q (q (w 0x25bc14e8a930d25 0x16ec2db841b08b6 0x125c24c82f512ea 0x178c14085c7090e) (w 0x173c411878e853b 0x2704370441b8b1e 0x10d41f188d08b1f 0x8fc16480dd086e)) (q (w 0x7ec18081490396 0x8041a580770936 0x147412a88cd0356 0x5244e086e28293) (w 0x17cc0b641498b1e 0x26940a4416d8e0e 0x56c20d816d0d26 0xbdc14082f50293)))) (q (q (q (w 0xfec16787a1059a 0x18ac316441b8bc6 0x4d422d800d0a82 0x4d224dc5e3095e) (w 0x4d62fe85fb0026 0x18b22c7c9c1002d 0x126c2a08091076e 0x4c42e084af08b6)) (q (w 0x4d62f18139026a 0x163c09a81ef0565 0xa04045815b02da 0xe541c887f9059a) (w 0x10941b9836b0726 0xa7406c85c70852 0x22e17b82cf0836 0x56c180894f02d9))) (q (q (w 0x3f42e081990592 0xa0404580111122 0x171c214836b059a 0xb3c20d829d01b2) (w 0x116a045c2f70bc6 0x22442e0812d09a6 0x22a096c5e3026e 0xdcc1b5812d05ea)) (q (w 0x3642e3841b0852 0x1c1a045c29d0502 0x22640a1412d938a 0x101422f8424826b) (w 0xa7406c85c70116 0x4de2a8888c8117 0x56e28e81438356 0xc20b6c1bd06b9))))) (q (q (q (q (w 0x2a4c1cb845b07b2 0x108c1bc84f10bc6 0x101c4c28379038a 0x171c2dd85b70812) (w 0xa742f1828101b2 0x7be1b884288333 0xa7406c85c70332 0x24bc1da86ba8333)) (q (w 0xa04308819912b2 0x66617b808b0bc6 0x10a410f89310b81 0x116c2ab8132843f) (w 0x87c20385b71202 0x36414085e3053a 0xdc454942b38b8e 0x66426681bd0566))) (q (q (w 0x21cc07e408b8116 0x18ac16284050832 0x6540c881970682 0x3642e382a10022) (w 0x178c140808b14d6 0x29404140fd86d6 0x159a041c2c5042a 0x4e43f784d50576)) (q (w 0x79c101847d0122 0x11941ca83910106 0x109450a807308be 0x22f404283d501ea) (w 0xdac07e81c911c2 0xbc2f18a6b053a 0xa042e3808b0542 0x102410f408381b2)))) (q (q (q (w 0x20c0de84e711c2 0x3642e382a1053a 0x178c140808b14d6 0x2160e2816c8107) (w 0x52408b81350231 0xbdc0e480270052 0x101c20283fb05ea 0x214211844907aa)) (q (w 0xa7404184290812 0x22c15085e314d6 0x24606c82810b8e 0x2440c88a4f0fc1) (w 0x20c21484050812 0x178c14e808b0542 0x20e06c85c70502 0x1c22048c1e50add))) (q (q (w 0x15fa052c7610356 0x17bc3f140f5806a 0x12f4307860b078a 0x117425c81531306) (w 0x2642d040fd82ee 0x42400d80bb0136 0x149c4364099820a 0x269450941178bc6)) (q (w 0x4e606c86f0826b 0x105c30e855512a1 0x5261b885bb080e 0x149c0b6c5df14ad) (w 0x4e4487871e832f 0xb04475862a8273 0x13643b541998bc6 0x18240db81a51106)))))) (q (q (q (q (q (w 0x17cc33687b70f86 0x21220dbc04b04e2 0x4ca0f2c281059a 0x124c347421f94c2) (w 0xace4d2860f053b 0xc6c174814f0c31 0xc6e2f18960829f 0x19bc48984b306a1)) (q (w 0x17b44e985cb134a 0x10e21a0c48b0926 0x11ac1a543c58946 0x17b42e588e70c2e) (w 0x2a42ce84e287b3 0xf6220bc29b052a 0xfe42c544198612 0x116e2f786888837))) (q (q (w 0x1e12235c83b00b1 0x90c01e447d8c02 0x75447d8519055e 0x15a428c87628937) (w 0x2b434244d38ab6 0x54c4ab837f007e 0x233c0e681d503a2 0xff421b86d9055e)) (q (w 0x9dc57640ad81c6 0x1d8c264816c83a3 0x1c7a26ac1cb03aa 0x1744056826f03a2) (w 0x10a2056c4550e66 0x13662e381d193e2 0x36c06389a309e1 0x5241b884d90272)))) (q (q (q (w 0x1ef226cc5c70a56 0x1c7c26c87610a3a 0x13662cc859d04de 0xdf42da893d0871) (w 0x177c292850d0a16 0xc043b2876309a6 0x233c42c81cb03aa 0x38c22a85d1055e)) (q (w 0x216426a876489a7 0x134c3b0852b055e 0x136457680e30ba2 0x137c24784e089a7) (w 0x1a141bf84370b36 0xabc0e681d50c6e 0x6bc46980ab0162 0x38c22a85d10a3a))) (q (q (w 0x151c5468428839b 0x1d94440882f0272 0xdc40ea84d50ec6 0xabc29585c30292) (w 0x134c38f81cd0ec2 0x38c056875d09b2 0x1682056c7330ba2 0x7c4fe41398be6)) (q (w 0x21fc0dd835a8293 0x736474852f0cc6 0x10de1b9836b1029 0x3b620680ed0889) (w 0x1036293843b0f95 0x1a3a21dc52f0f7d 0x123e4d2848d117e 0x2de04f80b703ee))))) (q (q (q (q (w 0x290c40c8739023d 0x118416a85e901e6 0xa143f344d380a6 0x109c1c480ed06b2) (w 0x1014438846101a6 0x12a436084371122 0x1aec2f087d501da 0x109c1b5838910e2)) (q (w 0x11ac202846101a6 0x34c21383891486 0x228a1c4c461080a 0x14a410944a98992) (w 0x27c19244d580a6 0xc9605587fc813f 0x13660d082730529 0x151c05886810dad))) (q (q (w 0x9d405486090f66 0xa6c4d2859904e6 0x23cc249848b052a 0x1d1c3ae81a70eb2) (w 0x1682270ca070ec2 0x219423544e38a6e 0x1d8a235c38110d2 0xe243b0846b0bee)) (q (w 0x125c4a8842706e2 0x171c23084250932 0xe26270871f01b2 0x109424382831245) (w 0x3da235c0d90b8e 0x29440e40f78bbe 0x254423580f706e2 0x109c24c849706c2)))) (q (q (q (w 0x3642e381f5084a 0x16423284e10e3e 0x3de1c4875f0b9e 0x293a1c4c55109c9) (w 0x2252235c49906d6 0x1d84052851d0aa2 0x3640fa86bb05f2 0x139e23284e10e3e)) (q (w 0x1d8404288df0265 0x121c27387630bee 0x10242dd86bb149e 0x3de270871f01ee) (w 0x1d84052851d0711 0x7d407b836106e2 0x29428e813681ef 0x1d9209bc1f50ec2))) (q (q (w 0x151c43182e10116 0xdc404281330542 0x3642e386bb026e 0x16fc2dd84e10e3e) (w 0x4de0fa80f70812 0x154444a89f909c9 0x2142052c761014a 0xe262a382e18a56)) (q (w 0x24d43b280830159 0x1d7c4a884cb0712 0x117c2438499092e 0x171c1b884270852) (w 0x1b5c270871f01b2 0x1d8428e80a4815b 0x3642e38137015a 0x7d407b84e10e3e))))))) (q (q (q (q (q (q (w 0x182c2f98502814b 0x1d7424884e10e3e 0x12ac50040a5814a 0x182c4938608815b) (w 0x15542ab800a81ef 0xe2603e8398826f 0x182c04e84710249 0xab417481470c12)) (q (w 0x17cc18182770ba2 0x275409d41258efe 0xe660258303055b 0x3ac1468a651151) (w 0x20ac45444e185aa 0x139616a828b03be 0x13840dc81bf0d51 0x257c16141bf8196))) (q (q (w 0xb3c140801101d6 0x56c387879489cf 0xa4c0ad89628a07 0x1e2c04186fe8a4f) (w 0x6fc03281288a83 0xb3c14086c91152 0xa0429382a0837f 0x6fc38b84e70a06)) (q (w 0x178c16786ff0196 0x1b9403e8540837f 0x6fe3cc8763037e 0x106437f82f50ea5) (w 0x1bfa0dfc763037e 0x2fc486441985ea 0x149e2a88a048a07 0x6fc2a0c2f70dfd)))) (q (q (q (w 0x1d4c1948798837f 0x1e8a2b3c5f30bda 0x38408284590296 0x52e2fc87e481c3) (w 0x15be2f8848b0c0d 0x6fc3a081250ea5 0x1fda092c5410ec6 0x106409241bf850e)) (q (w 0x4ec1858234824b 0x1dfc14b80af11aa 0x1cb44ea826f0096 0x245439640af824a) (w 0x2354396413b824a 0x11a41594419824a 0x13b433989010a8e 0xabc26681db09e2))) (q (q (w 0x8d404980950d52 0x14b44788879052e 0x10640d381a30e2e 0x9bc025877f0b86) (w 0x1e520edc1250e5a 0xfdc09d81db0cca 0x1e2c092872d13aa 0x215a057c6ff015e)) (q (w 0x1cb446687cd096a 0x1b942c98717024a 0x1d0422b878b08ba 0x4ee2288791015e) (w 0x54403c801d1539 0x414085834d06a2 0xa5c139829b02ee 0x33446c878a80f3))))) (q (q (q (q (w 0x1e437286ff0152 0x1dfc05482970b3e 0x42e09d81250e5a 0x1d4c092822b0e59) (w 0x168429b84c683b7 0x26c2f98609036e 0x197433680b90002 0x5e418280b300c2)) (q (w 0x76c1a8834b02e2 0x9c43e187b7003e 0x1cb4025877f0ea6 0x1aa2000c0ff024a) (w 0xb54296869110f2 0x69c0d987170f2a 0xce42f181250e5a 0x1a043ca4061825e))) (q (q (w 0x166430485471482 0x4943968061052a 0xf240d1809e80c3 0x23e43078295003e) (w 0x12442cc85ef11ae 0x1843c5809f9342 0x1cb43bf86ff0002 0x4ec0578741024a)) (q (w 0x236c37240018216 0x1cb43bf87990002 0x23ba000c0af024a 0x6000877f0682) (w 0x98a030ca090885 0x13ba057c37108ca 0x122409a40b38162 0xbcc3a985f30217)))) (q (q (q (w 0x1b94092872d0efe 0x4d600087630dfe 0x63c3c885930e81 0xdbc2b38799155e) (w 0xbcc1ab87530602 0x494396804b0d92 0xb7413281f50306 0x1a3209dc0010ec6)) (q (w 0x90c249848b1366 0x17b4421896b11de 0x1d0448a88f0831f 0x10142308593131a) (w 0x18bc3cc818f0f22 0x49439685c30276 0x43b1852d019a 0xbcc44987528277))) (q (q (w 0x4ec38b81250e5a 0x109209dc0010ec6 0x4d20c7c40508c2 0x4d637f87950276) (w 0x1d8c179866d0ea5 0x1bfc09a878b0002 0x4ee0238a5a826b 0x14c42c5853f1135)) (q (w 0x1d4a0dbc3f900ce 0x49439682f31196 0x43b181350dfe 0x49623288e88003) (w 0x207a09ac4650cc5 0x76e1838305075a 0x28205bc0b7052d 0x18ec33580ab01be)))))) (q (q (q (q (q (w 0x1adc19186790cee 0x14006869b0dba 0x1ae401a8037001e 0x286035806300da) (w 0x1400682f30d45 0x18c03686b9001e 0x14ec4c540df80d6 0xf0c2ae848b12ca)) (q (w 0x1afc53980890976 0x1b040bb84a308a2 0x37c007800d000a 0x1b2c2f380010b92) (w 0x18c03686b90dba 0x1b1401a803700d6 0x1e206fc6b70bd2 0xb4c02c422b8152))) (q (q (w 0x1ae436e80df0d5e 0xdc035806300da 0x1adc56185c9006a 0x8d61c486b081bf) (w 0x2aba131c2f50d69 0x1b1406f82738602 0x1ae436e86cb0bd2 0xdc035806300da)) (q (w 0xb2206fc6b7006a 0x1b74365828904e6 0x9ce3628035006e 0x3c52187c108a5) (w 0x1436082350072 0xc9c139800f001a 0x1b2c06f82c90602 0xd435c82890dba)))) (q (q (q (w 0x1b40358063006e 0x121c3bb40df8d6e 0x1f8c04d84e2846b 0x1afc504806112f6) (w 0x9c40a382970096 0x8341db82be80c3 0x122c03086b305aa 0x1824305819d0796)) (q (w 0x37c2f980330f6e 0x1adc01a89cd0d6a 0x1afc4d74061806e 0x262c1278698828f) (w 0x51c3db86b3033a 0x3c22980370066 0x22c351414781be 0x20cc1648a6b068a))) (q (q (w 0x1f43f981470d6a 0x341a3806108a6 0xdc0078005006a 0x1adc036806b00c6) (w 0x29aa030c0df05ca 0x1adc00288330596 0xb4444986b28117 0x1eda0a3c0df0d6e)) (q (w 0xb9c174814f031a 0xa5c47780b10156 0x12c2f9800f08a6 0x60c351414f84e2) (w 0x3c002800d031b 0xb264b986a284e7 0x17cc1738229109d 0x9cc08c80a904e2))))) (q (q (q (q (w 0x1b2c0198035029e 0x51c15f8301065e 0x1ad435b8037006a 0x37c03086bb0116) (w 0x22e49c845280c3 0x1eda0a3c407077d 0xc2442e834b044a 0x3c169808a829f)) (q (w 0x10a41b886c68117 0x1fcc05481af090e 0x22c14b829511de 0xb4435a86b304e2) (w 0x1b403580630596 0x1b2c06f85b10b46 0x22e35b80610bc6 0x22c15f83011085))) (q (q (w 0x17a43628037006a 0x1842f186cb0bf2 0x53a045c0df0d6e 0x22c360814f84e2) (w 0x37c007800d000a 0x1adc03085e30d96 0xb344a786b2835f 0x1b0418481af0d6a)) (q (w 0x1b2c007800d000a 0x1ac04583451586 0x37c17280610bc6 0x3d2030c6b700da) (w 0x1ad2045c0d305b6 0x115c35840df8f6a 0x6be0078005001a 0x12c423a82c9031d)))) (q (q (q (w 0x1f7422085a30bc2 0x1dcc22886c5044b 0x3422481af0822 0xe40078005006a) (w 0xd411241af80d6 0x14006806b0072 0x10d2112c411001e 0x220c2008095812a)) (q (w 0xf0c36381a5148e 0x46c212816b0b86 0xa5c14a80a9003e 0x1274257840708ea) (w 0x1ac01986bf006a 0x894362841101fe 0x17440d786b504de 0x168c15a41a580c2))) (q (q (w 0x16c415a4225884a 0x196451442298bfe 0x17fc1148225090e 0x93c35c83010422) (w 0xb7c1a88399069a 0xdc35f81830d82 0xa8c036806b00c6 0x6940078005001a)) (q (w 0x2a408d816b01ea 0xa540ce8033006a 0x1840d786b504de 0x3c002800d0d46) (w 0x18435a826f052e 0x3340c1811a834b 0xd40d280590d46 0x3403085d10066)))))))) (q (q (q (q (q (q (q (w 0x1aca02cc00f000a 0x5ac36081a5919a 0x22c07a811b05b2 0xd4006805901a6) (w 0x166019800f000a 0x1fd407a82db0349 0x1ac031816b030e 0x1400686c10526)) (q (w 0x1fd4351408b801e 0xcc01a808b0236 0xa4c007800d000a 0xb640c681208117) (w 0x1401980350116 0x1ed2045c00f001a 0x124435840f58152 0x340028059031b))) (q (q (w 0x273c20941a5801e 0x12741f884410d8a 0x5ac0d284b9097a 0x1ac401c8033006a) (w 0x3c006800500b2 0x3d408d4059835e 0xd404586b500b2 0x22ba02cc0610066)) (q (w 0x203a045c6d901c6 0x170c35a86c70956 0x20a207ac0610b8e 0x1ad4407801d0316) (w 0x18f407a84251392 0x167c20182af047e 0x12cc21a87a307f6 0x41435187f300ee)))) (q (q (q (w 0x38c070808b020e 0x1afc0078005001a 0x1744036806b00c6 0xbba03bc48700c2) (w 0xf74045c3010442 0xef42d685b3001e 0x1842e8814b0d72 0x386035806300da)) (q (w 0x16cc036800f0115 0xef435c88e70b5a 0x1b2c258885f0296 0x1ac03187dd0bc2) (w 0x110424e806100da 0x340c68039006a 0x189a045c00f000a 0x199436340f58c5e))) (q (q (w 0x1fcc2e385c30d6a 0x1b403580630922 0x3d434d411b80c2 0x10941fd84350946) (w 0x1400684910fe6 0x1b40358063001e 0x18d436040f5890e 0x1afc249848b01ea)) (q (w 0x1ac25783010236 0x1b1407180770152 0x114c2e881af0116 0x14006806100b2) (w 0x1ffc0c640f5801e 0x1dc054848701ea 0x6bc04586c50236 0x16422980610ba2))))) (q (q (q (q (w 0x3d60078005001a 0x14006884b0319 0x2ea0c5c487001e 0x6c001865f0922) (w 0x9e413d84b30212 0x38c46789a7155a 0x6320d2c6c500c2 0x69407a85b1084a)) (q (w 0x1dc054811b0316 0x34243808b0d8a 0x3c02c8453000a 0x1de03085d1035e) (w 0x1a8c35d82f70d69 0x3403e844f016a 0x1642298077000a 0xbdc351408b801e))) (q (q (w 0x2d60078005001a 0x165c4b584ff12ad 0xc7c044843502ea 0xabc11f84a3078a) (w 0x6bc55680e304de 0x1eba044c0610ba2 0x18b428984af08ea 0x177c0358039006e)) (q (w 0x22c3f9842d0ad2 0xc04031806d00d6 0x22434d8061155a 0x1dc35d80b50d6a) (w 0x14006805908a6 0x2c414c40f5801e 0x127c05086310d8e 0xe40198435094a)))) (q (q (q (w 0x1acc0eb8aad047e 0x38c13782af03aa 0x6c31d40a180c2 0x5d433c81050212) (w 0x46e35f88870646 0x46c0a9816f0971 0x75c40f80a10806 0x8fc04480f50002)) (q (w 0x1ad41378aad055e 0x17440d786bb016a 0x114c03080e300ee 0x22c3f9800f00b2) (w 0x226031806d00d6 0x22e030830b01f9 0x1e6c1a782370ca1 0x127c03d808b02ca))) (q (q (w 0x42425c84bd0036 0x2240bb80e5020a 0x16422986bf01c6 0x1842e881af001e) (w 0x2d435d408980ee 0x127425c81770117 0x1dc01c80350882 0x3c02c8453035e)) (q (w 0x1ac41fd8aa48143 0xd400687dd088a 0x39601c800f000a 0x1b2c0a582f30d71) (w 0x28435a80e50bc2 0x12e40bb86bb0d46 0x2243628441093a 0x1ac0318039006a)))))) (q (q (q (q (q (w 0x114c002800d00da 0x17440d7800f00b2 0x182044c07700c2 0x1a8a050c0a901be) (w 0x3422780e59392 0x3d6054800f000a 0x1f7407d8aa30d61 0x3c0028035001a)) (q (w 0x2a403082a30072 0x105423a80e081f7 0x2724365885f0962 0x127407d86a30bc2) (w 0x28407a86c50882 0x1ac01c80350152 0x1642298005001a 0x16603b81af001e))) (q (q (w 0x1804365864b0fd9 0x3c002800d0bf6 0x19ec04440a180c2 0x1a8a02cc07700b2) (w 0x17f41df836b1256 0x16940078005001a 0x13fc15740778b6e 0x10d41c6859f0002)) (q (w 0x25ac25183c50ab6 0x17ac05080770d96 0x38c01b85b50b5a 0x14a4359407780c2) (w 0x1b244ab8a35152e 0xabc4b584ff0ab6 0xc7418f859f0b2e 0x128c02a83c5086a)))) (q (q (q (w 0x15d202ac06101c6 0xe3425783930b4e 0x1ac01b862d146a 0x1b24044c5690bbe) (w 0x1952050c30100b2 0x6c30940e182ea 0x1ad207ac4591216 0x203c045c1770116)) (q (w 0x6bc00d801d020a 0x2c4045401d80c2 0x20a400e81070212 0x7540eb80e101ea) (w 0x15434d842d0142 0x14006805900ee 0x8fc20183fb001e 0x167c46780e3055e))) (q (q (w 0x22e03085d1035e 0x42400d8a210085 0x193c3228a0f020a 0x8fc03081af0d7e) (w 0x22604480588087 0x218426e83cb0801 0x10a41b083710d8e 0x15c42ad862d0b46)) (q (w 0x121c2cd83fb0d7e 0x25dc2e181ee8143 0x22400081d70142 0x6c03d84bd090e) (w 0x10c0ba81050212 0x22c24e84a5085e 0x100c46782af0602 0x10b41fd859f0b2e))))) (q (q (q (q (w 0x1dc02a869b01c6 0x3c002800d00b2 0x10e03085d1035e 0x1ad416b85050d81) (w 0x13ec35982af04de 0x14006851b12ee 0x17441518037001e 0x206a044c4f700c2)) (q (w 0x49c2d7893f0af6 0x1ad43168629007a 0x1f3c137855b0486 0x1842e886bf055e) (w 0x3c002800d0d36 0x51a01ec3710602 0x2a7c214855507ea 0x5d403d84bd090e))) (q (q (w 0x7429787d1073a 0xf411f81d50d66 0xcc35f85c306e2 0x129424e80770072) (w 0x10c3d28089086a 0x1400680550d36 0x38c02c842d08ce 0x114c03085d1035e)) (q (w 0x15e4316403d801e 0x168c4c0408b8c4e 0xe4019839d0116 0xd8430284dc8117) (w 0x12f424385310116 0x1f442d0817500f6 0x18435f823f054a 0x1ee35984c10602)))) (q (q (q (w 0x83c045c65f0131 0x26d412180030236 0x9bc13c827b04ee 0x1ec15787cf0b32) (w 0x1b1c24d84c1003a 0x104435f8089007a 0x1e9403b80550d36 0x10c21a84a5093a)) (q (w 0x38c02c842d08ce 0x1842e881af08a6 0xf60078005001a 0xf436485df0781) (w 0x1dc02a869b0602 0x119c0218435093a 0x114c0718059085a 0x3403085d1035e))) (q (q (w 0x128201ec00f000a 0x1b2203bc0610d7e 0xe401b81d90446 0x5d4045403780c2) (w 0xdc00e88290006 0x9e413d80770d66 0x2ab40b285990b3a 0x1a6c208803d119e)) (q (w 0x10c21a84a500aa 0x38c02c842d08ce 0x1842e881af08a6 0xe0078005001a) (w 0x760308857119d 0x8fc50785f3110d 0x1afc00e8857055e 0x129403080e30ba2))))))) (q (q (q (q (q (q (w 0x4240bb84b302ea 0x38c02184350006 0x164216805508ce 0x1842e881af08a6) (w 0x272406f4003801e 0x104400180a90d46 0x14006842d08ce 0xe030800f00b2)) (q (w 0xc362845f00b1 0x2d433886b48007 0x1ac403e86bb00c2 0x1400684530006) (w 0x1642328003801e 0x1fd416c8118803b 0xcc00780350d6a 0xab414a40338306))) (q (q (w 0x1afc1378035852e 0x3c00680050d82 0x1ae413180610ba2 0x1b400e86b10cda) (w 0x3c351806b00c6 0x23e201bc005001a 0x7435881af0922 0xe60078005001a)) (q (w 0x28343f183490cb1 0x22fc30785ef0792 0xc2c18680391342 0x18435f86c1006e) (w 0x743588491035e 0xde0078005001a 0xdc01986bf013d 0x7435880030d46)))) (q (q (q (w 0x6bc007800d000a 0x1628f80008007 0x2006c4f70705 0x133c000400f8992) (w 0xce2b48000803b 0x201bc5090001 0x142c00040398a1e 0x10e2868000807b)) (q (w 0x7c202ac4f703e5 0x1494000405989ee 0x18e2f3800080c3 0x2035c5290001) (w 0x1794000406d8a46 0x1ee2ef800080ef 0x2044c1e70001 0x1594000408b89a2))) (q (q (w 0x27e2b680008133 0x2050c3810001 0x78400040b583d6 0x3d60f6800081bf) (w 0x207dc8270001 0x238c00041059102 0x4264dd8000820f 0x208dc8bb0001)) (q (w 0x23b40004147925a 0x59651680008297 0x20b7c9190001 0x16440004175945e) (w 0x6364a280008317 0x20d2c86b0001 0x203400041af947e 0x766434800083af))))) (q (q (q (q (w 0x20f0c88f0001 0x22c400041e78a22 0x6160c2800083d7 0x20f6c8850001) (w 0x2b5400041ef8ed2 0x7ce3ce800083e3 0x2107c2e30001 0x13dc4534221905e)) (q (w 0x8963d480008447 0x2114c5890001 0x11400042638fb6 0x9ce4928000808b) (w 0x213cc6670001 0x1f2c000429985f2 0xab64638000854b 0x215aca770001))) (q (q (w 0x1af400042c98eda 0xb8e2eb800085bf 0x2172c9890001 0x65c000416d82da) (w 0x45e08b8000832f 0x20c4c1890001 0x135400042e7881a 0xbe6254800085df)) (q (w 0x139a000c0910001 0x13dc0db409189ee 0x42e2f6810a836f 0x14629883f900a1) (w 0x23bc243822b0e15 0x364488870a861b 0xc03e86b10d46 0xd0418686ac8683)))) (q (q (q (w 0xc03e86b10cfe 0x170c412869c861b 0xc3603e86b1061a 0x25341ae887b0a09) (w 0xd7c1dd83af0772 0x8aa1a0c69b0006 0x19fc14e422b8cfe 0x170c34e80ad148e)) (q (w 0x1ac4243822b0e16 0x122c001832500fa 0x1dca056c0ff0ee6 0x170c1a0422b81fe) (w 0xc34520881f0d3a 0x8ac056807d0d62 0x1c2c4948340815b 0x1ac405686ad0b8e))) (q (q (w 0xc115830d00fa 0x2b4356807d01ca 0x39622f843e815b 0x8ae25389790971) (w 0x25f40a483050641 0x9c414a81a3052e 0xbac23889208293 0xa762f98609103e)) (q (w 0x1ca0a4c1730291 0xc3f840738006 0x986001826082e7 0xcea182c0030de5) (w 0xc315430d8006 0xcae001832a8643 0xd7219dc003075d 0xc1dd43418006)))))) (q (q (q (q (q (w 0xd3e00188128693 0xd7a1aec0030771 0xc1ac435f8006 0xdae001880886b3) (w 0x62a1b7c0031371 0xc0d2418b8006 0xe060018800834b 0x7aa1c1c0030a85)) (q (w 0xc0c241eb8006 0x8960018224830b 0x2320bfc00302fd 0xc1ea408d8006) (w 0xa660018298871b 0xb22094c0030251 0xc3fd42c98006 0xb7e00182de8727))) (q (q (w 0x7321ccc0031181 0xc47041cd8006 0x6660018198873b 0x10da1d6c00313fd) (w 0xc04243af8006 0xede0018948810b 0x492057c003015d 0x1dc2e040038006)) (q (w 0xfec2144125880a 0x203c07180a9086a 0xa3c10e819a8773 0x87648482c08337) (w 0xeee3be80ef00e5 0xb04079861f03cd 0x1ec04482d5058a 0xafa0f3c5ab0b4e)))) (q (q (q (w 0x193432343bd81de 0xd0a02bc04100ae 0x59c18682470642 0x189431185851296) (w 0x91e2f18a7082cf 0x7820e6c4650399 0x18c04481f30812 0x7ce019862283c3)) (q (w 0xd0e12a854b129d 0x33e1678281019d 0x3b21dfc5e30121 0x2143ef40ed8142) (w 0xcc31243c18812 0x1f7c21443c380f6 0xf562e18371133e 0xf76002800f02d9))) (q (q (w 0xd7a1f8c2dd11c9 0x90c2b1435f899a 0x23ac19582e68803 0xb9e04482d104ca) (w 0x2af2201c23f03f1 0x14c112440d8aa2 0x14c0c2441385aa 0xeb408c418580d6)) (q (w 0x22fc246814c882b 0x9dc18c885910c6 0x9840d244198bda 0xa662328298834b) (w 0xf52217c52f112d 0x37c0cb44378a56 0x14ac40d41978116 0xa0416582a0887f))))) (q (q (q (q (w 0x7fc01f863c8597 0xc3c1ec4441932e 0x11162fe85c08887 0x113e2a88a6710cd) (w 0x114e14082cd0541 0x22aa233c00f05c1 0x14c45294469851a 0x9bc025803488e3)) (q (w 0x78c0888804806b 0x168c50c411182fe 0xdc423281728913 0x83e1fa820e82e7) (w 0x122c24989d30cdd 0xc64171449b91de 0x27842498a1085c7 0xf9c280449d9306))) (q (q (w 0x12444ce44a187c6 0x1282253c77508ae 0xfc2254c04b0a36 0x235439b43f184ca) (w 0x84410a819d05aa 0x3c40b444ab80a6 0x115c040812b095a 0x2bc34387750e92)) (q (w 0x93c16a820b0e6e 0x1cdc05484e08103 0x70c46a829b0cfe 0x204109819d0376) (w 0x1bd41d6834b0602 0x12ac127825f06d6 0x12c02983f10eb2 0x117431f40818a5a)))) (q (q (q (w 0x2a42a38a9e8257 0x1dd43e187ad06e2 0x1bd417984910e92 0x4ac3ac899d090e) (w 0x1e0c04086db08ba 0x12c28381cb0436 0x12a438683e707c6 0x1dec28b84a08103)) (q (w 0x10ca040c04b0102 0x5a61f283e308a2 0x1d22105c7c7087d 0x12fc10543f190f6) (w 0x204260877b0b3a 0x115c24884b68103 0xf941f080810eea 0x250421e86dc8103))) (q (q (w 0x1cdc3bc808905ca 0x9c413784330e92 0xf941f1804b0b3e 0xe2105c0810066) (w 0xeda01cc0770142 0xfd44ad42e580ce 0x3b623180ec876f 0x4421e2c5d50789)) (q (w 0xec448d411185ba 0xf8424384b68763 0x20c53443f587ca 0x1dc05080e4887b) (w 0x1082072c4050102 0x1cda23ac47508f6 0x37407187831322 0xf941f184390436))))))))) (q (q (q (q (q (q (q (q (w 0x130425044a988aa 0x101421987788943 0x1bd406c842907f6 0xf8c1f084b7090e) (w 0xf7c36d44ab87ca 0x1124228845d0476 0xe9402f805d00b6 0x12ac1efc3a9074e)) (q (w 0x12c62e18371095b 0x1edc39b83fb07e1 0x293c36d83b90866 0x121c15886f50ef2) (w 0x170c1f283e3133a 0x4140ce8371001e 0xee625887230102 0x6340f680450abd))) (q (q (w 0x117411d86db0072 0x17402d83b908a2 0xea41d383a500be 0x2040828005001e) (w 0x116258872306e2 0x1e0a0f6ca4f0de9 0xf941f3804514e6 0x7b624381ec808b)) (q (w 0x9341cf80f1100d 0xe40c680a101f6 0x145c25040f180c2 0x7bc42a8722849b) (w 0x1d2407187370106 0x4ac3ac86f505e6 0x6343bc843903df 0xf941f180610066)))) (q (q (q (w 0xe7e22e821b0f06 0x1c8c1dcc5c70955 0xe7e22e839f0102 0xe7c36d81ed1339) (w 0x1c8c2e383de83db 0x8ec20280f10102 0x17402d81ed08a2 0xea41d383a500be)) (q (w 0x3c61cf86db08ca 0x1de421283fb02d1 0x1bd40c6838701b2 0x121c019806103e2) (w 0x93453984b70f06 0x1dec1f283e707c2 0x5a62e380f1008a 0x31407182090db5))) (q (q (w 0x19fc39b82af0ef2 0x1bd40c683870396 0x5b40cb81170416 0x1e0c0b58033020e) (w 0xf941f38a731306 0x41e040806106e6 0x41c386851d0495 0x1143bd81690e46)) (q (w 0x1e0a083c0f106c2 0x1840c6821b0066 0x11dc1d741698102 0x1dc050817502db) (w 0x34c212824d02eb 0x1dec0b487230b8e 0x117436d8449008a 0x114411d840501e2))))) (q (q (q (q (w 0x1741d283a7020e 0x3c61d4805b00be 0x117c2d3817505bd 0x1143bd824d020f) (w 0x5b4426416981e2 0x22c00e80a101f6 0x16bc0b487230102 0x5a622f80f10b76)) (q (w 0x11d41e880a30731 0x7405080fb00c2 0x16d42d7808101ca 0x16ec21384210b7a) (w 0x1c8a051c5a708be 0x169c0b480a3095a 0x11441dc40a381e2 0x1e0a072c0a30ef2))) (q (q (w 0xf8c21c8a7303de 0x20422883e507ce 0x109c060867e81f7 0x3ec36d846510e2) (w 0x39439180810116 0x1de407885bb0b4e 0xfd43e940e58146 0x9ac3f740fb88ca)) (q (w 0xebc37a80c50262 0x204045801d0cfe 0x3c42de83e507c6 0xdcc051877908a2) (w 0x12a43ac401d81ca 0x19fc07d86db0256 0x74391824d0116 0x1de422880e506e6)))) (q (q (q (w 0x169c022877b0146 0x10f439b401d81e2 0x172c2e887230f06 0x17402d801d0096) (w 0xea41d383a500be 0x704086401d894e 0x16e00284f0808b 0x268202ec2f70dd9)) (q (w 0x120c2e0405f93ae 0x11ec3dc40818902 0x39600a89e48147 0xcea078ca810dd5) (w 0x98a07dc1bd018e 0x440e3412b8112 0x64402c4131800e 0x5b600e888882d3))) (q (q (w 0x1a3a0bac01d0c79 0x7432841c7803a 0x7be00e864283db 0x194a0f8c01d0d29) (w 0x741d54209803a 0x86e00e87e28417 0x53211dc01d110d 0x74506414d803a)) (q (w 0x93600e8a128497 0x1a2a0bdc01d02f5 0x742904263803a 0xb7e00e866884d7) (w 0x259219dc01d1241 0x742474373803a 0xace00e82b2870f 0x76a03cc01d00f1)))))) (q (q (q (q (q (w 0x740a441db803a 0x42e00e810a8293 0x3da14ec01d0539 0x7405b40f7803a) (w 0xe7e00e8418816f 0xd21d2c01d0881 0x7424d4035803a 0x7600e8970874f)) (q (w 0x1be21d4c3890e4d 0xe2438843ab8712 0x71a1d4c3a90382 0xd9e1b383b98d06) (w 0x17020f9c07b03e5 0x8821e8c28100c6 0x23c412443df800a 0xbdc38042498b86))) (q (q (w 0x4c40c9839c87c3 0x21dc2aa86010a8a 0x266007809911e2 0xc4c50481ef01ed) (w 0x4c62f683d90622 0x1a842b041938eba 0x4ae031812a8627 0xf8e2aa85570e41)) (q (w 0xf962c6861f0b0d 0x1ac4190828d0609 0xb5410b8047009a 0x1d32182c5e309ca) (w 0xc043e043e785e6 0x1d721f8c5fd0786 0x22a436f43f59356 0x17f42fd87208833)))) (q (q (q (w 0xcc030820f02ce 0x17cc12d874c841f 0x1e242a884218c12 0xb1e14082c6887b) (w 0x1c82220c1f50289 0x83c30e855507e2 0xd1c21e800f0b8a 0x4c43c643f180f6)) (q (w 0x4c638883f507e2 0x52c00283ff0441 0x6bc0d242218066 0x155439085fd02ca) (w 0x3c2e2861d0442 0x2a6c17c4165887a 0x10f409885c50382 0x11040b2875c834b))) (q (q (w 0x4c609881a50f1a 0xbbc08680df0d61 0x17140e082db085e 0xed41e14165801e) (w 0xf8c0c9878d0bfa 0x26ac3ae85c50236 0x4c436f81650e22 0x103c22241a5887a)) (q (w 0x171403d820f07c6 0x1ac414389ab001e 0x10f40d281c5037a 0x6940c9878c834b) (w 0x1b7c4d581650e22 0x432098c43d0262 0x1ac43e086df05b6 0xa4c38883a90876))))) (q (q (q (q (w 0x10f429586c30b8a 0x96c3a683091536 0x1d34184894f0eba 0x5964d5875d04b6) (w 0x1d7412d82270e99 0xcec54241939356 0x6be22086de834b 0x160a107c2cd0f75)) (q (w 0x1c82110c4eb079e 0x96e2fd85fd0c3a 0x17142da81650f1a 0x5dc36f4287887a) (w 0x253c18082c1059e 0x7d412a805906a2 0x64c39d85e30502 0x1d7409881650f1a))) (q (q (w 0x83c20c40599356 0xa0402c8711028a 0x178c0b3856b0d86 0x1cec0b2878d050e) (w 0x10f44d5875d0326 0x108202cc43d0a56 0x46202cc0590a8e 0x1a1c39d82d501de)) (q (w 0x1b7c054816b00a6 0x9c40a4829706a2 0xdac12780590e4e 0x51618180348263) (w 0xc140e588390e75 0x164393819d0422 0x1edc36f80530a5a 0x13820b2c0590e4e)))) (q (q (q (w 0x20c40e186b112e6 0xc0c39d830505aa 0x14c29686f902ca 0x3ac20a41658dbe) (w 0x854358897303c6 0x59e16a88310276 0xc240b380350e75 0x1b7c02981650f1a)) (q (w 0x4c429680590e4e 0x52439341318df2 0x1e22098c13100b2 0x164393874d1196) (w 0x1f343a687110262 0x164393874d04e2 0x7ac07582788263 0x59642b80b68293))) (q (q (w 0x59e06480bd0d35 0x1162e282db0089 0x3c06f842f0d35 0x64e132876481bf) (w 0x171402280df0fd1 0x97c02a40df8382 0x11c09d80cf0426 0x7042e282db0012)) (q (w 0x83e45b82a083d7 0x17140f5869b050a 0x14b406f80450382 0x50438040df85b6) (w 0xa1434d87570062 0x34c2e382a1021a 0xd842a884dc8063 0x1a6c02384c10062))))))) (q (q (q (q (q (q (w 0xa8428a810d050a 0x1e5c16d80d30b8e 0x64a018c06b01be 0x84c45981cb1186) (w 0x1a6c0238031042e 0xa0c14287430eaa 0x434150845304da 0xc62e380d305b6)) (q (w 0x1f4c091813d0e01 0x34c16d805308ca 0xc60188a590b8e 0x506035808902dd) (w 0x26f406f85510f2d 0xe8a018c0310f1a 0x1d9206fc11905ca 0xf843b2416f85ee))) (q (q (w 0x84611383ea8327 0x93e1f087430eca 0x114a12fc1c111e1 0x1f43c685c71192) (w 0x93c01886e70326 0x15443d683ea8063 0xc601881c10f2e 0x2240f0822915a5)) (q (w 0x14bc40d419380c6 0x62e029818a83c3 0xd202ec05d0e35 0x195c1894035861e) (w 0x165c2fa843306fe 0x128c22888430c36 0x9e603f84b6849f 0x165c21984ff049d)))) (q (q (q (w 0x186c42d82ab0482 0x128c2e884511086 0x14c23281228483 0x165427e896a849f) (w 0xbbe2ac838a850f 0x128c2cd82870865 0xbbe17782ae850f 0xa9e2cf82a70869)) (q (w 0x12e425b807f02f5 0x5ee13c84b880ff 0x255a13cc1c3085d 0x25fc228849502f6) (w 0xff424882a7115a 0xc7c25184510ba2 0xc162f68241063a 0x1baa12ec25d02fd))) (q (q (w 0xc64184c71d05e6 0xc4e120830f0e3e 0x8c611882f115cd 0xe2e1208319061e) (w 0xa1c27c84ff05dd 0xa9c18e831f12ae 0x38c07084390946 0xe2c18940e18946)) (q (w 0x29605286f0850f 0x128c53980e10481 0x1b32070c5d108a2 0x1b5c177c6d505e6) (w 0x90418c830f01c2 0x1d741f386f881c3 0x90418c830f060a 0x2e404d8094860b))))) (q (q (q (q (w 0x7c29a81f10cc2 0x122c14a829710c6 0x1044539807f0926 0x9bc07080ff060a) (w 0xc3c18f831d050e 0x174422884a30482 0x25613780b680ff 0xd0204dc49102c9)) (q (w 0x340a440b98812 0x4d602984d3026a 0x1be20b2c52f07a9 0xa344b986a301a2) (w 0x464054869f0516 0x99410681110572 0x11c2120c2d500a6 0x482189c2d506aa))) (q (q (w 0x222a18ec2d500a6 0xc4c12088a9065e 0x44612e81108483 0x9761c083530779) (w 0x1eac1958353036d 0xc4c088824105aa 0x5fc08c4111830a 0x3040dbc2d5100a)) (q (w 0x20943c7424181d6 0xd3c1c088368627 0xb54232886f1476 0x34120880302fe) (w 0xef20bfc18509a6 0x97441b4241865a 0x64608882d50322 0x976039800d00a1)))) (q (q (q (w 0xac0db80ef01e6 0x200c0888185005e 0x2f437c431f8a62 0xc7c35880eb036e) (w 0x5fe298819102fe 0x227a0c8c9b70e01 0x77c0c880a913ee 0x6dc0bf82d50e4a)) (q (w 0x1ab442787ec8323 0x77c0ce828d0512 0x44414f802b0152 0xac19e81908057) (w 0x59a015c1b705aa 0xcbc0ef82fd136e 0x5fc088829f064e 0x972015c02b036e))) (q (q (w 0x3ac07780f3073a 0x6140f181df0056 0x14c410a402b8222 0xac16a82410702) (w 0x78c039402b80a6 0x1aac14588a88223 0x1e1a0b3c047009a 0x2bf4355417f8712)) (q (w 0x334532877d00e6 0x1bec16a8841025e 0x794069817e830b 0xc4c015875f0b8a) (w 0x11943ec41918f26 0x1ca20dbc79309ae 0x62a120c191126e 0x3340db82410a2e)))))) (q (q (q (q (q (w 0x1bec3c984d70fb2 0x6de29688788317 0x66c039852d010d 0x1aac0ef81bb099a) (w 0x4bc0c280ef036e 0x1e3c0bf814f0e9e 0x1bec0c887290316 0xac3af82d50f26)) (q (w 0x2974047815c825f 0x53e16a83ba811f 0xf920aec7b70e51 0x99c161839309d2) (w 0x22a445e80eb00ca 0xdd41b783910d56 0x23416a852f1062 0x178c0298149001a))) (q (q (w 0x9e4355408d825e 0x22a42de85ab051a 0x20c4006808d00a2 0xb54029852f0292) (w 0x9140a7408d825e 0x67437d82170426 0x1aac0068051052a 0xa3414581170e52)) (q (w 0xb542de826d0502 0x2220a7c053025e 0x22a40cc8051001a 0x14c409782d5029e) (w 0x1c522837a829f 0x81c10183e4800f 0xf5c2f180eb0586 0x22a40268007079e)))) (q (q (q (w 0xb54046812f051a 0x3ac4168129029e 0x1e09782d5051a 0x1c1ce82d50251) (w 0x4bc4548065029e 0xae43be86fa811b 0x78c0038359011a 0x1892003c14f05aa)) (q (w 0x15dc2c083210b72 0x8342f1826702c6 0x11a40b3839d0426 0x4bc2f182d5000e) (w 0x2bc40ae4007829e 0xc6c3a78163033a 0x4414581df02ce 0x4bc2f182d5000e))) (q (q (w 0x1bac3fa8a64800f 0x4a62318696811b 0xb540238463023d 0xa34094412f81e6) (w 0x2064015812f0d82 0x4a616a85e901e6 0x4a401580bd0de1 0x324378412f800e)) (q (w 0xac094812f0d82 0xb542f480f31032 0x19b43774129800e 0x1df433687ec825f) (w 0x1df437c412f825e 0x24cc40c812f0d62 0xafc0f183ef0bd2 0x1c07984d305aa))))) (q (q (q (q (w 0x1c079831c825f 0xc041a68128829f 0x4a6097814f02d6 0x4be39383890e5d) (w 0x1e00384630251 0x1cc19a895d0e39 0x34408c815905ca 0x10b407c812f0e5e)) (q (w 0xb540238301000e 0x11c0468320808f 0x1cba004c2d50012 0x23600380479022) (w 0x13417284650241 0x4bc046833700e6 0xb5440c85c90bc6 0xd1417280e8811b))) (q (q (w 0x3043f7815f00e6 0x11a42e485e3025e 0xb5404686ad051a 0x11a004c0090056) (w 0x1c0048335067e 0x1fd402981188013 0x78c16a86eb075a 0x2600481df008f)) (q (w 0x244058047057d 0x130409c400985aa 0x16f4136871d0002 0x1cbc2f188bd14fa) (w 0x10b416a87d90e56 0x1c2e7872707fa 0x178c571872e8003 0x44410940478e4e)))) (q (q (q (w 0x3435681c3011e 0x14c29781491062 0x3ac003842d05aa 0x4039408d81de) (w 0x6004808d01de 0x2416a82b70331 0xbc1c940d18e5e 0xb54209800d00a2)) (q (w 0x2400380ef085a 0x1a44356800100ce 0x37402380eb05aa 0x342000c009000e) (w 0x2343ec80010576 0x77c45240018012 0x119443783a10d5a 0x10b4006804d05aa))) (q (q (w 0x1c000800901d6 0xb541b582148003 0x3bc298805303c6 0x4112402f8012) (w 0xbc039804d0a62 0x600480ef05aa 0x2603281550a79 0x2924053815f057d)) (q (w 0x46008806f0b62 0x13ac1c4857300b1 0x16a401b89690fb2 0xc040af80a70b76) (w 0x119400882c30122 0x4741ca838f072e 0xa0405f80090232 0x2616782c701de)))))))) (q (q (q (q (q (q (w 0xb3c16383370eb5 0x18c0b4820e8023 0x4415f82c30b46 0xb1c077806f0502) (w 0x5a40314011859e 0x25a2017c2bf0586 0x171c150802f0602 0xa04008878d01a6)) (q (w 0xb3c16380ef00de 0x1f640de86b08023 0x47402484650712 0xb3c14082a10232) (w 0x564008800901de 0x32c06983aa8013 0x260088009008f 0x1462e385c50fb1))) (q (q (w 0x2401780470541 0xb3c140801100a2 0xe12004c0ef00de 0xfa2008c2cf0502) (w 0xb3c140810f116a 0x1524504821a805f 0xe6c1fc80730466 0x18440b886706c2)) (q (w 0x129424f837d0e26 0x173c226862111ee 0x3cc29c87930076 0x67426b841101ba) (w 0x1c6422b851d0012 0x1461728186808f 0x16608f81210196 0x88c02c803b0a71)))) (q (q (q (w 0x147400482cf068e 0xfa400840598e32 0x11c02c806304e6 0x11b41044047859e) (w 0x23dc24f837f0d0a 0x18842e780dd089a 0xa0406f819d0a3a 0x16603185cf059e)) (q (w 0x201c08a80f50589 0xa04031802f00b2 0x118c3c98449059e 0x1c6400480470bee) (w 0x11e2d1820e805f 0x16628e81ab03f5 0x1640e580470581 0xed4167828104aa))) (q (q (w 0x83a017c719005e 0x7e2023c2cf0502 0xd2c01d830115ea 0x3ac1a8816b0232) (w 0x6f41f4869b04aa 0x1c641678047033a 0xbc3cb85c5019e 0xb3c2e3844e805f)) (q (w 0xd0a023c0d30502 0x14740238063033a 0x34c15081bd0f2e 0x11e16782810b8e) (w 0x72c06782bd057d 0xb3c0a181fb0f2e 0x146c14c879680b3 0x162032c0d30a3a))))) (q (q (q (q (w 0x67412a894f0602 0x171c150804700ca 0x1c64017878d01a6 0x1212017c2cf0502) (w 0x128c0a340478102 0x78202cc3fd0896 0x18401c4065899a 0xac201cc0b50116)) (q (w 0x2a411a40679252 0x1a40eb808680df 0x18c036808908d2 0x121c10f406985aa) (w 0x1f0c40f819d0152 0x55c03940878f6e 0x174428d87d68117 0x29e13d8ab4811b))) (q (q (w 0x2fe2f785f1038d 0xda202dc00f00b5 0xa3c2e040d18772 0x1ec404340df899a) (w 0x1cd2043c5f30b86 0x93a074c11901ba 0xf7a079c0d305b6 0x58425740f986e2)) (q (w 0xa9c157410f88fe 0x53442c41118bb2 0x47e2fc82e2822b 0x48638d82870e51) (w 0x27423981b10c71 0x77430c896d052a 0x9bc025885905d2 0xc1439d409d8bf2)))) (q (q (q (w 0x38437041298f0e 0x1960dd806481c3 0x7dc2cc81b10529 0x1b42097c2b30c12) (w 0x5e40f641398cea 0x4368414782e2 0x5ec54c83f2829b 0x55603e86d0829f)) (q (w 0x55e2ff830d0c59 0x9f20acc49304d5 0x285c1fb826b0926 0x15bc0ac860e82bb) (w 0x1c7a0acc55107ee 0x129413f415f82ba 0x224114821c82c3 0x1520b3c12b00c6))) (q (q (w 0x176c50f4055906e 0x641e6805682d3 0x92a00cc22d045e 0x15e07b85f1034a) (w 0x69c0ba88470f01 0x9541a881711412 0x8f40d3801882f3 0x9544c58a090696)) (q (w 0x23fc0b6417982f2 0x5c4504834b1126 0x15a0b8c25506a2 0x1f43714057934a) (w 0x2c009835a82f7 0xf6c1cc417f802a 0x1ddc2df8409080e 0x1eb411841858c2a)))))) (q (q (q (q (q (w 0x4520c5c547030f 0x9dc2f987ad142e 0x124c47741158632 0x840684115822a) (w 0x23e44a385ef0792 0x34645f860b0c1e 0x33441a87ff12a5 0x125c366419188d6)) (q (w 0xc441ec419b9142 0xd420d2c5ed0ba6 0x17b41d380f704c6 0x13d42a740f7834a) (w 0x1444b41a586c6 0x20c36641ab838a 0x172c373804b0da2 0x636030818c836f))) (q (q (w 0x6de0db89c30dbd 0x71e00285570441 0x220a0ebc0f70dad 0x101430a41dd814e) (w 0xf2c10d41e188c2 0x182450b860b1412 0x7543e781510616 0x54604684c50b2a)) (q (w 0x1caa0f1c51b0f4e 0x1d8447f86fd05ee 0x1be20f1c51903c6 0xb8439341ed85c2) (w 0x2942a381ed05ee 0x165425f89a10c12 0x9320f1c1e3011a 0x1ed414a80a714f6)))) (q (q (q (w 0x16740ea85d103c6 0x54404684c50b2a 0x109a046c51b0f4e 0xb64069842b010a) (w 0x21c40b940a78b86 0x21120a8c5c30b76 0x224c39741738606 0x250c0b9870105ee)) (q (w 0x5ce13b87c903aa 0x78e36680e30df5 0x1b3444982f70da1 0x95c46e41ed8dae) (w 0x2adc4d283a50407 0x250c18a88b903da 0x75413b87c9062e 0x7b62e8808d0a36))) (q (q (w 0x1edc0d681a103b9 0xbdc39741a18f86 0x77645c80a4835b 0x1caa103c1a10e51) (w 0x7840b484c10342 0x75413b80cd080a 0x1c9a0b4c5e101fe 0x81c0b481e18342)) (q (w 0x5a607f81d505ee 0x43415082850d45 0xec02481fd033a 0xb6406985c70fd6) (w 0x37437c81a10dd6 0x146c0ea8277055e 0x80a086c0ff0ba2 0x64623281910a66))))) (q (w 0x16820d0c0ff0341 0x1cac26089550862 0x6840c885f30b86 0x250c41e803b03fe) (w 0x60c18a831701ba 0x9dc15787c905ee 0x19183aa 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6752319071829623316532),(1,1031441423998943385),(2,15638241382),(3,100616656592982),(4,6752323574879898247233),(5,128657491853445),(6,14362927207),(7,15369789542),(8,74356907723997784650727572),(9,128657491853459),(10,128657491853475),(11,729666712316706840),(12,1771076602053286559753),(14,26575978572),(18,70126147119328881896915096),(21,106115154387097),(22,9003002018649834406021),(23,76773541869103832089215041),(24,139650124816510),(25,17114718310),(26,69823350890549),(27,9076870068534930620518),(28,118209782243430),(30,9076870068534930358374),(33,1071984267951915110),(34,1031423831812808851),(35,5071211541165059937815837818896562),(37,974901),(40,76773873820419668957143158),(42,4705974644994263388395753490677863),(43,224304734593072),(44,609136625364445089288950571093),(45,1099004216314462310),(46,106115086336052),(47,102266795892790),(48,1908838),(49,16577388646),(50,125908376952995),(51,125908511531067),(52,8449451059505949515878),(53,15637749862),(54,128108473950310),(55,1031443076218593301),(56,9002835366218879410324),(57,11678236816),(58,7969952807180618244249),(59,16577650790),(60,396352504893480980),(61,17114783846),(62,5704785945),(63,8523538487),(64,9076897086833690034331),(65,1148535015250239645),(66,1031440325292630162),(67,1031441425810022453),(68,100616656707686),(69,95668317380752),(70,60480052191273),(71,8449500599651606339717),(72,74355690229874573739974759),(74,5704704053),(76,604185772123488610947104571494),(77,696373),(78,571991241496387637),(79,140203773485158),(80,14430036070),(81,9076897086833958805682),(82,12885426217),(83,567041827846159142921486672018),(86,729663412841750553),(87,1044961021926867097),(89,3556974597),(90,100616522457190),(91,5704687666),(92,117112149655684),(95,26576117836),(103,9003042532902390931589),(104,54981756125269),(111,75566940623002805772705955),(112,963853891664273432),(114,8634058123377103929509),(115,14228324441),(116,455610297135174820400791478325),(118,1108003716101988454),(120,959365687549272116),(121,959366237774938265),(122,100617059360870),(123,1040449),(124,1099008066820153446),(125,69218862409250361008365700),(126,27808614557838352220102672),(128,116560716038185),(130,125908376911974),(131,8375790200495231377510),(132,1071984266945257574),(133,8523259929),(134,477892008916289360149065687081),(135,14967029915),(136,292182262275129489041381335062),(138,8523309111),(139,1148542162075721830),(141,1099008066819752038),(143,74357498213433237096063031),(144,963870387896049716),(146,75566866754954021261688934),(147,1031423831544315944),(148,963886880704684116),(149,1071982617677865062),(150,102265856499752),(151,59379668131858),(152,1153038065322328129),(153,8707894651364685938852),(154,1031441424938508441),(155,130307497607301),(156,83566776451096),(157,70126146975193350909665413),(160,1108014713231712358),(161,6980149289),(162,35738087776309),(163,215508641497121),(164,8449433037409784758374),(165,140203102093414),(166,6752319071823717629976),(167,2576168112700570588392511792316446),(168,125909316837529),(170,810731501515186228),(171,9408947493956987871376),(172,6778527799),(173,827433),(174,532535),(175,105565196312628),(176,4353827965996922036255),(177,609122116668419432823647404168),(178,8449599694786327249044),(179,567032155332675947987733495910),(180,23295091088166783032053140290568792023791883968553),(182,38083487868852574695440400),(183,1144013821691543616),(184,567489290733731881),(185,1143970934160810025),(186,217706389553168),(188,35737685008393),(189,1026904284635766849),(191,128657491853511),(194,5071211541165465820233602558501012),(195,12147589184),(196,8449568161893159420006),(197,15906283584),(198,130857052069990),(199,9003002018100078125204),(200,19458392782602053609087641458907562608930224267305),(201,75566313294067970375753830),(202,9076653869361651818659),(203,140199075274854),(204,9408668240540568199334),(205,8634071639125398847512),(207,109413689352324),(210,454914145805574221),(212,468400752277266437),(213,9003042556541890764902),(214,1144020418761310260),(215,9408794333631807651905),(219,100615515463704),(223,959366236768223379),(227,77380255538426858006224998),(230,8449626716384091381906),(232,9002970490152766570618),(235,105563317854232),(236,968389380887748710),(237,477417298857517072),(238,864747757263839273),(240,4300316530054707864154342152257560),(241,963856092365250583),(242,9003042532902391062676),(243,77682892853200041708560486),(245,70126146961678702662951015),(246,684603772169019433),(247,224853215133712),(248,224307486343244),(249,1153061709118423142),(251,218256615030788),(260,216061149134924),(261,222658218901580),(264,1144013819610669111),(269,3911115109377417396240),(275,4362559543),(277,4686022498754126086175),(280,12147228730),(285,38083524784860919274651664),(291,1153061708312830135),(292,8560320698775345209508),(293,3911115109378692669488),(294,26576109674),(295,7859141730651176378516),(301,77078282364961830410551380),(303,9003069581441411489961),(304,12953460894),(305,224854490333217),(316,1099004218327769221),(334,27380899893),(338,7010591510958326489190),(340,9408870918461617520724),(342,7010587006259187490918),(344,125908847091925),(346,9076870068531105128550),(356,73753182891128349166551142),(357,9002880403315805683860),(363,1031430429688012966),(367,477431043625328695),(368,129757741859029),(371,106115154387046),(373,3959857178),(375,106113073102872),(380,9003074083387744747622),(388,106114952151092),(402,3556974611),(405,106115691372688),(413,27381309530),(416,116009349562500),(420,129203489095812),(428,108312768168068),(429,109412279795844),(430,120407396073604),(431,125909316288644),(435,3911115113777477492740),(438,127558718431396),(441,477431043960963088),(449,75566940483364826897465493),(451,3244117),(454,7859263336088862007444),(463,69824693100599),(465,74355727132375418508853392),(471,128657491927237),(472,73753109117679898526916813),(475,140753462141133),(479,77075773324007489383063655),(480,8560320693827207323829),(482,572005537026719766),(488,75566866754951270469378150),(489,1153052362061488304),(494,140203101831270),(502,1842001386934575125),(507,4362526767),(512,1648386740300103743),(513,2324505951910792298504),(518,6913040437),(523,66498890031570548171382820),(525,1153052362061250705),(529,990910679573102740),(539,1031445275242430612),(543,125909249728676),(544,1148534464553951257),(545,69825834000439),(547,3557105684),(556,396351403905458196),(557,7181475932),(563,129757741752422),(564,9076626847212990832787),(574,1130529414847176891),(580,1112507869512106132),(582,696397),(590,14610298736321206034464),(609,75566940623001157109194899),(620,3557105699),(633,9003074083389556687011),(634,553993337607725124),(641,55617340025843423485517960),(642,140199946887193),(659,6980149316),(702,9482693894969058492552),(774,121503283060772),(778,1031443076219551892),(782,134155788370125),(793,213857293451268),(797,218255339962372),(800,15089675361768039424004),(804,3252489),(812,414379547518304273),(818,6778445877),(822,696379),(830,3350847),(832,1062975420436258964),(833,3252549),(846,1026909785281298532),(849,89070912028804),(851,7859128216003466666008),(854,810737003167514676),(856,954852191243370580),(864,864780198695960640),(865,1062977070777671843),(891,128657491853468),(912,1053962173800874068),(933,6913040420),(947,1130522268021588116),(951,1148520721598988442),(952,75566940582470409327886514),(975,75566940623001157109244051),(976,14362542169),(982,884795),(987,3959857188),(992,4362584089),(993,3959857172),(994,954865381221507113),(998,3557179433),(1001,9003002018649833939091),(1004,15302557823),(1014,837758600931737658),(1020,9003002017000365547668),(1023,9003002020299303198868),(1027,95668116070537),(1037,1044961022799683748),(1040,9002984002600916123795),(1042,1040485),(1049,99517815881782),(1051,8560118009301034098824),(1055,827484),(1065,70124745022643749386526856),(1067,753715),(1073,1040492),(1082,1062978720045375657),(1083,1099007517265797316),(1086,9002826357370692771973),(1087,8560320698775009304709),(1089,3099206139966084235268),(1094,59380608049188),(1097,3959857193),(1102,10805059632),(1108,9408663734191557648528),(1119,745557),(1122,531460494117494822),(1125,6778478645),(1126,4362412064),(1127,391847256133091353),(1130,3691421732),(1134,4649079464410648657936),(1135,1941596),(1144,1099007517265797284),(1145,6174449705),(1146,4362526745),(1148,50583441154116),(1149,463904850170945558),(1150,837753097131728920),(1151,3691421737),(1152,1053968221517553861),(1153,106115086327844),(1154,125355600289829),(1155,7859128216003735101586),(1160,1810559),(1162,11073413173),(1163,74357940935341590908985522),(1166,116559507873832),(1167,74357608907455764484284594),(1178,8523710556),(1181,8188166229),(1184,1148548761762881719),(1187,50583441154068),(1191,4362584105),(1192,1053962173263904832),(1193,1053962173263806516),(1203,74356059205296692592320662),(1205,69827176546391),(1209,729669461565677652),(1219,69823350923305),(1221,4362469401),(1223,468396903650959368),(1232,999509),(1234,107),(1243,1040469),(1246,884821),(1248,4362412057),(1249,974933),(1250,827451),(1258,4362526751),(1260,9002970490152766611604),(1262,35738289045529),(1268,9003002018649968648388),(1271,65289853454972069885542553),(1283,6778429481),(1284,4362412049),(1291,91),(1312,827445),(1327,9003002016999425630355),(1330,55616823408919120069165201),(1342,9076640358562769789097),(1347,827469),(1355,396339308874874897),(1357,1941631),(1360,8449599694786998206597),(1364,974956),(1367,8523538494),(1373,396345906414428165),(1381,14832279605),(1396,99517077078056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480834 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x7840c8846502d1 0x754046810d05ee 0x77407f85d10a36 0x43633681ed02e6) (w 0x27a43e9802d06b1 0xa82016c461080a 0x2720b4c1c10506 0x6c4320409d8632)) (q (w 0xa543e1829d0346 0xfb419d812e82e7 0x285c14b81a30156 0x5ca055c26f052a) (w 0x7dc05f417384e2 0xce415240bf8aa6 0xfe01f898e8323 0x51c02082530401))) (q (q (w 0xd941048649097a 0x22fc00e837309b6 0x69430788f91412 0x1d8200ec49108b6) (w 0x2b400b404182f6 0x2e009800b02f7 0x1b4a009c0410f11 0x106399873b00fa)) (q (w 0x852005c0150015 0x98c02b401580aa 0x15e520879680ab 0x26940fb80bf0499) (w 0x111c05880bf825e 0x12720d0ca17064a 0x1e405889a503ee 0x2fa03cc3510f82)))) (q (q (q (w 0x11741928abb142e 0xbdc46687648163 0x2c439780310e32 0x111c39740b18e02) (w 0x6b20d1c0a901b2 0xbcc3aa41a18342 0x1d94018872f02e6 0x696058870102ee)) (q (w 0x1c040d281a10e31 0x2c605881770eca 0x115c248855101a1 0xb3c28141a1937a) (w 0x1c0403f86fa834b 0x720d6c07b00ee 0x7628e807d08ae 0x1bf20d8c66d0461))) (q (q (w 0x1c041768193104a 0xbec1418191054a 0xb7a0c8c1a10df2 0x5a450b86fd150e) (w 0x26942ff81970706 0x1bb40d684430e02 0x1bc417d82830322 0x6460d086f90b8e)) (q (w 0x233412a83f700a9 0x1074051804680ab 0x924150847d083e 0x674007800509e2) (w 0x171c0a181fb0dfa 0x11e14181a10df2 0x1bdc35186030985 0x3e430e81ab0aaa))))) (q (q (q (q (w 0x11c28e86fd001e 0x18c16081cb016a 0x253c18080550dda 0x9540d086f90b8e) (w 0x2b435340478506 0x2d606980c701b6 0x644374804705f5 0x110c38040478de2)) (q (w 0xb3436686ed0a0a 0x270436640db85b6 0x15437682cf0287 0x36c37480470de2) (w 0x220a023c6f1008e 0x80400d82750206 0x69c22387cd119a 0x11e02382fe8037))) (q (q (w 0xbfa00dc4d90035 0x117403c40db8526 0x3ea03cc32502ee 0x121c0998429038a) (w 0x182c48086f70a8e 0x17ac2fe85fb0c12 0x1be42e185b50b6e 0x2402840fb8342)) (q (w 0x1162028c3bf034a 0x18cc0ba865b0176 0xfc4ee81a90c76 0x24c02886cd08ba) (w 0x1a8c0e981cf0076 0x6f40e281fb0402 0x1bac2e681a1033a 0x954023851b01b6)))) (q (q (q (w 0x50a01dc6f10dd2 0x794374803b00e2 0x1bc40d086f90b86 0x10fa01dc0db0dd6) (w 0x1bc405a81bd099a 0x36c37581a10df2 0x1bc201dc03b007f 0x14601d86ed11ea)) (q (w 0xc3c18589a511b9 0x234504834b13aa 0x1bb4378804704aa 0x5a417d403b8076) (w 0x1b3401d86e905b6 0x36c375803f00a2 0xee0d086f90b86 0x1bf201fc36709b9))) (q (q (w 0x1824028c03b0aa2 0x119403a409388de 0xf1c4d2836680eb 0x137c26e81b5016b) (w 0x11c26085170342 0x24c028803b0dfa 0xec41f86fc808f 0x1bc14d403b808e)) (q (w 0x2762023c8f3034e 0x33c4f781bd0172 0x1ba402386eb01a6 0xec169802b08ca) (w 0x68437c83710b86 0x1462048084808f 0x1be0de818b09e5 0x68437c80c7120d)))))) (q (q (q (q (q (w 0x17cc05c81d0810b 0x2141658231038a 0x170c01d834700de 0x2fa037c1a10df2) (w 0x1bac049c3250166 0x285c02386cd00de 0x11e0d086f906e2 0x1b340ce80030dd1)) (q (w 0x1be405588d511fe 0x208405340038342 0xdc42e1846501a6 0x54c11f832280df) (w 0x233c15784350cfa 0x215c2cb85f30676 0x232053c60b0c1e 0x151c07c88fb0802))) (q (q (w 0x8c437540b38b86 0xd1c02386ed0006 0x72c16b40bb8076 0x9dc05982af0dd2) (w 0x82c35280bb0f5a 0x1b340f180a70926 0x1fc00186eb00de 0x68437c80470dda)) (q (w 0x269450b803b068e 0xc9409740a7885a 0xb436682f10dd6 0x17ac24385e101be) (w 0x182430786ef0e02 0x170c01d87ad10c6 0x29c37d8405142e 0x1baa016c1a10df2)))) (q (q (q (w 0x109c2668003010a 0x11c22f82e10dda 0x1014016854706e2 0x1be42e180a70df6) (w 0x2b2c37540038342 0x1bc20282b1084e 0x114436686fb06e2 0xec001844908ba)) (q (w 0xe0d086f90b86 0x1bb420280fb07a1 0x1bac380800f0df6 0x172c2e685cf0ba2) (w 0x68437c85c30096 0x6742a3811a805b 0xa023c7b70f5a 0xbc43754003805a))) (q (q (w 0xc37e803b081a 0xc4e286fc805b 0x91c33286ec8097 0xec31780030dfa) (w 0x21646586ee80df 0x1be00186fd00de 0x12e02582f10ddd 0x1be01d806f0dd6)) (q (w 0xca01dc04b0075 0x1bac042806f005a 0xb600186fd0076 0x1bf401688250e01) (w 0xb617b80038006 0xa01dc0b10dcd 0xbc0b7404b81b2 0xbe01d80030062))))) (q (q (q (q (w 0x5bc01782110e85 0x151c340402f8006 0x29042cc87970c12 0x26c3c687cd0346) (w 0xec017872f0006 0x1cbc09a80568063 0x1d0c05886e7005e 0x1e32018c0310e32)) (q (w 0xbc39780310136 0x93a02bc15d0063 0x15c3b282dd0306 0xc04d878d019a) (w 0x3a202bc02f0e5e 0x334001406f809a 0x30420489d8810b 0x29e2e18371039a))) (q (q (w 0x15c38c88ff0061 0xbe01d802f0e5e 0xc624380850845 0xa8201dc2f30005) (w 0xa02bc5c5024e 0xe3c08c40b18196 0x19b457440b3823a 0x20c11387048177)) (q (w 0xc17b870915d2 0xba041c0bb0e22 0xbdc384808301ee 0x117c30a40838006) (w 0x14405740bb880a 0x1c22028c0d30c2a 0x57c38d40c1814a 0x32e0ae873a818f)))) (q (q (q (w 0x1c42066c1310eb9 0x22a069c70900fa 0x22e16082c301ea 0xa06bc0d70005) (w 0x4dc16440d98306 0x7641a085a90816 0x18c050803901da 0x28624b80028073)) (q (w 0x36e2e18a9b01f1 0x245a076c5ed12d5 0xbd400140f98512 0x40e08586e281f7) (w 0x1c72085c02d0ec1 0x6f440d40f981f2 0xec3a84119899a 0x4be47f872a824f))) (q (q (w 0x2d2098c1970d61 0x223441f8a170046 0x8e28b85510a4e 0xb540d740b58f12) (w 0x45c04485bd0332 0x32c07b802f016a 0x2d40ad8710816b 0x169412d40b58f12)) (q (w 0x2d400780f7005e 0x50e019802e826b 0xbc04f812b0195 0x1404c80b501ee) (w 0x4c204fc0b50526 0x32a098c00f04f2 0xcc00286b10212 0x187404f87210f3e))))))) (q (q (q (q (q (q (w 0x1ec05a800f026a 0x55a084c0f7005e 0xcc03d81f30afa 0x28c14480ca82a7) (w 0xa41a8816b02a6 0xdd402d84eb004e 0x4c438882550212 0x1ec04f87210f3e)) (q (w 0x3c30e8005026a 0x9e07b802f016a 0x2d401380470e99 0x10cc25988cc804f) (w 0x45c1e8871107f6 0x173c2f9860b0196 0x52c154837d08a2 0x2d400780f7005e))) (q (q (w 0x1d340138727026a 0x9e013872701f6 0x8640bb801903f1 0x43c3b783511412) (w 0x32c01982551282 0xf74019818d0396 0x3c07b802f034e 0x2d401385c50e4e)) (q (w 0x1b7c03480ca8033 0x1c4407b802f0882 0x1b7a00cc0b50032 0x3dc017844103ce) (w 0x51439d8347019a 0x9c2e287270e9a 0x224c3884029816a 0x1c9c00c874d0052)))) (q (q (q (w 0x6605a80270b8a 0x9e07b8441005d 0x1c216800d011d 0x3dc01788a905aa) (w 0x58a003c0b50032 0xb542f181df0376 0x2992014c8a9009a 0x1ac4075800312e6)) (q (w 0x2d445480070052 0x1e16a80f7005e 0xa3414582790d61 0x2d400385bd0b56) (w 0xa606a8002800f 0x1e00380270dbd 0x6428d801b0e4d 0x2c4038401b84aa))) (q (q (w 0x33c1df86b1037a 0x262c36f801b0b8a 0x2d407b802f04aa 0x32c00c80070e22) (w 0xaac11b8146800f 0x1c0c0a6871a8033 0x1f40a382530136 0xd341a582090032)) (q (w 0x23e42cc85ef0792 0x115c3058a17137a 0x7406840198922 0x1c0c00384570922) (w 0x1c03e86d10002 0x98c32c81ee8037 0x1c6c4ea830b0496 0xf240f880190036))))) (q (q (q (q (w 0x17bc50b89bd11f2 0x1c22b84910c16 0x1c4e180070136 0x170c1d983b08033) (w 0x7606280028037 0x442013c151014d 0x1d72019c45501c6 0xa041564047800e)) (q (w 0x16e2e281e4809b 0x502034c5c5019d 0x14ac1b6408f80c6 0x28e296825e813f) (w 0x7aa028c46500a1 0x3c0e340a78a5a 0x22e031808a816b 0x61204cc0050131))) (q (q (w 0x177401940c58b86 0x32e2ff802e8067 0xba066c5e3005d 0x17f401740cf8bf6) (w 0x1ee03d802e81a3 0xba06ac62f005d 0xca40174109865e 0x44619f802e821f)) (q (w 0xba08bc331005d 0x189401741318666 0x4d624c8002805f 0xa061c0c30005) (w 0x60400140bd817a 0x4fe09f80028283 0xa064c0c90005 0x5f4001413d827a)))) (q (q (q (w 0xa406186c08007 0x1240648122828b 0x51e05087fe8093 0x106a0a5c085031d) (w 0x23f4368414d80c2 0x5fc01b41538d9e 0x1ec2da80d1019e 0x171400783d082af)) (q (w 0x5a6005895082c7 0x45e098811700e5 0x15639f80550ec1 0xba09ec13d0849) (w 0x1ab2017c14301aa 0x1cfa0b7c291051e 0x5041d14175844e 0x55c01741138226))) (q (q (w 0x5f603d8143022e 0x5c20a7c22b029d 0x253c12a81790806 0x2c4025801282e3) (w 0xf2412a824a8027 0x26844de88f90bde 0x5e645f84570922 0xa0c3a8828102e9)) (q (w 0x201c088819482ff 0x60602481230392 0x50403981110115 0x69407a88068117) (w 0x1d4207ac2cf08d2 0x4464d085f301f6 0x1194038889d0301 0x95408887890b8e)))))) (q (q (q (q (q (w 0x1c5402a8009059e 0x1d420c0c3470026 0x60e38a80fb130e 0x1540c180cd0301) (w 0x5d202ac715068e 0x15407d875100ea 0x5760ae873e80eb 0x1d43ec80cd02e9)) (q (w 0x69203ac0fb0ea2 0x11a400882050226 0x21f40dc869d01d6 0x1a008c2db0542) (w 0x89c3a840078222 0x171c00880fb0e7e 0x4c02a8075000e 0x86a003c17f068e))) (q (q (w 0xc1c2a6855304b2 0x1eb450b83510472 0x1b8c008c1770f82 0x42c00380fb0ea2) (w 0x4e04e8750800f 0x1c39580950e7d 0x26c39540558f12 0x1c0974075800e)) (q (w 0xc040378116812b 0x1c5416e826506ae 0x1cac06c80d5012a 0x1d82037c085000e) (w 0x1cfc02a806f02ba 0x15405586e280ab 0x15639f80070e56 0x1c39580350ec1)))) (q (q (q (w 0x1cac01d801280df 0x1cfc02a806f000e 0x24140b887148027 0x1d4202ac0070e56) (w 0x1be482803b0f6e 0x1543b080070e56 0x29f40ed875080ab 0xd441a6807304b2)) (q (w 0x3340b581410006 0x1e437189a505aa 0x1cac3b080550026 0xb54042824f000e) (w 0x1cac3b080790dc6 0x1e2402a8013000e 0x5cc093400380ea 0x154001802b0dc6))) (q (q (w 0xe00980070e56 0x1bc00180f70ec1 0xa02ac0070e56 0xac081406f81ee) (w 0xc02a806f0ec2 0xe00980070e56 0x1840a683d302f9 0x20c381400781aa)) (q (w 0xa6014817a8027 0x4a02ac15b0005 0x18401e401380f2 0x344067800a80df) (w 0x1d600c80c080e7 0xc04ac5511379 0x183420b40ab808e 0x1c0c0d9855108ca))))) (q (q (q (q (w 0x15400186cf0156 0x2b2055c0550106 0x1c22056c01d01ae 0x4e05580550026) (w 0x5a2014c0c30051 0x26f402340558142 0x30e0db86d28157 0x1fe409a80a10015)) (q (w 0x10c2d385bb015a 0x23c044803d056a 0x11c07f806b0286 0x31a005c0cd00fa) (w 0x119409e40018002 0x15440c3404381e6 0x1f60018a410e3e 0x10a000ca410001))) (q (q (w 0x25402385c7071a 0x1f400082db0162 0x57a000c0130006 0x290436840438cca) (w 0x1e438d400b8016 0x124c01f40898da6 0x183c0da85f10bde 0x130428b874b0c12)) (q (w 0x104402180890016 0x109a005c5510032 0x101422f818d020e 0x1eb409c403f8b8e) (w 0x165c0b040438526 0x13439e860902da 0xd44180825104b2 0x2aa40bb87c10f5a)))) (q (q (q (w 0xfc021c7a10086 0x1044011804b0286 0x154400581590156 0x4c001807d0002) (w 0x2e42980148003 0xd5a009c28506b1 0x99406a85310016 0x5601680008017)) (q (w 0xc20689c50611 0x1cea00ac0150002 0x1a011c7110056 0x1ec017813104c2) (w 0x994096403f8286 0xfc0658143000e 0xfe00180150002 0x136065810f005d))) (q (q (w 0xfe0018a07007d 0x1f601d87ad0e39 0x2714026c04d0e39 0x5403d80010006) (w 0x6000802d007e 0x200ac5d10185 0x6001855110c6 0x5a001c1350335)) (q (w 0x3c200bc0d7003a 0x135c000401d8096 0x17043018952807f 0x21fc178816f123e) (w 0x1c0a047c0010b86 0x1dc047409595d2 0xb4394871d080a 0x6c03f8115012a)))))))) (q (q (q (q (q (q (q (w 0x23e000800f000a 0x3540be82690299 0x17404780958286 0x400780050036) (w 0x5bc00e8aa080bb 0x284301812501be 0x47c38e809912a6 0x1fc394840500ee)) (q (w 0x3c002801b0b86 0x6c04a408f8002 0x256000800f000a 0xb40fa871b011e) (w 0x2704052405d80ba 0x26606d8000811f 0x2963d688f50e89 0x20cc02180730249))) (q (q (w 0x3ec1bb80a50e66 0x70417c84f10a8e 0x3c2e1806d10fe 0x1c12021c00101fe) (w 0x23c021870911ea 0x10e02e80c70132 0x1b6000800511e1 0xdc2e084090311)) (q (w 0x140a1801b02ae 0x403d800f0b86 0x344067895280e7 0x170c488814a811f) (w 0x1c6c000807f0e52 0x9e0138000814b 0x1b4406380a50129 0x231436a40a58086)))) (q (q (q (w 0x1cc01e82830396 0x5403d80050286 0x3c0eb86d70da6 0x1402840158002) (w 0x17400a803d8002 0x3e200ac043014a 0x151c07287ad080e 0xdc4233810510ee)) (q (w 0x3c00d80630b86 0xb9c002c001000a 0x3dc38f4043802a 0x50c095800480a3) (w 0x5402180510002 0x10e2e18000800b 0x2028c52f0001 0x1714000405d86e2))) (q (q (w 0x2960e0800080e7 0x2055c4cb0001 0x13b400040ad899a 0x31e27580008187) (w 0xda2067c3790001 0x14ac000403f807e 0x35e0de800081a3 0x206dc1c50001)) (q (w 0x13c400040df8386 0x3c6099800081d7 0x2079c7710001 0xac400040f990ea) (w 0x40e340800081ff 0x2083c6c30001 0xedc0004025804a 0x16e02d80008217))))) (q (q (q (q (w 0x2087c1370001 0x2bc00041118236 0x4160828000815f 0x2007c00f0001) (w 0xb84000411385f2 0x1a60348000822f 0x208dc8770001 0xf0400041258276)) (q (w 0x4b60a48000824f 0x2022c0450001 0x28c000412f82ca 0x4ae09580008147) (w 0x2053c0a70001 0x19c0004087810e 0x4c6233800080cf 0x2099c4370001))) (q (q (w 0x59c000406580ca 0x3160628000826f 0x205ac0b50001 0x2ec000413982a2) (w 0x15e02b80008177 0x208cc1190001 0x6c00040398072 0x27e04f80008037)) (q (w 0x209dc1630001 0xb4002400186be 0x33c06d80ea827b 0x297c0df40cf8086) (w 0x4ec040835d08f2 0x46408d80b902d2 0xa04031804300ba 0x3c03080cf0036)))) (q (q (q (w 0x54002813d007a 0x5654d80f0800b 0x10c43185470221 0xf40ce8902807b) (w 0x2a6c089403d800a 0x1ccc06089150086 0x1401e81d700f2 0x52c01a875e8103)) (q (w 0xeba01ac0430142 0x10c00a803500da 0xf448a807f001e 0x1cca00ac081000a) (w 0x5601e801501ee 0x1b3a01aca170125 0x254399403d91fe 0x5408289150112))) (q (q (w 0x1b4a00ac0050526 0xd4002406d81c2 0x2060a1812a80ff 0x2d40ab40898182) (w 0x3540a18061005e 0x52049c0630212 0x5c2040c0990102 0x20404ac6cf034e)) (q (w 0x10c03f80930dae 0x160028099002a 0x1194098803111bd 0x482002c00500ba) (w 0x1b7a00ac06d006a 0x47a018c09b006a 0x1c6c03b800f00c2 0x26dc094406d8e3a)))))) (q (q (q (q (q (w 0x1cec04e874c80ef 0xec002806d136e 0x1b6016800500ee 0x1de00289b7008d) (w 0xbac3a6406d80da 0x7c05f80970076 0x9bc50b8297052a 0x13200fc0050e4e)) (q (w 0x7c04d807b0cda 0x26c38d401f80da 0x7e002801f0e76 0x5f201fc683007d) (w 0x354003810b04d2 0x7a003c0610286 0x13d449d401f805a 0xd842a384570922))) (q (q (w 0x31a026c0eb0186 0x2dc023407f80c2 0x64399871f04de 0x132040c01f000a) (w 0x2940028047001e 0x204039801f00d6 0x1ae0bc8706809b 0x17440e588c501f6)) (q (w 0x3c0a1806e8127 0x11c036809300f6 0x7c0608081000a 0x3ec02f404d809a) (w 0x1400f8047009a 0x55438f401f8102 0xa60148144809b 0x17e39387c50e21)))) (q (q (q (w 0x4da036c03b00ed 0x7c02f85ed05a2 0x1b42e5800500ee 0x32c017405f936e) (w 0x424031866d0e3a 0xc2017c0050e4e 0x7c02f802f000a 0xc606986ce805f)) (q (w 0x17c00f80190111 0x1ca2017c005005e 0x18c007803900b2 0x1439385ed00c2) (w 0x67a02cc02f003e 0x3744b380b30192 0x2abc1be8301078a 0x1144076855b006e))) (q (q (w 0x18c002800f0f0e 0xe406c801f05a6 0x247201cc061003e 0x1244015800511e6) (w 0x164017801f0072 0x14c0964007800e 0x1400380748057 0x1e00f802f0056)) (q (w 0xbe003802d00ed 0x151c47c836100fd 0x3c0738491137a 0xb4002804700e6) (w 0x3d41ad4005800e 0x22c0a18061006e 0x18c00780c10012 0x1a4167802f0502))))) (q (q (q (q (w 0xb403880d70056 0x1cc00f80050162 0x37c05c4005800e 0x2ea003c12f0852) (w 0x1a004c7a1002e 0x1e032805d0086 0x3e043803505dd 0x1f2004c45d0011)) (q (w 0x2844a980f90a8e 0x19400e8007026a 0x8ea007c05d001e 0x2a5c47d84a50486) (w 0x75404680e30066 0x1b443818729021a 0x1b4a00fc0050e36 0x5400f8035007a))) (q (q (w 0x3fc09f80ba802b 0x560078347002a 0x11743d0806705dd 0x43c08b4015802a) (w 0x16ec20380b9003f 0x24d42a9814e8057 0x142e685ed0946 0xa3400f8348805f)) (q (w 0xbc066808f01e6 0x2844a980ab0a66 0xac2148487026a 0x10c00e80bb0e52) (w 0x54a004c00900ba 0x2400ec03b006a 0x1f42a381168013 0x54004801d015a)))) (q (q (q (w 0x1c9a004c02d001e 0xb400486df006a 0x17cc05b871c8013 0x1c72007c9a10b32) (w 0x26c004803b0cda 0x312004c02d0012 0x40c08d87670912 0x10c02e8465010a)) (q (w 0x1ac405e80e8802b 0x2c09288370632 0x994393873b0e9a 0x36401382dd00a6) (w 0x392005c00501a2 0x6c057811b028e 0x17423280850272 0x34400587110086))) (q (q (w 0xcac160400b8076 0x3bc027880703d2 0x47409185bf0172 0x2144ec84890092) (w 0x8c021805d08ca 0x36400582a305a6 0x5606880148017 0xec00a87c50e4d)) (q (w 0xec007400b8016 0x2601680090016 0x2e246803f070d 0x3e00480350e3d) (w 0x24060401b81ee 0x2400d81d6803b 0x11c04d804c8037 0x1ccc08a8230803f))))))) (q (q (q (q (w 0x304004804b00b6 0x8e07b80090036 0x104083802900b5 0x8c4431839f0a8e) (w 0x14401180f7008e 0x402013c0090036 0x9c018801b01f6 0x15200dc0090046)) (q (w 0x2940048133013e 0x1b5c007804b0146 0x2406080090086 0x1b5c0d8800e8047) (w 0x3e0048023008e 0x116424380a9000d 0x94412c816d01fa 0x23341a880110e06))) (q (q (w 0x5dc3e0815f142e 0x3c00d807908ba 0xc00340118012 0x174032811b002e) (w 0x4402880178086 0x6c00886d1012a 0x46004801f001e 0x121c00880070105)) (q (w 0xd44128825901fa 0x12c3e08a17119a 0x1e008800f02ee 0x46c09380030851) (w 0x3440068017004a 0x12c039805d0176 0xe00380050022 0x23e44a380210015)))) (q (q (q (w 0x2400180470922 0x54001c00301ce 0x15c00980ea800f 0x29402882db0002) (w 0x140018045014e 0x1c00480468003 0x2438f809b0017 0x2400380188013)) (q (w 0x26336800a800f 0x1600180910009 0xa006c0690005 0x2c4001400f80e2) (w 0x2e035800a8007 0x1cc0fa80030001 0x3ec0034001800e 0x4e000801c8023))) (q (w 0x4004800b0e61 0x1fb2005c0130022 0x3dc06680050012 0x3400780d701f6) (w 0x1cc00180130016 0x1000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h22 h28 h33 h48 h56 h58 h60 h62 h64 h94 h100 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480834 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z996 u28 28) u148 148),(R u57 Z2076 57),(R u121 Z3149 121)⟩,⟨(R u7 Z344 7),(R u121 Z1265 121),(R u101 Z2320 101),Z3632⟩,⟨Z551,Z1553,(R Z2615 u179 179),(R Z3979 u14 14)⟩,⟨Z795,(R u100 Z1799 100),(R u120 Z2903 120),Z4123⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1072 u69 69) u86 86),Z2164,Z3251⟩,⟨(R Z410 u137 137),Z1338,(R u48 Z2385 48),Z3821⟩,⟨Z597,Z1574,(R u100 Z2676 100),Z4021⟩,⟨Z866,(R u100 Z1869 100),(R (R (R u57 Z2929 57) u58 58) u185 185),Z866⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),(R u7 Z1148 7),Z2218,Z3327⟩,⟨Z470,Z1389,(R u57 Z2490 57),Z3920⟩,⟨(R u94 Z698 94),Z1598,(R u101 Z2738 101),Z4045⟩,⟨Z905,(R u37 Z1906 37),(R u121 Z2945 121),Z905⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u120 Z1217 120),Z2253,Z3420⟩,⟨Z499,(R Z1445 u124 124),(R (R Z2565 u58 58) u178 178),Z3952⟩,⟨(R u71 Z746 71),Z1712,(R Z2829 u56 56),Z4073⟩,⟨Z947,(R u37 (R u7 Z1962 7) 37),(R u121 Z3037 121),Z947⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1004,(R u121 Z2100 121),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z367 71),(R u121 Z1274 121),(R u48 Z2330 48),Z3651⟩,⟨(R (R Z571 u28 28) u140 140),Z1557,Z2641,Z3984⟩,⟨(R Z809 u112 112),(R u100 Z1847 100),(R u120 Z2909 120),Z4134⟩⟩,⟨⟨(R u65 Z67 65),(R u22 Z1083 22),Z2168,Z3261⟩,⟨Z440,(R (R Z1362 u28 28) u155 155),Z2420,Z3854⟩,⟨Z626,Z1583,(R u100 Z2683 100),Z4026⟩,⟨(R u22 Z876 22),(R u37 Z1880 37),(R u121 Z2933 121),(R u22 Z876 22)⟩⟩,⟨⟨(R u100 Z182 100),(R u71 Z1171 71),Z2223,Z3353⟩,⟨Z477,Z1393,(R u121 Z2516 121),Z3930⟩,⟨(R u7 Z713 7),Z1614,(R u62 Z2758 62),Z4054⟩,⟨(R Z913 u86 86),(R u37 Z1911 37),Z2999,(R Z913 u86 86)⟩⟩,⟨⟨(R u71 Z322 71),(R u120 Z1228 120),Z2276,Z3430⟩,⟨Z520,(R (R Z1470 u30 30) u157 157),Z2586,(R Z3960 u14 14)⟩,⟨Z754,(R (R Z1735 u33 33) u36 36),(R u120 Z2837 120),Z4084⟩,⟨Z954,(R u101 (R u71 Z1988 71) 101),(R u121 Z3041 121),Z954⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1019,Z2117,Z3211⟩,⟨Z386,(R u121 Z1280 121),(R u62 (R u48 Z2341 48) 62),Z3666⟩,⟨Z577,Z1562,Z2645,Z3990⟩,⟨(R u65 Z840 65),(R u100 Z1855 100),(R u57 Z2921 57),Z4142⟩⟩,⟨⟨Z87,(R (R (R u22 Z1100 22) u30 30) u150 150),Z2185,(R (R (R Z3313 u112 112) u124 124) u126 126)⟩,⟨Z454,(R (R Z1366 u28 28) u155 155),(R Z2432 u112 112),(R Z3898 u14 14)⟩,⟨Z632,Z1588,(R u120 (R u100 Z2692 100) 120),Z4034⟩,⟨(R u22 Z881 22),(R u101 Z1891 101),(R u121 Z2937 121),(R u22 Z881 22)⟩⟩,⟨⟨(R u100 Z186 100),(R u22 Z1184 22),(R u60 (R u48 Z2229 48) 60),Z3384⟩,⟨Z481,Z1425,(R u121 Z2529 121),Z3942⟩,⟨(R u7 Z722 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u62 (R u22 Z2771 22) 62),Z4059⟩,⟨Z922,(R u101 Z1933 101),(R u60 (R u57 Z3003 57) 60),Z922⟩⟩,⟨⟨(R u71 Z332 71),(R u57 Z1242 57),(R u37 Z2285 37),Z3469⟩,⟨Z526,(R u94 Z1527 94),Z2591,(R Z3965 u14 14)⟩,⟨(R u48 Z768 48),(R u100 Z1752 100),Z2858,Z4094⟩,⟨Z966,Z2011,(R u62 (R u57 Z3111 57) 62),Z966⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1023,Z2145,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u1 Z395 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2373,Z3696⟩,⟨Z593,Z1566,Z2651,Z3998⟩,⟨(R u65 Z853 65),(R u100 Z1865 100),(R u57 Z2925 57),Z4161⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1137 7),(R Z2195 u171 171),Z3321⟩,⟨(R Z462 u14 14),Z1381,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3908⟩,⟨(R u94 Z686 94),Z1592,(R u37 Z2710 37),Z4040⟩,⟨Z892,(R u101 Z1898 101),(R u121 Z2941 121),Z892⟩⟩,⟨⟨(R u7 Z304 7),(R u22 Z1196 22),(R u48 Z2236 48),Z3390⟩,⟨Z485,Z1432,Z2548,Z3947⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1692 65) 101),(R (R Z2804 u86 86) u126 126),Z4068⟩,⟨Z935,(R u101 Z1938 101),(R u57 Z3013 57),Z935⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1250 57),(R u101 Z2310 101),Z3609⟩,⟨Z538,(R (R u94 (R Z1548 u86 86) 94) u126 126),Z2600,(R Z3971 u14 14)⟩,⟨(R u48 Z778 48),Z1758,(R u120 Z2893 120),Z4116⟩,⟨(R (R Z991 u28 28) u148 148),(R u120 (R u100 Z2056 100) 120),(R u57 Z3118 57),(R (R Z991 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z997,(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨(R u71 Z363 71),(R u121 Z1268 121),(R u101 Z2322 101),Z3635⟩,⟨Z557,Z1554,(R Z2616 u179 179),Z3981⟩,⟨Z796,Z1817,(R u120 Z2906 120),Z4130⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1073 u69 69) u86 86),Z2165,Z3258⟩,⟨(R u65 Z415 65),Z1341,(R u48 Z2388 48),Z3823⟩,⟨Z598,Z1577,Z2677,Z4023⟩,⟨(R u22 Z869 22),(R u100 Z1870 100),(R u121 Z2930 121),(R u22 Z869 22)⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R u7 Z1149 7),Z2219,Z3328⟩,⟨Z472,Z1390,(R u57 Z2493 57),Z3922⟩,⟨Z700,Z1600,(R u101 Z2740 101),Z4049⟩,⟨Z906,(R u37 Z1907 37),(R u121 Z2980 121),Z906⟩⟩,⟨⟨(R u71 Z319 71),Z1225,(R u100 Z2258 100),Z3424⟩,⟨Z503,(R Z1446 u124 124),(R (R Z2566 u58 58) u178 178),Z3954⟩,⟨(R u71 Z748 71),Z1729,(R Z2830 u56 56),Z4074⟩,⟨Z948,(R u37 (R u7 Z1971 7) 37),(R u121 Z3038 121),Z948⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1007,(R u121 Z2102 121),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z368 71),(R u121 Z1276 121),(R u62 (R u48 Z2332 48) 62),Z3661⟩,⟨(R (R Z572 u28 28) u140 140),Z1558,Z2642,Z3986⟩,⟨(R u1 Z814 1),(R u100 Z1848 100),(R u120 Z2910 120),Z4135⟩⟩,⟨⟨(R u65 Z69 65),(R u22 Z1089 22),Z2169,Z3262⟩,⟨Z443,(R (R Z1363 u28 28) u155 155),Z2424,Z3866⟩,⟨Z628,Z1584,(R u120 (R u100 Z2685 100) 120),Z4028⟩,⟨(R u22 Z877 22),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z2934 121),(R u22 Z877 22)⟩⟩,⟨⟨(R u100 Z183 100),(R u71 Z1172 71),(R u48 Z2224 48),Z3372⟩,⟨Z478,Z1421,(R u121 Z2519 121),Z3938⟩,⟨(R u7 Z714 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u22 Z2760 22),Z4055⟩,⟨Z917,(R u37 Z1913 37),(R u60 (R u57 Z3000 57) 60),Z917⟩⟩,⟨⟨(R u71 Z327 71),(R Z1229 u86 86),(R u37 Z2278 37),Z3443⟩,⟨Z522,(R (R Z1472 u30 30) u157 157),Z2588,(R Z3962 u14 14)⟩,⟨Z758,(R u100 Z1749 100),(R u120 Z2841 120),Z4086⟩,⟨Z958,(R u101 (R u71 Z1997 71) 101),Z3105,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1020,(R (R Z2138 u58 58) u170 170),Z3226⟩,⟨Z387,Z1288,(R u62 (R u48 Z2343 48) 62),Z3668⟩,⟨Z579,Z1563,Z2646,Z3991⟩,⟨(R u65 Z843 65),(R u100 Z1858 100),(R u57 Z2922 57),Z4146⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1129,(R Z2191 u171 171),Z3317⟩,⟨Z455,Z1373,(R u48 Z2439 48),Z3900⟩,⟨Z637,Z1589,Z2700,Z4035⟩,⟨(R u22 Z882 22),(R u101 Z1892 101),(R u121 Z2938 121),(R u22 Z882 22)⟩⟩,⟨⟨(R u100 Z187 100),Z1187,(R u48 Z2230 48),Z3385⟩,⟨Z482,Z1426,(R u121 Z2532 121),Z3943⟩,⟨(R u7 Z725 7),(R u94 Z1634 94),(R u62 (R u22 Z2773 22) 62),Z4060⟩,⟨Z924,(R u101 Z1934 101),(R u57 Z3010 57),Z924⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1244 57),(R u37 Z2291 37),Z3501⟩,⟨Z529,(R u94 Z1529 94),Z2592,(R Z3967 u14 14)⟩,⟨Z775,(R u100 Z1753 100),(R u120 Z2887 120),Z4102⟩,⟨Z969,(R (R Z2034 u36 36) u56 56),(R u62 (R u57 Z3112 57) 62),Z969⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u22 Z1028 22),Z2148,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u1 Z396 1),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2379 u112 112) u126 126),Z3756⟩,⟨Z594,Z1569,(R u60 Z2656 60),Z4017⟩,⟨Z859,(R u100 Z1866 100),(R u57 Z2926 57),Z859⟩⟩,⟨⟨Z141,(R u7 Z1139 7),Z2201,Z3322⟩,⟨(R Z465 u14 14),Z1384,(R (R (R u48 Z2460 48) u64 64) u176 176),Z3910⟩,⟨(R u94 Z690 94),Z1594,(R u37 Z2712 37),Z4041⟩,⟨Z894,(R u101 Z1899 101),(R u121 Z2942 121),Z894⟩⟩,⟨⟨(R u7 Z306 7),Z1199,(R u60 Z2239 60),Z3412⟩,⟨Z486,Z1434,Z2560,Z3949⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1698 65) 101),Z2806,Z4069⟩,⟨(R Z940 u3 3),(R u101 Z1939 101),(R u57 Z3014 57),(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1251 57),(R u101 Z2313 101),Z3610⟩,⟨Z540,(R (R u94 (R Z1550 u86 86) 94) u126 126),Z2604,(R Z3972 u14 14)⟩,⟨(R Z779 u14 14),Z1763,(R u120 Z2896 120),Z4120⟩,⟨(R (R Z992 u28 28) u148 148),Z2064,(R u121 Z3142 121),(R (R Z992 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z999,(R u121 Z2093 121),(R u62 Z3166 62)⟩,⟨(R u71 Z365 71),(R u121 Z1270 121),Z2325,Z3644⟩,⟨(R (R Z569 u28 28) u140 140),Z1555,(R Z2618 u179 179),Z3982⟩,⟨Z801,(R u100 Z1845 100),(R u120 Z2907 120),Z4131⟩⟩,⟨⟨(R u65 Z63 65),(R u22 Z1077 22),Z2166,Z3259⟩,⟨(R u65 Z424 65),Z1352,(R u48 Z2389 48),Z3824⟩,⟨(R (R Z621 u5 5) u14 14),Z1579,(R u120 (R u100 Z2679 100) 120),Z4024⟩,⟨Z873,(R u37 Z1873 37),(R u121 Z2931 121),Z873⟩⟩,⟨⟨(R u100 Z180 100),(R u71 Z1161 71),Z2220,Z3351⟩,⟨Z473,Z1391,(R u57 Z2499 57),Z3924⟩,⟨Z705,Z1603,Z2748,Z4050⟩,⟨Z910,(R u37 Z1908 37),(R u121 Z2981 121),Z910⟩⟩,⟨⟨(R u71 Z320 71),(R u120 Z1226 120),(R u100 Z2264 100),Z3425⟩,⟨Z512,Z1447,(R (R Z2567 u58 58) u178 178),Z3955⟩,⟨(R u71 Z749 71),Z1732,(R u120 Z2833 120),Z4078⟩,⟨Z950,(R u37 (R u7 Z1973 7) 37),(R u121 Z3039 121),Z950⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1017,(R u121 Z2106 121),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R u71 Z369 71),(R u121 Z1277 121),(R u62 Z2335 62),Z3663⟩,⟨Z575,Z1559,Z2643,Z3988⟩,⟨(R u1 Z817 1),(R u100 Z1852 100),(R u120 Z2911 120),Z4139⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R u22 Z1097 22) u30 30) u150 150),Z2170,Z3263⟩,⟨Z444,(R (R Z1364 u28 28) u155 155),Z2427,Z3868⟩,⟨Z629,Z1585,(R u120 Z2686 120),Z4029⟩,⟨Z878,(R u101 Z1889 101),(R u121 Z2935 121),Z878⟩⟩,⟨⟨Z184,(R u71 Z1174 71),(R u60 Z2226 60),Z3373⟩,⟨Z479,Z1422,(R u121 Z2523 121),(R Z3939 u14 14)⟩,⟨(R u7 Z716 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u62 (R u22 Z2762 22) 62),Z4056⟩,⟨Z919,(R u37 Z1915 37),(R u60 (R u57 Z3001 57) 60),Z919⟩⟩,⟨⟨(R u71 Z328 71),Z1235,(R u37 Z2281 37),Z3445⟩,⟨Z523,(R u94 Z1477 94),Z2589,(R Z3963 u14 14)⟩,⟨Z764,(R u100 Z1750 100),Z2843,Z4088⟩,⟨Z961,(R u101 (R u71 Z1999 71) 101),(R u62 (R u57 Z3106 57) 62),Z961⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1021,(R (R Z2140 u58 58) u170 170),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u1 Z389 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u62 Z2346 62),Z3670⟩,⟨Z581,Z1564,Z2647,Z3993⟩,⟨(R u65 Z845 65),(R u100 Z1859 100),(R u57 Z2923 57),Z4153⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1132 7),(R Z2193 u171 171),Z3318⟩,⟨Z456,Z1375,(R u48 Z2448 48),Z3904⟩,⟨(R Z651 u69 69),Z1590,(R u37 Z2703 37),Z4037⟩,⟨(R u22 Z883 22),(R u101 Z1895 101),(R u121 Z2939 121),(R u22 Z883 22)⟩⟩,⟨⟨Z188,(R u22 Z1193 22),(R u60 Z2233 60),Z3386⟩,⟨Z483,Z1428,Z2537,Z3944⟩,⟨(R u71 Z733 71),(R u94 Z1647 94),(R u120 Z2780 120),Z4064⟩,⟨Z926,(R u101 Z1936 101),(R u57 Z3011 57),Z926⟩⟩,⟨⟨Z334,(R u57 Z1245 57),(R u101 Z2304 101),Z3506⟩,⟨Z531,(R u94 Z1532 94),Z2593,(R Z3969 u14 14)⟩,⟨(R u48 Z776 48),(R u100 Z1754 100),(R u120 Z2890 120),Z4114⟩,⟨Z970,(R u120 (R u100 Z2049 100) 120),(R u57 Z3116 57),Z970⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1060,Z2152,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u1 Z398 1),(R u94 Z1325 94),Z2382,Z3773⟩,⟨Z595,Z1571,(R u60 Z2662 60),Z4018⟩,⟨Z864,(R u100 Z1867 100),(R u57 Z2927 57),Z864⟩⟩,⟨⟨Z155,(R u7 Z1143 7),Z2214,Z3323⟩,⟨Z467,Z1387,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3914⟩,⟨(R u94 Z694 94),Z1595,(R u37 Z2716 37),Z4042⟩,⟨Z899,(R u101 Z1901 101),(R u121 Z2943 121),Z899⟩⟩,⟨⟨(R u7 Z315 7),Z1213,(R u60 (R u48 Z2242 48) 60),Z3415⟩,⟨Z493,Z1437,(R (R Z2562 u58 58) u178 178),Z3950⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1703 65) 101),Z2817,Z4070⟩,⟨Z944,(R u101 Z1941 101),(R u57 Z3015 57),Z944⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z1253 57),(R u101 Z2316 101),Z3612⟩,⟨Z541,(R (R u94 (R Z1551 u86 86) 94) u126 126),Z2606,(R Z3974 u14 14)⟩,⟨Z785,Z1765,(R u120 Z2899 120),Z4121⟩,⟨(R (R Z994 u28 28) u148 148),(R u57 Z2067 57),(R u121 Z3143 121),(R (R Z994 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1000,(R u121 Z2096 121),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z366 71),(R u121 Z1271 121),Z2329,Z3645⟩,⟨(R (R Z570 u28 28) u140 140),Z1556,(R Z2620 u179 179),Z3983⟩,⟨(R Z808 u112 112),(R u100 Z1846 100),(R u120 Z2908 120),Z4132⟩⟩,⟨⟨(R u65 Z64 65),(R u22 Z1080 22),Z2167,Z3260⟩,⟨Z436,Z1353,(R u48 Z2392 48),Z3825⟩,⟨(R (R Z623 u5 5) u14 14),Z1580,(R u120 Z2680 120),Z4025⟩,⟨(R u22 Z875 22),(R u37 Z1879 37),(R u121 Z2932 121),(R u22 Z875 22)⟩⟩,⟨⟨Z181,(R u71 Z1163 71),Z2221,Z3352⟩,⟨Z476,Z1392,(R Z2511 u33 33),Z3928⟩,⟨(R u7 Z707 7),Z1606,Z2753,Z4052⟩,⟨(R Z911 u86 86),(R u37 Z1910 37),(R u121 Z2982 121),(R Z911 u86 86)⟩⟩,⟨⟨(R u71 Z321 71),(R u120 Z1227 120),(R (R Z2272 u112 112) u124 124),Z3427⟩,⟨(R Z514 u3 3),(R (R Z1469 u30 30) u157 157),Z2577,Z3959⟩,⟨(R u71 Z751 71),(R (R Z1734 u33 33) u36 36),(R u120 Z2834 120),Z4083⟩,⟨Z952,(R u37 (R u7 Z1974 7) 37),(R u121 Z3040 121),Z952⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1018,(R u121 Z2109 121),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z370 71),(R u121 Z1279 121),(R u48 Z2340 48),Z3665⟩,⟨Z576,Z1560,Z2644,Z3989⟩,⟨(R u1 Z823 1),(R u100 Z1853 100),(R u57 Z2919 57),Z4141⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R u22 Z1098 22) u30 30) u150 150),Z2181,(R u120 Z3299 120)⟩,⟨Z450,(R (R Z1365 u28 28) u155 155),(R Z2430 u112 112),Z3896⟩,⟨Z631,Z1586,(R u100 Z2689 100),Z4033⟩,⟨Z879,(R u101 Z1890 101),(R u121 Z2936 121),Z879⟩⟩,⟨⟨(R u100 Z185 100),Z1182,Z2227,Z3382⟩,⟨Z480,Z1423,(R u121 Z2525 121),Z3940⟩,⟨(R u7 Z720 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u62 Z2770 62),Z4057⟩,⟨Z921,(R u101 Z1932 101),(R u60 (R u57 Z3002 57) 60),Z921⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1239 57),(R u37 Z2284 37),Z3449⟩,⟨Z525,Z1499,Z2590,(R Z3964 u14 14)⟩,⟨(R u48 Z765 48),(R u100 Z1751 100),Z2850,Z4092⟩,⟨Z964,(R u101 (R u71 Z2000 71) 101),(R u62 (R u57 Z3110 57) 62),Z964⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1022,(R (R Z2141 u58 58) u170 170),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u1 Z392 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2362,Z3689⟩,⟨Z591,Z1565,(R u60 Z2649 60),Z3994⟩,⟨(R u65 Z847 65),(R u100 Z1864 100),(R u57 Z2924 57),Z4157⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1135 7),(R Z2194 u171 171),Z3319⟩,⟨Z460,Z1379,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3906⟩,⟨(R u94 Z681 94),Z1591,(R u37 Z2706 37),Z4039⟩,⟨Z884,(R u101 Z1896 101),(R u121 Z2940 121),Z884⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u22 Z1194 22),(R u60 (R u48 Z2235 48) 60),Z3388⟩,⟨Z484,Z1431,Z2541,Z3945⟩,⟨(R u71 Z736 71),Z1657,(R u120 Z2791 120),Z4066⟩,⟨Z932,(R u101 Z1937 101),(R u57 Z3012 57),Z932⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1248 57),(R u101 Z2307 101),Z3608⟩,⟨Z535,(R u94 Z1538 94),Z2594,(R Z3970 u14 14)⟩,⟨(R u48 Z777 48),Z1755,(R u120 Z2892 120),Z4115⟩,⟨Z971,(R u100 Z2050 100),(R u57 Z3117 57),Z971⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1070 u69 69) u86 86),Z2161,Z3246⟩,⟨(R u1 Z401 1),(R u94 Z1331 94),(R u48 Z2383 48),Z3820⟩,⟨Z596,Z1572,(R u120 Z2674 120),Z4019⟩,⟨(R u22 Z865 22),(R u100 Z1868 100),(R u57 Z2928 57),(R u22 Z865 22)⟩⟩,⟨⟨Z158,(R u7 Z1146 7),Z2217,Z3324⟩,⟨Z469,Z1388,Z2488,Z3919⟩,⟨(R u94 Z697 94),Z1597,(R u101 Z2729 101),Z4044⟩,⟨Z904,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121),Z904⟩⟩,⟨⟨(R u7 Z316 7),(R u120 Z1215 120),(R u100 Z2251 100),Z3417⟩,⟨Z496,(R Z1442 u124 124),(R (R Z2563 u58 58) u178 178),Z3951⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1704 65) 101),Z2824,Z4071⟩,⟨Z945,Z1958,(R u121 Z3036 121),Z945⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z1254 57),(R u101 Z2317 101),Z3613⟩,⟨Z546,(R (R u94 (R Z1552 u86 86) 94) u126 126),Z2613,(R Z3975 u14 14)⟩,⟨Z790,(R (R (R Z1788 u3 3) u33 33) u36 36),(R u120 Z2900 120),Z4122⟩,⟨(R (R Z995 u28 28) u148 148),(R u57 Z2074 57),(R u121 Z3144 121),(R (R Z995 u28 28) u148 148)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
