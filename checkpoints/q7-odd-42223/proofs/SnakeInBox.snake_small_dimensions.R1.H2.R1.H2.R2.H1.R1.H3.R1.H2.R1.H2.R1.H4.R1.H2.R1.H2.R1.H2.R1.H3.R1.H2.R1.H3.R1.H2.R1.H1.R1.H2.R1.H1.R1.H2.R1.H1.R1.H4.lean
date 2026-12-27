import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2469771 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277151) (lf 57349) (lf 57349)) (lf 99517413499043) (lf 565315) (lf 56631493189671)) (node (node (lf 7379382255801213173892) (lf 117657945423896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1400875) (lf 1794255) (lf 16980484301)) (node (node (lf 47832447000599) (lf 105565330604086) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 4353827965996922093590) (lf 17114783975)) (node (node (lf 6375596055) (lf 138552827412566) (lf 6375596055) (lf 6375596055)) (lf 12819194011) (lf 69825364451415) (lf 3326211))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 8412526040113556504708) (lf 15369576645) (lf 9076870067985174806694)) (node (node (lf 385055) (lf 14362574934) (lf 385055) (lf 385055)) (lf 8707655931444491223180) (lf 13758931085) (lf 17114718383)) (node (node (lf 7895918115861830975622) (lf 13893107776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 32988906012708) (lf 5973401673) (lf 17114816747)) (node (lf 53328528793625) (lf 69823350956087) (lf 9371950412022486253726) (lf 3277077))) (node (node (node (lf 13221798021) (lf 1597447) (lf 13221798021) (lf 13221798021)) (lf 127005338443943) (lf 1646665) (lf 15638257833)) (node (node (lf 5435957257) (lf 123156577386536) (lf 5435957257) (lf 5435957257)) (lf 11745452199) (lf 12396576851988690042896) (lf 1007735)) (node (node (lf 101715094462601) (lf 15033983072) (lf 101715094462601) (lf 101715094462601)) (lf 531458844581576742) (lf 1008925627905540248) (lf 572024230805094494)) (node (lf 123705863938201) (lf 140200686117023) (lf 6913024035) (lf 3195179))) (node (node (node (lf 40133852274697) (lf 15436144742) (lf 40133852274697) (lf 40133852274697)) (lf 468400752277372936) (lf 8560226109437932765320) (lf 15772442795)) (node (node (lf 3422724115) (lf 15436447846) (lf 3422724115) (lf 3422724115)) (lf 11879702697) (lf 1761491) (lf 2056371)) (node (node (lf 10671579283) (lf 139651399532616) (lf 10671579283) (lf 10671579283)) (lf 9076653868811560468630) (lf 2072801) (lf 17249067261)) (node (lf 12013854883) (lf 35738289045536) (lf 468429893160960036) (lf 3342661)))) (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (lf 95119098552453) (lf 1614019) (lf 4353900032388126785574)) (node (node (lf 95118293082253) (lf 138548666662936) (lf 95118293082253) (lf 95118293082253)) (lf 11611234467) (lf 1925339) (lf 130307497500845)) (node (node (lf 84023517438318590189256710) (lf 12214460470) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482931) (lf 135804250415255) (lf 16577781943)) (node (node (lf 10805829783) (lf 138553498501216) (lf 10805829783) (lf 10805829783)) (lf 104465551409306) (lf 105785658228184424664121374) (lf 3227913))) (node (node (node (lf 1089541) (lf 1278087) (lf 1089541) (lf 1089541)) (lf 56627600613411) (lf 125907840311429) (lf 57731273498665)) (node (node (lf 1187975) (lf 16912711804) (lf 1187975) (lf 1187975)) (lf 1433647) (lf 663631) (lf 9372022478413690945710)) (node (node (lf 18143619768341) (lf 126456722931776) (lf 18143619768341) (lf 18143619768341)) (lf 101716973740197) (lf 6510288921) (lf 2056411)) (node (lf 53330676293657) (lf 69823216672799) (lf 53332622901280) (lf 3277079))) (node (node (node (lf 188423) (lf 13422878792) (lf 188423) (lf 188423)) (lf 6715398561535624495238) (lf 3837319128084159971396) (lf 128108474212521)) (node (node (lf 10805715085) (lf 139649252048936) (lf 10805715085) (lf 10805715085)) (lf 16040452263) (lf 15101206733) (lf 1007699)) (node (node (lf 119309428007049) (lf 15436636262) (lf 119309428007049) (lf 119309428007049)) (lf 105015777091735) (lf 2056411) (lf 572022031244836926)) (node (lf 123705863905425) (lf 17114325167) (lf 15369789603) (lf 3309873))) (node (node (node (lf 79791760533807327459983364) (lf 17046757502) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 101716705222823) (lf 647245) (lf 68726792429645)) (node (node (lf 3025491222364862709779) (lf 105565196386356) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879686313) (lf 14430134419) (lf 1126035161941164210)) (node (node (lf 88521223397517) (lf 15034081376) (lf 88521223397517) (lf 88521223397517)) (lf 106115288719529) (lf 2072781) (lf 17249050849)) (node (lf 29139809902627) (lf 141300197744817) (lf 128108474179749) (lf 3342663)))) (node (node (node (node (lf 548899) (lf 3211631) (lf 548899) (lf 548899)) (lf 125905424130181) (lf 1613893) (lf 131407143526567)) (node (node (lf 918820095555379332) (lf 12080873524) (lf 918820095555379332) (lf 918820095555379332)) (lf 15772016811) (lf 7315529805) (lf 69826438291503)) (node (node (lf 118207768879251) (lf 125356540198966) (lf 118207768879251) (lf 118207768879251)) (lf 12282388643) (lf 9076798002144061571222) (lf 8389615723)) (node (node (lf 12819095707) (lf 139653278580836) (lf 12819095707) (lf 12819095707)) (lf 137450900242586) (lf 140202833862871) (lf 3211535))) (node (node (node (lf 2483200005) (lf 1409159) (lf 2483200005) (lf 2483200005)) (lf 56628540137507) (lf 56630687899719) (lf 7047258185)) (node (node (lf 1302663) (lf 100066832859176) (lf 1302663) (lf 1302663)) (lf 7449468971) (lf 1712335) (lf 17248886961)) (node (node (lf 18143619751945) (lf 13423370312) (lf 18143619751945) (lf 18143619751945)) (lf 12148162724) (lf 14564384921) (lf 68727664902204)) (node (lf 10625756967207516225552) (lf 12953575607) (lf 17248821471) (lf 3244321))) (node (node (node (lf 1237127) (lf 1695879) (lf 1237127) (lf 1237127)) (lf 1384489) (lf 114912455614661) (lf 7449976939)) (node (node (lf 11879456905) (lf 1409091) (lf 11879456905) (lf 11879456905)) (lf 35737416622121) (lf 14027399313) (lf 679987)) (node (node (lf 972878684850667656) (lf 17047249022) (lf 972878684850667656) (lf 972878684850667656)) (lf 105015642742935) (lf 14698569883) (lf 140204578824415)) (node (lf 8265006124671624773776) (lf 9371810785588483047582) (lf 8634112179769926238370) (lf 3326269))) (node (node (node (lf 110510650499205) (lf 98966247473176) (lf 110510650499205) (lf 110510650499205)) (lf 128104984289445) (lf 876623) (lf 16980484331)) (node (node (lf 29138736029715) (lf 12080242740) (lf 29138736029715) (lf 29138736029715)) (lf 106114751733905) (lf 14497235140) (lf 974935)) (node (node (lf 87971467575436) (lf 15436734566) (lf 87971467575436) (lf 87971467575436)) (lf 106115288703129) (lf 1135030266031079580) (lf 3162371)) (node (lf 55528894308389) (lf 141300197630113) (lf 1062975421309026468) (lf 3260747)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (lf 125906229436549) (lf 11953940561512599404548) (lf 9076870068535266394278)) (node (node (lf 385041) (lf 1597596) (lf 385041) (lf 385041)) (lf 95119232770189) (lf 15906513101) (lf 17114718443)) (node (node (lf 100615985488019) (lf 12885450816) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 1777753) (lf 17114833147)) (node (lf 14966841503) (lf 173731159212093) (lf 140202699579551) (lf 3326223))) (node (node (node (lf 11074084997) (lf 12214919222) (lf 11074084997) (lf 11074084997)) (lf 96218610196643) (lf 127008023060679) (lf 15638257893)) (node (node (lf 927837191354318982) (lf 109962437656616) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 1712209) (lf 1071986469257216176)) (node (node (lf 396334361072533512) (lf 1695939) (lf 396334361072533512) (lf 396334361072533512)) (lf 34638307680279) (lf 15101272265) (lf 2089087)) (node (lf 123705863954585) (lf 106115691372719) (lf 6913040483) (lf 3211559))) (node (node (node (lf 22541666164741) (lf 15033491552) (lf 22541666164741) (lf 22541666164741)) (lf 57727112241161) (lf 128107668906183) (lf 8255299691)) (node (node (lf 14027202705) (lf 1695916) (lf 14027202705) (lf 14027202705)) (lf 97318524526761) (lf 6107619411) (lf 2023635)) (node (node (lf 87421711769747) (lf 123158724870216) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651925158) (lf 2072795) (lf 9445881521099733975230)) (node (lf 11208532131) (lf 35738356162593) (lf 59930430971941) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 13087473688) (lf 110511187435657) (lf 110511187435657)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 139104127639725)) (node (node (lf 1237015) (lf 125356405981236) (lf 1237015) (lf 1237015)) (lf 7084346957107568115856) (lf 47834326425623) (lf 8523800631)) (node (node (lf 6375612447) (lf 17047347326) (lf 6375612447) (lf 6375612447)) (lf 864792845495992472) (lf 53332690034719) (lf 3252619)) (node (lf 10773348927598900822020) (lf 1153027620231053472) (lf 61029942616103) (lf 3227987))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (lf 125905692565667) (lf 581699) (lf 61029808136231)) (node (node (lf 7379454313395251101828) (lf 123155503644696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 163834346455083) (lf 1925327) (lf 16980484269)) (node (node (lf 47832446984211) (lf 12214362166) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 4353854988144777674774) (lf 17114783959)) (node (node (lf 6375858207) (lf 139652339056726) (lf 6375858207) (lf 6375858207)) (lf 16845889691) (lf 69825364451359) (lf 3350935))) (node (node (node (lf 1597587) (lf 10200743943) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 13490495621) (lf 1908841)) (node (node (lf 647199) (lf 15033663584) (lf 647199) (lf 647199)) (lf 1062946280693907596) (lf 1941709) (lf 140203773485287)) (node (node (lf 7896026205551489900678) (lf 117660629778496) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 32988906012692) (lf 5973401625) (lf 17114816731)) (node (lf 53330676293663) (lf 69823350956079) (lf 1843297) (lf 3326229))) (node (node (node (lf 882795696314450053) (lf 1105987) (lf 882795696314450053) (lf 882795696314450053)) (lf 127005875314855) (lf 44535120453701) (lf 128108608430249)) (node (node (lf 3288604689) (lf 125355600674856) (lf 3288604689) (lf 3288604689)) (lf 12819226795) (lf 12396644407632502292496) (lf 974947)) (node (node (lf 119307280507017) (lf 15301640259) (lf 119307280507017) (lf 119307280507017)) (lf 531458844581576726) (lf 1794139) (lf 572024230805094462)) (node (lf 106113677893777) (lf 12819292335) (lf 106993846205060452603936802) (lf 3178801))) (node (node (node (lf 40134926016521) (lf 16912449543) (lf 40134926016521) (lf 40134926016521)) (lf 468400752277356552) (lf 8560262138234951729288) (lf 9224444023324234498218)) (node (node (lf 5570207763) (lf 16912842876) (lf 5570207763) (lf 5570207763)) (lf 12953460911) (lf 1794259) (lf 1859795)) (node (node (lf 14698143899) (lf 14362001487) (lf 14698143899) (lf 14698143899)) (lf 106115288719541) (lf 1843357) (lf 17249067233)) (node (lf 15235113123) (lf 35738154827808) (lf 486445941139210276) (lf 3211591)))) (node (node (node (node (lf 286727) (lf 3195245) (lf 286727) (lf 286727)) (lf 125905692598437) (lf 1630403) (lf 4353927054535982366758)) (node (node (lf 112711552868493) (lf 139648178307096) (lf 112711552868493) (lf 112711552868493)) (lf 129204227498147) (lf 1053962173398220994) (lf 139104127393965)) (node (node (lf 84023517546408279781031942) (lf 13893025846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12148170915) (lf 122609976533143) (lf 16577650871)) (node (node (lf 12819112095) (lf 139653010145376) (lf 12819112095) (lf 12819112095)) (lf 137451705614506) (lf 105785658223678075989245982) (lf 3293449))) (node (node (node (lf 1409359877) (lf 11274616839) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 15369543813) (lf 7047274569)) (node (node (lf 1302673) (lf 17046929534) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 647239) (lf 16040960233)) (node (node (lf 13745439023113) (lf 138551351017536) (lf 13745439023113) (lf 13745439023113)) (lf 101167217918116) (lf 5973286937) (lf 2072701)) (node (lf 53330676293649) (lf 11732417495893667069982) (lf 53332622835744) (lf 3326231))) (node (node (node (lf 319495) (lf 647175) (lf 319495) (lf 319495)) (lf 8486285992611741450374) (lf 3837319124235667931144) (lf 15638012073)) (node (node (lf 11879456909) (lf 12081004596) (lf 11879456909) (lf 11879456909)) (lf 16040583343) (lf 14027432081) (lf 1007667)) (node (node (lf 828750302635278472) (lf 16912449603) (lf 828750302635278472) (lf 828750302635278472)) (lf 135802505339063) (lf 1794203) (lf 141304358985951)) (node (lf 123708011454617) (lf 17114325151) (lf 15772475619) (lf 3326257))) (node (node (node (lf 79791760605864921497911300) (lf 10470227992) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101716168335497) (lf 630851) (lf 1639370194860933196)) (node (node (lf 10403111059) (lf 12080144436) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 1777875) (lf 2023543)) (node (node (lf 10805813403) (lf 15301640271) (lf 10805813403) (lf 10805813403)) (lf 106115288719513) (lf 1679517) (lf 17249050817)) (node (lf 55528088969251) (lf 141300197744801) (lf 1062977070778040516) (lf 3162443)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244399) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413499013) (lf 55530505183301) (lf 135805726941351)) (node (node (lf 918828891648401540) (lf 12215091254) (lf 918828891648401540) (lf 918828891648401540)) (lf 15771984035) (lf 7315497029) (lf 13503516619794991923246)) (node (node (lf 100615985504407) (lf 126456051843126) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 9076770979996205891734) (lf 8389615707)) (node (node (lf 14966579355) (lf 138553901154406) (lf 14966579355) (lf 14966579355)) (lf 1126004372394033306) (lf 123710025162911) (lf 3244303))) (node (node (node (lf 4630683653) (lf 12080021511) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 98530627489893313900199942) (lf 7047258153)) (node (node (lf 1433759) (lf 105564391079976) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 1695943) (lf 15638077617)) (node (node (lf 396334361072549908) (lf 647235) (lf 396334361072549908) (lf 396334361072549908)) (lf 12349513892) (lf 123709622509769) (lf 8389607484)) (node (lf 88521357631641) (lf 12953575599) (lf 17248821409) (lf 3178789))) (node (node (node (lf 1368199) (lf 14362001415) (lf 1368199) (lf 1368199)) (lf 26940786663461) (lf 110514274869385) (lf 7315742819)) (node (node (lf 14026940553) (lf 1597612) (lf 14026940553) (lf 14026940553)) (lf 35737416572945) (lf 15101206673) (lf 549504032302579762)) (node (node (lf 7969822190145161576584) (lf 13422420040) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 135802505322647) (lf 16846119067) (lf 140204578693311)) (node (lf 2617548835) (lf 1581121) (lf 1876069) (lf 3211583))) (node (node (node (lf 92919001325701) (lf 100065759117336) (lf 92919001325701) (lf 92919001325701)) (lf 128105521160357) (lf 745539) (lf 15906726061)) (node (node (lf 29138736029701) (lf 13893009460) (lf 29138736029701) (lf 29138736029701)) (lf 12953460905) (lf 1761367) (lf 974903)) (node (node (lf 1302559) (lf 16912449615) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 1826911) (lf 3187075)) (node (lf 55528088969221) (lf 869299194036617376) (lf 1062977070777794724) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (lf 6641602578041397330052) (lf 13758963909) (lf 8781695141208057757862)) (node (node (lf 647185) (lf 13423050824) (lf 647185) (lf 647185)) (lf 130303739076749) (lf 14027432077) (lf 16040943791)) (node (node (lf 118209782145171) (lf 13087801408) (lf 118209782145171) (lf 118209782145171)) (lf 33538661834773) (lf 53332287348809) (lf 16980599019)) (node (lf 8191210140627843104918) (lf 1564735) (lf 9371954918371161194702) (lf 3178773))) (node (node (node (lf 13221568645) (lf 12885426183) (lf 13221568645) (lf 13221568645)) (lf 100616656707747) (lf 7896134315035445444742) (lf 128108608659657)) (node (node (lf 1187857) (lf 11274936360) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 53331750395977) (lf 1153052362329948336)) (node (node (lf 88520954929289) (lf 14362001475) (lf 88520954929289) (lf 88520954929289)) (lf 30239992635415) (lf 15101272217) (lf 69827243663455)) (node (lf 123708011454623) (lf 106115691372703) (lf 7181475939) (lf 3227943))) (node (node (node (lf 40133852209157) (lf 15301640199) (lf 40133852209157) (lf 40133852209157)) (lf 26940786647049) (lf 128107668906121) (lf 16040960235)) (node (node (lf 7674638256168252833928) (lf 14362706006) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783085) (lf 5839151123) (lf 2023603)) (node (node (lf 10671595675) (lf 125357748158536) (lf 10671595675) (lf 10671595675)) (lf 9076653869361651925142) (lf 1794205) (lf 9445881521099197104318)) (node (lf 11476967587) (lf 35738221944865) (lf 59930162274341) (lf 3178821))) (node (node (node (lf 110512261177481) (lf 109961363914776) (lf 110512261177481) (lf 110512261177481)) (lf 8560118005452542083208) (lf 1695949) (lf 16980484325)) (node (node (lf 30238247673875) (lf 126455917625396) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 52232641372183) (lf 7986798679)) (node (node (lf 2080595991) (lf 123159664394326) (lf 2080595991) (lf 2080595991)) (lf 833265998702641304) (lf 69825498701911) (lf 3260675)) (node (lf 95119098552483) (lf 9445602264933327044768) (lf 57731273252903) (lf 3277139))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 286725) (lf 286725)) (lf 125906229436579) (lf 680003) (lf 4353927054535982596166)) (node (node (lf 7379454317793767399558) (lf 125354526933016) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 96218878664867) (lf 1794243) (lf 15906480301)) (node (node (lf 47832447049751) (lf 13087719478) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 122610110881991) (lf 17114783927)) (node (node (lf 3468267126628559306774) (lf 125359358771296) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12013887643) (lf 69825364418591) (lf 3178761))) (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (lf 25841275035683) (lf 125907571875973) (lf 7047274597)) (node (node (lf 647215) (lf 15302099044) (lf 647215) (lf 647215)) (lf 1062944631225090188) (lf 1679501) (lf 140203773485231)) (node (node (lf 7896026205551422750854) (lf 123158187999296) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 29140413874196) (lf 6510288969) (lf 2089211)) (node (lf 35736342700049) (lf 69823350956063) (lf 53332689952801) (lf 3211543))) (node (node (node (lf 1105927) (lf 1597575) (lf 1105927) (lf 1105927)) (lf 127005875298467) (lf 40136939708425) (lf 15638241481)) (node (node (lf 5436088337) (lf 126455112319016) (lf 5436088337) (lf 5436088337)) (lf 16040452267) (lf 14027432137) (lf 974899)) (node (node (lf 119309428007063) (lf 15302418532) (lf 119309428007063) (lf 119309428007063)) (lf 531454995955236886) (lf 1827035) (lf 572024230804963390)) (node (lf 123708011454621) (lf 12819292319) (lf 15504023779) (lf 3211569))) (node (node (node (lf 40134926082057) (lf 16912539772) (lf 40134926082057) (lf 40134926082057)) (lf 92919941079177) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 3422740499) (lf 17047060606) (lf 3422740499) (lf 3422740499)) (lf 106114751766697) (lf 1728659) (lf 1859763)) (node (node (lf 14698111123) (lf 14362992726) (lf 14698111123) (lf 14698111123)) (lf 101717107974313) (lf 16980385997) (lf 17249067201)) (node (lf 8338730055520019054755) (lf 106115691389089) (lf 128108474425541) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3244397) (lf 286739) (lf 286739)) (lf 99517145063557) (lf 1728707) (lf 4353927053985891008550)) (node (node (lf 95118293049477) (lf 11275567144) (lf 95118293049477) (lf 95118293049477)) (lf 15772000427) (lf 1679437) (lf 1957999)) (node (node (lf 87421443301523) (lf 117659958689846) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 9076798002144061571270) (lf 2056315)) (node (node (lf 14966595743) (lf 126459138850916) (lf 14966595743) (lf 14966595743)) (lf 137451705614490) (lf 123710025195735) (lf 3326217))) (node (node (node (lf 2483101701) (lf 11275395112) (lf 2483101701) (lf 2483101701)) (lf 56628003282983) (lf 8412634141899923931268) (lf 7047274537)) (node (node (lf 1433745) (lf 11544100904) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 778319) (lf 16040927409)) (node (node (lf 18143619768329) (lf 139650862661696) (lf 18143619768329) (lf 18143619768329)) (lf 12349513906) (lf 15101272279) (lf 68727732019261)) (node (lf 10625612834976808763408) (lf 11732696719620923834398) (lf 436900846807679008) (lf 3195163))) (node (node (node (lf 581639) (lf 1695751) (lf 581639) (lf 581639)) (lf 8486322021408760414342) (lf 3837319128084159971336) (lf 1049465172316979368)) (node (node (lf 14026940557) (lf 12215222326) (lf 14026940557) (lf 14026940557)) (lf 8781505959783715651750) (lf 15101206729) (lf 811091)) (node (node (lf 972865490711134344) (lf 16913031292) (lf 972865490711134344) (lf 972865490711134344)) (lf 135802102669463) (lf 14967070931) (lf 141304358953151)) (node (lf 123708011454609) (lf 140200551833775) (lf 15504007331) (lf 3195197))) (node (node (node (lf 84122371432581) (lf 92369177608216) (lf 84122371432581) (lf 84122371432581)) (lf 128105521160359) (lf 745549) (lf 1639378441399517260)) (node (node (lf 14161240211) (lf 13087703092) (lf 14161240211) (lf 14161240211)) (lf 12953460909) (lf 1728709) (lf 1040503)) (node (node (lf 10537361549) (lf 15302516836) (lf 10537361549) (lf 10537361549)) (lf 101717107875993) (lf 2072733) (lf 17248821441)) (node (lf 55528894275619) (lf 106115288670369) (lf 1062977070778040484) (lf 3195211)))) (node (node (node (node (lf 1106053) (lf 3260783) (lf 1106053) (lf 1106053)) (lf 125906229502117) (lf 55530236715013) (lf 131407143297191)) (node (node (lf 139271) (lf 12886179904) (lf 139271) (lf 139271)) (lf 1053937981860438178) (lf 14027432133) (lf 13503584176538449985582)) (node (node (lf 118208171548823) (lf 138550679928886) (lf 118208171548823) (lf 118208171548823)) (lf 1466531) (lf 9076798002144061472918) (lf 8523833451)) (node (node (lf 12819095703) (lf 139653412798566) (lf 12819095703) (lf 12819095703)) (lf 68723839311925) (lf 140202833862815) (lf 3260687))) (node (node (node (lf 4630814725) (lf 12080701492) (lf 4630814725) (lf 4630814725)) (lf 88858040197222780681601030) (lf 98531217785703672605851654) (lf 57731139051561)) (node (node (lf 1695903) (lf 11274838056) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 1827023) (lf 1153052362330144976)) (node (node (lf 396330512580509704) (lf 1695811) (lf 396330512580509704) (lf 396330512580509704)) (lf 1499191) (lf 123709622509721) (lf 8389492796)) (node (lf 106113677910173) (lf 12953575583) (lf 9445746397715736690848) (lf 3195173))) (node (node (node (lf 1630343) (lf 14362402902) (lf 1630343) (lf 1630343)) (lf 22542605918217) (lf 119311039013063) (lf 8255283307)) (node (node (lf 11879587985) (lf 13423181896) (lf 11879587985) (lf 11879587985)) (lf 1369121227842846736) (lf 8265082710607389065360) (lf 2056439)) (node (node (lf 972878685320454280) (lf 13893173320) (lf 972878685320454280) (lf 972878685320454280)) (lf 135801968320663) (lf 1843419) (lf 9445881521099734106334)) (node (lf 6644097059) (lf 35738356260913) (lf 59930162520133) (lf 3244351))) (node (node (node (lf 110511187370117) (lf 105563317338136) (lf 110511187370117) (lf 110511187370117)) (lf 6789194545579406164104) (lf 876611) (lf 139104127639781)) (node (node (lf 1243006692703223812) (lf 117659824472116) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 11879653521) (lf 52232775720983) (lf 8523800679)) (node (node (lf 2214846487) (lf 16913129596) (lf 2214846487) (lf 2214846487)) (lf 106115288604825) (lf 53332690034775) (lf 3195139)) (node (lf 55528894275589) (lf 1153027620231119024) (lf 1892455) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 8412490009117514285188) (lf 125907840344261) (lf 9076843046387410583718)) (node (node (lf 253959) (lf 1278031) (lf 253959) (lf 253959)) (lf 792728653582860428) (lf 1679557) (lf 17114718439)) (node (node (lf 118209782210711) (lf 109964048269376) (lf 118209782210711) (lf 118209782210711)) (lf 29140480991253) (lf 6510288983) (lf 16980599003)) (node (lf 1318945) (lf 35738356211759) (lf 8265145767599913156766) (lf 3195157))) (node (node (node (lf 11074117765) (lf 12886007872) (lf 11074117765) (lf 11074117765)) (lf 127004935774371) (lf 8486430125394151096454) (lf 128108608659625)) (node (node (lf 2214731785) (lf 13892911144) (lf 2214731785) (lf 2214731785)) (lf 12819243183) (lf 53331750395921) (lf 1153052362061512880)) (node (node (lf 101715631349911) (lf 14362894422) (lf 101715631349911) (lf 101715631349911)) (lf 34638307581975) (lf 14564270233) (lf 69827243663423)) (node (lf 88521223381137) (lf 140200686117047) (lf 6778806307) (lf 3309863))) (node (node (node (lf 40134925950981) (lf 15301927012) (lf 40134925950981) (lf 40134925950981)) (lf 468400752277372964) (lf 8560262142083443769540) (lf 15906726059)) (node (node (lf 1204243) (lf 15033794656) (lf 1204243) (lf 1204243)) (lf 11879702701) (lf 6107586579) (lf 2056419)) (node (node (lf 10537361555) (lf 126457259802696) (lf 10537361555) (lf 10537361555)) (lf 9076626847213796245654) (lf 16980336797) (lf 9445881518900173848766)) (node (lf 15235063971) (lf 35738289143856) (lf 486445941139456068) (lf 3195205))) (node (node (node (lf 110512261243017) (lf 10201194520) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 1794253) (lf 15906676941)) (node (node (lf 30238650343447) (lf 138550545711156) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 4353854988144777773126) (lf 7986798647)) (node (node (lf 6375596059) (lf 125358687682646) (lf 6375596059) (lf 6375596059)) (lf 864792845495894168) (lf 53332690001951) (lf 3285391)) (node (lf 99517145063587) (lf 1153027619828400288) (lf 61029808365639) (lf 3342675))))) (node (node (node (node (node (lf 548869) (lf 3342691) (lf 548869) (lf 548869)) (lf 99517413531813) (lf 811075) (lf 4353927054535982596134)) (node (node (lf 95117487743109) (lf 126454038577176) (lf 95117487743109) (lf 95117487743109)) (lf 11745468587) (lf 1925315) (lf 139104127590573)) (node (node (lf 84022336846697872777953286) (lf 109963377180726) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282405043) (lf 122610110881943) (lf 16577781975)) (node (node (lf 10805829787) (lf 126458870415456) (lf 10805829787) (lf 10805829787)) (lf 16845725851) (lf 105784551419033653416149022) (lf 3211529))) (node (node (node (lf 873787397950718084) (lf 1277959) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239321546787) (lf 15369609413) (lf 57731273498697)) (node (node (lf 9961593105864873607174) (lf 15436316774) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062946280693858444) (lf 1695823) (lf 140203773452463)) (node (node (lf 1253401) (lf 125357211287616) (lf 1253401) (lf 1253401)) (lf 32988905898004) (lf 53332287234073) (lf 2056427)) (node (lf 53328528744465) (lf 69823216672815) (lf 53332622901328) (lf 3227927))) (node (node (node (lf 73735) (lf 13422362631) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 44535120453641) (lf 15638241449)) (node (node (lf 5436219409) (lf 138549740404776) (lf 5436219409) (lf 5436219409)) (lf 12819226791) (lf 114912724066449) (lf 1007715)) (node (node (lf 119309428072601) (lf 15435874371) (lf 119309428072601) (lf 119309428072601)) (lf 531458844581478422) (lf 1794259) (lf 572024230268092478)) (node (lf 106113677861009) (lf 17114325175) (lf 15772459235) (lf 3244337))) (node (node (node (lf 79790579942186610048679940) (lf 17046683655) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104447402149) (lf 8560262142083443753096) (lf 68726792478821)) (node (node (lf 5570224147) (lf 100067638165556) (lf 5570224147) (lf 5570224147)) (lf 97318390276241) (lf 14698602707) (lf 1728691)) (node (node (lf 981871590655615122) (lf 15033172047) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974297) (lf 16980385949) (lf 141304358772929)) (node (lf 1351717) (lf 141300197744825) (lf 128108474425509) (lf 3293511)))) (node (node (node (node (lf 548883) (lf 3162479) (lf 548883) (lf 548883)) (lf 125906229469349) (lf 1859779) (lf 128108608413863)) (node (node (lf 112711552966797) (lf 1409180) (lf 112711552966797) (lf 112711552966797)) (lf 11745452195) (lf 5436448837) (lf 69826438324327)) (node (node (lf 100615582834835) (lf 123157516910646) (lf 100615582834835) (lf 100615582834835)) (lf 1499315) (lf 8191327264458147414166) (lf 8523849851)) (node (node (lf 10671579287) (lf 138553766936676) (lf 10671579287) (lf 10671579287)) (lf 137451705548954) (lf 140202833862875) (lf 3162383))) (node (node (node (lf 4630585349) (lf 1409031) (lf 4630585349) (lf 4630585349)) (lf 56628540153895) (lf 1630279) (lf 57731273269289)) (node (node (lf 1695889) (lf 98967321215016) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 909391) (lf 17248919785)) (node (node (lf 48930482233367) (lf 13422362691) (lf 48930482233367) (lf 48930482233367)) (lf 101167217918116) (lf 14564384969) (lf 8389607532)) (node (lf 10625756950164884619280) (lf 11732696719070564040734) (lf 53332220182560) (lf 3178785))) (node (node (node (lf 1122439) (lf 1105999) (lf 1122439) (lf 1122439)) (lf 8486322024707295297670) (lf 3837319128084159954952) (lf 1925227)) (node (node (lf 10805715081) (lf 12886310976) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 123709085524113) (lf 811059)) (node (node (lf 972878685320454294) (lf 17046683715) (lf 972878685320454294) (lf 972878685320454294)) (lf 100617327796375) (lf 14967070875) (lf 141304358756543)) (node (lf 8264866511433774596240) (lf 140200551833759) (lf 15772442787) (lf 3277117))) (node (node (node (lf 92918464454789) (lf 11543969816) (lf 92918464454789) (lf 92918464454789)) (lf 97318121808009) (lf 745551) (lf 15906726117)) (node (node (lf 945853788618670227) (lf 109963242962996) (lf 945853788618670227) (lf 945853788618670227)) (lf 11879686289) (lf 1777861) (lf 974951)) (node (node (lf 10805813389) (lf 15435874383) (lf 10805813389) (lf 10805813389)) (lf 106115288703145) (lf 16980222109) (lf 1157564759124213952)) (node (lf 29139809902597) (lf 141300197695649) (lf 1044961022799544484) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 125905692565637) (lf 11953832472922519257092) (lf 9076870068535266394310)) (node (node (lf 253969) (lf 1278019) (lf 253969) (lf 253969)) (lf 97318390292645) (lf 1712333) (lf 16040943847)) (node (node (lf 118209782161559) (lf 139650191573046) (lf 118209782161559) (lf 118209782161559)) (lf 1466515) (lf 9076798001593970114710) (lf 8523833435)) (node (node (lf 14966579351) (lf 139654889193596) (lf 14966579351) (lf 14966579351)) (lf 173727132655668) (lf 140202699612375) (lf 3293455))) (node (node (node (lf 9463472261) (lf 12214255623) (lf 9463472261) (lf 9463472261)) (lf 88859811084653856798556166) (lf 98531217821735768159698950) (lf 7047028777)) (node (node (lf 1695919) (lf 13087604776) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 1958095) (lf 1153052362330144944)) (node (node (lf 396334361072549896) (lf 1597519) (lf 396334361072549896) (lf 396334361072549896)) (lf 34638307680295) (lf 119311441666201) (lf 140754468946156)) (node (lf 106113677910169) (lf 17114341567) (lf 1859683) (lf 3309861))) (node (node (node (lf 1122313) (lf 15033171975) (lf 1122313) (lf 1122313)) (lf 26940786663433) (lf 114912455614601) (lf 7449960547)) (node (node (lf 14027071633) (lf 1409103) (lf 14027071633) (lf 14027071633)) (lf 1369129474381430800) (lf 1728595) (lf 2023651)) (node (node (lf 155037179559963) (lf 117661166649416) (lf 155037179559963) (lf 155037179559963)) (lf 7010591510958326464662) (lf 16980386011) (lf 9445881521099734106302)) (node (lf 3615787041520735256611) (lf 35738356260897) (lf 59930162520101) (lf 3277119))) (node (node (node (lf 92919001391241) (lf 10201096216) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123428) (lf 876635) (lf 130307900350637)) (node (node (lf 1243022085866012676) (lf 123157382692916) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 12953460881) (lf 52232641470487) (lf 8523800663)) (node (node (lf 4228128799) (lf 17046683727) (lf 4228128799) (lf 4228128799)) (lf 864792845495992488) (lf 69825498701915) (lf 3227907)) (node (lf 10773348921001831055364) (lf 1153027620231119008) (lf 61029942616135) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 8412526037914533249156) (lf 112713432342661) (lf 9076870068535266164902)) (node (node (lf 385031) (lf 1695900) (lf 385031) (lf 385031)) (lf 1062946280693907620) (lf 15906480325) (lf 16040911023)) (node (node (lf 6715326495144419672198) (lf 12885549120) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33538661720085) (lf 53332287348761) (lf 2072827)) (node (lf 35736342749209) (lf 35738356211743) (lf 9371954918371161129118) (lf 3227925))) (node (node (node (lf 13221601413) (lf 548871) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 8486466157489704943750) (lf 15638257865)) (node (node (lf 3288473609) (lf 117659019165736) (lf 3288473609) (lf 3288473609)) (lf 16040468655) (lf 53331750363153) (lf 1153051262549885104)) (node (node (lf 119307817394327) (lf 15033172035) (lf 119307817394327) (lf 119307817394327)) (lf 279253416822489110) (lf 123709622395033) (lf 69826438225983)) (node (lf 106113677893785) (lf 140200686117039) (lf 7181492323) (lf 3326247))) (node (node (node (lf 22541666230281) (lf 15435874311) (lf 22541666230281) (lf 22541666230281)) (lf 468396903785332744) (lf 7969930299079227113608) (lf 16040943787)) (node (node (lf 1543675923) (lf 15302230116) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 12470404365078690807826) (lf 2056403)) (node (node (lf 14698127515) (lf 138551887888456) (lf 14698127515) (lf 14698127515)) (lf 9076653869361651826838) (lf 1843405) (lf 9408965512754617893054)) (node (lf 11476983971) (lf 35738289143840) (lf 486445941139456036) (lf 3227973))) (node (node (node (lf 6198790635083801870468) (lf 13892780056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034107016) (lf 1925325) (lf 15906676909)) (node (node (lf 47830836387863) (lf 139650057355316) (lf 47830836387863) (lf 47830836387863)) (lf 3557187619) (lf 4353854988144777773078) (lf 7986667575)) (node (node (lf 4228112407) (lf 126458199326806) (lf 4228112407) (lf 4228112407)) (lf 864792845361676440) (lf 69825498701855) (lf 3293443)) (node (lf 125905424130211) (lf 1597507) (lf 61029808365607) (lf 3244383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x266628e85291101 0x266e4bd852112b1 0x266c28e852512ad 0x13fc36883429337) (w 0x4142be839f133b 0x40428f8500933f 0x1b3c1a049a18dfe 0x9a4d1c22f0c0e)) (q (w 0x76c14a8487890e 0x1904121827c934b 0x26a61c082a2934f 0x26ae10382150c99) (w 0xb543c7881f0f85 0xf2c05c49ad814e 0x4c3c18780935f 0x134c17a86bc8f03))) (q (q (w 0x26ce16783dc9363 0x1fba4dac6650e61 0x4c23c8777103a 0x26e607c8342936f) (w 0x1dda4ddc2fd0645 0x1e423bbc0130ef2 0x4c05387751042 0x5c010821c8ef3)) (q (w 0x26f604482a6843b 0x6a41ef49bf85ea 0x270e0f883209383 0x271617a807704f9) (w 0x17b24d1c6fd1345 0xc824e3c67f042a 0x8bc1a049c983ce 0x273617683f89397)))) (q (q (q (w 0x36a4e7c1df049d 0x1e0c3cc49d18112 0x1e663f48783814e 0x256a4e9c0d304f1) (w 0x1b3c1a249d58c8e 0x1e124ebc6fd0c0e 0x29c035878f103e 0x2576316895c93b3)) (q (w 0x14324edc3090655 0x148c4ab49dd89c2 0xa9c06686be93bf 0x181a4f0c67f05de) (w 0x15cc3a049e3845e 0x279e2bd85a893cb 0x27a60c780eb023d 0x144a4f5c30d0659))) (q (q (w 0x104427849ed89c2 0x1fb24f8c4e113df 0x29c23c87911042 0x27d60c9816693e7) (w 0x27de1b883731165 0x22e24fcc53d02a1 0x72c4c249d593aa 0x139407749fb924e)) (q (w 0x1f0641087c093fb 0x27fe105864904f1 0x280617482f3119d 0x280e32582e904f1) (w 0x14423d6c8210f59 0x1b8c2784a058e06 0x28260e5814c940f 0xe32505c6830e6d))))) (q (q (q (q (w 0x7f41954a0d876e 0x9f40ec8220941f 0xb7c05c4a1184fe 0xb7c11f827c9427) (w 0x285e1dc8356942b 0xaf450cc18b0171 0x8ec18883569437 0x287e36d835e943b)) (q (w 0x285e11f8a170772 0xc92510c3b50171 0x102c2314a2385fa 0x1d5a512c0270812) (w 0x1782513c3bd0e0a 0x9e2514c5b90c4a 0x28ae0fd82d90472 0xe32516c4210bdd))) (q (q (w 0x28c61ad8a2f8daa 0x28ce21c87070a25 0x1d5a51ac7250725 0x90c13d4a378d3a) (w 0x28ee1d087429473 0x22fa51ec2010655 0x1bbc37888c50872 0x290634385ec947f)) (q (w 0x17aa521c2010661 0x1c0c2894a458b8a 0x7fc13d4a4789c2 0x292e16180b89493) (w 0x293618b8315004d 0xa7a527c39511c5 0xe544444a518512 0x295611f80b894a7)))) (q (q (q (w 0x9fa52bc3b106b5 0x2e252cc27d03b2 0x122a52dc3bf0782 0x53238ec71b0e3a) (w 0xf0c1ab4a5d8a7a 0xf1c1ad4a5f847e 0x298e16c80b894c3 0xe341c8818b1495)) (q (w 0x15ec3a24a4b830e 0x28861d98a2094cb 0xc3c0ad83c51461 0x1c7c392899694cf) (w 0x29ae144839094d3 0x26ba536c2f307e5 0x56c0cd49af8792 0x29c61e1838a94df))) (q (q (w 0xcc2539c7ed08f1 0x5744fe4a75840e 0x29e633f85f294ef 0x29f62108a7b8416) (w 0x29c253fc4210bd5 0xf141c64a71850e 0x29c405c8a8182b6 0x2a1636587329507)) (q (w 0x9f2543c6650545 0x1d1215fc2c9057e 0x1d1a544c6c50d96 0x11223a3c7490d82) (w 0x167a3a4c44b0182 0x1772545c1930a9e 0xf82546c6510cae 0x1872547c0bf017a)))))) (q (q (q (q (q (w 0x2a4621c8a330dc6 0x1d7a549c70f0e61 0x10ea54ac38d0a9e 0x1dd254bc43f0c86) (w 0x16e42ef4a999042 0x45c21c85129537 0x1dcc3f58478953b 0xbdc17180b88ee7)) (q (w 0x28de38c8a36953f 0x2a8630b86dd0ead 0x2a8e03a842308c5 0x2a9633785c70bd5) (w 0x2e2553c2e10171 0x139c2864aa98226 0x1d5a556c58d1557 0x4542884aaf876e))) (q (q (w 0x84421585ee9563 0x108431d85ee9567 0x207c3cd4ab58b8a 0x1e6e00980f50ee2) (w 0x2ade3ca88170fad 0x276a55cc0a7075e 0xdd41fd4abb86e2 0xe3255ec1c705e2)) (q (w 0x1c7255fc30f0762 0x97a38ec737093a 0x59a560c22f0c5e 0xe243948ac3831e) (w 0x8bc12e4ac58716 0x1b1c3984ac78c52 0x12c1a24ac98bbe 0x1bf44e54acb8092)))) (q (q (q (w 0x10e431d861c9397 0x4d2566c5c50e0e 0x1822567c0650a56 0x23c1534ad1845e) (w 0x11e43be87f095a7 0x1fc621385f08efb 0x1afa56ac23b06b1 0x4ec13a4ad78c96)) (q (w 0x2b6e31e85ec95b3 0xd6a56ec1e70649 0x265256fc11706da 0x19409c4ae18dde) (w 0x2b96111825c95c7 0x11e2573c1170a25 0x1bcc48b47ef8fde 0x2bae08d835c95d3))) (q (q (w 0xcc2576c6390bd9 0x19142f54aef842a 0x90c1ac4af1883a 0x2bd608880ee95e7) (w 0x181257bc11702a1 0x1e440534af98b72 0xbac16d80b88f23 0x2bf6218860895f7)) (q (w 0x2bfe08086ff0685 0x1de2580c1f11445 0x26da581c0fd01f6 0x118a582c5bf0b82) (w 0x1b541ac4b0780fa 0xcbc37384f09613 0x2c3637186209617 0x2c3e27886e70661))))) (q (q (q (q (w 0x2862588c727157d 0x28661ae835b058e 0xd12589c4bf0899 0xa541c94b1585fa) (w 0x2c661118360962f 0x11e258dc3090661 0xe5449647f38fe6 0x2c7e1b78332963b)) (q (w 0x167a590c4a50121 0x2c8e289851509ce 0x185a50bc369142d 0x1e22592c7010d3a) (w 0x1f413e4789903a 0x2ca61cd8340964f 0x4a3efc81d0fbd 0x1d12595c81f0ee2))) (q (q (w 0x15d427e4b2d8e1e 0x2a141914b2f89b2 0x2cce14481e49663 0x2cd60fd82890539) (w 0x1aa259bc65f0529 0xa9a59cc5c50b8e 0x15cc2884b3b8cfe 0x17145924b3d81f2)) (q (w 0x2d0607c8510967f 0xc825a1c70f0e65 0xedc1fc4b45950a 0x12dc25886bc968f) (w 0x19bc2e385ec9693 0x1d6a5a6c6471697 0x2e23adc75d0daa 0x284a1e6c3cd079e)))) (q (q (q (w 0xbf4190475d85e2 0x20b431b88489427 0x25764ae88b8969f 0x2d46204840b08b9) (w 0x257431b862b1189 0x2d4e36f875492bb 0x272a5aac3b70eb5 0x25c43ad8b578736)) (q (w 0x12dc25a890b117a 0xeec1dc80b896b3 0xe6c07c835e96b7 0x2d7e07c84fe96bb) (w 0x1432570c6ed15c1 0x1d0a2a3c5470a8a 0x196c2454b618d1a 0x2d8e35e86bf0946))) (q (q (w 0xdac5b2c3b107ed 0x2da64dc814e96cf 0xd6c1ac811314a9 0x2dae08b851094ab) (w 0x26e25b6c1110a21 0x15c23249b98736 0x2dc617e89c296df 0x1af25b9c19d07f1)) (q (w 0x2d8a5bac63f0d3a 0x21a45104b5196a2 0x5c25b1c39b165a 0xbf41a04b778112) (w 0x274626889d096f3 0x2dee37886f31219 0x15245bec54b0719 0x5c40468a4c96ff))))))) (q (q (q (q (q (q (w 0x272a526c54b16fe 0x15ec5964b8185fa 0x2e160f888de9707 0xe22574c6ed15d1) (w 0x2a821c4c38f0dc2 0xdec1f9438f8d3a 0x2e1e27d86089543 0x1e525c4c33d0a01)) (q (w 0x2adc0534795902e 0x5325c5c3ad156f 0x14525c6c0f900ae 0x1ed25c7c7070872) (w 0x8bc4b847b59042 0x143c36c85149723 0x12d425885b48a1f 0x1e3c40f87ae8a2b))) (q (q (w 0x6b605381ad1727 0x75a5cac68d0c41 0x2e4c0534b97844e 0x1d9434e86b69727) (w 0x2cee59d89849733 0x2e6e2e286390bd5 0x1d5a5cec76507f1 0xe3436d8315166e)) (q (w 0x1d9454f815b0712 0x2e7e39283b705c6 0x2e862c2858113e5 0x2d1a5d1c1670719) (w 0x7c44424b9f973e 0x1a643ab4ba590da 0x1c9c146838a974f 0xd5a5d5c30f1753)))) (q (q (q (w 0x2eb6187805100a6 0x1dda5d7c1170a1d 0x1c141b04bb18052 0x2ece028805310d2) (w 0x2ed625184a50545 0x2ede2a485450eb1 0x2ee6385811d06b5 0x20425ddc11314cd)) (q (w 0x11e434987ed1042 0x274603c89d08fdb 0xe2a5dec7270715 0x18e42f94bbf8512) (w 0xbbc16e80b89783 0xc925e1c15b05bb 0x19aa5e2c5df0d9e 0x11e43f5881f1012))) (q (q (w 0x1dc440f87b288f3 0xd6a3b8c01303ee 0x1c3c39747eb8236 0x2f2636785de978f) (w 0x18625e5c6850545 0x17240f24bcd8dba 0x35606a8a1a979f 0xa7a50dc5730ebd)) (q (w 0x8bc12f4bd18516 0x1dd63ba801297a7 0xd125eac6d70be1 0x2adc1d54bd78202) (w 0xbfc0f78776956f 0x1c943af4bd98602 0x2d1a5eec70517b7 0x2a643d24bdf8eca))))) (q (q (q (q (w 0x1e540534a998026 0x2c1e21c8b068f2b 0x185a5f0c10109fd 0x181a5f1c7070872) (w 0x1d941fd4be58b72 0x1444f44be7877a 0x2a2e25a8a8a93d3 0x10f259bc2c5166d)) (q (w 0x14c126443d8816 0x1aa625b86a8849b 0x10fa21dc40b0875 0x12d42cd443f8816) (w 0x167625a859c8b37 0x17422d0c4b50b41 0x102421645d1881e 0x167e25a859e885b))) (q (q (w 0x922127c053049d 0x14c125424980a6 0x273e16089ce8497 0x47a091c0510245) (w 0x144092411f80a2 0x4860288120824b 0x21226ac4b109a9 0x13c0404085809e)) (q (w 0x1fe027807e8103 0x28f2041c04f0105 0xf1c5ee4a3d8616 0x2ce625b8b3897bb) (w 0x42a084c0490211 0x12a4261410b8092 0x10ce02684328987 0x10da21ac04d0869)))) (q (q (q (w 0x11c0334437809a 0x1a6023806880cf 0x105a035c04700d5 0x100420c44178802) (w 0x162625685888833 0x162a2c3c4ad0b0d 0x12bc349458b895a 0x130625484c08d27)) (q (w 0x170a34ac4af0d29 0x101426f45c3880e 0x8de025823689bf 0x8d2083c049020d) (w 0xda450a42358096 0x2fa61858a42942b 0x29c252fc30f14bd 0x102c54b4a71861e))) (q (q (w 0x2a6e3128a9a952f 0x2f7a551c53d1545 0xc3c5184bdf85da 0x2a463838a909463) (w 0x292a4ecc04713b1 0x1ca454a4a4b816a 0x1c76204871c952b 0x1fb2582c4071609)) (q (w 0x1bfc4cf47ed895e 0x2a0e1878a82933f 0x2d42581c0491605 0xdb452a4b519692) (w 0x2e7e5ef8b9e94ab 0x4a526c4851499 0x1dfc009477b8ef6 0x1dfe3c980a68027)))))) (q (q (q (q (q (w 0x29a3c7c78f014d 0x1fec26f40a78f2e 0x1e5e3fe84de8f27 0x170a26fc7f909bd) (w 0x207c40745c3900e 0x1e3e40f878e8ff3 0x1f323cec8210f39 0x20843ee47cd9042)) (q (w 0x1fee410880a8fbb 0x29ca3bac8210ee9 0x20743f247fd9042 0x1e7e40e879e8fcb) (w 0x1eea3d3c81d0f4d 0x207426f47bb903a 0x201e40b881489bf 0x1f9a3bdc8170ef5))) (q (q (w 0x200c3c547e79006 0x4e40180128f17 0x1e32053c803014d 0x1f643d1478d8fb2) (w 0x1eae3ec87aa8f47 0x1f2a3dfc7d90f7d 0x1f643e847cb8fb2 0x103e20780268fa3)) (q (w 0x9a204c409004d 0xffc013440d881a 0x102e205802687ff 0x9a242c485004d) (w 0x24dc01347d99082 0x202e49c80269007 0x9a407c931004d 0x22dc013481591a6)))) (q (q (q (w 0x20764a88026902f 0x9a40fc945004d 0x252401348219132 0x226649e80269083) (w 0x9a45bc8ed004d 0x241401348d39236 0x21e643c802691db 0x9a482c94d004d)) (q (w 0x8c24540279282 0x6e00d848a8047 0x122a012c0250915 0x100c219448b908a) (w 0x10d620184348867 0x10ca21bc403086d 0x12ac21a44338956 0x10de2558436886b))) (q (q (w 0x10f2405c8511015 0x12cc21d443d8966 0x10fe259843e8877 0xffa422c053139d) (w 0x15420543ff9086 0x1f6602287d88817 0x122a401c84f1005 0x12cc54b448b90a2)) (q (w 0x203e424880e9237 0x205a40ac8311029 0x21a440e4817905a 0x207e42e881e903b) (w 0x2102410c8291041 0x215444c482990c2 0x226641a88b69083 0x23b245bc83d11a5))))) (q (q (q (q (w 0x209443c48d39072 0x21e64328904904b 0x292a013c859004d 0x1d945cf48ed8162) (w 0xa3401188b6920b 0xa3400d89210512 0x6c10f49319242 0xa74339867f004a)) (q (w 0x19a40fb49378546 0x2cac3bb87b30fde 0x24601f80909273 0xa1c144880b0171) (w 0xedc5c18978927b 0x59424249418736 0x186c36b861e928b 0x187e17e83428c37))) (q (q (w 0x252644681f11149 0x5540a585310249 0x254636f84f0929b 0xe224e7c3150721) (w 0x292e51080b902b6 0x1394086816101dd 0xc5c4fe410d862e 0x1e042de86d294e7)) (q (w 0x15ec3f9877d0f26 0x1b6c5174a978aee 0xb6c1758a4a945f 0x2e7e3928a0c9707) (w 0xf1c5efc7250715 0xf141c44beb861e 0x116c2784bed82b6 0x17c402186e3010a)))) (q (q (q (w 0x2afa042c42b0be6 0x1dda5f7c72902c6 0x2afa5f8c2ff0602 0x36a5f9c15f0e52) (w 0x12125fac07909a2 0x28d2242c317062a 0x1ba251ac30f078e 0x1c1c21e4bf78b8e)) (q (w 0x21ea5fcc50f0a22 0x25625fdc5290a4a 0x2ff65fd88830a56 0x2ffe290852b1101) (w 0x277e5ff89df10f5 0x2ffe445852b12c1 0x260a600c51d12c9 0x220a601c98b0a3a))) (q (q (w 0x30164cc897b0a46 0x301e01385291049 0x302644585291315 0x302e1db83b50b3d) (w 0x303641285231081 0x303e4aa852512d1 0xe32600cc0112d1 0x15ac0ae80230e4e)) (q (w 0x21fa608c31716fe 0x8a609c9690a52 0x9260ac3171752 0x92a60bc289177a) (w 0x1b54384838b0512 0x3066187835706b6 0x306e172837507e5 0xb6c57d81131831)))))))) (q (q (q (q (q (q (q (w 0xec41b58c1b07e6 0x297c03b80b885b7 0x3076087810d0296 0x2e403b82e704e9) (w 0xd741ac81130786 0x7ec11d81e50dae 0x1de260fc30f0512 0x198a610c3ff1006)) (q (w 0x53a611c6a30b96 0xd1407c814d04d6 0x215c3bc426b8446 0xa72612c93f12ce) (w 0x3ac0924c278112 0x1a8c30b4c29831e 0x1e6421b4c2b8e02 0x89c5814c2d8956))) (q (q (w 0x30c62b98758985f 0x2082617c22b185d 0x1432619c0250046 0x9440a4c358dc6) (w 0x10bc2874c378046 0x29c40c86929873 0x8c00d88b69877 0x6c44c4c3d804a)) (q (w 0x30da61fc0250046 0x23643408c378036 0x310e02c825e9883 0x4e2586cb0d0a2d) (w 0x27ca622c05f034e 0x1822623c5770afe 0x8bc3148c498b72 0x1f9421a4c4b8dfa)))) (q (q (q (w 0x1bdc5324c4d8efe 0x12fc25d8c4694cb 0x314620885e0989f 0x92a629c3070655) (w 0x167c2864c55858e 0x8c4694c57823a 0x316648580250036 0x30fa62dc1a91145)) (q (w 0x1dcc3fa4c3f91e6 0x18a42ef4c5d8982 0xe943bf4c5f8b72 0x315c2894c618746) (w 0x30ce00d8c3298af 0x17aa61ec9211879 0x16b220ec41d0c76 0x8c40b4c638972))) (q (q (w 0xcca632c01b004a 0x22f46324c678426 0x101420386d298cb 0x12bc256874098d3) (w 0x31b65c981b098d7 0x31be0bb81790e89 0xf8254cca990215 0x24b2638c2d3034a)) (q (w 0x16b2639c76b0ec2 0x1ba263ac4a9095a 0xdf263bc40d081e 0x31e61988333060e) (w 0xcb22bcc5790b51 0xb3263dc30706c6 0x11c09b4c7d849a 0x17043044c7f8092))))) (q (q (q (q (w 0x320e032825e9903 0x321646e82151309 0x321e12e802d04c1 0x4ca644c1e704b9) (w 0x32360d08c8b82fe 0xcae18383630655 0x2f12647c1eb0bbd 0xe9c3c84bc583e2)) (q (w 0x6a41f14c918752 0x325633d88a49927 0x17c264bc67b11bd 0x8c43c4c998822) (w 0x326e4ba80250036 0xd6264ec68d0cc5 0x1c141838363077a 0x328615a8260993f))) (q (q (w 0x328e13181d304c1 0x98a652c08d0085 0x17c2653c05903e6 0x6943bf4ca98b92) (w 0x32b63d981f89957 0x32be1a08c2f0685 0x323a658c4e70dd1 0x2b2c41b4c8f8b7a)) (q (w 0x32d618688d29967 0x169a65bc12b04bd 0x113265cc4a9095a 0x3f409b4cbb80ca) (w 0x6941f14cbd8342 0x253c4f94cbf85a6 0x30c09c4cc190ce 0x331616b82609987)))) (q (q (q (w 0x29c663c7c905ad 0x1f2416b8ca29993 0x328e3c880a70eea 0x1c242e682450c31) (w 0xe8c1ee4ccb8c7e 0xcf41304ccd85a2 0x209c44b89f2999f 0x1fbc2de877699a3)) (q (w 0x1a64390875499a7 0x32b65958cac99ab 0x1fb266bc6cd0c11 0x7e412f4cd9855e) (w 0xad4157825c99b7 0x337e1cd89cc99bb 0x33860ba81810b51 0x26f2671c37d0665))) (q (q (w 0x17144e34ce585d6 0x195e32b86d299cf 0x33a608d84e91465 0x29e2675c2191029) (w 0xb241244ced842a 0x33c617683fc99df 0x33ce37b857b0e81 0x33d61d086f90e89)) (q (w 0x8bc1304cf78e1e 0x1a96352875699f3 0x17ba67dc59113b9 0x2b4267ec421140e) (w 0x1b3c4e54ad18dfa 0xd1a568c62f15a2 0xc143ba4cff8202 0xc4c2044d018606)))))) (q (q (q (q (q (w 0xa4c0f24d038622 0x1c2c08b89ec9a0b 0x136426d89b69a0f 0xc1c1b3835c9a13) (w 0xd6c1238aa89a17 0x2aa61b58b5b06b2 0x2542686c6cb0e85 0x1e642194d0f893a)) (q (w 0x1e663038605045a 0x344621987e50fdd 0x276a52bc30f14ad 0xe841a14d13840e) (w 0xbd45534d1585fa 0xc5c0ae838c954f 0x2efe18a8bbe9a2f 0xc9268ccd1710f2))) (q (q (w 0x1f8c2194d1b83ea 0x1ea40844d1d8eea 0xd141a0877b02fe 0x34860d183de9a3f) (w 0x10ac2044d23873e 0x349e29e84f09a4b 0x2fe2694c20f163d 0x1872695c0f90ae6)) (q (w 0xc2c6924d2d8b8a 0x34961978b0b061a 0x34be1018217090d 0x1cdc38e86dd0bd5) (w 0x10c45684d318cf6 0x34ce0d483e095a3 0x181269ac7810fc1 0x10bc2814d378862)))) (q (q (q (w 0x34ee3648a649a73 0x13fa62fc1f118bd 0x40428f8aff0da2 0x34fe21184f09a7b) (w 0x5426a0c7170e81 0x1ba26a1c4f10076 0x1b343024d458b96 0x352607c850e9a8f)) (q (w 0x2fc26a5c71713e5 0x1c546a54d4d882a 0x1b9c0cc8bb89a97 0x2ee628785131646) (w 0xcc26a7c5730b59 0x9141b04d5183ce 0x2ae26a9c3110e12 0x1e6a6aac57b0afa))) (q (q (w 0x7a45814d578066 0x8bc560834503de 0x356603282fd0dfa 0x27726adc6c70e5d) (w 0x1e9c0834d5d8ae6 0x3586218844c9abf 0x4da6b1c0df020d 0xc8a5aec3df16ba)) (q (w 0x27ca5ecc32717b2 0x178a6b2c3a3074a 0x35c22f4d6783e2 0x35ae6ad85dc9ad3) (w 0xc8a6b6cbc90641 0x1dfc3ba8bf101e2 0x3cc5f84d6f8f22 0xf8a6b8c3270642))))) (q (q (q (q (w 0x27ca6b9c2d30356 0xf8c691839d0356 0x6741f94d7587ba 0x94c1904d778736) (w 0x1c4c3994d798682 0x35f636c84f09af7 0x35e617e8d7907b9 0x35fe1d086f916f1)) (q (w 0x34041a24d81845e 0xb4c58187911b07 0x97c13081f303d6 0x4da6c2c39f073a) (w 0x1b442804ccf999e 0x362668087909b0f 0x1de26c5c197023d 0x140a6c6c22b044e))) (q (q (w 0x3c43ba4d8f8862 0x1f0c16a4d9181e6 0xe741cf89ac9b27 0x365e0e983209b2b) (w 0x13f26ccc2e90d6d 0x335c27e4d9b8862 0x30405e85ac9b3b 0x1d540cc87569b3f)) (q (w 0x1d526d0c69d0e02 0x341a6d1c5910ec6 0x18e459f4d078872 0x36962db85f0967f) (w 0x171433f820b0bd9 0x28ee3878a3a9b4f 0x2b4a6d4c1b50171 0x172c30c4dab85d2)))) (q (q (q (w 0xdbc13b4dad8d2e 0x172c5f14daf85e6 0x70c6d44db18d2e 0x339e31c8ce69b53) (w 0xb526d9c1ed0eed 0x1b3c2f04db583e2 0x1b3c4e14db78642 0x1d843808a369b73)) (q (w 0xabc1558606946f 0x31c0c1877e9b77 0x36f615685af0b52 0x36fe0aa818902a1) (w 0x9e26e0c36d134d 0x28e26e1c64b0446 0xefc3ab4a3986da 0x1f6c20b4dc58d4e))) (q (q (w 0x1a645134dc79656 0x2aa63848aa89b93 0x27b26e2c7011b89 0x372e08b870b0a62) (w 0xd7a4fcc10f13f1 0xb7c5ad80b90226 0x334a1afc37505e2 0x1c5436945bb8b76)) (q (w 0x1cc23c9c7ef0f26 0xc92669c7110cce 0x37360f8830101e2 0x373e3b283bd07e9) (w 0xcb26e8c423161d 0x145a6e9c30d06e2 0x12d425b870316a6 0x1c0c6584b538966))))))) (q (q (q (q (q (q (w 0xb1c0f24cb18e46 0x1ca464d4dd58586 0x149c09c4dd78e3e 0x287c1ab4dd980ca) (w 0x227e44f8c3286af 0x187250fc3090719 0x171410881ff0816 0x2bae1898aea9867)) (q (w 0x376e13b80d104f5 0x92a6eec3110815 0x183c21e4ddf8032 0x3cc02d81389bc3) (w 0x186422c86209bc7 0x37960c7812088b3 0x17c26f3c1a91bb1 0x19ec38e87370dba))) (q (q (w 0x37a603d827e8e3b 0x1aa26f5c07d04fd 0x12d43aa4ded8cb6 0xc3445b4def896e) (w 0x37ce2db86d29be3 0x32443c8857f0e89 0x1a843ab4df58df2 0xfd26fcc3bf1bef)) (q (w 0x36a41f94dfb8762 0x37fe59b875e9bfb 0x9fa507c30b141d 0x1a443a14e018422) (w 0xa52701c6f50746 0x2e4525818f1622 0x8ec6fe82e505e2 0xec41ad8359047e)))) (q (q (q (w 0x3ac6f242f1861e 0x335e66b85009bcb 0x9fa56ac31115a9 0xb9c0378e058412) (w 0x9dc01c827c9c0f 0x28d66f28a349c13 0x382e028805306b9 0x3836278849d0859)) (q (w 0x1032707c15d14e5 0x1672708c1fd041a 0x384e3ab87550332 0x385639283c70ead) (w 0x1af424c80d709a9 0x1c3c3a04e178d6e 0x21c41ca88749c33 0x66428b4e1b9112))) (q (q (w 0xd740ca83589c3b 0x299436484fc832b 0x10544db4e1f8af6 0x12fc2274e218826) (w 0x189c2dc8afc9c47 0x12fc0d585ae95fb 0x13a408d85169c4b 0x189e3138c489c4f)) (q (w 0x31262e6823d0c31 0xc3c11f83c306b1 0x10ee02a843a9c53 0x38ae38d86750e6d) (w 0x17aa696c63d1a59 0x15dc6884e2d8c92 0x1c2c6f24d118af6 0xec418783589c5f))))) (q (q (q (q (w 0x38ce36b85ec9c63 0x167a6a3cd470a01 0x117a2a6c1990a9a 0x59a283c50b0a0e) (w 0xa5c1c680db02d6 0x38d604380170072 0x25e401280231039 0x10540fa85e09c6f)) (q (w 0x15542af80249c73 0x38f621084f09c77 0xe4271fc02b0f35 0x33c0414e41851a) (w 0x3916106832e9c87 0x1b4c30386590d29 0x17c02c8d888cb3 0x391e0ef824a9b13))) (q (q (w 0x38de4bc801b1c6d 0x1b5c16182cb0cc5 0x80c5e842c38daa 0x10f602a843c97a3) (w 0x246a21fc055087d 0x1284048491b80aa 0x375e3938dd68123 0x30da6f0c0531bc1)) (q (w 0x172c6154c3791b2 0x308e3908c229857 0x2e6a64bc683192d 0x18fc6d84b9b8cf6) (w 0x389e3858e269b63 0x23b2575c70b15d5 0x1a0c62048ed8156 0x2bd62748af49883)))) (q (q (q (w 0x2bc2616c04d1859 0x171420e4af18cfa 0x39261868330883b 0x2bb2682c3151a09) (w 0x1c2c5734aed8b8a 0x368e3818da295cf 0x2f426fcc7651bf1 0x1c041c74bd18cee)) (q (w 0x36ae3428daa871f 0x2a72619c63d1865 0x382c50c4a9d8a6e 0x305e18a8c169433) (w 0x315a60fc36d183d 0x22746684c578e16 0x33064bb8cc099a3 0x371a684c4051a11))) (q (q (w 0x18e46d34dc78802 0xbc61b482f09b4f 0x351a688c4ad1a21 0x12b46234d478df6) (w 0x30863ec8c20988f 0x323260ec36d1839 0x12b45d04c8d8a52 0x33fe37f8cfe9743)) (q (w 0x363269ec6ff1a79 0x1bfc4ce4d8d8096 0x35562568d54933b 0x313a70fc6f71c3d) (w 0x10047104c4f895a 0x36260238d889c43 0x2a5a6decc751b79 0x12dc30d4a97895a)))))) (q (q (q (q (q (w 0x15430d4e4b8966 0x173c6824e4d80a6 0x2a763858a9c9a0b 0x344260fc01f183d) (w 0x7460e4d118806 0x2a5e6348a96983b 0x393e1ba80770295 0x3946210853d140d)) (q (w 0x281c2f54e5394fe 0x395e37185ea9cab 0xa3433986970cc5 0x1a143398c9a9cb3) (w 0xb4c1688b029cb7 0x2b04130830303e6 0x1bf403289cb068e 0x1be468a4e5d845e))) (q (q (w 0x1bf411783449a2b 0x361472e4e5f85fa 0x361611786fd00ca 0xc542e681fb1665) (w 0x397654489ca9667 0x3986100821310f1 0x6ba731c101086d 0xdac1ad4b939726)) (q (w 0x7bc0f487769ccb 0x39a61ca87329ccf 0x35c2735c6690e69 0xe844884d71872a) (w 0x1ea40854e6d9322 0x37c0854e6f8f2a 0x39c60f889388217 0xcb25b6c4e916d9)))) (q (q (q (w 0x27ac01c84870616 0x2ef2739c04f0666 0x57c1c64bbd8cba 0x316273bc7291ceb) (w 0x273a73cc56b0ab6 0x1b9433149cf8e4e 0x2884148838b0ce6 0x20e448588cd0e4e)) (q (w 0x39ee73c869b015a 0xa3415180891495 0x39ec46682ed0ce6 0x39ee41c890b1cf2) (w 0x296a5d3c721174d 0x39f61fe83f705ee 0xe2a73fc03d02e1 0x2062740c3b30522))) (q (q (w 0x17c09b4e83814e 0xadc3a04e85834e 0xc2c65a4e878e8a 0x3a2604682a6996b) (w 0x3a2e3b286990eb5 0xcb2746c293139d 0x126435b4e8f8612 0x1b846fc44998d7a)) (q (w 0x3a4e1d983889d23 0x29aa5efc3b717bd 0x29ae0af8729090a 0x3a1409a8d910f21) (w 0x1b3439f84fc9b23 0x14844e586090c16 0x18bc11784310dfe 0x3a5e0318b129d2b))))) (q (q (q (q (w 0x9274cc4a30e6d 0x1a1449b4e9b8d12 0x19e401249378546 0x64405c468b8d16) (w 0x942e789cf1baa 0x7ec59a8c27011e 0x7c00c8a6b062a 0xa6c3314c278512)) (q (w 0x2a0c1e88dd50596 0x173c4e787270322 0x2240128a21135e 0x645358315011e) (w 0x21c214dc289003e 0xb2e0d483dd14a6 0xf726eac2fd15fd 0x19dc74d4e9d872a))) (q (q (w 0x273c2b580249d37 0xa2400f801914d6 0xb2e16583e09d3f 0x1fc2750c70f14c9) (w 0x24da3f8c2030d12 0x6453582dd184e 0xe440c8829b003e 0x309e18a82890716)) (q (w 0x5340aa83491851 0x35415e80b901a2 0x2b1c47d40d18322 0x3a7447c88e7115e) (w 0x80c74d82a4857b 0x3a7c1c18c269d47 0x177a1c1c3151486 0xa8c14e866503ce)))) (q (q (q (w 0x2cd41738a629d3f 0x290c49b4a63803e 0xe240ad8a63062a 0xe0c60b808f0512) (w 0x298e00f801914d6 0xe0c1c4815b05ba 0x2cca1c1c289003e 0xa6c60b4b33847a)) (q (w 0x7c00c8a6b011e 0x2cd61ca89008537 0x5c25e1cbc30711 0xb740ad838901aa) (w 0xa2414d82a3182f 0x1a2c72d4ea5803e 0x7c00c8a6b1d4a 0x2cf659e87448d17))) (q (q (w 0x3a9636786c30681 0x64535829b126d 0x7941008b33003e 0xc5414485cd048a) (w 0x7c1448bed05ba 0x29ac60b89369d4f 0xa6c144801f0032 0xcfa60bcb330632)) (q (w 0x9219fc3470d8a 0x7c00c8a6b0ce6 0xd1c16e82a2868f 0xa6c01289cf02b6) (w 0x7c00c8a6b0512 0xaf612882bc868f 0x249c4948ac71201 0x3a8c0f38201057a))))))))) (q (q (q (q (q (q (q (q (w 0x6453582890536 0x7c167839b0d16 0x273e34282a4857b 0xd1c144829b057a) (w 0xa2400f8a631786 0x298e16e8bca857b 0xa2414d838902b6 0x2f2a535c347003e)) (q (w 0x3a744574bc38512 0x22cc34282a50402 0xaf45e182cf0736 0xa6c144868b068e) (w 0x7ec4e742bd94d6 0xd1c144829b057a 0xaf45c18bca857b 0xd1c00f82890536))) (q (q (w 0xaf45f68a62857b 0x7c144829b068e 0x23e431988ae8537 0x65471480b8857b) (w 0x11ec0df889e939f 0x145a535c4810906 0x1c1c5864bc38dc6 0x2f2e58d88f2961b)) (q (w 0x1c046f74bed872a 0x23ca754c7251d47 0x1cc4755c3950662 0x3abe5e389789d5b) (w 0x22f2758ceab1525 0xd8c1b488f318be 0x25e475889211bf6 0x12d425b830f17ba)))) (q (q (q (w 0x3ec1a24eb392da 0x2d5275bc3051d6b 0x3abc5aac4b5096e 0xaac06182d49d73) (w 0xe6c1a083df07ba 0x25e43f9875b0f96 0x2a4c66986cb0e26 0x17742098bed0e62)) (q (w 0x12dc128864b12aa 0x16e449a84a7096a 0xf7275dc6fd0c46 0x19047254ebd8736) (w 0x3b061b7832c9d7f 0x2a6a6f7c7051bdd 0xc1c1964ec383ce 0x36ba763c3651d8b))) (q (q (w 0x2f6a6d7c647041e 0x9a45a44bdb8736 0x90c485426984da 0x37c1a2426d92e2) (w 0x3b261ca87349693 0x396c75787651242 0x199424088d90d06 0x3b2e1b28d129d5f)) (q (w 0x9b253ac30914e9 0x23ca136c6ef0de6 0x22f446c8eaf14ea 0x259438589dc9d9b) (w 0x314c507824e9d9f 0x19041338269016e 0xba425b84b10d7a 0x3ac41fa892098a7))))) (q (q (q (q (w 0x2de41cd875b12f2 0x12d4485824f03c2 0x9a41368223016e 0x12c435e864104ce) (w 0x1d6a134c2e9096e 0x37bc4bc426d877a 0x9a2758c70d0e1e 0x25c462988f31d66)) (q (w 0x3b3435e864104ce 0xba433284b1096e 0x12043418e5b117a 0x37ea134c8d90cfe) (w 0x314e1ca892106d2 0x1cc46298ecb11e5 0x25e2629c2e91d62 0x12d425b870f17ba))) (q (q (w 0x24841ca88f29bf7 0x79c13b836906ca 0x1abc6fd87311536 0x25b4174866518a6) (w 0x314e75f89710cfe 0x3abe0f38eaf1795 0x12dc2588ebb0d79 0x5744054eb185d2)) (q (w 0x3ac475c89209d67 0x199454d81e71d5e 0x19fc4b68ebf12e2 0x396c1348c531216) (w 0x22f446c84810d06 0x314e3b28b5484d3 0x2a4a594cb290715 0x7c412f4eaf872a)))) (q (q (q (w 0x2ebe5d78c009d63 0x392a75cc67f11b1 0x396a572c97115ca 0x120446c8683178e) (w 0x7c45e54ebb8cca 0x9225e5ca9b03ce 0x2c9472585cd17ba 0x3aec4bc8bcb12e2)) (q (w 0x12cc05b84b5096e 0x3ae44b682510cca 0xbb446c4e4b84d2 0x12d425b826c9d77) (w 0x3b2e0f38b1a9d7f 0x2f1a5e5cbcb12e1 0x2d544bc4ecd8cca 0x392c35789751d9a))) (q (q (w 0x2d5624084831882 0x188c768cd5b0bbd 0x1b741a886209da7 0x25943ad8def16a6) (w 0x1bc44bc89711216 0x1bac37686ef0de6 0x2d4e25984b5096e 0x25e438783091d59)) (q (w 0x2f2c76981e71d52 0x396c76981f111e6 0x1abc33284810d06 0x2d54490896d1c96) (w 0x9a675c88d904d2 0x11ec44f81bf16c9 0x2eba5aac4810906 0x2d9625984b50a32)))))) (q (q (q (q (q (w 0x15ec5328d770b51 0x1c2c08b8a56975f 0x29ac1f94bcb86d6 0x35de3878a650736) (w 0x25e44ba8bcb12ca 0xdac35887650ed6 0x29ac1fb46b192d2 0x25a41b58ea10736)) (q (w 0x1cda535cebf12f2 0x392e1348def8e3e 0x25d45358bcb12c9 0x2d52358c6b11c96) (w 0x1ac61b586b10eda 0x1db4535cebb0d75 0x12c413484b716ab 0x14642918ece9c97))) (q (q (w 0x29aa754c4b3096a 0x12c425b8ead8ed6 0xaac12f4eb984d2 0x328c5a1831f04c6) (w 0x3aec35d876512f2 0x31ec47980f101e6 0x2b3c74281370342 0x25540328eb912ea)) (q (w 0x277428b852f01f2 0x12c425a84b709c2 0x24d442684b3094e 0x1c2c754892104d2) (w 0x3afe109880a9d73 0x21fc7258eb912d1 0x3ae631189210d62 0x12d425b876504d9)))) (q (q (q (w 0x12c425b8a6a84db 0x323455b4a6b84d2 0x323642684a7188a 0x3b3e42684a7156d) (w 0x3b3c769c1a10b51 0x399c1314ed58af6 0xeac2d687d5018e 0x3b5404b805f034e)) (q (w 0x15ec3118935109a 0x3a847438c8d01e2 0x29ac3b589751bf6 0x25e42bd8c7b11e6) (w 0x3ae44b286f104da 0x21fc7548e4b12d2 0x9b649083350d62 0x25c411180f91619))) (q (q (w 0x12dc4e583410686 0x2e8a358c4b3096a 0x18841f986dd037e 0x259435887070736) (w 0x34043ba8d7701ba 0x18c43f8df506e2 0x2d425b805d00ca 0x213425984a70902)) (q (w 0x29ae184870f126a 0x374c405821311b1 0x1c1c31085cd13b6 0x12dc1b88d7712ca) (w 0xf9c4f54b0d8966 0x145c4f4811f071a 0xc2425980b5096a 0x227c0ae8ebe991b))))) (q (q (q (q (w 0x25944a0838d1636 0x1b8c2e688d9191a 0x11ec25b86210dba 0x1bcc25984810906) (w 0x10b24a0c3091216 0x13c43bf84db1762 0x15ec0808e8509fe 0x1b6438389650a82)) (q (w 0x2c3443f8cbd1282 0x2134253847b14d6 0x25e448586f3126a 0x9a425b86bb18a6) (w 0x168c60789550962 0x1fa47318e969283 0x32f43c08d8d1b22 0x129c0328dcd01e6))) (q (q (w 0x8bc1138935109a 0x2772535cb010456 0x12d43838b0d8a62 0x38e43cd4bb18966) (w 0xcf427f86cd09b6 0x2ec44b28a650af6 0x23cc5808a6b10fe 0x25b44aa8c0f1282)) (q (w 0x8ac4b886390c7e 0x21341118227045e 0x25e438786f3126a 0x168c3118ebb18a6) (w 0x2506490826d1216 0x37c6fa879d01e9 0x3ac41a2805d00c6 0x213425382fd1602)))) (q (q (q (w 0xdc46bb4a6b8e1e 0x25b453589549763 0x188c37986390c7e 0x13e43044a6b824e) (w 0x25b42dc86d309f3 0x25c474a89550c8a 0x23cc17e834514d6 0x1bcc53283a71762)) (q (w 0x314c4bc870f0c46 0x143a535c9211d76 0xbf41a280f90a62 0x2ec637984b3096a) (w 0x23cc646c3711d1d 0x242c53589651762 0x4d2535c92104da 0x3624680825f0062))) (q (q (w 0x3a141d383a91bea 0x21342538345067e 0x31146644bb1926a 0x21342538031190e) (w 0x19432289549aef 0x2c0c0f58ca312da 0x188c49a884d094e 0x16ba651c0fb01fa)) (q (w 0x17c6678d91818e 0x3f46bb8ca3034e 0x25e43878bb1074e 0x328e311892118a6) (w 0x97c12e805f1991 0x213425383a71946 0x168c6098bb101fa 0x1bcc62989790e1e))))))) (q (q (q (q (q (q (w 0x9b448586231242 0x97a651ca6b10fe 0x24d42538d891aa2 0x332617d80fd0c46) (w 0x98431f806512a9 0x332434882af12e2 0x1d0c3588b7911e6 0x304c5d889651946)) (q (w 0x1c3c535887f0b46 0x242c3798c5312f2 0x404311892104da 0x29ac43f8c131762) (w 0x314c4bc870f1282 0x242c37989210c46 0x25d2136c5a304da 0x12c425b826d1d5a))) (q (q (w 0x25a2136c92104d2 0x12c425b826d16aa 0x2c7a136c92104d2 0x8c43ba46b1840e) (w 0x110c7678c910c12 0x16a42d38177018a 0x38c54b8b2d1d0e 0xc6c18f86d31452)) (q (w 0x236435888f31c72 0x2f1c39986690cce 0x248449a884d094e 0xc6e38785b90dde) (w 0x2c7c507820d1015 0x22f2358c36f13d6 0x7ec14f431b8636 0x2d4057880b127a)))) (q (q (q (w 0x2ebc4b2494190a2 0xbf448583691c4e 0x29ae38784b3096a 0x169c0bb80c50f21) (w 0x2a5c5968e870b52 0x129c5e386690cce 0x7b43ba870f109a 0x213406e8a6b064a)) (q (w 0x3a22535c6ef126a 0x29ac4a08b1f8412 0x23cc71c88d9113e 0x120c23d831b0d62) (w 0x16e445e89210902 0x25e44b48c0f12ea 0x1aec3b2876d0ed6 0xbcc4b6897112aa))) (q (q (w 0x22f432386410c96 0x12c425b892104da 0x1a2136c62304d2 0x7cc2ed82610892) (w 0xad43f28789086e 0x311c3f78e0319ba 0x16945e386690cce 0x2cb453287430aee)) (q (w 0x213425383d70352 0xc6e38786ed126a 0x1ac618483670659 0x8041098eb30711) (w 0xe6c1988941852e 0x2364167831b07c2 0x120423d8309113e 0x250458d431b8906))))) (q (q (q (q (w 0xc6c0d583e10736 0xba445e8b43113e 0x1204241847b11b2 0xc1c198431b859e) (w 0x26ae4d58b1a9283 0x191c322863905f2 0x2dc057831b12da 0xcfa17cc62307a6)) (q (w 0x242c1d0831b845e 0x2d9407c8971117a 0x304c287863f0c96 0xbe428c8c0f1802) (w 0x12dc39c876f0d76 0x9a425984b1096a 0x168c136872b07a6 0x29ae1178c8885f3))) (q (q (w 0x2d5625a84b717b9 0x1c4c4f98dbb1ae9 0x1cd43998e250cd2 0x16e449a884d094e) (w 0x2fb25b2cd2319a6 0x2d9446c8bb1840e 0x303c3778b551216 0x192c4b6897112aa)) (q (w 0x168c31186470c82 0xa641c84b5592f2 0x4f414c817096cb 0x13940ae80ef0722) (w 0xcb4109837d1016 0x2f741848eab1486 0x12dc46c8725113e 0x120424184b508f6)))) (q (q (q (w 0x26e4539413d87a6 0x2a14386815d1a2e 0x19a44b649b98e66 0xb444b889f3167e) (w 0xf7c1ee89cb0356 0x24d442684b3094e 0x84c49e4bed9a46 0xe6c1c581db052a)) (q (w 0x1c4c388830917da 0x1cd43998a850e1a 0x2d405784831372 0x4f445e8851016e) (w 0x1bcc17c897916aa 0x11ec44f826d1216 0x1e0a057c4810906 0x206c2d480b58356))) (q (q (w 0xd14304865909f6 0x1ccc54286c70d92 0x2c6a05bc84d094e 0x37ec39940af815e) (w 0x25e45aa813d015e 0x3af2057c26d05f2 0x1d8c35d875b059e 0x9a425884b5096e)) (q (w 0x2d4c3b18978827b 0x16cc0b842f98dda 0x12dc14b82990d76 0x3ba2d9c2690962) (w 0xe441c486df0692 0x804405815d0b66 0x31e4183832d0426 0xcb41b3836507a6)))))) (q (q (q (q (q (w 0x11ec46c889f060e 0x25a413684810906 0x2d0c4bc45b3815e 0x277c6b0413d827a) (w 0x192c1b984f312aa 0x2fc40088bd0b0e 0x27cc3be82d3018e 0x1d0c32882af19b2)) (q (w 0x1aec3b189790e8a 0x129c25884b7059e 0x188c1348935109a 0x22f232cc96905f2) (w 0x69443f837319f2 0x129c3f689f3151e 0x202e1f08935109a 0x26415a8cff035d))) (q (q (w 0x1ebc40085871016 0x1d0c32887730efa 0xf8449a84a70e8a 0x22f45358b1a835f) (w 0x1aec75182e912e2 0x6bc4bc87630e4a 0x9a425884b70cb2 0xc2419682f90c46)) (q (w 0x2e4445e41af92d2 0x1d8c39283731d46 0x67c4bc833f10fe 0x364a2c3cc6f02ea) (w 0x336419f8773045e 0x1d143a181810ca2 0xb3c35d876312f2 0x28404b858707c2)))) (q (q (q (w 0x129c25884b7035e 0xcb417c8269126a 0x1d120d7c9690612 0x1aec3b189790b06) (w 0x12dc2c383e1059e 0x1a4a2c1c2690962 0x143c40c80f90636 0xdf41698535014e)) (q (w 0xabc4b28bb1117a 0x25e43a287430b02 0x12dc16786bb0ec6 0x12cc25384b1096a) (w 0x11dc1e98269109a 0x4f4184832d0b06 0x25a417c85b31216 0x18822c1c26d015e))) (q (q (w 0x25c43838587986a 0x3e419f8223045e 0x12d425b85350a1e 0x14fc4d544b38966) (w 0x1c9428a8ea30cb3 0x25942c089790ec6 0x2ec445e837d0966 0xdf2259c90b07a6)) (q (w 0x145475182e90cb2 0x25e43b187250d76 0xf840ce84b3165a 0x9a425884b70b06) (w 0x4f4184832d07a6 0x25a413682f90b66 0x85458d42f9815e 0xbe433481ae8967))))) (q (q (q (q (w 0x242c259896d0e5e 0x6be13680af0b66 0x25e43b18ea316b1 0x1b2c386870f1762) (w 0x25e43b1875a85f3 0x12d425b839b0742 0x236417c81ae8a2b 0x16cc485813d0a2a)) (q (w 0x2be13680af12d2 0x2fb40e980df1271 0x21342538b790c3e 0x6be0188395126a) (w 0x22f4218864b12a9 0x2dc19e822f0a02 0x1c0c4b889651802 0xe6c1ce875f0e02))) (q (q (w 0xc844858d23035e 0x1c4c3888dfb12f2 0x2d0c542870d0d92 0x12dc59887350e66) (w 0xe5409e8969096a 0x1b0439940b78c46 0x23cc1ca80b7027b 0x1dfa057c26d015e)) (q (w 0x227a034c0690f12 0x120c240847b0ada 0x2be0578975016f 0xe420d7c6c70c0d) (w 0x2f743b7416d82da 0x12d425b88d905da 0xbe6087835c84db 0x129e25a84b717b5)))) (q (q (q (w 0x284c4b681e71c65 0xe5474e84a716e2 0x18cc5638ae4894f 0xc24259896d1aa2) (w 0x23cc17488bd059e 0x24843b788bd094e 0x25d416782ed05d2 0x1ad405b826d1216)) (q (w 0x9a425884b70d72 0x227a057c8d9015e 0x1204241847b0ac6 0x3e428140af815e) (w 0x9a60ef8248816f 0x10320ebc5bd03ad 0x81410c826d89ca 0x120627084f088f7))) (q (q (w 0xdac241c1bf07e5 0xd647178356894f 0x1dec3d080f68963 0x12de0e98778896b) (w 0x145607880f30f01 0x306a2c1c20d0665 0x1f441cc45b3837e 0x1c2c1878ade8733)) (q (w 0x27742a28c568cb3 0x1ebe187835c8ef3 0x15b42ac8569113d 0x15ac2ad8c9a9017) (w 0x15b4449484d9152 0x396243fc91510a3 0x264c47188bd8b96 0x19fc47148d98e4e)))))))) (q (q (q (q (q (q (q (w 0x156442648f3992e 0x33c03f490b8912 0x172c3938e589243 0x156c2b58c3d126b) (w 0x9f249ec895119e 0x24e206cc0d301b2 0xa34447495583da 0x31da4b2c56d1016)) (q (w 0x2dfc011801b0916 0x2c744cb4969815e 0x22a41ca889492db 0x85c21485f292e3) (w 0x107c26384668853 0x1a24214441f80e2 0x25d652788ce8853 0x24524bcca8b0a21))) (q (q (w 0xe5449449ab966a 0x19fc53f49b99326 0x2bc05c4a6b8b8a 0x28860578a208173) (w 0x2a7a541c0af1505 0x2bc5914a8f815e 0x28660578a18953f 0x295216ec0af05b9)) (q (w 0x2bc5b14a55815e 0x2416057890495bf 0x26ba52dc0af14b5 0x2bc1e649af815e) (w 0x35605780d4879b 0xb6a572c0af16b5 0x2bc01242db815e 0x292e0578a4a804b)))) (q (q (q (w 0x307a58ec0af1705 0x2bc57d4b23815e 0x2cd60578c1c95f7 0x30425a9c0af1829) (w 0x2bc0114b55815e 0x6e057801a8047 0x2aa2553c0af154d 0x2bc6984aa9815e)) (q (w 0x2d6e0578da896b3 0xbc25b1c0af1771 0x2bc38e42f1815e 0xd7e057835e8e3b) (w 0xe0a5c1c0af1bf9 0x2bc3454383815e 0x2e460578e3a8d17 0x309a5d8c0af1cf9))) (q (q (w 0x2bc0684bb9815e 0x24de057893681a3 0x1d725edc0af1d35 0x2bc753475d815e) (w 0x30060578c1697db 0x298a1a3c0af068d 0x2bc14d4a63815e 0x2be05789ce8537)) (q (w 0x14324e7c6650bd9 0xc5c0134c0f9b16 0x304e21588209823 0x229a5c2cb851159) (w 0x186260ac8a10df6 0x7641244c178d3a 0x88c1cd83568493 0x273e0f389ce9837))))) (q (q (q (q (w 0x4da60ec2ad1add 0x159c4554c1f82fe 0xf1c4b445679316 0x1a8405c4c27861e) (w 0xf343ac87570b32 0x14402a8512986b 0x1bac270877898a7 0x260c570843915d2)) (q (w 0x1af23bcc6ed0de2 0x12e4167860f0c2a 0x25b422683e316ba 0x2d8c2b6842f0ede) (w 0x19409b80f91156 0x1bac3bc89610c6e 0x1bc44c18ae115d2 0x262c0d481271812))) (q (q (w 0x260a307c6ed125a 0x1de637686f10a5e 0x35ba5aec5730b51 0xf7c16881e902fe) (w 0x25b41f18321197e 0x4dc6f188ab0ada 0x183c3bc896100ca 0x1b144c58c090352)) (q (w 0x25dc4a78867024e 0x4f2307c6ed125a 0x183c2b0899712da 0xdfc37688c90dda) (w 0x2e6a307c1270632 0x15b445047798842 0x38f2644c6f11813 0x328e2978c9789c2)))) (q (q (q (w 0x13c4452894918a1 0x314627086c30ada 0x28dc34e83510c35 0x314431186331222) (w 0x138421c8a331946 0x1bcc3078c890a5e 0x33262b688a69913 0x1ad2644c6ef1912)) (q (w 0x1d8434e8681098a 0x31443118c2b18ca 0x14bc28685971946 0x28fc46288bf09c2) (w 0x1bac64486ef0de2 0x10ec59f46818c1e 0x1a745ae8754947f 0x1c6437581a90ec2))) (q (q (w 0x22525aec12717fa 0x1a045ae8c518ada 0x15b445146818c1e 0x3322340c68116bb) (w 0x29fa340c6810dde 0x1b0431d85c5136a 0x32260f385f0936b 0x1a2433b8a69184d)) (q (w 0xe5452789ab0406 0x171431d8a7f156a 0x309c4da88f2984f 0x1bac31d85c514fe) (w 0x14bc2784c278ba6 0x1084613897f09c2 0x309e37986f10dde 0x29a467fc30f0dd1)))))) (q (q (q (q (q (w 0x17c2534c3951356 0x238c215821711e6 0x2454188831310f2 0x30b42254d318ba6) (w 0x35de012880e9ac3 0x1ba46c5c7211099 0x1384534813d1a62 0x1bcc37585c5147e)) (q (w 0x4f251fc6ed184e 0x1bbc51f89931372 0x29a63928cfe947f 0x248c48085c509c2) (w 0x183c3758a3f1252 0x1a0437986f10dde 0xf1c5d5884c947f 0x309e1ca8a4f1356))) (q (q (w 0x1bc44c08db11099 0x264a67fc6c11cd2 0x1b043778cff1cd2 0x34c607c813699ff) (w 0x19418783c706b6 0x1bac1ca89ab12be 0x270c4c74d938de6 0x364c7348da98d8a)) (q (w 0x1b0429481a919fe 0x183c093831906fe 0x26141ca89c299ff 0x1a043628cff1312) (w 0x24f44944a3f947e 0x28fe3778a3f19ff 0x28fc4598e69118d 0x28da340c6c10d02)))) (q (q (q (w 0xe541914a37878e 0x10ec59f897e947f 0x1a746c58da29b27 0x183c2b089931302) (w 0x183e37886ef0d02 0x4f26c5c9c312f9 0x183e3078df5872a 0x29826fdc5631129)) (q (w 0x183c6fd4a61861e 0x1a746d1460f8d02 0x109c34485f28d03 0x37f62e486e89bf7) (w 0x2072717c56d1155 0x2fcc5d5856b0036 0x23941c183b116aa 0x1bb45748e3b9156))) (q (q (w 0x6c4144e4b8c1e 0x398e01180251cb3 0x289e3b2869d144d 0x102273ec9cd11c1) (w 0x122c744c023004a 0x2dea74dc42b084e 0x13042d34e9d944e 0x3a9e513860e9d47)) (q (w 0x392c379860f1cf6 0x27345d98b5a9d53 0x23843b28df9061e 0x1bac7548913077a) (w 0x1bcc377860f0dda 0x3a9c449460f9c96 0x229c3078e4b0de6 0x86a307c6ef0c1e))))) (q (q (q (q (w 0x18cc4ad4ea78036 0x12e435d4ea98c6e 0x392c392860e9d57 0x6c01280268c1f) (w 0x944204e4b8046 0x13c2756c01b0046 0x102c4ee4eb38856 0x14b45c8801b0046)) (q (w 0xc4c6ee4b918abe 0x3ae63948e9a9bbb 0x38da75dc4e90dd1 0x36b475ec5690ab2) (w 0x2b8457482430c82 0x265c30786ed0dd6 0x37d44964ebf8dda 0x38c275fcebf0dda))) (q (q (w 0x2b8412186eb06d2 0x3afe5748ebf0c1e 0x17ba767cde506c1 0x8fc05c45ef9d36) (w 0xc3c767838c9dab 0x2132767c719078e 0xc3c1b04ed79016 0x33244c94ed9878e)) (q (w 0x3b760af8e4a9db7 0x3b3a76fc5691c95 0x2dec4bf89810486 0x3b3e37886ef0dd6) (w 0x3b64770c50b17b9 0x3b8e320869d0c36 0x3b3c43f8edb0486 0x49c37986ef0dd6)))) (q (q (q (w 0x3b3e6fa860f1d7e 0x33fa76dc68d1c29 0x377267fc6ef1d9e 0x1b94121861d1c12) (w 0x3b3e3708a269c13 0x90c1de836906b2 0x1cc2772c60f0dd6 0x1b043628321139e)) (q (w 0x39ee73d8892939f 0x1bcc67f8ebf1dca 0x1bbc378897e9dcb 0xbc40298e309dcf) (w 0xbcc1fa42f186d2 0x244c1de83690eca 0x33fc77286ef0de6 0x3162307cebf0c1e))) (q (q (w 0x188267fc55d0ade 0x368a75fc6a30b96 0x1a7430d4bcd979a 0x2e42772c6411b47) (w 0x246c30c4b918aaa 0x19045e6491b8c42 0x4f448a4bcd8d3a 0x3ba62cb8758827b)) (q (w 0x52a529ca5310e9 0xd5c1ae8e0901aa 0x3bae039836d0486 0x2e2776c1bd02a9) (w 0x1e47764eef80f2 0x3bce03681549de3 0x3a6a77ac5730eb5 0x8ec5244ef797ee))))))) (q (q (q (q (q (q (w 0x382c1e68a549493 0x3bee122861c9df3 0x274277ec7211d35 0x3bfe17789d1837a) (w 0x2e437286a71235 0x1a9e121836d1df2 0x2062780caa7134d 0x156c74d40138026)) (q (w 0x308e1468c229e07 0x6c0118025103d 0x3c1e0de80b89e0b 0x55408a80770171) (w 0x8c4124f09829e 0x29061058a409e17 0x26fe4df856b09a9 0x3c3639185970ea9))) (q (q (w 0x185a6ccc6411b31 0x552787c7550a0a 0x6dc05c4f1180f2 0x85c2f84f13838e) (w 0x1c9468b4f158856 0x1c8c2cb875e9e2f 0x3c6e285875e9e33 0x3a6a78ec5990171)) (q (w 0x3ba278fc4f1176e 0x90c1af4ee98e46 0x3c862688b7486bf 0x3c8e1b6824306ad) (w 0x2d8c792cddd06b9 0x34b67928d2c9e4f 0x2bac1ae83111039 0x20746818eba95d7)))) (q (q (q (w 0x2e6c38f8aed0082 0x3aee2e288690cf6 0x1bb44b689cf132d 0x2bb410188e4939f) (w 0x1bac4e7867b1d76 0x1714378898315d2 0x34b24e7c6ed0c72 0x34b61b682431dd6)) (q (w 0xc8275dc6ed1c5d 0x7c475d8f2592da 0x3aee37689910d8a 0x3c9e3208eeb1e4d) (w 0x3aec464836d0486 0x2ba408b88690dd6 0x183c44586f11306 0x3c944e785610dda))) (q (q (w 0x273c4c886c503e2 0x3bac57549cf8dda 0x21a41b682430c82 0x14c44e74aeb822e) (w 0x2ba43758aeb1192 0x1bc44c1860f1116 0xdac52b49cf8dda 0x2ba408b86eb139e)) (q (w 0x183c44586f11306 0x3b8453049cf8dda 0x273c375869d167e 0x1bcc43986f11102) (w 0x94418c837f0c1e 0xc8451b8a5295d3 0x1bcc43989cf0d8a 0x2ba4575cba50c1e))))) (q (q (q (q (w 0x2602574c2510c1e 0x26025d2c3951812 0x2e946c98779136a 0x26d64e786f10dde) (w 0xe54374830f10fd 0x3c7a5d2c4e10e4a 0x1ba4390874b0ea6 0x45c6e585111bba)) (q (w 0x1d2e2708eb30b8a 0x1bcc37589cf10a2 0x1bac4e7874b027a 0x1bcc3758ba50de6) (w 0x26d42e28ae9139e 0x248c3a58900827b 0x1bcc37886eb027a 0x53209ecae9139e))) (q (q (w 0x1d4e036874b837a 0x107c00d49b59506 0x9142cc840d0172 0x30ac2738053048e) (w 0x33a431d8acd171e 0x107e08b8439153a 0x21040af856f0035 0x1a2c5d5838d1e2e)) (q (w 0x1a2e46d83c7061e 0x21fc51bca37139d 0x36a254ec72b0de6 0x2a7461386c10e66) (w 0x2e9609e89cf0de6 0x19944668c2319fd 0x18cc0f888930bbe 0x1bcc3618a371222)))) (q (q (q (w 0x22da361c13d139e 0x30045d98f17136a 0x25c44ba83c7061e 0x1b0c19089010e4a) (w 0x2404493811703e2 0x1b1409e8ba51246 0x273c37986f10dda 0x10dc225413d95d2)) (q (w 0x2dec34588a08d87 0x1a2e38c872b0de2 0x2204377853d1b25 0x273c09e86f10c1e) (w 0x1a2c4e749b59b16 0x26041ca89b48d17 0x1bc449186c50d16 0x9443078aea8d17))) (q (q (w 0x14145ee49b58a62 0x1a2c4e7869d167e 0x14c44394a37827a 0x4f4379860f146e) (w 0x1a2c09e89b50d16 0x6c0128f0a827b 0x1bcc51388728d17 0x26d630789cf027a)) (q (w 0x26d64da8725139d 0x1c9409e8e9d139d 0x3b3c7324a27939e 0xef45138117146f) (w 0x26d409e89cf0dd6 0x4f43798e7a936b 0x15a4345413d936a 0x107e29b841e936b)))))) (q (q (q (q (q (w 0x125462c85971555 0x190c5838c2b08ca 0x289e29b843900fa 0x3c02555cf1d0eb1) (w 0x44c3538ae980ee 0x273c3758f23175a 0x220409e88bf06da 0x273c1e3860f0de2)) (q (w 0x112c3a480668d4f 0x28da575c78900cf 0x45c6fa88b3077a 0x183c375886d118e) (w 0x1a9c54e813d139e 0x273c3758ee2946f 0x1a9e51b82430d4e 0x224c33289bf0d71))) (q (q (w 0xba4190873103ce 0x1b14466869d0c82 0x22c451389150d82 0x2dec3078873027a) (w 0x2a744d586eb139e 0x3ba362c6f30d4e 0x3c3c78449bf82ba 0xfec39085cb077e)) (q (w 0x126470b8f0d18b2 0x1d9434e82f30c82 0x20e451386c506ea 0x1a9c5bd88731162) (w 0x273c379860f0dd6 0x2ac405c46c5827a 0x26c43ad86df058e 0x19043b18681179a)))) (q (q (q (w 0x20e429a85910d3a 0x1a9c5bd88731162 0x1bac4e7813d0d8a 0x92a09ec6f30c1e) (w 0x23845dc8ed9050e 0x1bac453872517d6 0x221c08b8ae10632 0x3b9c37989130c1e)) (q (w 0x1dd2340c6ef027a 0xdb453046a783da 0x244c3408ae1022e 0x3b9c30788870de6) (w 0x4f609e86ef0dd6 0x183e45586f71141 0x1a0601c804108c1 0x3512362c5cd1df5))) (q (q (w 0x15ac61f49cf8e36 0x25e40774a278ab6 0x25e618984e90236 0x46c0778a8b1c4d) (w 0x6f450c4a3789d2 0x91c1e18360953b 0x43c53b4ab18e12 0x5740b84a77861e)) (q (w 0x2a7609f8a9c95c3 0x2dee0ca81431e01 0x231a5d2c1a30b51 0x232a5d9c8af072a) (w 0x19c46204a4f949e 0x2f3646c884c9773 0x326a600c5f5072a 0x13ac5a18dd71a8a))))) (q (q (q (q (w 0x1c24600856b0ab6 0x1c346a24c01861e 0x156c27587331c6e 0x30044cb896d0ad6) (w 0x30062b6830f0e12 0x2d0c611c3d70b51 0x15ec615cea1184f 0x23f429888f51883)) (q (w 0x15b428c8c0111fe 0x352c2238ca09803 0xf5c5328e1f0e8e 0x16a425d83db0346) (w 0x22842bd8e250b4e 0x209c44e85310c6e 0x146444d888d112e 0x94011840e98b3))) (q (q (w 0x273c374848b0036 0x1c7c2ac856909d6 0x328638484eb861e 0x22ac674cb431151) (w 0x3004650889112e2 0x100c70f893a9803 0x31362558c4c9943 0x358c08380e50645)) (q (w 0x33fe1d28d20820f 0x26223f3c7e70f79 0x13ae384839509d6 0x7c42088bc11309) (w 0x314131844f03ce 0x19945c982d300c6 0x26243878eaf18de 0x18dc42b89670ada)))) (q (q (q (w 0x2f064c58ccd12b2 0xc840f381f11675 0x9c014808d17e2 0xb4c46e8c610706) (w 0x2f041f183df059e 0x24fc4b3812714ee 0x228c4c588c110ae 0x300447b853d09d6)) (q (w 0x55c07444eb8a32 0x55e275893c81d3 0xc840f781e90f35 0x13ae36884db0646) (w 0xc3c3d78e0b16f5 0x55c1b682430e12 0xd64372891a82af 0x29943a0839b0d1a))) (q (q (w 0x246e2bd82430e12 0x246c3648b5f0f5d 0x15ec12187091677 0x1ac40ab4b5f9246) (w 0x210410988da82af 0x804109802696f7 0x81410c88b69783 0xe2c160824a9803)) (q (w 0xb741534ccd86c2 0xd840ef838a9a43 0x5745bb80b883bf 0x13c7774b77803a) (w 0x12402685029b17 0x36a6218889a9b27 0x385e70f8df5914e 0x10c462c84eb09f9)))))))))) (q (q (q (q (q (w 0x49c45388971136 0x224428c857b1b26 0x14c40ab853d1142 0x31662b6888d0ada) (w 0x38ba0efc1df1999 0x5c262ccb5d18b2 0x31646284ccd8366 0x24ec2bd84fc98b3)) (q (w 0x13aa74ec403080a 0x10c470f84fd1846 0x3a744c0895f0af6 0x3aee6cf82629d5f) (w 0x3abc767c3951685 0x26e45a14ee1824e 0x14f47708ee39326 0x3164298851902ae))) (q (q (w 0x214c2bd8d929dc3 0x3b8629885191dc2 0x8b41ee82b70c15 0x41c3d4879505a2) (w 0x13f42808e970afa 0x13ac29e89610862 0x25b44ca89830c5a 0x3b84433894f12ee)) (q (w 0x55c19a81270a62 0x231a770cc590a32 0x2324773cbb31686 0x2cb2770cc591dc2) (w 0x357c6304eeb9846 0x13f474b850309b6 0xe9429e88ef0862 0x14c447a857b1d42)))) (q (q (q (w 0x23ec45788fd0c5a 0x3b8441988f111fe 0x55c28c8335024e 0x2d0c4c54d5f98b2) (w 0x357c47b8989072a 0x3140d64d5f98b2 0x3a1c2d485a718de 0x14c4491857b1dc3)) (q (w 0x20ec48f8519024e 0x2494777c92b0e1e 0x316662c8d5f125a 0xd646afc2c11c8d) (w 0x3482723c30f0716 0x1c2c4504d218cfe 0x31663588c589df7 0x2e262acc551a15))) (q (q (w 0x1cc03b840d1c3a 0x28dc11d82c70296 0x382c1ad835d153a 0xd7608b870b06da) (w 0x1cee363873b0c0d 0x2a765d68ed506ad 0x2e25d6c1bd0295 0xc4c51b4d0b9c52)) (q (w 0x38760d98f06946f 0x112a5d6c0771759 0x10c470f4ed58862 0xf1450e880f1082) (w 0x13c03980770172 0x16a2783c36d14be 0x3c3e0a58f0b833a 0x3c3a783c36d1e0e))))) (q (q (q (w 0xe6c50e882100e6 0x2282787c36d1e0e 0x2cd478ec19d13ce 0x14c428c8f0f1e3f) (w 0x55c6648c590ada 0x3c8e29888a09e1f 0x14f4787856d0af6 0x22846fa85029e1f)) (q (w 0x3c942bd88a09e4b 0x45c29e85190ada 0x3c3e0ab8f0f01f2 0xdb45d68a671539) (w 0x2e459688649e53 0x297c794839b078a 0x3182795c36d175a 0x31d42d683e3018e))) (q (w 0x2084039814b033a 0xdb4783839b143a 0x25c467f81070f4e 0xcd409388911e3e) (w 0x3cac79288a70092 0x19ff 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(9,13540207406371123019780),(13,128657491853445),(17,128657491853459),(18,128657491853475),(19,1008895386771816544),(51,5354813653491273922465216791248900),(52,1582206226354241226135316910358532),(53,9740205152083120300036),(63,756688309946753156),(64,900803498022609028),(65,900812294115631236),(66,584376915744717109950485201029),(72,108312365498509),(83,14942214005766452543494),(87,609122116668419432823647240326),(90,1012664271464551554390421651462),(91,5571448186699267104838),(92,95668115996806),(104,65289890325938369132175494),(106,105015240040582),(108,8560230603689764896913),(116,698225386013387028763422916627),(131,84022558315729091737878551),(132,10256777031044749778962),(133,10256777044239291965461),(134,10671562899),(143,819742003801809042),(144,963857191877664914),(145,963870386419859607),(146,963870386419851410),(158,974901),(171,628943363688174656190011351158),(182,1125997774787289229),(202,9076626847213796245663),(214,193137990638882247014325813254),(215,4538430527368699109414),(235,3726467505962992566307),(239,619044377066954495596661375126),(270,1026915284316102803),(282,10846928735012546469922),(283,10847144907794660253730),(292,819750800968704165),(293,1035923583082487970),(294,1035927981128999074),(295,1035927981531652258),(308,819750801170038951),(309,534841180249096177518981341234),(310,116009349464196),(333,126455448363165),(350,1026919682362122292),(351,8818588603513530818696),(353,1112518866104737967),(357,76168968148188647481917488),(365,7121267466302190198918),(366,97318390186118),(376,1107991623487529117),(380,74355727132375418844422291),(397,463904850170945558),(405,106115154485412),(415,34088551759894),(419,112161797202077),(427,855785096552431766),(430,42207532663253261057265073761218175129),(431,609136321915757308587025834118),(449,11611168925),(452,12752076954),(455,9445881511203122495678),(460,224858449903677),(486,1148522920622030982),(511,89070240825411),(516,887298196832829572),(517,109412279795844),(518,950348591616016516),(519,1022406185653944452),(523,1459208065542299652),(524,1459221259950268420),(526,1062976521022054601),(527,77077544427637189358575769),(532,1044961021390069893),(534,1026932878649892996),(537,179226167279687),(538,179227241021511),(539,179227241136199),(541,14362935495),(542,15436677319),(543,15436792007),(556,74357719596934553291792550),(572,32947139744651717431099458),(573,1031440325292630150),(576,14497276100),(577,7121298997547969519769),(578,120408536825988),(579,1058434982672908420),(581,128657491853447),(588,1153052362061488304),(595,7121298996998213705881),(600,57430765657770610398552216),(601,15369412781),(602,19949194638158980586717188),(603,12961311711839042777250506621497425924),(608,1513254010118275088),(609,1513262256791060496),(618,1008921229187940496),(623,1787978535861379090),(629,215426654481653634234935607302),(636,292185285143130405016711774231),(643,67405547480326508163293320),(647,999917878962077846),(650,123615100264523036400721926),(675,1108005919353659590),(678,1144037465621422271),(691,139654956302432),(700,436899197539844127),(705,101167217844357),(707,609138438938069845619039060134),(708,12913288357932669026334),(709,12913288357382577635358),(717,1144037465621479638),(718,1008928926708973726),(719,1144037465621479582),(720,1144036915530088606),(729,7121298991500185804953),(733,2048768509300306193827614299308036),(737,15053020601789300105250),(744,1053968771944571042),(759,8634121187518869880996),(775,139652339302519),(781,1071984270166769830),(783,531458844581601302),(787,4353895527687310065702),(811,4501537039771236974642),(812,968378385771602073),(832,8560226109437932511365),(837,1053962173263577112),(841,1648378493627318318),(842,1648386740300103726),(850,77380661420849021597499567),(851,973051398690463094309457543172),(852,1144045712696983726),(856,12282405017),(865,807168341448910074680627986440),(866,9076843046385531412643),(910,140754468774052),(925,38387933203288546393972774),(931,69826371108926),(932,3837319124235667931153),(933,7969700589106730508424),(937,7969700589106730508421),(941,1153061708313116862),(942,869292046204256390),(952,247607956609005874137090015236),(953,14352044320389790793794),(954,14499438098204019703812),(955,14647012050793696116740),(956,139103724937417),(957,14794586003383372529668),(958,14794766178158820032578),(959,14610172612439680614406),(960,15089733908562725355524),(961,15089787958356128956422),(964,3252489),(965,3318025),(966,3350793),(967,14351918195407746891782),(968,14462598659850004201478),(969,4460688068079215394915491723432973351153713170),(970,14794640053176776130566),(971,1837518131762454546),(972,1315893708236805254329856215789287278739849222),(973,19948530510336330769154052),(974,3219733),(975,3252501),(977,3350805),(979,3252503),(981,3350807),(982,3219739),(983,1107986675685179542),(986,3219749),(989,3252519),(991,3350823),(992,3219755),(997,3350833),(998,3219773),(1000,3350845),(1004,89070240825351),(1006,3219781),(1007,3252549),(1010,3252551),(1011,2679079),(1013,74356870862036485904154771),(1014,33551602663466231138893870),(1015,14610298737421724516418),(1016,1031448573240516771),(1017,15053020595190753755202),(1020,3187055),(1021,3219821),(1022,14499618272979467206722),(1025,89070240825423),(1027,3285359),(1029,2072810),(1031,900808995714924616),(1034,94568872820868),(1035,756693807639068712),(1038,1144003375592931454),(1039,1026909785281298532),(1040,89070912028804),(1042,729666712316706840),(1044,1035916984536039526),(1056,963859390498111574),(1058,126456052408487),(1062,16913350780),(1064,16980033590),(1084,1134996176338190460),(1087,12214829110),(1100,810737003167514676),(1103,128657491853468),(1115,864780198695960640),(1118,137454725947565),(1129,819744202422255670),(1132,138554236698726),(1142,137450900168863),(1145,130307496837220),(1154,1148524018590261382),(1157,1794172),(1165,38385799269561876336406985169624113239),(1168,756693258285949060),(1176,8043699256026075586624),(1178,15772475565),(1179,65893098789592479042961548),(1180,1393944955634238029669111270132103687922827268),(1182,15503720512),(1184,12282405028),(1186,986377389238960260),(1188,1026913084486623269),(1190,55617303037778584379998344),(1192,16846094532),(1194,11419197076557505870962197447618480697628552118276),(1198,126457260343401),(1202,2072747),(1204,75566940577953064261402786),(1206,9372081002112122069045),(1208,1135012669683114037),(1210,1135012670756855861),(1212,76775866352538295909933203),(1228,117657945514073),(1229,123159665246297),(1230,3468384250457521315862),(1231,3579064714899979952159),(1232,3579060208551909056537),(1233,4058752127206357917737),(1234,52594619603403980974112900),(1235,8523224525002375504008),(1236,8707723487088370475148),(1237,9298023804337721360437),(1238,23575861470592067547824134),(1239,140200551514246),(1240,9445804950009054306449),(1241,97311141642300),(1242,1139539363216162840),(1243,2150158270771006118228631549427716),(1244,9298194946623871098933),(1245,32989040254996),(1246,8707655931444088512657),(1247,945853788819996819),(1248,436884902144081945),(1249,454896551270432809),(1250,8560118005452541993105),(1251,1044961022799421613),(1252,90713736257586),(1253,463904850171019305),(1254,1153027620231028896),(1255,9335160516013486391474),(1256,7416383846283950104721),(1257,70125409069397757016703121),(1258,1049448671051579432),(1259,4058752127205888016406),(1260,193140408490553001469529890820),(1261,12349513892),(1262,1108007568621101254),(1263,117661167190105),(1264,9445777926758532939921),(1265,35667370430758769427669033),(1266,1004372544080232558),(1267,572010484896292896),(1268,100065961246871),(1269,12349513875),(1270,1108004270018969750),(1271,14497235013),(1272,14497275973),(1273,2150158270771006118235229424582662),(1274,1004422574141300882),(1275,833265447134036008),(1276,7416419880578258722952),(1277,8412440461270913384512),(1278,97866870866067),(1279,69218419556783805007446152),(1280,11879653440),(1281,7416370333286648807560),(1282,9408839395470833500310),(1283,15235481796),(1284,8302007716801951219848),(1285,140754468946093),(1286,1148555356886417562),(1287,101167217844387),(1288,4706083584322330994628697533776004),(1289,32989040255012),(1290,8560158545546373832840),(1291,869295345141883030),(1292,74355727132375418508853392),(1293,9408965512754617630815),(1294,7010591510957722460310),(1295,137451705639066),(1296,106115691053190),(1297,30240126828564),(1298,574469467638996418572978274436),(1299,128654941331508),(1300,56631627382820),(1301,8560077475255120322696),(1302,1044961022799585444),(1303,16577446042),(1304,855785096552333462),(1305,8523368657784919367830),(1306,9408803348528852304023),(1307,9371954913971772252307),(1308,70126220757662197494259848),(1309,4686036009554215968823),(1310,101167217877155),(1311,562985691106394132),(1312,9335097462319832473769),(1313,99517749108899),(1314,1062977070912282820),(1315,1148536666665304214),(1316,70126146975197199200444552),(1317,7121226932256075022470),(1318,8080529683332478509190),(1319,1135006073687121981),(1320,1062946280693858467),(1321,9298023787845046935576),(1322,609123930057148854766536884358),(1323,1107991623554752662),(1324,8560118009301034098824),(1325,1148524020670529670),(1326,905311496300576904),(1327,828762948495548566),(1328,1148553157259223190),(1329,7563944286425543966854),(1330,572024229395619902),(1331,828762947421708438),(1332,1148553160078016695),(1333,1044962122512539821),(1334,869299194036560032),(1335,8191210140627843129494),(1336,137451235827885),(1337,10335994003),(1338,12148121769),(1339,100615851286675),(1340,1044961020786090148),(1341,1044961020786090153),(1342,1044961021121634473),(1343,1062977070778040521),(1344,1126000524103245981),(1345,9224196290704877682822),(1346,8389099571),(1347,792728653582663789),(1348,69825297104947),(1349,139653010940059),(1350,499958389490360388),(1351,106114751643782),(1352,70126220906306276448059542),(1353,69827377856572),(1354,9408947493956786569394),(1355,1416263397510015110796392331513835558891732996),(1356,1744450650320982405170890815881220),(1357,59380540940324),(1358,57430765657765662059315344),(1359,628947897159993720095179522198),(1360,477902285856014068528362815640),(1361,1044945627757355141),(1362,129208187396292),(1363,97318121750662),(1364,69822587350213885338714246),(1365,5192928283521803664847668568522886),(1366,9076811514592278274246),(1367,9445881521099734106305),(1368,1040432131183337622),(1369,1044961022799323269),(1370,127008962584740),(1371,193137991266166129909121024006),(1372,311984466277931287501548421126),(1373,106115020128409),(1374,9445602264932320223377),(1375,137451906982042),(1376,3800358072196287201288),(1377,981870491076845714),(1378,7010564482212260143250),(1379,3800484172986323378212),(1380,4612172464368527048740),(1381,64874877435911),(1382,1040457422434017446),(1383,328785314464317460),(1384,3800421132488084480041),(1385,8707786537483153735837),(1386,9076653869361651851427),(1387,9445795929614049476777),(1388,455615133428830169469295992983),(1389,8707903660214080315556),(1390,90713266470932),(1391,76773910849008106535305310),(1392,87971467518092),(1393,3246955742287815188500),(1394,869299743725060230),(1395,7969961829224420925593),(1396,571983915489817486131840819334),(1397,8052374130776946088850201212289028),(1398,129757876101284),(1399,125906229543085),(1400,125909249663177),(1401,74357461157846844609806505),(1402,968371786755547283),(1403,7969961814929762885768),(1404,4353927054535982620742),(1405,869292046472691846),(1406,4353895527688249614374),(1407,391847256133091353),(1408,454893802491289620),(1409,1582191373794443236556237485244420),(1410,255045572327589054522597621764),(1411,574474001664461016664517189785),(1412,9261121310098747441318),(1413,972885284001063076),(1414,1108007568553853081),(1415,118760410620068),(1416,129205569773722),(1417,31435650374687562276151304),(1418,531454996156563478),(1419,619040748813702077668639654042),(1420,9076653868811560337447),(1421,1482916),(1422,7121240444705097097350),(1423,8707655931444424056965),(1424,85771571798148),(1425,824253850907336857),(1426,1148545463832297670),(1427,70125113957525223174881433),(1428,75564431532481375549931558),(1429,14351864145614343290884),(1430,572025880072405054),(1431,4353868500592994476102),(1432,68723503702036),(1433,127005204226211),(1434,824251651280019603),(1435,131403183644834),(1436,1144045712361414830),(1437,22473163701345344694680310844840458432128458883159),(1438,4990007617582793217391287194861591),(1439,140203236565190),(1440,9076798002144061571095),(1441,8523849788),(1442,68723503702052),(1443,1153061705292841120),(1444,4353679326865300561939),(1445,129208187396260),(1446,129207985578148),(1447,109962438172777),(1448,77379812726489948396003504),(1449,981896881704902803),(1450,12751970451),(1451,860244157367992361),(1452,140754468798693),(1453,869290396399935622),(1454,16980377696),(1455,314456467778512647889927874333080394858560),(1456,1076430138118160446),(1457,5152341173534668555019712390946966),(1458,9224173772707277783181),(1459,1153027619761160345),(1460,534845713462633770903849590834),(1461,74357129233564152391721113),(1462,9076798002144061104275),(1463,8560262142083443769353),(1464,454896551404675113),(1465,1153027620231053345),(1466,9445881510651823202480),(1467,6420246148357993767059),(1468,531458844581601318),(1469,7896021705800824275030),(1470,137453651869874),(1471,14698397874),(1472,463904850171043881),(1473,58337681387912967446831238),(1474,1026915284315185189),(1475,292185285143130409415026720791),(1476,292180448849484069200078495783),(1477,311984466314865308045613858822),(1478,972865490710093833),(1479,8523395679932774949014),(1480,1108014166294905047),(1481,237708063293524588112805756934),(1482,9076838540037124833391),(1483,29620711947609596695445539),(1484,9408902454662783312048),(1485,139103724937412),(1486,1148524020603682976),(1487,140200686010522),(1488,2576128491667288936085706539925510),(1489,75565907362112257123385490),(1490,436900846807556127),(1491,1153061708850094270),(1492,129205368406189),(1493,129205368447149),(1494,6789163013784072274065),(1495,477900472245684997228256231511),(1496,9445881489759491326086),(1497,9297969753445880012840),(1498,112711754424490),(1499,1153061708849963198),(1500,16980484314),(1501,828762947421708441),(1502,130307900031154),(1503,137451705573539),(1504,8264956591673263145056),(1505,9076820523440733208726),(1506,3984965149811403989012),(1507,8523849836),(1508,486445941139071012),(1509,118210453495961),(1510,16912449638),(1511,8449410519962276364451),(1512,1058471818326024355),(1513,3837386668332527419400),(1514,1112518865702125732),(1515,4353823444802960932889),(1516,119988322837214792702394374),(1517,1067479020399337635),(1518,140203706269879),(1519,140200686010538),(1520,35666780062882019517325337),(1521,8781695141208057897161),(1522,4353927054535982620710),(1523,9408708773487305949344),(1524,12148121763),(1525,17114259626),(1526,1040432130847695005),(1527,120409476751519),(1528,14647012061241271173124),(1529,120409476751517),(1530,7416383839136856023180),(1531,9224480051571094864050),(1532,67103352950441143751065734),(1533,109961364119641),(1534,123158725328985),(1535,1144024266716463193),(1536,8449473576404306247744),(1537,1144037465016746073),(1538,123159664853081),(1539,8264871011734195830873),(1540,16980295766),(1541,1008928926708801727),(1542,7895936130260004798553),(1543,4990007617582793537179848369430674),(1544,1008904733694394464),(1545,1031432627436093586),(1546,126458199769207),(1547,9408947490659057287334),(1548,57430765657768411845165206),(1549,828762946816958503),(1550,869818907756448972893133702926872613063016452),(1551,3246910701343672049672),(1552,3286111874179291240596150509764612),(1553,3579091737047500054589),(1554,554626153516774707917492453380),(1555,38388006895683750492381247),(1556,117659959255191),(1557,38388006895683750492561473),(1558,3763523139640452431888),(1559,1582191373794258791633498526580740),(1560,9445881521099733712991),(1561,74357461333478982599090322),(1562,633902378359595173931130159238),(1563,128657491853484),(1564,999917878961684551),(1565,274854729019061305799199555590),(1566,1053962173263904832),(1567,1053962173263806516),(1568,4686035998007867662401),(1569,3837107435809445978117),(1570,3579064689608527872017),(1571,2576128492272046993798200480104454),(1572,9076870068535265927331),(1573,463926291654434857),(1574,30830265051100522454581254),(1575,2576128492272047016320048250077190),(1576,16980115520),(1577,1108004270019068039),(1578,4990042272649342409390900605296790),(1579,628941247846624910751009652919),(1580,628941247809623318617528672374),(1581,1008892082800304153),(1582,262470492148165809933201719312),(1583,486445391383273513),(1584,119688341966159519812812806),(1585,941305654743334944),(1586,1053962173263708200),(1587,101167217877125),(1588,67078128689202),(1589,69827176611919),(1590,237708063957665923211175526406),(1591,572024230804463647),(1592,292768063391211537),(1593,141304223744064),(1594,53332220174368),(1595,75566940325728392431321220),(1596,864790645533081752),(1597,12953510069),(1598,4827782995517860675093368573067426),(1599,48380659310599),(1600,4353900032386247475235),(1601,3837251552646923583513),(1602,1008905833407086688),(1603,468400752277372933),(1604,1062975421309026341),(1605,3246910701343672049684),(1606,12953493657),(1607,486445941138989091),(1608,118479416146543790589607942),(1609,436884902009765913),(1610,139104126992484),(1611,125908578656457),(1612,1062975421308764229),(1613,1135035763589218428),(1614,9224435015574619504751),(1615,1148524020133961894),(1616,7895778474032584220734),(1617,15369691337),(1618,7231902889800170012805),(1619,3837377657284981891077),(1620,1062975419295498403),(1621,980472087565787576298069237766),(1622,247607957051727731906119254020),(1623,19607695129203419520865495694713159684),(1624,1148542164492017842),(1625,100063477383175),(1626,819754649997312054),(1627,31433584114150981452881941),(1628,6510280783),(1629,31435318297265438485454873),(1630,3579064697305511960584),(1631,292766963879583761),(1632,628911625031406149845175746576),(1633,3246847647099859902472),(1634,752698978318211617057430175752),(1635,1819489437118480400),(1636,16980426854),(1637,1071983718397567139),(1638,716158662750707852),(1639,2109588495269298967992738181750792),(1640,47152018080079915230937104),(1641,68726658211900),(1642,1153061708850094302),(1643,292185285143085369019565654038),(1644,33551602663466231138893873),(1645,5922721126019523259307649279262724),(1646,499956736397221924),(1647,1153027619090071615),(1648,53332219781143),(1649,7084369478953727197336),(1650,8707732492637753811089),(1651,127008962420909),(1652,138548935123004),(1653,8449424031860602978450),(1654,1044961020786155693),(1655,1076460377775333538),(1656,1153027619828375712),(1657,572024230268117079),(1658,572024229194113079),(1659,572025878461554743),(1660,3837386668332997222408),(1661,9408947486809759867078),(1662,1044961022128496804),(1663,12656047154589227348302304047254479372077771842013043259801665),(1664,14499438109751106387972),(1665,887309743919513732),(1666,129203757678755),(1667,8523368657784315240601),(1668,262469585527588075253608267780),(1669,74355727132370470505152646),(1670,572022031244574771),(1671,16846094541),(1672,38387305919409498479984711),(1673,101167217877161),(1674,571992890495377430),(1675,137451705442451),(1676,76171550863537540275667068),(1677,454892702778163205),(1678,212947450041573385342862540804),(1679,160627567726412864958653021312499385942020),(1680,8449387998665067561094),(1681,436884902009823263),(1682,8449581664445704470662),(1683,115462211403929),(1684,125907034874025),(1685,65289927305007552445276183),(1686,4990047236500454856520821634154630),(1687,8671001134076987064454),(1688,680091924392255496),(1689,436884902143983641),(1690,11990680904179520684036),(1691,35667370430758769427931209),(1692,7342335617775384059926),(1693,572010484829151294),(1694,3579091736497542848537),(1695,118761350307973),(1696,572022031244836955),(1697,7969939296929612742789),(1698,9224480051571229081778),(1699,33249297426088779860983830),(1700,999917878962077719),(1701,2576170576490284032236265043787782),(1702,982954919263072627079889969158),(1703,1004356049123803168),(1704,12148162597),(1705,1040435979809480854),(1706,240189082819596846065216782342),(1707,20856405511705665804058630),(1708,17115392654439071734999309483184955408),(1709,8389492835),(1710,1108004270018969695),(1711,126455314186407),(1712,17282032968886920331012282139814264840),(1713,10256632915856673923093),(1714,21103644591356310488466182758950109190),(1715,3984965149812410720297),(1716,65289410742128095838478472),(1717,563009334029361220),(1718,3984965149811873849380),(1719,106179065827373837923690248959914928029700),(1720,982962172559717876276528357382),(1721,436884902009708561),(1722,144295842289536806560234485352461299482630),(1723,70730204146716229030150216),(1724,35665710034617308832768041),(1725,8389353532),(1726,16577659076),(1727,571992890495377446),(1728,4685936901221664596009),(1729,973056536625205464232729034756),(1730,141574580498272642272906176298000528384006),(1731,4353827965996116631574),(1732,1582191373794627758048966672064521),(1733,905319193217540233),(1734,1582191373794258791636246970105860),(1735,35667112131297494144983062),(1736,436897545655156753),(1737,531476438982516743),(1738,193138293497625538815980601350),(1739,270245118056128547),(1740,9445804952208480247977),(1741,35667112131297494145056841),(1742,292185285143112391168226803750),(1743,436900846807162889),(1744,1153061709118496927),(1745,1148545463832068262),(1746,1062975419295498339),(1747,127008962355369),(1748,900805694293991495),(1749,923333042709495965),(1750,1108014716520554662),(1751,1031430429688012966),(1752,129208120172745),(1753,982954919004746136508650536964),(1754,91882088771732427979923472),(1755,3837377668281373466660),(1756,454917992216961065),(1757,4353900032388126613551),(1758,119687235206549993062400006),(1759,972878685253345416),(1760,8523220017553987543176),(1761,7416383844085396471847),(1762,9445881521098727104687),(1763,22972247214591635689095172),(1764,9445881521098995540151),(1765,118210789040281),(1766,454892702174224403),(1767,1148524020201087152),(1768,972888032578666629),(1769,106115020038291),(1770,391847256133115929),(1771,16845996156),(1772,3578997135614587117588),(1773,8560118005452542083217),(1774,109413689352324),(1775,1035923583082487941),(1776,128106528039079),(1777,3246955748884884955141),(1778,117658147291287),(1779,3578997148809330630676),(1780,70125113957525223174865041),(1781,70125113957525223174865049),(1782,1144045712898310318),(1783,17181941996),(1784,7084364974254185283648),(1785,1022384193541914674),(1786,1035937875927687239),(1787,9445881521099733713071),(1788,1148555360443310255),(1789,1044961021390069924),(1790,9224480048271284650147),(1791,631424986976067842369496899746),(1792,70126146975193350909526149),(1793,572024229798092847),(1794,70124486732196270763475077),(1795,8560118007651766509701),(1796,609136625549169268745078964393),(1797,1107986675685277831),(1798,1026939476390772868),(1799,10537320595),(1800,7785341243557791547526),(1801,633902378359595186578265948374),(1802,1153061708850118839),(1803,569512870118211819394608848958),(1804,572025880072536158),(1805,9298023803244316696600),(1806,783714856385847430),(1807,4685909892270431715390),(1808,2150185509078721673959301611405318),(1809,31435650374687562141933576),(1810,436897547266039825),(1811,999917328065290387),(1812,1107986675685253289),(1813,140754468823269),(1814,8707894651363880632489),(1815,17047724158),(1816,1107991623554752678),(1817,1112518865903722660),(1818,340318592603035270998969445366409158860933),(1819,1144042962843959422),(1820,3837377684774920298501),(1821,139650930237566),(1822,125908578615497),(1823,19948530510336330769178630),(1824,1126029111405682842),(1825,900812295256481924),(1826,828761849185247365),(1827,75566940559930968767914152),(1828,12148048019),(1829,1053965472738410592),(1830,130857454854279),(1831,7121204408760111644817),(1832,125909316739225),(1833,1062977070777835673),(1834,1062977070777958596),(1835,1062977070777917636),(1836,70730646931626592939688038),(1837,1135037412856406140),(1838,4685936917165052977193),(1839,463901001746030614),(1840,9297974259800998035580),(1841,1053968771273293926),(1842,74356059205296692592320662),(1843,119988322805682997972582406),(1844,68727664549941),(1845,68726255362108),(1846,9371972910221762240575),(1847,1744480360882367976155257424183302),(1848,11419197076557505870962197447618467185180402565124),(1849,129204965777545),(1850,1126020316118007965),(1851,120409275383965),(1852,128655075549238),(1853,12953501750),(1854,9445768899769209716838),(1855,743181909983707269),(1856,1126029112412356783),(1857,13540261456164526620678),(1858,3579064689608527888401),(1859,572024230804963375),(1860,8634058123378244501636),(1861,1148547112495489214),(1862,15771918490),(1863,1507509),(1864,1148553157863170223),(1865,106114617524378),(1866,38387195193896963911598121),(1867,31435650374687562276347921),(1868,140754468946125),(1869,128658230165701),(1870,7895778485578060464195),(1871,53199119402182096639008866),(1872,572025878663061566),(1873,101553347939365898913644560),(1874,54429986775078),(1875,579421832369809290518511001762),(1876,125357748199465),(1877,1153052362329686097),(1878,1053962173935091798),(1879,188588337069629122845728871078429220131633112545427462),(1880,3837377660033761067016),(1881,125908578615429),(1882,4353679326865300594707),(1883,531454995149824019),(1884,138004414636229),(1885,257520848090868980952139595793),(1886,139654957187198),(1887,9408947492308324499622),(1888,106115020243113),(1889,90716957892709),(1890,12349530293),(1891,12282405033),(1892,68726725025845),(1893,1482789),(1894,15905841277),(1895,69827377504309),(1896,563009334029361188),(1897,436900846807277593),(1898,31435871735624143573909512),(1899,1917052),(1900,1148553157191975062),(1901,1153061708849668207),(1902,8634085144973324542048),(1903,1139539363619356768),(1904,21103969179240354176999303790140260358),(1905,9298194946625549156405),(1906,1148544911861424294),(1907,9297969753450040795176),(1908,9445881518898898723006),(1909,314474553264218049228348858429),(1910,7969822188495894093960),(1911,623987371109784597056249929792),(1912,7969898764533234868369),(1913,7969822190145161535621),(1914,1153061708312854623),(1915,75566940555442764048277682),(1916,631423775762676315617599103120),(1917,135801968230486),(1918,1148555909058478277),(1919,905318643394617489),(1920,69822255308815611099938950),(1921,128658229993629),(1922,1053967671761666148),(1924,534855083523274103454310801542),(1925,88517196365912),(1926,9445881518900173824215),(1927,42208120870463531747251556763451703393),(1928,7969898764533436194961),(1929,869290396399902854),(1930,1062975421308838021),(1931,140200484511891),(1932,9408947493956786774206),(1933,631424986976139913709242269847),(1934,7895931628858125328472),(1935,4340888792318707871905970482061400),(1936,9445881510651353235601),(1937,119307481849942),(1938,569517102982024565017629360150),(1939,23204081798745632893491867720311469444484234920070),(1940,7010586999660708307094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2469771,get4 s2469771 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2469771 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c1e4c08ecf11e9 0x14c467f8f2b8af6 0x3c3c62c81570a32 0x3cbe76789809e5b) (w 0x1b242188e6912bd 0x3b8c79784ff0a06 0x23bc6c788f49e63 0x3cac798cf3111f6)) (q (w 0x14f479680f9022e 0x3c3e0ab85191e1e 0x297c79483c50171 0x2e2795c36d175a) (w 0x1cc5d6814b0366 0x134433d86b89e5b 0x2a9c05c89d11422 0x297c3258f2d14ce))) (q (q (w 0x1d1c596868d1256 0x274603e883d06da 0x3c3c41e8f2b18b1 0x1d1460d86089423) (w 0x299e27e86c90d9a 0x28467878a111129 0x248c29e8d8f1239 0x146450880f9022e)) (q (w 0x284678781571252 0x145c373835d1129 0x1c2c08b8537087a 0x28442b9857b1246) (w 0xd7662c81571e1e 0xd72508c36d1d89 0x2164795435d8d62 0x1dd43dc82349837)))) (q (q (q (w 0x3c3e1e28a1c9b1f 0x262260dcc1b1145 0xe54799c8a30ada 0x2a9c13a81e70642) (w 0x1b4436686090446 0x256431584310a02 0x249447b851910b2 0x2a9c13a4f3592f6)) (q (w 0x50c29e8f349e6f 0x306c07c81170226 0x55c4c38c5906da 0x834013435d86ba) (w 0x28441ae4c1b83fa 0x382c05c435d98b2 0xc3c52f8f29078a 0x9d2794c36d175a))) (q (q (w 0x45c7944f35847e 0x2952794c8ab0e16 0xd441a7868109a2 0xdb4553827d04fe) (w 0x2e21a7c11300fa 0x7ec13a82d905ce 0x3ce60e9860894ab 0x1402582cb050f36)) (q (w 0x3caa79dc4db01be 0x239279ec8ab10d2 0x21a479b4f3f8412 0x207452a88e49e6f) (w 0x18241118f371e7e 0x44c0a185010d9a 0x21a41b680f9021e 0x14f44b084310c56))))) (q (q (q (q (w 0x260c79e8519132a 0xd740ab8c591e52 0x55e40886948287 0x5341b08ddf0105) (w 0x2cc05581b30a9a 0x2b9c54f850f0dce 0x20e08b870b087a 0x18221aec5450b3d)) (q (w 0x31da2a6c5b90c4a 0x362c3a54ae783b2 0x31661e283c30172 0x1ca4059859f0a21) (w 0x77a6efc24b0dbe 0x3ca638f81df861e 0x293c79bcb4311c5 0x316402a8a9e9e7f))) (q (q (w 0x77a7a0c70b078a 0x20c7a083611bbe 0x20e14d830f0e16 0x21944318c591d5d) (w 0x213262ccecf024e 0x2d0c4264ddf872a 0x3164757cbab1bbe 0x17d40a18f3f0106)) (q (w 0x17d40418f3e98b3 0x15b462c851d1e5e 0xa8a79fc14306ce 0x354064868312ca) (w 0x10f405c8d8b029a 0x3ca41e28a9f00aa 0x17d4385888f14e2 0x6740a64a9f8e3e)))) (q (q (q (w 0xf1470b8d8b0b52 0x3ca62bd85f50736 0x3ca47a0cbab1015 0x1c7c53881431142) (w 0x3d1628e88a09e87 0x50c54f888f1e86 0x25c46744a9f9e7e 0x2a7e79f8a9f19d3)) (q (w 0x377a79fc65d1d59 0x3cda6efca4f1756 0x2d0c4c04eaf9d5e 0x377c7574f378a3a) (w 0x2b126efc3670ada 0x3d0e1878eaf92ca 0x15ec28e84eb09fd 0x25c444b88271142))) (q (q (w 0x43c1a48ddf1e86 0x49c54f80f9022e 0x377e06385ac953f 0x2a7c1b3856d1dcd) (w 0x224254fca9f111a 0xd9c54f8f438ada 0x16e471e88f89e8f 0xe6c1b082230c12)) (q (w 0x10f42888573165a 0x1c2c4f684e1085e 0x3bac5a14f498bea 0x3d2447a857b0a3a) (w 0xc3c0a18f4711fa 0xd9c54f88af0c5a 0x3d0e1b38f429dd7 0x29947a18c2711f9)))))) (q (q (q (q (q (w 0x15ec28e84ff0d92 0x3bac07c811711ea 0x53254fc367153e 0x1514229859f031a) (w 0x138421e851109e2 0x114e08b870b13da 0x394a613c4931b8d 0x2a7c6284eeb8c8a)) (q (w 0x15ec28e8ee09e87 0x114c7a4c9231e8f 0x247c2fa8143024e 0x3d2e495870f1076) (w 0x286254fca9f1e86 0x45c0a8814f019e 0x1d46ee4f438e16 0x3ca67948c189bbb))) (q (q (w 0x3abc27f839b1a75 0x29c479480f9021e 0x22842bd871f111e 0x50c2b6830f1e86) (w 0x14746044d3b953e 0xc3c0a18f431a76 0x15b44464c09953e 0x13ac6118a649a77)) (q (w 0x3abe07c84ff0d92 0x364c74e812718b2 0xc3c7a18f070af6 0x30ac47e4c598286) (w 0x3d0c783857b18b2 0x3c1a615c143061e 0xc3c7a18c2b0a3a 0x33a44484c2b8286)))) (q (q (q (w 0x30ae187832d1856 0x3024615832d1dcd 0x117254fca9f061e 0x3d2a615c4210c8a) (w 0x10f254fca9f1812 0x2d8c7a181511bba 0x2eaa604c70b022e 0x392c036874b0692)) (q (w 0x2ddc2ae856f004e 0x2a0c5388a81037a 0x1d2e18788590e3e 0x2ddc0aa806d004d) (w 0x29c45408b77837a 0x262438f874b1506 0x228c46e829b1d9e 0x316618788590bea))) (q (q (w 0x249462c86b111ed 0x238254fc143153e 0x3332041c1170106 0x1d4c05c8c5982b6) (w 0x3ca643c8ddd811a 0x293c1ca8bed10ca 0x3ca27a5c30f1562 0x2ac443288e317da)) (q (w 0x36e42f04f29861e 0x3d2c5a18f289e9b 0x45c4bc80831e53 0x15b479781430e16) (w 0x546ee4083953e 0x2ac45278bed1132 0x15b447e8b43061e 0x23d4384811712f2))))) (q (q (q (q (w 0x2a7c0a1808311f6 0x273e4e7880a8107 0x1c241878bed89c2 0x229c44888a119d2) (w 0x23ea041ca9f0106 0x29dc7944ddd9dc6 0x3a742bd8d931d5e 0x49c6ee84f30a3a)) (q (w 0x232c5d58a269bbb 0x377447e8ea10736 0x20c54f81430ada 0x1c7c4b283908107) (w 0x59c1e28f40944f 0x273c27184e5144e 0x229c4478709061e 0x2a7c041889119d2))) (q (q (w 0x34ec77340838d62 0x2e2041c6b10106 0x354c0b9840b0ea6 0x3a1c74b839b156e) (w 0x15cc29286370e8a 0x2ac42178511123a 0x45c4f684e11a0e 0x20f441d891f066a)) (q (w 0x3d2453b830f0e12 0x49c2b6892b0e1e 0x24a441d891f0286 0x273e0bf84fe8ea7) (w 0x2a7c45987531129 0x1d2c5bb40838106 0x237453883831506 0x228c187871f1502)))) (q (q (q (w 0x1d2e041814310b2 0x23dc3a58ecf1311 0x20e3588083124a 0x11923a5c11716c5) (w 0x2dc533475389a2 0x8440878c76944f 0x6f452c827f02a6 0x2a0405c8aa700ee)) (q (w 0xc3c714871f1c16 0x50c041864706da 0x18ac2188a2684ff 0x256c2bd851d14cf) (w 0x1d2c13f897d131a 0x20c1b68143087a 0x2a7e087815084ff 0x2d8e02880530f5d))) (q (q (w 0x2e25bbc36d1811 0x38a438f8a811de2 0x50c13f8ce9861e 0x9fe041836d16c6) (w 0x3e41ad839b1c2d 0xc3c2bd899b1e4a 0x1d2c6a9c8a106da 0x20c1b68143087a)) (q (w 0xdb40a18c089bbb 0x54c06b8a189813 0x10945128d03021e 0x1924524846508c6) (w 0x10fc452807d06da 0x50c13f8ddd1812 0x9fe041836d16c6 0x2a0405c80771dd9))))))) (q (q (q (q (q (q (w 0xdb41878e290e3e 0x20c1b6814316c6 0x50c21e874b1aa6 0x33a26a9c08306da) (w 0xdb45b1814306da 0x229a674c0831aa6 0x9fc3a5842f0a9a 0x45c0a187af0446)) (q (w 0x9fe041836d19d2 0x28922a6cf1d02a5 0x2a9c1a7874b94b2 0x153478f81130c96) (w 0x10fc7a2807d06da 0x354c674827f16c6 0x9fe0a1808306da 0x289a1a7c04f02a1))) (q (q (w 0x15ec44d8df50c56 0x266c453836d1df6 0x1924231454d8e16 0x1f445287af8842) (w 0x10fc04181430a9a 0x15362b6827f0e16 0x9fa674c07d0f5d 0x5426a9c56d1df6)) (q (w 0x1d2a6eec07d06da 0x1d2e3258aa71546 0x3774028810f0226 0x289c218889b00fa) (w 0x15ec28e836d0c4a 0x50c6a9843f114e 0x15b413f870b0106 0x1f43a5427f8a9a)))) (q (q (q (w 0xdb408b8f268a9b 0x2ba23a5c2430e12 0xdb418780af032a 0x1c245b182430e12) (w 0x9fe041827f06da 0x2d8c3a582431675 0x50c041836d0e12 0x289e450851d0af6)) (q (w 0x1c2431e8c331471 0x1b2448d4a398486 0x274248dc57b09fe 0x6f40d98a9d0736) (w 0x299c48e807d02a6 0x27461b6857b0a3a 0x1d2c491851d16bd 0x2ba66048082953b))) (q (q (w 0x28643738d0309e1 0x5440a78bad00e6 0x6f46854a1986da 0x2864089836d02aa) (w 0x2cec03b8d0a9677 0x50c5b18a190226 0x28ba59dc08306da 0x5440aa835302d6)) (q (w 0x7fc6824b5f86da 0x3cac08783550812 0x1cc03e8e0d1d36 0x13c42ad8b5f009e) (w 0x20c0a18b3b0db2 0xdb4785815486ab 0x3cc259dc8a10af6 0x2cec03e8cff01f2))))) (q (q (q (q (w 0xd547a288a10af6 0x9fc041814315d2 0x246e48d8f0686ab 0x246c4cd8ef11a15) (w 0xdb450c80f90226 0x2d8c3a58a270e12 0xdb40a183550e12 0x247213fc27f0106)) (q (w 0x299c08781130a9a 0x248c2bd851d13a2 0xdb40a18b77087e 0x2254494883d0106) (w 0x50c13f883d153a 0x2d7413fc08306da 0x1d2e767892486ab 0x1f454f8dbf0a99))) (q (q (w 0xd543a589888a9b 0x20c508827f11ee 0x384420484f08107 0xcbc722805103fa) (w 0x9b4706427f82a2 0x13c19781fd041e 0x9fa136c07d00e6 0xc1c1b6826d153e)) (q (w 0x9fe14d840c84db 0x109414dc2171949 0x109603a814c86ab 0x6f43ca82a90171) (w 0x41c0a687a90366 0x13f4280857d01f2 0x49c2b6896d09d6 0x25dc434894f0286)))) (q (q (q (w 0x20c19a898b10ce 0x260c2188e971156 0x258421e85251b96 0x20c4c589950c5a) (w 0x13c4272827e820f 0x21a421083550367 0xbfc1808d5684ff 0x28a41aac321064e)) (q (w 0x9fc3a5c99103e2 0x50c093856d12da 0x219c4ca88e5129e 0x20c45581070106) (w 0xcc5828320820f 0x2cc4542850101be 0x15b44cb896d09d6 0x25dc316894f024e))) (q (q (w 0x20c4c58b2f10ce 0x112c22684bb1156 0x20c4c5862d0862 0x21a421081b284ff) (w 0x49c2b6896d0e96 0x2654472894f0286 0x1d4455808310ce 0x41c02b827f12c2)) (q (w 0x26542298c031306 0x41e04188c90286 0x1ba20d9ce2f12d9 0x79c18785f109da) (w 0x1ccc19086650e1a 0x15b44cb8a850e6a 0x9fe38485c50366 0x114e17f83010f35)))))) (q (q (q (q (q (w 0x36e419083271c72 0x18dc13f899103e2 0x253c433812712c2 0x265a13fc0830366) (w 0x394c2b686650e6a 0xcc61344eb8c76 0x17842ef82ff0602 0x7c46dc8321064e)) (q (w 0x110427589910c66 0x20c43381b304fe 0x20c46481071156 0x41e358808311fe) (w 0x9fe01881d30f35 0x136c19183210c12 0x3e428086d10d9a 0x49c31584311e7a))) (q (q (w 0x2582275c94f10ce 0x300c21f84eb0a9a 0x21a44ca8b771306 0x13ae13688ff06da) (w 0x15361b688691e01 0x15340398b331039 0x2864087811311ca 0x21a40d984eb0e12)) (q (w 0x50c083826d11fe 0x20e04188ab0106 0x41e706804109e1 0x321a0a1c4e9137d) (w 0x34040d9c79505a6 0x15fc08487a50f52 0x12425786910806 0x3a9430483051512)))) (q (q (q (w 0x8bc4e5831b1346 0x13ae600833084db 0x153610c8205102d 0x9b631683a104d9) (w 0x3ba3a5c6030e8d 0x246e0ae8d170dbe 0x1cf6369873d0c0d 0x30ea4dfcd510bc1)) (q (w 0x1c5465989d1895e 0x284667a8a890e8e 0x2d9250cc2130661 0x57407781710dbe) (w 0x2a760618dde944f 0x1dd254fc6871bdd 0x4243d287a90366 0xc0c18281810d22))) (q (q (w 0x272c72e831b1346 0x2e1a0d9c3a1045e 0x18b472e831b1d4a 0x7646774ae9845e) (w 0x2c1630e861703b3 0xf4259dca27004d 0xc5c0a14b5f8316 0x352c2d2874496c7)) (q (w 0x112412b84bb07c2 0x38946708c2d0896 0x2d960d58a1084af 0x50e18b81110285) (w 0x23725bbc3951af1 0xcb418580270426 0x10b25c3c9eb0666 0x26ac5a1403f807e))))) (q (q (q (q (w 0x30264738c01922a 0x14c44c08b7711e9 0x6ac2d44c3b8742 0x267c652c22b1422) (w 0x15ec5748cef9afe 0x33fe61d85190742 0x15ec67f8cf711f9 0x234a604cc091876)) (q (w 0x246c46683830426 0xe6c1968331028a 0x243448a8ea10612 0x289c4204c3b8a62) (w 0xc2458d83830426 0xc241968147028a 0xd02513c53111b6 0x32964cf8a89194a))) (q (q (w 0x15ec1d0851915d2 0x289e6048c3b144e 0x231c604c57b19ed 0x289c61dc8b1117e) (w 0x289e29880830ada 0x15b4495870f1dc1 0x247c41d89230af6 0x14c428c8127144e)) (q (w 0xc241098b3a944f 0x51c0a28b1b0706 0x2ddc46e88f7170e 0x24941d0856d1312) (w 0x20c513890f1182 0x124025833e944f 0x2d60d180b49677 0xe842bd8ad11949)))) (q (q (q (w 0x224c44688a11136 0x14c451380830a32 0x8bc57e4ad18a7a 0x289c5688894994b) (w 0x33de2ac8ede95a3 0x289e5138ad11145 0x161a568c8090cd9 0x2a243a185730d1a)) (q (w 0xcfc1a182230d96 0xad41a045878e0e 0x2fa4109882899ff 0x3e42c34d0591c2) (w 0x2e3e21c8b8f0b0f 0xcc4675c20519d5 0x342e0a183090966 0xbec3738b410685))) (q (q (w 0x17843288e209683 0xc0c1828bc90e86 0x18225e4c6cb0d9e 0x352e07c850f085e) (w 0x236a5a0c6db1681 0x29426a9cb1b042a 0x31c4d64a518402 0x343668683409aaf)) (q (w 0x13aa6bcc2ab055e 0x8bc5f24ddd8612 0xc6c7528d4a9bbf 0x35226a5c22f0c5a) (w 0x18b430589d7085e 0x39040114d49845e 0x2dda6fac31702ba 0x293c3994e178742)))))))) (q (q (q (q (q (q (q (w 0x6460c881669c8b 0xc5c07c8d43090d 0x314c68a880b062a 0x9b4453870717da) (w 0x13cc18c8377024e 0x289c2b6889309c2 0x350e2b6888d0106 0x34546bf822b04ad)) (q (w 0x25cc4af85250c6e 0x2ddc1d0894b10c6 0xe8427884110842 0x1e6a12bc12704da) (w 0x21e406f82270052 0x50c1c18d151afe 0x238c4c781f11446 0x22a4093894b10c6))) (q (q (w 0x13cc60082571c2e 0x289c6a18ee709c2 0x9b212bc0830632 0x21426a1c3a115d2) (w 0x22f44054e538106 0x15b444788a70e3e 0x394c0938d43117b 0x14746774d3b9a76)) (q (w 0x350c70b89810af6 0x30ec0938c010742 0x95e04182571a76 0x229c383830917d9) (w 0x3a6a5f6c56d1122 0x9b45f64cef8ab2 0x95c041812710a2 0x9b62b6888d09e6)))) (q (q (q (w 0xc241988213090d 0x233473c83470286 0x13c424e88391126 0x22621a3c4e111ce) (w 0x3acc72281430706 0x214647e870f09c2 0xcfc1a183051b19 0x10bc07c85251d2e)) (q (w 0x1434288802911de 0x15cc2bf8899171e 0x293c59681430706 0x1c1c42882bd1686) (w 0x23ac47888fd11f6 0x350c1d084e11122 0x290c47042bd824e 0x10e42c348519052))) (q (q (w 0x41c02088511466 0xe840a183090662 0x167a2c3c4e109e2 0xcc45a08a8b199a) (w 0x21462ad8213011a 0x342c0938d430b0d 0x2fb60838b1a8b0f 0x15145c7888f0966)) (q (w 0x12742c38571114e 0xe8427082bd09e2 0xaf61a381271a86 0xd1e1a18d2b1659) (w 0x95c51380830579 0x290c456426d84da 0xc241988041102e 0x22bc44684f10286))))) (q (q (q (q (w 0x95c51384e104da 0x15ec28e85a884db 0x161e53288a0857b 0x1fb440d84bd0f05) (w 0xad430184bd8d26 0x267c27e87470b5a 0x1b2438a87170682 0x15ec1d08cf50d96)) (q (w 0x2d544694a438a3a 0xcc446682010426 0x224c750839b0612 0x333648a890d11ce) (w 0x302647e8c0911e9 0x3ab4685c7271be9 0x8045bd856b0ab6 0x290a5bdc8db1636))) (q (q (w 0x25cc4cf822b16ca 0x1c3c65083411596 0x15ec28e8cf50d96 0x1c3c2c34b658742) (w 0x350c5b2898116f6 0x333460483a1024e 0x95c1368d3b1876 0x6441c842578106)) (q (w 0x13944b281918716 0x9b638f86e709c6 0x161e4a5870f18d1 0xe2c2b5828d0035) (w 0x1b7c27184e5081a 0x1cba5b2c3830dce 0x3444d48b7b8cca 0x23400d828d0722)))) (q (q (q (w 0x13945b2840d0ad6 0xe0c37386df09c6 0x23402082a481a3 0x50c1c188b696cb) (w 0x30ec3328b649877 0x156c4ba872f1262 0x24ac27887330ad6 0x24ac3878b6589c2)) (q (w 0x24a45c781069877 0x2d046a584eb0662 0x138459685730286 0xa3414889a489d7) (w 0x1c9c198838b0082 0x13ac1cd81430612 0x13c42b5855b187a 0x24042708c3b11d2))) (q (q (w 0x3d2449588b3107a 0x49c2b6892b0e1e 0x95c41d891f144e 0x95e12b88950106) (w 0x3672275cb3d0c3d 0x146e28d862f0862 0x6ca4d2c1070665 0x6ce1d0862d15d2)) (q (w 0x262259ec25716b9 0x20c4878b3d1c2e 0x2d0612b89251182 0x13845c788511c19) (w 0x2c6c068810690a3 0x37d43938e4a96bb 0x13c420d80270ab6 0x2c6c0688b5d0426)))))) (q (q (q (q (q (w 0x216445188510706 0x6cc4c38ce70e1e 0x49c4b3893f10ae 0xe84596857311ba) (w 0x23dc59e89891182 0x95c48789251682 0x3a3a068c083144e 0x82c71941b386e6)) (q (w 0xf846ab85ae84af 0x289e104827890a3 0x2cf625784ad0e8d 0x2f225a0ca01054d) (w 0x2d7647788f90c62 0x283c4f58583116d 0x6ac6c883e08b07 0x284615a8a10971f))) (q (q (w 0x2be25d2c57f1749 0x180c5084af98c4a 0x2f2607c861e9423 0x2d0604682091681) (w 0x2842163c2c70715 0x267c70f87470356 0x32846bf8b3d1486 0x15ec1d082fd1596)) (q (w 0x284c06f827e9423 0x328413fcd7f1a2a 0xe8417e8acb0646 0x2ac1e88b529487) (w 0x8245908821015a 0xba414f82a303f6 0x15a44b2880b0cf2 0x20c2b6888f0ab2)))) (q (q (q (w 0x6342cf43d181a2 0xe5450889808cf3 0x49c6008a431423 0x239a59ec5310a32) (w 0x14c459e8c099812 0x2fe44858678967b 0x108c68a80f9029a 0x1cc104808d0086)) (q (w 0x21941c1814310f2 0x13841ca897112ea 0x161c431827e8cf3 0x49c17e83231686) (w 0x2cf40688c010cf2 0x177213fc08307a2 0xc145ae8a8d1272 0xd1c3a186cf0606))) (q (q (w 0x23bc3188cf50aee 0x10c47c84110846 0x1cc104808d1d66 0x50c1c188990052) (w 0x20d42708251149e 0x1c3c47888eb1066 0x2d0c47e83a11122 0x34413f88fd11ce)) (q (w 0x9fe04183d1167a 0xe54508851d1301 0xd1c79b8a42868f 0x9fc6048c01024e) (w 0x3440d983d10106 0x2a321a3cc5104ff 0x2d9444a46798c62 0x3bbc491892b0e1e))))) (q (q (q (q (w 0x20ec48f81271e8e 0x23a41a3892b0e1e 0xdcc2c1434784fe 0x9fe068834704fe) (w 0xaac06181751725 0xcba1a3c3dd07be 0x306c1994583861a 0x242e47b837313d6)) (q (w 0xe5430f83471afd 0x259c093890b0742 0x1d0a1a3c98910ae 0xe843698d7f0bfe) (w 0xd1c068490b85fa 0xf444928083121e 0x13dc59640d184fe 0x1c3c1d0890b0c3e))) (q (q (w 0xd1e0688e2e84ff 0x2de406182ab096d 0x13c21e8c3dd07be 0x1084587847b88f6) (w 0x108423d8ab4896f 0xf646c8879088f7 0x13de3fe8d75073a 0x2652485c2d11981)) (q (w 0x37c1a2822f15da 0x7bc3bf86650eee 0xe7439a81e703d2 0x35cc5bb8d231426) (w 0x25dc4a788671662 0x26424c4c98b05fa 0xf424c4c98916e2 0xf46018861f01be)))) (q (q (q (w 0x2074039842b0535 0xe6c45583831a2e 0x1ccc38688e507a2 0x219c5988d231426) (w 0x23244c58977129e 0x19a427b429b9312 0x1cd466983d10e26 0xc8c6918a130e66)) (q (w 0x2f240a644f785fa 0x2072508c3df033a 0x1c4c49c8bbf01ba 0x334c0fa81ed0e1a) (w 0x219c50987330e6a 0xe6c4728977129e 0x1f450884e11a7e 0x1464601852512c2))) (q (q (w 0x25dc4a7886709ee 0x26444c488c91316 0xd1c4cb896d0536 0x3444968083122e) (w 0x156c6858e368107 0x29cc0a284f1093a 0x84c40e84e502ba 0x22ac4728b1b0706)) (q (w 0x20c47f829b9d1e 0xb4c485408381a2 0x1c5c2bb874481a3 0x1dd43c3806a868f) (w 0x2a0c17789bc89ef 0x242e73b8e4a8f0f 0x4da4c4c1f108f1 0x1a3435c4a119b3e))))))) (q (q (q (q (q (q (w 0x2a3615986069487 0x1e0c62387f71d45 0x57c242838c8fef 0x1c2c4bc4b3d8e52) (w 0x2d76330829492f3 0x1cba5b2c22b1b11 0x18dc1314b938cce 0x46c2884bc980ca)) (q (w 0x19fc35f4c0189d2 0x302610b8d209807 0x271e57786e5138d 0x237260dc0491cdd) (w 0x2c6c47b4c3b8966 0x6960d2879098d3 0x22b41098201102d 0x7f410688149943))) (q (q (w 0x32866508cc1840e 0x1532579c70915e5 0x834410454d841e 0x1c9c5d14ccd911a) (w 0x101c3024ba38912 0x344c46f4d0b8806 0x34ee3328a9a9a57 0x2e26a1c07702a9)) (q (w 0x352e3258aa71bd2 0x46608c815901dd 0x2a9c6a5823f04ed 0x5d41e841598c96) (w 0x37d439380229a97 0x367603282609aaf 0x30826f4c7291a2d 0x67c6554df58036)))) (q (q (q (w 0x385e0ad82dc9957 0x35da70fc2131635 0x6926bbc0230036 0x1a0c6f741a5833e) (w 0x394e4f58ca09c8b 0xf7c4dd8d4b1425 0x34041a14d4b9a2a 0x14408e80b89cdf)) (q (w 0x39e61808322823b 0x32d2520c5c51481 0xb041344cb5860e 0xfe250803e84d3) (w 0x23ca160c6831cb5 0x1c2436244a18ba6 0x1b163808ebe8d07 0x3b62479c70514c1))) (q (q (w 0x1c0c7864a618e0a 0x3a8e3818f189cb7 0x33da558c30f1561 0x1c2c6004cf78ac2) (w 0x2de609e8b789803 0x1fc230fc13d0c3d 0x71c72747f18b92 0x29ae31c8a6a9c9f)) (q (w 0xe32534c70514d1 0x14bc6834eaf8e3e 0x2bf637d8afc9a0f 0x2a0275fc53d1a7d) (w 0x1346264a81861e 0x4661898118989b 0x2c525d8c7651761 0x14dc5834b15827a))))) (q (q (q (q (w 0x382636d8e08960f 0x3be21afc70906bd 0xc5c48d4ed986da 0x295600f8a549237) (w 0x377a652c6ff1949 0x1b0439d4ddf8c52 0x1cee00a8f2c8d83 0x34aa604c0151811)) (q (w 0x382c0574d2b86e6 0x34b631e8d2c815f 0x16ea61ac7051869 0x1bdc13f45bb880e) (w 0x24f61ca893c84ff 0x146a5bbc13d16ed 0x1bdc574451b8df6 0x12f625784bc95d3))) (q (q (w 0x3612705c0ab1c69 0x4f427546358c6a 0x1fde65c87f689d7 0x2c1a6c2c76b16b1) (w 0x1c1476c4b078c86 0x377e37e8dde9c6b 0x34b2057c30f015d 0x1bf46a44d2d8e12)) (q (w 0x382e23e8e0a9a93 0x33321e8c31f07a1 0x18f45204ccd941e 0x5ec54483429483) (w 0x1b2c1a1417b82fa 0x20820bec17518de 0x46c5b14ed9941e 0x6c0128c7696c7)))) (q (q (q (w 0x19840f185d09dbf 0x1c24121836083c7 0x3b8633485dc8ba3 0x1822771c7bf1035) (w 0x3832773c04d0096 0x21ba776c07d00e6 0x156c6ab4eef8966 0x1b441904ef18ad6)) (q (w 0x3bee2708bf89df3 0x1a0c020c0410811 0x171431c8aed0bd6 0x10b424f82a09e0f) (w 0x1054225442d807e 0x3c2e26c84fc893f 0x2bfa786c4d909fd 0x39844714d879b0e))) (q (q (w 0x134023844c9cc3 0x3c7634286be9e33 0x35c473380f117b1 0x354e6a988f49e3f) (w 0x3c7a6c3c1011b0d 0x3c9e6558f1f872a 0x130a794c67d0bd5 0x2fda261c78f0fea)) (q (w 0x19741c84bf78e4e 0x15cc07c8bc29e57 0x1fc01c8cfc9787 0x1084231845d01a6) (w 0xe0c6ab88d280ff 0x355c4144cfd919a 0x34f2796c8e10706 0x81c1be4d3d8af6)))))) (q (q (q (q (q (w 0x147e28f89e69e5f 0xd0c11982311605 0x7c47a64f318682 0x7c479ec3551e6f) (w 0x7400a88249e83 0x3d1e74788709e8b 0x3d264388a7510dd 0x23f41b98d1311c5)) (q (w 0x23ec21c88f49a27 0xf4c7778e1a9e97 0x3bbe149838a9c37 0x2d627a6c3831199) (w 0x2341524b598c8a 0x3d466508b1a9e9f 0x3caa720c7271c81 0x7f41984f2b8e4e))) (q (q (w 0x3d5676388ac9ea7 0x175636985d50e5d 0x178211cc23903c9 0x1c3c4b94f578b76) (w 0x334c46f4c6b98d6 0xa0e14181d69eb3 0x3d6e49d885313e5 0xcc27aec2190661)) (q (w 0x2cda797ce8f1e5e 0x153c4fa4f5f83b6 0x3d860d48c7493eb 0x3d6a7b1c69d0ebd) (w 0x39dc00d4f5b92c6 0x322e0bb8c8a9ecb 0x3c724dece0b1379 0x167278ec4cb05de)))) (q (q (q (w 0x3b7a7b3c1930a9e 0x196c7b4c48b0046 0x2edc32dce990e6e 0x2ede38287610eae) (w 0x26f27b5c37f06b5 0x39dc16082dd0996 0x56c1c582870172 0x385c15149bd871a)) (q (w 0xd661e383589c2f 0x3db63bf8f1f1359 0x23827b7c6991ed1 0x361a7b8c8611506) (w 0x134456b4d878dfe 0x2e44d78df69ee7 0x3dd615583dc9bef 0xe0c50c8e491039))) (q (q (w 0x22ac18488e5040e 0x1bc10480429c93 0x1e1e70587869eef 0x282a7bcc3cb0245) (w 0x7c40a4a0b8ec2 0x2a9c174801d002a 0x3dee6d5848a954f 0x2ede18783c7176d)) (q (w 0x36ca505c71f1415 0x14b467d4db383ea 0x3df66bd87ee99f7 0x15ac7bfc55b1c95) (w 0x3e0e2ad8c369f03 0x3b927c2c1ff04ed 0x3a6c7944ee58486 0x3e42b985029e53))))) (q (q (q (q (w 0x29f63258a7c9f0f 0x1faa7c4c52f0879 0x1b843af47eb8626 0x3c0e78184f09f17) (w 0x36ac2ad86730035 0x31927c6c209163e 0x33545c84f8f8ab2 0x36525c8c5910e06)) (q (w 0x4dc1f183df017e 0x3e4e2b1888e9f23 0x3e5620184050a01 0x365454e87251861) (w 0x20bc4e08c930736 0xf245ae4c3191ae 0x33040ae8f170722 0x223c3748b1b03fa))) (q (q (w 0x1c0c0fec7250612 0x30c446e4b5d89c2 0x132c20d84669863 0x166405c8e4b00f6) (w 0x1d6434c86a10b2e 0x314c1cd87250eae 0x314e32584e10e06 0x314c1ef812f0c3d)) (q (w 0x14642948bfd11ee 0x293c38181271862 0x3e42097cf9316ba 0x236c46e81010352) (w 0x49c602882f11ae 0x3c5c7bc8a7296bb 0x223c58d8cc102ba 0x4bc5ae8c31949e)))) (q (q (q (w 0x4be4668f93024e 0x1a52629cf4b11dd 0x10f2741c4af1d06 0x14bc38185051ec6) (w 0x1c942b98a050a2e 0xe6c6ca80f9153a 0x14a41f189c11f22 0x235c3b188dd0352)) (q (w 0x1384381812f105e 0x28140fe8a4e940b 0x2d720fec70309c2 0x49c0fe8c310ec6) (w 0x307a0fec8cd025e 0x7c41314a0582ee 0x10c4315860896bb 0x3c4c0414c318de2))) (q (q (w 0x60430f4f4b8392 0x3e4629884809ef3 0x2faa6a2c7211a89 0x6240904f938cc2) (w 0x1d7c2b58f6e9f2f 0x117c31f843e9edf 0x3e4c374446788ce 0x3dbe2ad8f6e9f27)) (q (w 0x16741838705078e 0x2b9a7ccc55b0ac6 0x5c44fe8361007a 0x3dbc0c68193032e) (w 0x1c947cc80b1079e 0x2b9e18383310e0a 0x156c3928f931ed1 0x1c142b58ae709c2))))))))) (q (q (q (q (q (q (q (q (w 0x189440f4ae7860e 0x18b42a64f6f9052 0x3e66102840c9f27 0x3e627cdc67d0be1) (w 0x28a44704f998432 0x1a743104f9d91be 0xd3e028834e9f3f 0x7f27cfc7011f3d)) (q (w 0x394c1954fa184a2 0xebc0808f949f47 0x1ccc248871113e6 0x3e963ca87d70e6a) (w 0x111c21a822f00d5 0x3dc1a284db1342 0x4dc7ca802b1a02 0xe541d781010266))) (q (q (w 0x16bc2c586f11f4a 0x1e7c3c487e50f22 0x1e543eb88010efe 0x16a40c18c7518fe) (w 0x1b4a1d7c1a90a52 0xac07b80e301c2 0xd823c4c133026e 0x1c143ab86e1016e)) (q (w 0x300e3238c02816f 0x64252ac23b14a9 0x1c0460b4f958e4e 0x2d6c1438e92982f) (w 0xa3458e82a29d27 0x3e9e3b5871c9f4b 0x2d4a4dac5591369 0x1c141ac4fa99cee)))) (q (q (q (w 0x12c62588a2e86b3 0x140a6a5c3a11a95 0x1c9c3744fab8af6 0x2e4e3888b929f5b) (w 0x3ae27d7c7cd072d 0x3e3445b4eb98e4e 0x22da7c6c3831de2 0x2fa450c8fb19de2)) (q (w 0xadc6c44fb38612 0x8bc18d8ddf068a 0x233c5008f8c9f6b 0x1d640c9838c9f1b) (w 0x36726fbc9af1bee 0x286c2814d9d8c5e 0x1416282843a9437 0x3ede03081a7026d))) (q (q (w 0x30f27dcc69d1c29 0x21927ddc6890cee 0x3ef641e8835072a 0x3a22352c7210d49) (w 0x422744c4230836 0x4261a2834102fe 0x13646848e211dc1 0x1b4c71c8d0989b6)) (q (w 0xfd40e38a209dc3 0x1742264fbf87fa 0x27cc3c884bb0eea 0x4442894fc19d2e) (w 0x38245794fc389d2 0x165c0414e098c82 0x4f4273850d155a 0x14c41b68af689cf))))) (q (q (q (q (w 0x171456d4aad80fa 0x24c47a788b695b7 0x2a1a57bc3831aae 0x24c41c48ed101aa) (w 0x5bc0b5856b0ab6 0x18cc46781f1107a 0x199470b8170950f 0x24c445b8ed1011a)) (q (w 0x2a1c2b5855b1de2 0x24ac41e88cf0706 0x3b6a543c1f10c66 0x3c473c4e178e0a) (w 0x156c7dd8af69cf3 0x85c7d84af78ad6 0x2a1c493838315ee 0x1c046a24a87919e))) (q (q (w 0xadc0818fc095ef 0x17042df8ea5068a 0x2cbc305857d0d9e 0x8bc218851b1862) (w 0x306a597c6370de2 0x29fa752cc2d045e 0x3d3e3328edb8c8a 0x2a1c4748fb3119d)) (q (w 0x16bc0638262950f 0x3d4a7d8c1a700be 0x1dac39b4f538616 0x3eee0d4851e9f67) (w 0x35c27e0c56d1325 0x39dc72c4fc59b66 0xf1c1878bab1e2e 0x2f6c6544e598706)))) (q (q (q (w 0x19bc33e801a97b7 0x3f2638687329f8f 0xa1c1c38b5b1cfd 0x23c56982a3043e) (w 0xe0c39487271cc6 0x229c7e489b905da 0x264c430866511c2 0x1c343974fc98632)) (q (w 0x3f2612889931f92 0x3f2e39487271cc5 0x840878c5506b5 0x25e262ac367060e) (w 0x23824bcca371f12 0x229c58d8d051de2 0xfdc1dd875c946f 0xae414a43bb87fa))) (q (q (w 0xb8c1fa42b9852e 0x3e2638187569a0b 0x30aa616c2ab1859 0x28327e6c4cd0a72) (w 0x2f7a506c30902be 0x2dcc2d64fcf8612 0x1d6c2b984b90d66 0x2d6c35086b70d76)) (q (w 0xe406d46b387f2 0x3f46389872e96e7 0x27ca7e9c30d13f9 0xe6c1a14fd585a2) (w 0x1a143398e629faf 0x316416e8fd9854e 0x2cf27edc8610ab6 0x2240478f2d135e)))))) (q (q (q (q (q (w 0x2cf64708861011a 0x238459e89c91fb5 0x2722796ca3711f6 0xbf479649c985fa) (w 0x3f62796ca3711f6 0x79c4708b3d0ab6 0x221c6498321059e 0x28dc47d82fd1e5a)) (q (w 0x352a796c995114e 0x4f44b7894710be 0x217e7968a3711f6 0x5fc05f802d1839) (w 0x4cc09c83df07c6 0xc8c17f83270352 0x238459e8fda928f 0x28dc47d8b4503ce))) (q (q (w 0x25bc5db899292df 0x217c48988a70e4a 0x132c3c3882892df 0xe0c0558a630d0a) (w 0x3dc459e8ef11cb2 0x1c94187886111c2 0xe6c45389951226 0x25bc44381a907be)) (q (w 0x3f045a1885f132a 0x33244dc4787914e 0x1e1c1e98a3711f6 0x1d9417686b28f0f) (w 0x3cc0788d8c8d67 0x4f47428135068a 0xa8a42fccbd05fa 0x2d6c749828702d2)))) (q (q (q (w 0x85c5708828910f 0xbb44438383054e 0x25be43089290cfe 0x28844148fcb1a2d) (w 0x25bc044808d011e 0x218445388e10706 0x3e124b7c7871252 0x1cc70049b98476)) (q (w 0x129e1d884a695c3 0x38d24b7c96f1319 0x1c1455e8f131d22 0xda4179876517ce) (w 0x1af46f68f72931b 0x2af626880ad0c96 0x1a14339855b1cc5 0x3bc44144b3d9682))) (q (q (w 0x23844538383167a 0x296c5554b3d8f0e 0x15645dc4a5b8e06 0x2d061ba8fbe9557) (w 0x6fc77f8a211399 0x2ee617b8a20976f 0x288405c815b1d5d 0x21845db88e0983b)) (q (w 0x2ede3c38929114e 0xff41fc83b106f5 0x332651b82f70386 0xfdc51b8b1106f5) (w 0x288405c815b16b6 0x218459e8bb71992 0x2c463c38929114e 0xc5460e8fc90719))))) (q (q (q (q (w 0x27340ad8b11052a 0x23ec5ad80b91496 0x23144b785d3146e 0x229c5db8cc91442) (w 0x1e1c4948861167a 0x23ec7e48f70852b 0x23144b785d3146e 0x2fcc731856f167a)) (q (w 0x1e1c4948a3706f6 0xfd42b7c8a7167a 0x3324510829505c6 0x218459e88a7176e) (w 0x31f2462c7871252 0x1a6c148830f062a 0x23144b7c7271d02 0x3324510829505c6))) (q (q (w 0x229c59e8861176e 0xff214ac7871252 0x3412171c3f71772 0xb8c0e18b5b1442) (w 0x2d6c4b7856e918b 0xfb40df83e50386 0x24a445388c5167a 0xdea2b7c8610f0e)) (q (w 0x229c4628b3d146e 0x1e1c49483b110c2 0x15cc2988efa92df 0x3a8459680f912fe) (w 0x25bc2b689930c3e 0x4f41cd83b11226 0x265414a8a3711f6 0x2184453856f120a)))) (q (q (q (w 0x24a473e87871252 0x265214ac56f0f0e 0x1dac4c98765178e 0xa563c38929052a) (w 0x20a4731808d1f49 0x2184778856b0ab6 0x229c14a86650706 0xa563c3892911c2)) (q (w 0x15be51186a71921 0x285a353c53d19d1 0xe2a09fcf13027e 0x11323c3c3b1061e) (w 0xbcc1fc4829817a 0xa542b1898691c3 0x27d41c64295914e 0x1be0378a26914f))) (q (q (w 0x1eb407880fb01d1 0xeb43ea87d30eee 0x298441c8843008a 0x7c00a801d103a) (w 0x2082074c05100a6 0x15ac24547ad8ada 0x20545d58e770fa7 0x5400e830f1042)) (q (w 0x208247dc839003e 0x244e00f8015003a 0x7c00e80150f59 0x3b3c19688349253) (w 0xd2c45b892910ca 0x5400e88fb0762 0x2984434830f003e 0xd2e41c805100a6))))))) (q (q (q (q (q (q (w 0x216447dc5631041 0x1c3c42a839b14ca 0x7400a830f06c2 0x14c5308869003e) (w 0x15b4432485980a2 0x7400a882110b2 0xd7428b4859803e 0x27b4270852d12df)) (q (w 0x14c53080b100aa 0x20e41a5885900a2 0x5340e088208697 0x52c0df88208383) (w 0x17cc7c982949073 0x19ee311867b1736 0x143c38185590b3d 0x9c28e885513da))) (q (q (w 0x7c00a8051003a 0x158428c80b100aa 0x14400e81c090b3 0x1464027801f002a) (w 0xe6c2b188a68383 0x1c0c2b98869165a 0x27b428786db0daa 0x14400e81c1181a)) (q (w 0x1bcc02a801f002a 0x216443285190696 0x143c381835c8383 0x1474287c85513da) (w 0x7428c81c1004e 0x15400f801500a2 0x15142ce41c18162 0x9446c88d9490b3)))) (q (q (q (w 0x22dc1bb83e307be 0xcd44278045037e 0x7c00a801d004e 0x1440a6819d069e) (w 0x20841a581c1009e 0x229e00f8015003a 0x6fc4bfc56d1f79 0x740a688a71042)) (q (w 0x13c00f801500a2 0x122c1848e40914f 0x15ac2ad816b1062 0xd3c0a6837103a2) (w 0x2a40278051114e 0x68409941d18162 0x1d943ac434f81fa 0x229e21882949063))) (q (q (w 0x20b418d839b1d15 0xa541a5832d06de 0x261e02a80530d8a 0x156c245859d0612) (w 0x5400e88210ad6 0x3d141a5810109e6 0x264e058801f03a2 0x180c245864f0979)) (q (w 0xd14679854b0ad6 0x1b2426c838d1042 0x13fc184839b0da2 0x3eac1d483a70b4e) (w 0x264c434857b1a7a 0x740138843008a 0x40437981c1002a 0x7c0e88f450696))))) (q (q (q (q (w 0x19e431c885c9327 0x12f46268e4d0886 0x33cc346860310c2 0x13fc0d386c909b2) (w 0x3eac1d4851f0b4e 0xacc42180450af6 0x375408082fd068a 0x110e1a586f30382)) (q (w 0x1c0405888590ebd 0x19e60d385ae89b3 0x13cc26cc69d09b1 0x20741a58dd50736) (w 0x20f44c988350886 0x7401381d11e8a 0x346a42cc01f002a 0x1ebc42e899581e6))) (q (q (w 0x15f42ba884901d2 0x13c4d084ff0862 0x8c46ea82b300aa 0xbf41a2822f105a) (w 0x1dda074c34b0202 0x1f5409981370056 0x1145c583ad034e 0x3b4a3d7c843109e)) (q (w 0x3a426d87af0306 0x110c42c82950462 0xbf46ea83450566 0x9c41e8993106a) (w 0x1bcc0e08015003a 0x7447a2834b0202 0x24a443240e9803e 0x110e1a5839d075e)))) (q (q (q (w 0x39bc1f082ab0f21 0x15d40608443067e 0x4dc2d485af0056 0x6a44cf851f0266) (w 0x213c022810101d2 0x5400e80271086 0x70400f81d11e8a 0x144287834b0de6)) (q (w 0x2e2a074c0b100aa 0x343c24541d18352 0x3a607487270e52 0x122c1f0c56b1041) (w 0x7c00a801d0e46 0x143e30183448887 0x13fc22c86d1052a 0x33cc2bd8fab0d1a))) (q (q (w 0x1c34393844310d2 0x40402986dd0daa 0x190c41644438696 0x21846268e4d1d0a) (w 0xd1467986030d1a 0xe9c1d486d10d92 0x15ec69e8fab09fe 0x1166220834b0202)) (q (w 0x13661cd84d910c1 0x13da42cc1a71421 0x1146458a050056 0x34a441e44f79086) (w 0x17840d4883510ba 0xbc0998a231327 0xd2c0e0802b005a 0xc40198992805b)))))) (q (q (q (q (q (w 0xb409a813701e6 0x20b442c84f71842 0x13642fd822f0462 0x207422084f30a06) (w 0x9c074844308b2 0x1b3400f8015003a 0x4041a282b309b6 0x1bcc0e086d115fe)) (q (w 0x1140e844d98696 0x1aa0e8c84f0566 0x4cc09b802b1b1a 0x1143c7878503a2) (w 0xd2c0e08843109e 0x3042d744f78566 0x13dc0d381370f0b 0x2bfc1a284d90afa))) (q (q (w 0x110408086d109b6 0x5400e802708b2 0xd2c37981c1003e 0x19ec0fe88b689b3) (w 0x29ec17e88351b5e 0x17ec4168421068a 0x74311862d1ede 0xcd4029801f002a)) (q (w 0x13de2fa834b0de6 0x1b5c5ea86af1459 0x1d7c3ad8d890a9a 0xbf434682b7106a) (w 0x210c427834513ae 0x7440e834b0de6 0x10841cd801f002a 0x27640d387848bf7)))) (q (q (q (w 0x8bc416802d0cf7 0x213c2fd82b30c02 0x15f42b984430882 0x13644d084f709fe) (w 0x740138459103a 0x3a42798541002a 0xd2c37981c10202 0x19ea2fdc01f1e8a)) (q (w 0x1806220884f0566 0x69433dc7a10f11 0x340415b877b0f5e 0x1b2c17e8303060a) (w 0xb4300834513ae 0x21747da85b9105a 0x213c02284f70bf6 0x268422c881d1086))) (q (q (w 0x150426c84ff0afa 0x3d1408080e909e6 0x9c1a586f30382 0x17ee00f8015003a) (w 0x17ec43087011ec5 0x110c22c881d0736 0x150426c84ff0ae6 0x3d1408080e909e6)) (q (w 0x9c1a586f30382 0x17ee00f8015003a 0xd2c421884f16c9 0x21843218da28c03) (w 0xd2c02a80530466 0x10d43f382368f13 0x1dec0d3867a886b 0x10d427b802d1842))))) (q (q (q (q (w 0xc14300882d0f12 0xcfc36586cf0606 0x1142fd8aff1baa 0x116440e84411086) (w 0x136427f857d1342 0x40407484f30a82 0xd2c37981c11e8a 0x7c00a801d004e)) (q (w 0x10d61b78e8e805b 0xd2c6ea84f7906a 0xd2c17e84f68bf7 0x13dc0e8834489ef) (w 0xd2c08086f30bf6 0x6a441e81a70afa 0xacc1178c4c83a3 0x4043798aff068a))) (q (q (w 0x261c50687d289ef 0x217c41a84f705f6 0x20f441081d1105a 0xb409b81a70352) (w 0x268427f85730afa 0x210c427844309b2 0x116440e84410202 0x3d1407484f30a82)) (q (w 0xd2c37981c1004e 0xb600f8015003a 0xb442a852f01d1 0x3e7c36e8f8883a3) (w 0x145c1ae869d0eca 0x20b411788610e0e 0x1540298051086a 0x6a441e834b0162)))) (q (q (q (w 0x5400e801f004e 0x217a221c85509c2 0xd2c421884f00ca 0x136639c8b8a88b3) (w 0x2184383851706ba 0x3cc0788c210462 0x213c0228051026a 0x6840d380b100aa)) (q (w 0x20d442a84e10352 0xb41cd82b30886 0xd2c3798343068a 0x5400e80271e8a) (w 0x13622fdc1c1003e 0x3dea26cc84f008a 0xe2c73b8815051a 0x5400e86db0daa))) (q (q (w 0x13644b78601803e 0x17ec0988a2303ce 0x110c41a8459105a 0xacc0e8884909c2) (w 0x1441a183450736 0x1bcc0e080b100aa 0x69c01688550696 0x3d1441081a90342)) (q (w 0x5400e801f004e 0x2c426c835c88b3 0x13661728b9c86bb 0x13644168b4f04c1) (w 0xab41d3881d102a 0x741cd833d06ba 0xd2c00f883d002a 0x3a401688550a5e)))))))) (q (q (q (q (q (q (w 0x213c0f78c2e86bb 0x218226cc34b1086 0x217468d8f310c82 0xd2c421884f0c8e) (w 0x17ec17982788bf7 0xd745bc84d9105a 0x69c0ce8053009e 0x9c0d4883d0342)) (q (w 0x79c0968015003a 0x3d1422c81291446 0xd761a586f3003e 0x113c22585a50e95) (w 0x213c5bc8f31006a 0x13660d3834b1086 0xe9c6ac86011059 0x21a431584d90736))) (q (q (w 0x145c3838703052a 0x1384297884906ba 0x154421884f00a2 0x69c016885501d2) (w 0x5400e80271042 0x4a451181e7025a 0x70400f8f4508b2 0xdea1aec34b0de6)) (q (w 0x13661fc83f705e6 0x110c3838c0b0a2d 0x79c560825f10c2 0x212402a80511636) (w 0x10d45a7882d09c2 0x20f401688550696 0x5400e80270352 0x7442ad801f1e8a)))) (q (q (q (w 0x1164096835d106a 0x3d1400a801d1042 0x30b412f41d1803e 0xd760328bc91582) (w 0x18c4221c54d10b9 0x208222cc01d0c6e 0x1945e9454d8ab6 0xdbc300c82d0bf7)) (q (w 0xcb414a81e708b2 0x145c36d87070662 0x15402885a90ae6 0x3a4297884909c2) (w 0x7047a2802d10aa 0x5400e80270696 0x28a4221467b803e 0x79c1a5801d0bf6))) (q (q (w 0x74433d444388b2 0xcb4660837c8cf7 0x16a42b985170db6 0xd2c19a805500a2) (w 0x74013801d09c2 0x21540e0801f002a 0x19ec58d874b805a 0x5b4151467b83a2)) (q (w 0xa3428b82ed0db6 0x122c2b986730e4e 0x20542ad856b0b52 0x79c190882112fe) (w 0x74013805500a2 0x19ec41a84e1002a 0x7c01688550382 0xbb414f416d83a2))))) (q (q (q (q (w 0x15ac2458673051a 0x20847de88150ab6 0x122e00a801d003e 0x15cc40e87030a2d) (w 0x14400e85a91686 0x70402a801f002a 0x7401388650916 0x215433d84e1002a)) (q (w 0x5b40e8801f005a 0x11425a416d9252 0xc1418182fd1086 0x110c58d41d18696) (w 0x20d47a281d10066 0x7c1a5816d05fa 0x138428b8707052a 0x212402a857300a2))) (q (q (w 0xb442a80e90a5e 0x1d0c3488c2083a3 0x4e419c805b00c2 0x7c00a801d0266) (w 0xd2c18283030d96 0x10d40f386008917 0x122c0d4883d1636 0x1c1c14a862b03a2)) (q (w 0x138429785171092 0x15402885730afe 0x3a400a801d004e 0x1bcc0e0801f1e8a) (w 0xbf441a802d10aa 0x21220e8c34b02da 0x122e09a805b0a5e 0x212422c84431ac1)))) (q (q (q (w 0xac019852f1636 0xce442c8c210916 0x74474387450752 0x3a400a801d004e) (w 0x1bcc0e0801f1e8a 0xc0c365802d10aa 0x5b417e8835060a 0x6a43a541d18696)) (q (w 0x9c7a28b1b116e 0x20d400f8015003a 0x110e1a5816d05fa 0x110c7e786610fa5) (w 0x145c37485971042 0x2074381872509c2 0xbec17e883503a2 0x144016885502da))) (q (q (w 0x5400e834b00aa 0xdc441c402d803e 0x7c016804f00a2 0x1f4a028c015003a) (w 0x1b14410816d8ab6 0x1144168b2f10c2 0x1540298843109e 0x14c442a853d1092)) (q (w 0x704016808301d2 0x7c00a801d004e 0x6cc1a586f300a2 0x19044534051805a) (w 0x12fc05f8623089a 0x1141678d9504f2 0xd2c029804f109e 0x10c411b41d184a2)))))) (q (q (q (q (q (w 0x3406f8f3b068a 0x1dfc3ce87bb01ea 0x7441f181ab0f22 0xf440f38031073a) (w 0x24a47de83230642 0x210c427804504a2 0xbf429e8849024e 0x14c442a88b7133e)) (q (w 0x20d437980e9005a 0x9c0e0834b00a2 0x74600f8015003a 0x1545b88b3f10b9) (w 0x282c7de44438696 0x2cbc43088150886 0x213c02281d1105a 0x14f442480271086))) (q (q (w 0x20d4074853110aa 0x7400a81c100a2 0xd2c3798083003e 0x1b140b64051805a) (w 0x5400e857b103a 0x74602a8053003e 0x1c3c3a086db1729 0xa344348adf0716)) (q (w 0x5b436287270b96 0x20b4597886103a2 0x20540df894d06ea 0x210c42780451042) (w 0x2a402a8053009e 0x7401383350162 0x14f4424801f002a 0x3a4016853110aa)))) (q (q (q (w 0x1441a586f30382 0xb43d68864805b 0x5600f8015003a 0x7612e80bf04bd) (w 0x5600a85631225 0xdea00fc17507bd 0xb61fc83f705ca 0x1161db87251f11)) (q (w 0xa52027c6390529 0x17d421e4051934e 0x1562fa824c80a7 0x10fa054c5f50d51) (w 0x171414a40b18bea 0x5b62e5829481d3 0xa520e0c6110529 0x1a7414a41d18c26))) (q (q (w 0xd2e30b8294849b 0xa5221ec61d0529 0x186c14a443f8c32 0x116631082948887) (w 0x92a127c5f5049d 0x17d4422424b8bea 0x171631f82948917 0xa522e5c63b0529)) (q (w 0x17d432646018e12 0x184e32182948c23 0xa5230bc63d0529 0x1c1c14a46198c82) (w 0x187638082948c37 0xa52121c2430529 0x1a5c14a45cd8b9a 0x18e635182948c43))))) (q (q (q (q (w 0xa5231dc69f0529 0x91414a44398872 0x8f611e8294848b 0xa5230ac6150529) (w 0x91c14a42418482 0x18f65198294848f 0xa5231fcacd0529 0x2ad414a46419522)) (q (w 0x193659282948c87 0x2572330cb750529 0x332c14a467b8bea 0x1a765cc82948d2f) (w 0xa5220ec41d0529 0x2cfc14a469f9552 0x1aa66d082948d47 0xa52380cb9b0529))) (q (q (w 0x36b414a470795da 0x1d2e6d882948e13 0xa523c4ca450529 0x2f8c14a438f871e) (w 0x1ebe6d382948f43 0xa523e9cce70529 0x30cc14a47e79b8a 0x20d65998294905b)) (q (w 0xa5241cc9350529 0x29ac14a483d927a 0x21162fa8d5e9087 0xa52424cd2d0529) (w 0x1a0c14a484f960e 0x1b1636282948d07 0xa5242ac5f51829 0x366414a485d9e02)))) (q (q (q (w 0x2186790829490bf 0xa523bcc7790529 0xd7c14a441f883e 0x2196558829486bf) (w 0xa52434cd070529 0x17d40ef48a7960a 0x244e51c829483bf 0xa52494c5f51c8d)) (q (w 0x290414a447b88f6 0x24f65798294926b 0xa524aecc490529 0x174414a496f9e0e) (w 0x25fe6e082948ba3 0xa524c3c5f51e49 0x305c14a49939dca 0x269e2fa8f9c933f))) (q (q (w 0xa524eccd450529 0x3e7c14a4a0b9c12 0x284657b8294941b 0xa52513cadb0529) (w 0x17d40f142959f72 0x28ce2fa8c5483c7 0x2af24bcc5f512f1 0xefc3ad45f58bea)) (w 0xa378d42 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(9,13540207406371123019780),(10,135),(13,128657491853445),(14,468396903785332753),(15,292768064666329111),(17,128657491853459),(18,128657491853475),(19,1008895386771816544),(22,633883637795493608715499864216),(31,125357748953229),(32,887299847174111366),(34,1153061708313059521),(39,15638241382),(40,6789226074625289551974),(41,13423403111),(42,819747502366670951),(51,5354813653491273922465216791248900),(52,1582206226354241226135316910358532),(53,9740205152083120300036),(55,70124191570778093304029317),(63,70126147119322284827148440),(64,900803498022609028),(65,1144037463540572278),(66,584376915744717109950485201029),(72,108312365498509),(83,14942214005766452543494),(84,1144045712696524903),(87,9076626847213192265872),(88,14362927207),(90,123616244075262640916799494),(91,348491517697090588978451510142279854252102),(92,95668115996806),(104,5152044032257279179542126351687710),(106,105015240040582),(108,8560230603689764896913),(116,15369789542),(131,1026939476390772901),(132,688330328327437770552456183826),(133,10256777044239291965461),(134,10671562899),(140,945856537733341331),(142,968374536876777616),(143,819742003801809042),(144,963857191877664914),(145,963870386419859607),(146,963870386419851410),(151,5192928284123905197747212168527897),(158,974901),(159,65591346981557735961862278),(161,118208037331091),(171,1765480330611736622),(172,60755311661705892692476038),(182,15772442726),(189,4686004453566807531547),(190,4686004453566807547935),(200,9224353919441487233170),(202,9076626847213796245663),(210,118477608307068424572575750),(214,193137990638882247014325813254),(215,4538430527368699109414),(217,12148088985),(224,131406874599526),(232,135805726416998),(235,3726467505962992566307),(236,1076460377775333541),(239,75566940379783134308384871),(241,125359560679527),(254,631425589077569216715839307801),(270,1026915284316102803),(282,10846928735012546469922),(283,10847144907794660253730),(284,68310876637340193592213667),(286,92919941062758),(288,96218610196582),(289,100616656707686),(290,100616522457190),(291,100617059360870),(292,819750800968704165),(293,783718705347706983),(294,17114718310),(295,819750800901554279),(299,9113754549483296104617),(308,100067035119783),(309,534841180249096177518981341234),(310,16980271260),(319,38388006922701498422321205),(321,737844303674773939675023573027),(330,1153061708849668198),(333,139650124685438),(348,1053939631060721826),(350,69825498636320),(351,8818588603513530818696),(352,130306759041148),(353,1112518866104737967),(355,1125997775122940071),(357,76168968148188647481917488),(365,7121267466302190198918),(366,97318390186118),(369,1153027619828269190),(376,1107991623487529117),(380,74355727132375418844422291),(397,463904850170945558),(405,106115154485412),(415,34088551759894),(419,572022030372397118),(421,9076870068534930620518),(423,3579064697305511960596),(426,20856405628815200040976390),(427,855785096552431766),(428,1148519072331612326),(430,17281708413190526589696146536373886992),(431,58337423101966888421343334),(449,11611168925),(452,12752076954),(455,9445881511200907837542),(460,224858449903677),(471,2555893124389703650842717131579408),(477,77378373727311667160940678),(486,1148522920622030982),(488,160626238498441842470970558828871288004614),(496,112710814679172),(511,89070240825411),(516,887298196832829572),(517,109412279795844),(518,950348591616016516),(519,1022406185653944452),(523,1459208065542299652),(524,1459221259950268420),(526,1062975419899781222),(527,77077470577602801947582566),(530,7969898751338826875013),(532,1044961021390069893),(534,564561111473924030507882152068),(537,179226167279687),(538,12953493673),(539,179227241136199),(540,118210990497894),(541,14362935495),(542,9076843043636752203878),(543,9076870068534930358374),(545,1071984267951915110),(553,19949231608209971139887108),(556,9076870065234516426854),(563,7969957324525483360392),(572,32947139744651717431099458),(573,8449581673791553060966),(576,14497276100),(577,7121298997547969519769),(578,120408536825988),(579,1058434982672908420),(581,100067035111527),(588,1153052362061488304),(591,31435797948640151952490501),(592,15906676860),(595,869295345208893593),(600,74658179952714309864571032),(601,15369412781),(602,19949194638158980586717188),(603,1031443075414007942),(606,18445188629502782599727253331441336326),(608,1513254010118275088),(609,237708971168674583382570696710),(618,1008921229187940496),(620,77378373754332715907547288),(623,1787978535861379090),(627,609132695986992818824632541237),(629,4990007617582793217391283436707893),(635,1764747920343815086853295607848976),(636,292185285143130405016711774231),(642,122610110759111),(643,67405547480326508163293320),(647,35667407319725722147635222),(650,123615100264523036400721926),(653,31133418946813199529615398),(655,572010484828733465),(675,1108005919353659590),(678,120407396073604),(691,139654956302432),(695,1416234807144242382560597720137242237185605636),(700,436899197539844127),(705,101167217803411),(707,1134976933005123634),(708,12913288357932669026334),(709,12913288357382577635358),(717,1144037465621479638),(718,1008928926708973726),(719,1144037465621479582),(720,1144036915530088606),(729,7121298991500185804953),(733,250093812170447533423001124868),(737,15053020601789300105250),(738,15638012006),(741,128108474212454),(742,15235047526),(744,7010587004609315913830),(746,37783433399991433710575666),(759,8634121187518869880996),(762,77380624306646005100716135),(765,31435871668052554829561881),(768,16577388646),(775,139652339302519),(776,1049464070926041191),(777,128106594902118),(778,131404995551334),(779,128108473950310),(780,15637749862),(781,16577650790),(782,17114783846),(783,34088551882774),(784,16040943718),(787,4353895527687310065702),(794,17115859162241472142339606384952418310),(796,140203773485158),(797,16040452198),(798,7969961829224621981798),(799,1031442525658071142),(800,70125667499472766603804774),(801,125907571605606),(806,1148545463496523878),(811,4501537039771236974642),(812,968378385771602073),(813,77380587633872727027957938),(816,9445881498006969516134),(828,436897547735474193),(829,109962437927015),(832,8560226109437932511365),(833,1044943977483362406),(837,1053962173263577112),(841,1648378493627318318),(842,1648386740300103726),(843,1071967224515027046),(846,9408902454660233035878),(847,58337423106461691351711846),(849,140203102093414),(850,9445881518899972260015),(851,1031434828875374745),(852,1153061709117907046),(856,12282405017),(857,5172598814967399995959224965013592),(864,4686026994657910317094),(865,807168341448910074680627986440),(866,1148547110884655206),(896,139103590449254),(899,129757741351014),(900,1108014716520022118),(910,140754468774052),(925,55617007930405251917725829),(926,2576158204948905274243567503949862),(931,69826371108926),(932,3837319124235667931153),(933,129207046316134),(937,8560262138234951311496),(941,1153061708313116862),(942,869292046204256390),(952,247607956609005874137090015236),(953,14352044320389790793794),(954,14499438098204019703812),(955,14647012050793696116740),(956,139103590490214),(957,14794586003383372529668),(958,14794766178158820032578),(959,14610172612439680614406),(960,15089733908562725355524),(961,15089787958356128956422),(962,436897544514183177),(963,137451906982058),(964,1062977070777794662),(965,3318025),(966,3350793),(967,14351918195407746891782),(968,14462598659850004201478),(969,4460688068079215394915491723432973351153713170),(970,14794640053176776130566),(971,1837518131762454546),(972,1315893708236805254329856215789287278739849222),(973,19948530510336330769154052),(974,3219733),(975,3252501),(976,8781695138458540515430),(977,3350805),(979,3252503),(981,3350807),(982,139099093745796),(983,125905692598374),(986,3219749),(989,3252519),(991,3350823),(992,3219755),(997,3350833),(998,3219773),(1000,3350845),(1001,125906229502054),(1004,89070240825351),(1006,3219781),(1007,3252549),(1010,3252551),(1011,9445881521096176820326),(1013,9076766462650938220691),(1014,33551602663466231138893870),(1015,14610298737421724516418),(1016,125907840114851),(1017,15053020595190753755202),(1019,172881056634392521548083735157587268730886),(1020,3187055),(1021,3219821),(1022,14499618272979467206722),(1025,89070240825423),(1027,3285359),(1029,2072810),(1031,900808995714924616),(1034,94568872820868),(1035,756693807639068712),(1038,1144003375592931454),(1039,1026909785281298532),(1040,89070912028804),(1042,729666712316706840),(1044,31435318297265438485389329),(1046,74357387276285060783947878),(1048,9408965512753543913662),(1050,95119098536038),(1052,15772000358),(1054,864759854777475125),(1056,963859390498111574),(1057,125907571679334),(1058,94019519832167),(1060,69217755442460957680386150),(1062,16913350780),(1063,7933005282983690838118),(1064,16118674494075519766647481287588429830),(1066,117658214129767),(1068,3579091737044815364113),(1070,55617339971799127304487014),(1071,9445804952204587901030),(1072,9445881494157000843366),(1074,100617059221606),(1076,968384433085423718),(1084,1134996176338190460),(1087,12214829110),(1091,71333744593204226173411462),(1100,810737003167514676),(1103,128657491853468),(1107,609136625364764877852272533606),(1115,864780198695960640),(1118,2072678),(1122,1153027619828244614),(1129,819744202422255670),(1132,138554236698726),(1136,1153027620230996128),(1142,137450900168863),(1145,140200082071702),(1149,123705930956932),(1154,1148524018590261382),(1157,70730425507639618134319200),(1161,69217755442460957411967078),(1165,104464141959315),(1168,756693258285949060),(1172,75566940379783685070979175),(1176,8043699256026075586624),(1178,1139536611417333862),(1179,65893098789592479042961548),(1180,1393944955634238029669111270132103687922827268),(1182,7010591510958326489190),(1184,12282405028),(1186,986377389238960260),(1187,16118674494075822108845906928278339590),(1188,1026913084486623269),(1190,55617303037778584379998344),(1192,16846094532),(1194,11419197076557505870962197447618480697628552118276),(1198,9076870068531105128550),(1202,2072747),(1204,75566940577953064261402786),(1206,9372081002112122069045),(1207,71335072857862221614596198),(1208,1135012669683114037),(1210,1135012670756855861),(1212,9371954913970765324391),(1215,6752301057431114416230),(1219,529898788861039121500128083990),(1220,2211045117290069552543043246432293),(1222,77076142299429607631429766),(1225,1148526768912932966),(1226,454892702778204165),(1228,117657945514073),(1229,123159665246297),(1230,3468384250457521315862),(1231,1148545463496261734),(1232,3579060208551909056537),(1233,4058752127206357917737),(1234,8412688190593211760821),(1235,1026915279953231908),(1236,8707723487088370475148),(1237,9298023804337721360437),(1238,23575861470592067547824134),(1239,140200551514246),(1240,9445804950009054306449),(1241,97311141642300),(1242,139103925633048),(1243,2150158270771006118228631549427716),(1244,70126146975197199670255779),(1245,32989040254996),(1246,5071110013759568863693704052908156),(1247,6678523052597913075780),(1248,436884902144081945),(1249,454896551270432809),(1250,8560118005452541993105),(1251,127558718234797),(1252,90713736273973),(1253,463904850171019305),(1254,1153027620231028896),(1255,35666780062882019517390879),(1256,33551602663442038795665414),(1257,70125409069397757016703121),(1258,1049448671051579432),(1259,4058752127205888016406),(1260,9408947492306915049574),(1261,12349513892),(1262,1108007568621101254),(1263,117661167190105),(1264,9445777926758532939921),(1265,35667370430758769427669033),(1266,1004372544080232558),(1267,572010484896292896),(1268,100065961246871),(1269,12349513875),(1270,1108004270018969750),(1271,14497235013),(1272,14497275973),(1273,2150158270771006118235229424582662),(1274,122606016749714),(1275,833265447134036008),(1276,7416419880578258722952),(1277,8412440461270913384512),(1278,97866870866067),(1279,69218419556783805007446152),(1280,11879653440),(1281,7416370333286648807560),(1282,396351403905458184),(1283,15235481796),(1284,8302007716801951219848),(1285,7010591510958192271462),(1286,1148542163082330214),(1287,101167217844387),(1288,1148547111690059878),(1289,32989040255012),(1290,8560158545546373832840),(1291,869295345141883030),(1292,99517749108869),(1293,42374213577183543791383223695531622422),(1294,7010591510957722460310),(1295,137451705639066),(1296,106115691053190),(1297,30240126828564),(1298,574469467638996418572978274436),(1299,1062975417483559014),(1300,56631627382820),(1301,8560077475255120322696),(1302,1044961022799585444),(1303,16577446042),(1304,855785096552333462),(1305,74355690229874573739974759),(1306,9408803348528852304023),(1307,1153061707239137455),(1309,4686036009554215968823),(1310,101167217877155),(1311,562985691106394132),(1313,1062977069368344687),(1315,1148536666665304214),(1316,70126146975197199200444552),(1317,7121226932256075022470),(1318,8080529683332478509190),(1319,1135006073687121981),(1320,1062949029674328227),(1321,9298023787845046935576),(1322,55617339989819574940057736),(1323,1107991623554752662),(1324,8560118009301034098824),(1325,633902378359455550247449788550),(1326,905311496300576904),(1327,828762948495548566),(1328,140200014823574),(1329,7563944286425543966854),(1330,572024229395619902),(1331,3732416491514034475475223639154761),(1332,140202900865207),(1334,869299194036560032),(1335,8191210140627843129494),(1336,137451235827885),(1337,10335994003),(1338,12148121769),(1339,100615851286675),(1340,1044961020786090148),(1341,1044961020786090153),(1342,125907571679401),(1343,1062977070778040521),(1344,137451235696797),(1345,9224196290704877682822),(1346,8389099571),(1347,1135012669750247465),(1348,69825297104947),(1349,139653010940059),(1350,35667370430758769427734575),(1351,106114751643782),(1353,69827377856572),(1354,9408947493956786569394),(1355,1416263397510015110796392331513835558891732996),(1356,1744450650320982405170890815881220),(1357,59380540940324),(1358,436900846807425041),(1359,140754468774061),(1360,477902285856014068528362815640),(1361,1044945627757355141),(1362,129208187396292),(1363,11879653534),(1365,2072813),(1366,968384433085554841),(1367,9445881521099734106305),(1369,1044961022799323269),(1371,193137991266166129909121024006),(1372,311984466277931287501548421126),(1373,106115020128409),(1375,137451906982042),(1376,3800358072196287201288),(1377,981870491076845714),(1378,7010564482212260143250),(1379,3800484172986323378212),(1380,4612172464368527048740),(1381,64874877435911),(1383,328785314464317460),(1384,1747464832456409164),(1385,8707786537483153735837),(1386,9076653869361651851427),(1387,9445795929614049476777),(1388,455615133428830169469295992983),(1390,90713266470932),(1392,70126146975193350909665413),(1393,3246955742287815188500),(1394,869299743725060230),(1395,140200014946461),(1396,4685936913316762279977),(1397,8052374130776946088850201212289028),(1399,125906229543085),(1400,125909249663177),(1402,968371786755547283),(1404,531485236082286662),(1405,869292046472691846),(1406,463926292795432998),(1407,391847256133091353),(1408,454893802491289620),(1409,1582191373794443236556237485244420),(1412,9261121310098747441318),(1413,972885284001063076),(1414,1108007568553853081),(1415,118760410620068),(1417,31435650374687562276151304),(1418,30240126844950),(1419,619040748813702077668639654042),(1420,9076653868811560337447),(1421,1482916),(1422,7121240444705097097350),(1423,8707655931444424056965),(1424,85771571798148),(1425,824253850907336857),(1427,70125113957525223174881433),(1428,75564431532481375549931558),(1429,14351864145614343290884),(1430,572025880072405054),(1431,17115778057366090004492059910343041030),(1432,68723503702036),(1434,824251651280019603),(1435,131403183644834),(1436,1144045712361414830),(1437,4161200135),(1440,9445602257235738828934),(1441,8523849788),(1442,68723503702052),(1443,1153061705292841120),(1444,4353679326865300561939),(1445,129208187396260),(1446,129207985578148),(1448,77379812726489948396003504),(1449,981896881704902803),(1450,12751970451),(1451,860244157367992361),(1452,140754468774089),(1453,869290396399935622),(1454,3837377660034230853640),(1455,9371810785588483047585),(1456,1076430138118160446),(1457,118209782194323),(1459,1153027619761160345),(1460,534845713462633770903849590834),(1461,74357129233564152391721113),(1462,9076798002144061104275),(1463,8560262142083443769353),(1464,454896551404675113),(1465,62870636617056572025176197),(1467,4611978786491718869033),(1468,34088551882790),(1469,15905824890),(1470,137453651869874),(1471,14698397874),(1472,463904850171043881),(1473,58337681387912967446831238),(1474,1026915284315185189),(1475,123157651824736),(1476,292180448849484069200078495783),(1477,311984466314865308045613858822),(1478,972865490710093833),(1479,436897546729144337),(1480,140754602959063),(1481,8389484645),(1483,29620711947609596695445539),(1487,140200686010522),(1488,2576128491667288936085706539925510),(1489,8670825496439829004434),(1490,572010484896112671),(1491,1153061708850094270),(1492,129205368406189),(1493,129205368447149),(1494,6789163013784072274065),(1495,477900472245684997228256231511),(1496,1148524020200898694),(1497,9297969753445880012840),(1498,112711754424490),(1501,828762947421708441),(1502,130307900031154),(1503,137451705573539),(1504,8264956591673263145056),(1505,9076820519591300816919),(1506,3984965149811403989012),(1507,8523849836),(1508,328789163828871193),(1509,118210453495961),(1510,16912449638),(1511,8449410519962276364451),(1512,1058471818326024355),(1514,1112518865702125732),(1515,4353823444802960932889),(1516,119988322837214792702394374),(1517,8449590678241492107427),(1518,140203706269879),(1519,140200686010538),(1520,35666780062882019517325337),(1522,4353927054535982620710),(1523,9408708773487305949344),(1524,12148121763),(1525,17114259626),(1526,1026939476390772917),(1527,120409476751519),(1528,14647012061241271173124),(1529,120409476751517),(1530,7416383839136856023180),(1531,1108014716319056050),(1532,67103352950441143751065734),(1533,109961364119641),(1534,123158725328985),(1535,1144024266716463193),(1536,999917878961954963),(1537,9445764404414980137129),(1538,123159664853081),(1539,8264871011734195830873),(1540,1031419433027993733),(1543,4990007617582793537179848369430674),(1544,1008904733694394464),(1545,1031432627436093586),(1548,57430765657768411845165206),(1549,212949262803023434589264822288),(1551,3246910701343672049672),(1553,3579091737047500054589),(1554,554626153516774707917492453380),(1555,32945885226412326380421124),(1556,117659959255191),(1557,1031443075883933894),(1560,463924643527991334),(1562,77380661420831975677231238),(1563,128657491853484),(1564,999917878961684551),(1565,125909115248736),(1566,1053962173263904832),(1567,1053962173263806516),(1568,4686035998007867662401),(1569,3837107435809445978117),(1570,3579064689608527872017),(1571,2576128492272046993798200480104454),(1573,463926291654434857),(1574,3763460089245669244944),(1575,2576128492272047016320048250077190),(1576,16980115520),(1577,7342614845350193201204),(1579,628941247846624910751009652919),(1580,87421711753356),(1581,1008892082800304153),(1582,262470492148165809933201719312),(1583,486445391383273513),(1584,119688341966159519812812806),(1585,941305654743334944),(1586,1053962173263708200),(1587,101167217877125),(1588,123156308951092),(1589,138546988892239),(1590,237708063957665923211175526406),(1591,572024230804463647),(1592,292768063391211537),(1593,141304223744064),(1594,53332220174368),(1595,75566940325728392431321220),(1596,864790645533081752),(1597,12953510069),(1599,48380659310599),(1600,4353900032386247475235),(1601,3837251552646923583513),(1602,1008905833407086688),(1603,468400752277372933),(1604,1062975421309026341),(1605,396351403905458196),(1606,12953493657),(1607,486445941138989091),(1608,118479416146543790589607942),(1609,436884902009765913),(1610,139104126992484),(1611,125908578656457),(1612,1062975421308764229),(1613,1135035763589218428),(1614,9224435015574619504751),(1615,1148524020133961894),(1616,99516876472360),(1617,15369691337),(1618,3800484190580187258921),(1619,3837377657284981891077),(1620,1062975419295498403),(1621,119686534126683053747281926),(1622,247607957051727731906119254020),(1623,19607695129203419520865495694713159684),(1624,1148542164492017842),(1625,100063477383175),(1626,99517815881782),(1627,31433584114150981452881941),(1628,6510280783),(1629,31435318297265438485454873),(1630,3579064697305511960584),(1631,292766963879583761),(1633,3246847647099859902472),(1634,752698978318211617057430175752),(1635,1819489437118480400),(1638,55617266184826682099253288),(1639,2109588495269298967992738181750792),(1640,47152018080079915230937104),(1641,68726658211900),(1642,1153061708850094302),(1643,292185285143085369019565654038),(1644,33551602663466231138893873),(1645,5922721126019523259307649279262724),(1646,499956736397221924),(1647,1153027619090071615),(1648,53332219781143),(1649,7084369478953727197336),(1650,8707732492637753811089),(1653,1031423832014233746),(1654,1044961020786155693),(1655,139103926264005),(1656,1153027619828375712),(1657,572024230268117079),(1658,572024229194113079),(1659,16980459616),(1660,3837386668332997222408),(1661,1148553160010948806),(1662,8043699250527443386422),(1663,4353931535042644164655),(1664,14499438109751106387972),(1665,887309743919513732),(1668,1393940871913751135490910928358373325824638980),(1669,531485236149411907),(1670,4686004479955556556838),(1671,16846094541),(1672,38387305919409498479984711),(1673,1135000025098584116),(1674,571992890495377430),(1675,137451705442451),(1676,76171550863537540275667068),(1678,212947450041573385342862540804),(1679,160627567726412864958653021312499385942020),(1680,8449387998665067561094),(1681,436884902009823263),(1682,8449581664445704470662),(1683,115462211403929),(1685,1026920232185438308),(1687,8671001134076987064454),(1688,680091924392255496),(1689,436884902143983641),(1690,11990680904179520684036),(1691,35667370430758769427931209),(1692,7342335617775384059926),(1693,130299040931876),(1695,118761350307973),(1696,572022031244836955),(1697,7969822195093433688209),(1699,33249297426088779860983830),(1700,67103352950386161659338793),(1702,982954919263072627079889969158),(1703,1004356049123803168),(1704,12148162597),(1705,125908443381812),(1706,240189082819596846065216782342),(1707,981896880563921043),(1709,8389492835),(1710,1108004270018969695),(1713,10256632915856673923093),(1714,21103644591356310488466182758950109190),(1715,3984965149812410720297),(1716,65289410742128095838478472),(1717,563009334029361220),(1718,3984965149811873849380),(1719,106179065827373837923690248959914928029700),(1720,982962172559717876276528357382),(1721,436884902009708561),(1722,144295842289536806560234485352461299482630),(1723,1053962173263970376),(1724,4686004453566807679023),(1725,8389353532),(1726,16577659076),(1727,571992890495377446),(1728,4685936901221664596009),(1729,973056536625205464232729034756),(1730,139103792046273),(1731,3247018808627530489881),(1732,1582191373794627758048966672064521),(1733,905319193217540233),(1734,1582191373794258791636246970105860),(1735,1338772745269375909803418336673796),(1736,436897545655156753),(1737,531476438982516743),(1738,193138293497625538815980601350),(1739,270245118056128547),(1741,35667112131297494145056841),(1742,3800358068347996520473),(1743,436900846807162889),(1746,1062975419295498339),(1748,900805694293991495),(1749,923333042709495965),(1753,119989614136321549866778630),(1754,91882088771732427979923472),(1755,3837377668281373466660),(1756,454917992216961065),(1757,4353900032388126613551),(1758,119687235206549993062400006),(1759,972878685253345416),(1761,7416383844085396471847),(1763,22972247214591635689095172),(1764,9445881521098995540151),(1765,118210789040281),(1766,454892702174224403),(1767,1148524020201087152),(1768,972888032578666629),(1769,106115020038291),(1771,16845996156),(1772,3578997135614587117588),(1773,8560118005452542083217),(1774,1031429879932010560),(1775,495452590638030889),(1776,128106528039079),(1777,3246955748884884955141),(1778,117658147291287),(1779,3578997148809330630676),(1780,120409275211923),(1781,70125113957525223174865049),(1783,17181941996),(1784,7084364974254185283648),(1785,1022384193541914674),(1786,318540521038896236604414160520461632536580),(1787,77380661420849017771917446),(1788,1148555360443310255),(1789,1044961021390069924),(1790,9224480048271284650147),(1791,631424986976067842369496899746),(1793,572024229798092847),(1794,70124486732196270763475077),(1795,8560118007651766509701),(1797,41542594117089027226949866251921531013),(1798,1026939476390772868),(1799,10537320595),(1800,7785341243557791547526),(1801,633902378359595186578265948374),(1802,1153061708850118839),(1803,140754602614895),(1804,572025880072536158),(1805,9298190421031528144920),(1806,783714856385847430),(1807,12148121733),(1808,2150185509078721673959301611405318),(1809,31435650374687562141933576),(1810,436897547266039825),(1811,999917328065290387),(1812,1107986675685253289),(1813,140754468823269),(1814,8707894651363880632489),(1815,17047724158),(1816,1107991623554752678),(1817,1112518865903722660),(1818,9408663734191557648528),(1819,1144042962843959422),(1820,3837377684774920298501),(1821,139650930237566),(1822,125908578615497),(1823,19948530510336330769178630),(1824,129204563058842),(1825,900812295256481924),(1826,17181941933),(1828,139650124816510),(1829,1053965472738410592),(1831,869287647083937937),(1832,125909316739225),(1833,101167217811496),(1834,1062977070777958596),(1835,1062977070777917636),(1837,1153061708313092311),(1838,4685936917165052977193),(1839,463901001746030614),(1840,1135006622973837436),(1842,74356059205296692592320662),(1843,119988322805682997972582406),(1844,68727664549941),(1845,68726255362108),(1846,9371972910221762240575),(1847,973056536625236998775969464324),(1848,11419197076557505870962197447618467185180402565124),(1849,129204965777545),(1850,1126020316118007965),(1851,120409275383965),(1852,32988905807891),(1853,12953501750),(1855,743181909983707269),(1856,1126029112412356783),(1857,38085258972452033805811718),(1858,3579064689608527888401),(1859,572024230804963375),(1860,1053962173062619270),(1862,15771918490),(1863,1507509),(1865,7121222423708645408902),(1866,38387195193896963911598121),(1867,31435650374687562276347921),(1868,140754468946125),(1869,128658230165701),(1870,7895778485578060464195),(1871,53199119402182096639008866),(1872,572025878663061566),(1873,1148548761561784510),(1874,14290783158438320202267231978667524112),(1875,579421832369809290518511001762),(1876,125357748199465),(1877,1153052362329686097),(1878,1053962173935091798),(1880,3837377660033761067016),(1881,125908578615429),(1882,4353679326865300594707),(1883,531454995149824019),(1884,16846201029),(1885,257520848090868980952139595793),(1886,139654957187198),(1887,115462211051653),(1888,106115020243113),(1889,90716957892709),(1890,12349530293),(1891,12282405033),(1892,68726725025845),(1893,1482789),(1894,15905841277),(1895,69827377504309),(1896,563009334029361188),(1898,31435871735624143573909512),(1899,1917052),(1900,6789217063576871780484),(1901,129757741859017),(1902,8634085144973324542048),(1903,619044377214654560520776073350),(1904,93547250055050698618681086886227304830138890515136518),(1905,3006759),(1907,531481937547378695),(1908,9445881518898898723006),(1909,129757741654169),(1910,8412688190591131132041),(1911,1126029112211030179),(1912,11611119763),(1913,7969822190145161535621),(1914,1153061708312854623),(1915,75566940555442764048277682),(1916,45633759518756),(1918,1148555909058478277),(1921,1053968221383311517),(1922,1053967671761666148),(1924,534855083523274103454310801542),(1925,4353854989794112364614),(1926,4353854989794112364566),(1927,6789226070776596390038),(1928,7969898764533436194961),(1929,869290396399902854),(1930,1062975421308838021),(1931,140200484511891),(1932,468422745127460871),(1933,631424986976139913709242269847),(1934,1153049061714403473),(1935,982962172559717876276863901702),(1937,119307481849942),(1939,20770769625516127530216047151528747014),(1940,8634121187518869881037),(1941,130307899932826),(1943,7084369478954398359704),(1944,19608202219155280939571775580621897732),(1945,15033401440),(1946,55617340003333672759754888),(1947,3837377668281373466665),(1948,35667149065323534627414051),(1949,4353827965996116385811),(1950,2109620682617199242549592940806150),(1951,8744738593318530015318),(1952,257522055983544829412792008710),(1953,7969961814929763090585),(1955,101165270728728),(1956,92918933520408),(1957,76773209737630265895862390),(1958,100066498158646),(1959,125909249630317),(1960,12147900456),(1961,12148088995),(1962,100617462054952),(1963,17282012691426659095524608977703845892),(1964,1026915281429946428),(1965,529870376669163829950157144080),(1966,125906229543045),(1967,131403183644837),(1968,436897547668693017),(1970,8633995065285605040261),(1971,123160269340827),(1972,9224480051020600803506),(1973,4989948188904125261088249311592598),(1974,170154144772228116727640561246114622341126),(1977,9445795925764081000593),(1978,292768064666460199),(1979,7231902892548143808645),(1980,427876053152079903),(1982,119688268305291162239385660),(1983,1053965471798501472),(1984,128657894121568),(1985,128656552067229),(1987,8227927965295285297222),(1989,9408947493956987895987),(1990,105564458950720),(1991,1139539362276769832),(1992,14430011545),(1994,8670951597230200684690),(1995,963858841145106578),(1996,8449559144797226287238),(1997,1031448573240705188),(2000,77078318979195461024882713),(2001,869295895434666024),(2002,71335294196267611172470918),(2003,139103590424740),(2004,7527127363870843445395),(2005,38387748641263419956707350),(2006,1108014716117729458),(2007,216058330325044),(2008,31435650374669967808471057),(2009,139105000063169),(2010,160630393045845194110829033518820856348681),(2011,3579064707200713932817),(2013,572010484829003801),(2015,9445602261634255102086),(2017,9076770979995400216723),(2018,8052426128187346711626014378835974),(2019,130307497607301),(2022,125909182521542),(2023,140200686035114),(2024,8389492827),(2025,99516138307731),(2026,144294678971646624732516993320055510007814),(2027,860252403705200662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2469771 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2da51ccc0f0a25 0x121c76b40b79dea 0x168c67b4a41802a 0x158c7dd8026948b) (w 0x2e4c7ea4a6b9042 0x79c650881f1792 0x12fc18483310966 0x203c40a85770922)) (q (w 0x2f1c5d285a90b5e 0x9c0d484f10a5e 0x1f641ff840911f6 0x29ac420840d1006) (w 0x2262535c01510f2 0x1eb443c8a6b1d9e 0xf4c797881494d7 0x103453481270612))) (q (q (w 0x2552548c015081e 0x19942f8881f16e2 0x3cc0f387110e26 0x284c73c87330e6a) (w 0x2a4444c83951662 0xffc2048a6911a6 0x103420788030fb2 0x543d68879103a)) (q (w 0x1c4c0f68e708f5b 0x1ccc39a8321132a 0x25566698e79150a 0x301a3d6ca6b0f59) (w 0x1eb63d6812711f6 0x1ce404184871489 0xf4c3d688250dda 0x14bc28648fb802a)))) (q (q (q (w 0x15fc63785a8948b 0x2aa673d89009523 0x224a54cc0491531 0x382c05c4ab19e9a) (w 0x26a41438387070a 0x56c57d8bb5054e 0x5424b84a3011a 0x2ad62198c809353)) (q (w 0x288205cc0150171 0x545414a21802a 0x2a3e00a8a8e9507 0x241216ec01505b9) (w 0x544d74905802a 0xf3600a83cc935f 0x2b9206ac01501a9 0x5416d4abd802a))) (q (q (w 0x2b3600a8bf885b7 0x2c72525c0151495 0x542064adb802a 0x121e00a8486881b) (w 0x103a512c0151449 0x54204440f802a 0x2b7e00a8afa8813 0x2512242c0150909)) (q (w 0x5463b4945802a 0x2bb600a8d2495cb 0x34ba34fc0150d3d 0x546814af3802a) (w 0x2bee00a8b5a95ef 0x2e0a582c0151c21 0x545d84b07802a 0x1d7600a875c9623))))) (q (q (q (q (w 0x2122531c01514c5 0x5461a4849802a 0x217600a885c963b 0x3c4a592c0151e11) (w 0x545264b33802a 0xd7e00a835e949b 0x12da59ec0151a41 0x5423d44b7802a)) (q (w 0x56600a815888f7 0x3b7a4b7c01512dd 0x544de4b3f802a 0x2d3e00a8fbe937b) (w 0x3872020c0150081 0x547444b5b802a 0x2dd600a8e9296cb 0x37da5c1c0151f31))) (q (q (w 0x547d24b95802a 0x2e6e00a8f4a9733 0x221a359c0150d65 0x544c64887802a) (w 0x296e00a8a5a931b 0xb8a5a0c0151681 0x5446242e3802a 0x4fe00a813e918b)) (q (w 0x1ba200ac0150775 0x6421ddc4e10c36 0x64601082890706 0x8e618a828f0471) (w 0x33c45a781b715bd 0xab405f8068851f 0x2e040bf8ac71d62 0x8bc17e813d068a)))) (q (q (q (w 0x2c4e0308b1280d3 0x242a00fc01f07a1 0xf4636d874d1752 0x2e23a6c1130171) (w 0xdb449e490b850e 0x2d3e18a8c10927b 0xfa43ae811306ad 0x12944b443e986ea)) (q (w 0x2ec61b58be6973b 0x2af24c6c3bd1319 0x2cca5dbca0b00ee 0xee65b383f50772) (w 0x29a25dcca210719 0x38525e9cbeb03c6 0x14bc31e4be38e0a 0x2fe630c844297cf))) (q (q (w 0x3d0a3aac24d0ea9 0x2e0c1984c078a62 0x1c1451944e989d2 0x302e21c8fc29467) (w 0x30361dc81b7151d 0x303e185830d004d 0x1d5a608c113029d 0x267a60ac61d049a)) (q (w 0x2c9a60bc04f01d2 0x17242074b2786ea 0x30866588e9a983b 0x1a52616c4810161) (w 0x7fc0204c2f856e 0x2fdc5a585eb09ca 0x30ce323866f0b8e 0x10ea61ac30f06b1)))))) (q (q (q (q (q (w 0xdb44c9885d00fa 0x1a7e0e3869e9893 0x350a15dc2bb0491 0x14c1264c55838e) (w 0x384a63bc50d0eb6 0x31f636f84e109c6 0x38c2516c6451459 0x3a476d4c818c02)) (q (w 0x1cac57381fc9963 0xa3433b82a483fb 0xa7432e8f7e854b 0x330646e808d163e) (w 0xe0c664cef1004d 0x36ac6608ccb91ba 0x330645188dd05d2 0x228c66082091995))) (q (q (w 0xc4c17c4cc191ba 0x339e3258dea85f3 0x1a52674c10f11e5 0x334c1ce80df0026) (w 0x7b45bc83450c0e 0x16e450983230062 0xbf41ca813d0c4a 0xc8c00f83428027)) (q (w 0x7e17e813d1426 0x18ac4bd899b1da9 0xb1435b4cf192b2 0x82c33f8647053e) (w 0x1a143398edc858b 0x33de46e888716ea 0x28c60c481871461 0x296a681c49b09a9)))) (q (q (q (w 0x34ec4304a5b9bf2 0x2edc02848619ee6 0x8fc56c8a1680a3 0xb6405c4ad99666) (w 0x33468142e785ce 0xf1c4e5890e976f 0x340e66088c10736 0x23740b88b991db9)) (q (w 0x9c5108fa89a0b 0x23741c1808d0112 0x392c24b80da9a0f 0x6f417780890282) (w 0x77c5d589291cee 0x1c1439283c71506 0xbbe46e830f1982 0xbbc04181bf05b5))) (q (q (w 0xbb45d842ef91ba 0x2345a78d069763 0x341e46e82a715a6 0x341268dc29715b5) (w 0x2344438e7f1352 0xa72682c8dd1a36 0x2b6c14f4d2195b6 0x3bc4146867715e6)) (q (w 0x228a56dc8dd1f02 0x330418c837b118a 0xcc42118c0e95e7 0x1d6c4c54b0f961e) (w 0x1a3427f85730e7e 0xd144eb839b0da2 0x25ec60281010636 0x230411786ef0c52))))) (q (q (q (q (w 0x26fa602c8831982 0x13c42088423181e 0x16e466088c10c52 0x243c602852f09c2) (w 0x360400949bf930a 0x26fc47b8af3124a 0x2614799893f10ae 0x3304460890f045e)) (q (w 0x288c01980688027 0x26fe0f886291452 0x2304220896710ae 0x2c3a579c1271982) (w 0x2c3e29e8a2903ce 0x230463e868d1bbd 0xdc45c34c059982 0x35f42788c050106))) (q (q (w 0x2bcc47b8b0f0822 0x1bbc48780130a7a 0xdac1dc4013930a 0xee646e808305da) (w 0x1a943918b6512a1 0x2ec41de8b331bf2 0x2d12352c7050a7a 0x2e1e0f88af3872a)) (q (w 0xcbe5198bc1065d 0x2e1c47b8367060e 0x3ccc1dc86a5124a 0x1bbc66088c111ba) (w 0x28ce57388a28d4b 0x332a5c3cb431e65 0x23dc45183071432 0x249446e8f33072a)))) (q (q (q (w 0x19a417f8dc69763 0x373462f83211e6e 0xa470f88f703e2 0x220c46e88571996) (w 0x330446086291e66 0x2f062208bb11146 0xec41fc8cf71145 0x1a945e088dd05da)) (q (w 0x2b02009c9850026 0x2304032890f1d96 0x1a9600989591982 0x2ec45198b871315) (w 0x1a9644186a518f6 0xc1c1dc8367065d 0xcbe3778cc111ba 0x14c42708e1f1c19))) (q (q (w 0xcbc4878ca512f6 0x330446088dd0d4a 0xcbe0098959130a 0x1a9656084451895) (w 0x220c3028e170771 0x243c3778065088a 0x18a42dc85e10d4a 0x256419788f703e2)) (q (w 0x330446089850026 0x2c742658e4a8773 0x2552519c7250d32 0x1d0c0c183ab072a) (w 0x1c4c519898b0e82 0x1ddc4db87d50a86 0x25ec6e588831b9a 0x1afc34686050862))))))) (q (q (q (q (q (q (w 0xb3c15582290d6e 0x243c1dc826304be 0x199433486670d4a 0x7c462f8e390bc2) (w 0x1bbc308832f11ee 0x3ccc4b3893f10ae 0x16e466088c10c52 0x4c0298959130a)) (q (w 0x237477888a28027 0x29e42e48217004e 0x19fc32284211db6 0x3fc6a3432f91ba) (w 0x31c35d84c30d1a 0x2f2412f82cf0556 0x12e403284310c5a 0x79c50385f08757))) (q (q (w 0x112c24784110756 0x220c2a08065089a 0x237433f896710ae 0xcbc4ac84311336) (w 0x13cc66088c10c5a 0xf2c3ad43ab8026 0x1aec17682dd0106 0x10442b984490972)) (q (w 0x1b3434685f11b36 0x19fc618860b0b6e 0x2564218899b11ba 0x3304460862d065e) (w 0xeac37d801309e6 0x20c1e780b68773 0x237417682dd0d5a 0x20145e38588816f)))) (q (q (q (w 0x130c3c1846d0922 0x351c3668d9b0302 0x60637d84310c0a 0x1a3435a80b70d75) (w 0x259c42b84b90302 0x266c46e867f1e66 0x18b419789590862 0xeac00984f30df6)) (q (w 0x8bc487822d0446 0xa9a0c0ccc11182 0xf3e34686bb176e 0x17c405b85b70c0a) (w 0x266c46e867f14f2 0x18b419789590862 0xeac37d801309e6 0xee4117890f0446))) (q (q (w 0x60205bccc11182 0x2dc20884490e92 0x2564218899b0772 0x3304460862d065e) (w 0x228a05bc01309e6 0x8bc0c0c90f05de 0xc92177ccc11182 0x1b3c2e0805d0f36)) (q (w 0x3741778c3104be 0x85c10188f7004e 0x49c05b81e7190a 0x18b419789590756) (w 0x237449f88570df6 0x4c2e98cc11182 0x27f45458acc816f 0x3f0c08886db0e06))))) (q (q (q (q (w 0xe2a177c53109c2 0xe6c5a782891d72 0x32a466088c11702 0xcbe46e82030cfe) (w 0x237419784b311ed 0x9e75982ef004e 0x4c6e58531121e 0x14c05b897b09c2)) (q (w 0x1a341678eaa85df 0x2ff43058d9d089a 0x19446e80130cfe 0x230422082ef1106) (w 0x16dc304432f9982 0x19fc19789591db6 0xcbe00986ef11ba 0xeae32284211ca9))) (q (q (w 0x15cc38187411315 0xee62708acd13da 0x151c3748efd18ad 0xd14487870b15ee) (w 0x1b3c36383b901f2 0x1afc34685e50c0e 0x10ac22784b90d76 0x367416784810822)) (q (w 0xbbc4418bfd00ca 0x237433f83ab12b2 0x10bc377897b09c2 0x4c05b862d065e) (w 0x17c2177ccc11182 0x237433f85b709de 0x4c316825f03ce 0x2304298888300ca)))) (q (q (q (w 0xbbc29789591982 0x181a197c0b712f6 0x237433f832f079e 0x97c0f38d9d059e) (w 0x194009862d0dde 0x14bc4ac85311106 0x230405b897b05de 0x2b6c45142ef9982)) (q (w 0xee656d8bb0865f 0x228c1878bf71f01 0x25ec487870b09c2 0x330446082ef045e) (w 0xeaa009c013016e 0x2ff205bc8dd0cfe 0x2f02177c0531b96 0x79c0f888f70656))) (q (q (w 0x261427884111452 0xcae66088c1016e 0x7ac3ba8d011d69 0x16420b43ab83e6) (w 0x28a454d825f0926 0x10cc3f187dd0756 0xcac487822f1896 0x1bbc49f88571106)) (q (w 0x110427084f30c5a 0x230429780b7130a 0x312c0c0432b9982 0x14bc05b89850dde) (w 0x6061958cc11182 0x23dc2788411161d 0x10bc6e5890f137e 0x261419581270302)))))) (q (q (q (q (q (w 0x215c220852f016e 0x138466088c112ce 0x6063528a28816f 0x6040f381f118d1) (w 0x230448780b712b2 0x30ec4c2432b9982 0x14c401343ab8656 0x261405b805309c2)) (q (w 0x1cd2013c90f0656 0x4e420c831f0926 0x1f6c06380c3089e 0x7a41568b2b184a) (w 0x17ec6ce80fb03de 0x9c4418bfd00ca 0x2de417e834502fe 0x8bc19583ab11ee))) (q (q (w 0x1bbc49f8857121e 0x3ccc66088c10c5a 0xb5a013c0b712b2 0x28404b8a0507be) (w 0xb5a195c1371532 0xeae06187c71956 0xeac05082d10361 0x1ec43e3832b0186)) (q (w 0x7bc18f80f11cce 0xee445140a183d2 0x4e40ba8a991cf2 0x7a44c280a1159e) (w 0x24fc42b81f103de 0xbbc19a84f312ce 0x194316825f1b3a 0x14c0138dcb1106)))) (q (q (q (w 0x330446080b712b2 0x2844a088f68143 0x194316825f03ce 0x14c0138dcb1106) (w 0x2dc4ac8cc11182 0x31ec3a7876e8143 0x4dc07c851706c2 0x1c2c2708f330e56)) (q (w 0x220c032801305de 0x330446080531b96 0x28411180b712b2 0x316a0d8c027060e) (w 0x1cac492876f15ce 0x4c0d88c7b1e66 0x14c0138dcb1106 0x2b6c4c241b1816e))) (q (q (w 0x31bc63680c316ba 0xf4c3b2898b0e1e 0x23dc451862d0dde 0x194050822d0362) (w 0x14c0138dcb1106 0x230400980b712b2 0x215c4b38f331982 0xcac79389248657)) (q (w 0x3ccc4b3893f10ae 0x14c0138dcb1106 0x2304050822d016e 0xcae0d888f71982) (w 0x1d943a7837f06ad 0x15cc5028b2d1316 0x3e406f85171532 0xcac6f181370272))))) (q (q (q (q (w 0x88c11481b111ee 0xbbc44180650142 0x9c19a870b1b96 0x138405b895900a6) (w 0x2304377893f09e6 0x9e0098f331982 0x60c27f825b1df1 0x148c7b680ff140a)) (q (w 0x28616882d3072a 0xc9c17f83011c7d 0x2de1ca825b0642 0x369207fcaf31e65) (w 0x25646788c310822 0x7c44c2867f1dd6 0x2dc07f81e704a6 0xf8c1ef80a11106))) (q (q (w 0x24fc42b8925072a 0x230437788dd12ce 0x9c4bd8f331982 0x341c682821e8143) (w 0x317c45186650706 0x3304460832f130a 0x2de46e82ed0632 0xf4434c8d030ebd)) (q (w 0x15ac7c08f67150a 0x2374665808d02e2 0x6744928395004e 0x2dc3b787250142) (w 0x228c0098f330e56 0x2fa41098cc88027 0x4c47b88dd1146 0x4e00988f71636)))) (q (q (q (w 0x237400988391f01 0x114427840139146 0xe9c5d0402788aa 0x22aa050c7430e82) (w 0x2de39589711686 0x1cac5438f8d1165 0x15ac71b40ff816e 0xc3c4728bab1cee)) (q (w 0xe6c05b8d23122e 0x4c07f83951382 0xab46c88f6c8363 0x31d41ca83e31382) (w 0x3fc0d4852918fe 0xe545a181b10026 0x15ac00d41b181fe 0x2ea473b8a6b04a7))) (q (q (w 0x14a446883831de2 0x253c2c382fb0026 0xe6c05b872b0362 0x4f407f83951382) (w 0x3b3c44540b78026 0x4f404180ff016e 0x22242b6886a816f 0x2dc09e808301ff)) (q (w 0xbbe2b58dd68363 0x18ac16586c71b75 0x313c46c83a31c06 0x193c4a5813d0632) (w 0x257c2978d3e8657 0x16a44c084e10656 0x15ac00d851f0b5e 0xe0c535855b18fe)))))))) (q (q (q (q (q (q (q (w 0x14a40d488e31de2 0x20c0d889970026 0x20e05b856d027a 0xcae18789791f29) (w 0xe84117823310a1 0x20e4195887f1afe 0x259428f8ba51142 0x22a444785591016)) (q (w 0x6a463a8c7f016e 0x20c00981b10a52 0x24aa041c0831156 0x20e05b808318a2) (w 0x36ac58f86731c6d 0x12ec2d740b785d2 0x1c4c24884788363 0x1cd439985af12aa))) (q (q (w 0x6a463a8c7f072a 0x31c1d7432b8a52 0xab429481a90b5e 0x19cc58f83fe865f) (w 0x11fc46883831aae 0x18121dcc8970912 0x366a1e7c4ab095e 0x14ac65d43d18a42)) (q (w 0x4f431683ce88a3 0x3f3429c8c2c88ab 0xbcc593446d8842 0x1f44ff88d68987) (w 0x166408a819a8b13 0xba446b45e582b6 0x14a47b045898b12 0x674482889c8c53)))) (q (q (q (w 0x4c25684a90b5a 0x14a4314891f12ee 0x11b4009858910fa 0x361423680828b13) (w 0x254c2c4873918d6 0xf3c306862b0446 0x191c25784ab027a 0xf3a22ac4551176)) (q (w 0x4f422a896b0c4a 0x12bc09e874088ab 0x11b622a86c7095a 0x26ec190803103ed) (w 0x258c3818cfa83ef 0x4f4029895307a2 0x11b44bb86cd095a 0x19fc76d446d88aa))) (q (q (w 0x25ac236858991ae 0x11b622a85b70b72 0x16e44b585b70b11 0x149465c445588aa) (w 0x4c22a89530b13 0x1b341e7445588da 0x1062306c4fd08db 0x18dc22846299a6a)) (q (w 0x1a962b6889c88a3 0x1d8c63b46ad98d6 0x242430f839b0b22 0x164456680f9022e) (w 0x11544b184e10c36 0x1d3e35689768d6b 0x149429080130d6a 0x114443e84410a32))))) (q (q (q (q (w 0x1ec609e84a90956 0x247a3edc13d0d59 0x1f7619083951412 0x1f740f881e90c51) (w 0x25cc36884db01f2 0x1ad42b084fd0a06 0x25dc65c80130a76 0x212c25684ab0fb6)) (q (w 0x17409e893308d2 0x1ec4226844900ae 0x12a431b845110fa 0x31aa314c4410956) (w 0x1624009813d0ac2 0x1ec63b18b908d6b 0x1b7412086a90171 0x1ec421d864d0886))) (q (q (w 0x25dc12687631362 0x110422a86190d6a 0x162400986291176 0x16261058a268483) (w 0x18a630d84390879 0x19363b582f31681 0x94011801b1005 0x1d843b480828d6b)) (q (w 0x15862b080128107 0x2ee435080451ecd 0x1c946fc86db0386 0x7143b28afb146e) (w 0x2ac5254045920a 0x14e400947698166 0x7160e280128a73 0x4a3b3c7670025)))) (q (q (q (w 0x1db4009453b8a76 0x158e2b180128edb 0x4a3b1c7630025 0x157c00945658aca) (w 0x132626480128abf 0x4a2d8c5b10025 0x163c00945918b22 0x16562ca80128b1f)) (q (w 0x4a2c9c5930025 0x133c00944cd899a 0x134e2698012899f 0x4a29fc53f0025) (w 0x14d400945338a66 0x14b629680128a6b 0x4a0e5c1cb0025 0x155c00945558aaa))) (q (q (w 0x16362c680128aaf 0x4a0ddc1bb0025 0x73400941b98372 0x7260e48012839b) (w 0x166a009c5b50025 0x168c2ce459b8b46 0x167e2d1859e8b3b 0x150226ac5a309a9)) (q (w 0x168c2b845418b46 0x73e2d181ce8ae3 0x20a2d1c5a30edd 0x191c53d40838ed6) (w 0x1dbe0568b9a8b6b 0x523d8c765146d 0x14dc605401586d2 0x1f761ba8c548fb7)))))) (q (q (q (q (q (w 0x3e8a0c5c18b1461 0x192c261480586c6 0x212e2938fb68987 0x366a37bc6f71f55) (w 0x149c58948518df6 0x21fe1b58c0c90af 0x2b62028c37500a1 0x1be40bd488386ea)) (q (w 0x11f623e8f2882f7 0x17ea44ec04b1b1d 0x1bec1e845fb8c5e 0x5de0bb817c8c5f) (w 0x3a920bec855130d 0x9440fe48558956 0x228e37a8a6683fb 0x282460c6fd1e61))) (q (q (w 0x1bf47da40a18df2 0x2a3c31d86bc91b3 0x125400d48dd8172 0x334247bc46508c6) (w 0x16447ad490595ce 0x12b42368850921f 0x258c290846d8df6 0x133435f48518c56)) (q (w 0x12b4255860c924b 0x18ac236460d8df6 0x24ce21c8a4488db 0x25da49fc53908f5) (w 0x1a94351894198d6 0x1832236c46d0de2 0x264c45d49558c62 0x4044bb80651212)))) (q (q (q (w 0x25542818c6b089a 0x1bc4236896b0c62 0x258c43e89530876 0x1464296853b0a72) (w 0x1a9425684ab0952 0x112426b89ee889b 0x12b425584a909fa 0x113431889598a42)) (q (w 0x1ad466a894092cb 0x25947ad861b0aaa 0x11a405280a30136 0x1a942af847108de) (w 0x1ad24b2c95312d6 0x3d6c66a824d1cb6 0x1bac37686f112ee 0x294051809b12ca))) (q (q (w 0x157c238846f08d2 0x1d6c37889408dd7 0x1d2c31080d512c6 0x4c2aa86b516a2) (w 0x157c37585c5099a 0xf3a06ac6a5089a 0x35431285b90dde 0x1bb463540d592d6)) (q (w 0x155435a444d8d4a 0x157c2108645154a 0x1c0c42840d581aa 0x155435a8cd50c3a) (w 0x254c2af844d12ee 0x83c57640d581aa 0x16d2375c24111e2 0x25dc2c7812f1d36))))) (q (q (q (q (w 0x247c43e86f318d6 0xd941b783731212 0x2d2c12886a501aa 0x191c12088f1041e) (w 0x14142368962825f 0xd9622085190a5a 0x3541b2812f0dd5 0x1bc44878976825f)) (q (w 0x294051809b0dda 0xd96238846f08d2 0x114625584a908a1 0x10ec290860d0d45) (w 0x1ab44bb859112c6 0x22ec31b844106ca 0x1ad2097c0d5025e 0x2a94236c5450abe))) (q (q (w 0x254a306c4210c8a 0x4be06a860d025e 0x235a1e7c5b9079d 0x16541e7866105ba) (w 0x25ac26686ad12ee 0x183606a8365025e 0xd94306895912a5 0x2422306c96301aa)) (q (w 0x31ac08089771326 0x255422888bb0a06 0x14e4282887d12a6 0x258c30685190a76) (w 0x25ac35284ad0956 0x114606a8365025e 0xd9422885910e9d 0x2d9422e445181aa)))) (q (q (q (w 0x14e42c684390e96 0x11b406a445d899a 0x2a9c2ca894088db 0x133423686210d7a) (w 0x18c431288bb12a6 0x1a9422886230c66 0x3541b2812f12d6 0x28440748c2081ab)) (q (w 0x1d8c4bb412f89c2 0x200a06ac0d5089a 0x1a8a185c30d0616 0x254c315812f0876) (w 0x25dc18584490842 0x10ac4a985250d5a 0x12ac25484110842 0x32e406a412f81aa))) (q (q (w 0x14742408f5a8617 0x294051809b0a32 0x354238846f08d2 0x4be09783658616) (w 0x1e84427841f03b1 0x14a47ad887d0c52 0x28c04d830b0a3a 0x11c42378469014a)) (q (w 0x190c2e580e901aa 0x9044a9842108aa 0x25da097c12f11e2 0x12b4257812f1c32) (w 0xf3a097c6a512e6 0x151c5b241d98c4a 0x90630d84390e96 0x1464097896b03b2))))))) (q (q (q (q (q (q (w 0x3d6c1b2852512a6 0x11bc06a830b0a3a 0x26c05280a308d2 0x241448440d588e2) (w 0x1bb437988f112ee 0x28c04d80d5027a 0x11c42378469014a 0x28e26680128137)) (q (w 0x29626781cd0025 0x327a06ac1bb0171 0x154c374412f8446 0x22451041d98aa2) (w 0x1b3c19d86088617 0xd9643f8b668677 0x23ea1e7c0251d4d 0x30f401180250036))) (q (q (w 0x5c010821a883f 0x114604d8ab8889b 0x24e222ac09b1605 0x26c3bf44698136) (w 0x11be04d87ee88db 0x29a238c09b0f1d 0x26c3c840a78136 0x12a604d87948903)) (q (w 0x1fca255c09b0f05 0x26c3fe44ad8136 0x133e04d877c895f 0x11e2282c09b0ee5) (w 0x26c4f944798136 0x154e04d8c908aa3 0x32ba306c09b18c1 0x26c63646a38136)))) (q (q (q (w 0x1ab604d87988d4b 0x365235ac09b1715 0x26c6ba46eb8136 0x1dce04d8d6e8e9f) (w 0x38823bec09b1b19 0x26c3c9477f8136 0x18d604d86348f07 0x6b23c7c09b1b11)) (q (w 0x26c55b41ad8136 0x2d604d80b48f23 0x306a2ddc09b0b75 0x26c4c447938136) (w 0x1e6604d89ac8f2b 0x6923f7c09b1955 0x26c6b241a58136 0x1ff604d88c08fe7))) (q (q (w 0x26da401c09b1ead 0x26c62e484f8136 0x21f604d88d890a3 0x342243fc09b1dc1) (w 0x26c59748bb8136 0x235e04d89469183 0x3db22b7c09b0add 0x26c03448d98136)) (q (w 0x7e04d801e80d3 0x3df21d5c09b0755 0x2f4352409b8136 0x1a963bb846c817b) (w 0x11ba478ca290c39 0x24ca3efc4170fbe 0x1d5247dc61b09c2 0xbdc1fc47558c3a))))) (q (q (q (q (w 0x18043744905839a 0x171422e4909860e 0x138430d8439148a 0x243e2b188aa88bb) (w 0x2bc45528555079d 0x108449f86431086 0x2d2c2f743cf81d2 0x7340dd88dc8bdf)) (q (w 0x153c2cf46438eda 0x11340ed804091bb 0x19bc39386631072 0x3a43108b4b154a) (w 0x155c2b2841e8c43 0x1b4c0718322883f 0x4f46d985d70602 0x1ee03d82788aaf))) (q (q (w 0x1d622b2c7251505 0x249248fc7030b22 0x7141fc49258c96 0x24e605684d49267) (w 0x2e24a0c4d30025 0x1aea4a3c1bb039a 0x1bb4596495385ba 0x134c346895292ab)) (q (w 0xe6c1da8a210e86 0x186c21c854689a7 0x25662c8850c92a7 0x2b5a4b1c4b91a9d) (w 0x6ec3ae496585d2 0x259e1b783f507ee 0x25ae55e81cd0029 0xe244ed8a0f0571)))) (q (q (q (w 0x1d7447681870e4e 0xdbc18483f507ee 0x14842bd88a28573 0x192c1798b5091db) (w 0x17d617a85f492e7 0x2943d880d50025 0x2ce2052c4cd0b22 0x3562f686b70592)) (q (w 0x292164ca210715 0x18ac69b40a58a66 0x212408789128a67 0xd141cf878e9093) (w 0xe741ee478f867e 0x348c6b9846d05a2 0xd401983269227 0x55e2578156806b))) (q (q (w 0x14ca4bbc2b51d05 0x1cc44bcc6530ca2 0x1dc42e497b8e22 0x57c5da8e36930b) (w 0xed456f81710702 0x288404483b315f6 0x19cc5cc4987925a 0x262e2828ad09313)) (q (w 0xbf47588b8d0689 0x1b9c1868a389337 0x26c6074843e935b 0x38da4dbc1f31885) (w 0x234146881d1bd2 0xe0c56982a7053e 0x5744d4881c937f 0x221c0b849a98706)))))) (q (q (q (q (q (w 0x26a471b48879a36 0xa6444349a982be 0xf4c4c389a90712 0x288417689be910f) (w 0x5c2443c88719ca 0x128c71b8a4d0616 0xc2e4d48b75110e 0x26220b5c16b16e9)) (q (w 0x12246ab881d011a 0xc2e1c1830b08fe 0xa7c2f882eb0121 0xa3433b85c7054a) (w 0xbac04382a6854b 0x7ac1818b96910f 0x1dd24c3c7770b76 0x39bc1a080fb044e))) (q (q (w 0x1f9455a49899a02 0x40407e846d08aa 0x7bc0798a229353 0x239418588aa937f) (w 0xda41218c8093df 0x36dc6a6809a93e7 0x27fe56486670642 0x28264f58c671041)) (q (w 0x2f609980bd0269 0x2ec32882b5188d 0x288459687430682 0x1db44b54a0f8736) (w 0x25ac3b683f492d7 0x33e24b5c36905e6 0x20c54f4a2785a6 0x28ce0418e449463)))) (q (q (q (w 0x282251bc88f12e2 0xe8400f4a09947a 0x28f62bd8a9c9473 0x29163b681cb07f5) (w 0x169a525c1ad0b51 0x13f415a8603097a 0x1b2438b87150682 0x29943a38a89020a)) (q (w 0x1bcc59d8e9d133a 0x12f62bd851d09e6 0x267603e853d02a9 0x22bc47786a711f1) (w 0x19c44da4a4d90e2 0x19344dac76b1bde 0x19c47c7464d98a2 0x22cc3b58def1d32))) (q (q (w 0x12f41d0871f0c9a 0x1b1c2fe8cf28c9b 0x13e627c873c8bfb 0x15ec36685fd09f9) (w 0x13e627c83448bfb 0xce6368833909fd 0x8bc31685fd09f2 0x1474379864d0e7b)) (q (w 0x33ca326c4bd0af6 0x140c1a286c90c06 0x1934080833909fe 0x12f42bd851d0de6) (w 0x13c30c88c28c9b 0x188c34986510bbe 0x1ef4366823703a6 0x364c42c80a71032))))) (q (q (q (q (w 0x1a3422183a70752 0x193427f86c919e6 0x12f419c83450446 0x1bcc28e8503085e) (w 0x98a0e9c57b0202 0x1df4567803105ae 0x110c31181d300ca 0x88c67987c30d1a)) (q (w 0x136c2178c4d08e2 0x140c42c83450d92 0x3a746c9833909fe 0x147427986f30202) (w 0xe9c1d483a10af6 0x3aea0e9c64d097a 0x98e2bd851d147a 0xea41d0857b1495))) (q (q (w 0x15ec6c9864d874e 0x169c06285a88d9b 0x74c25e86cd0f87 0x74e28e857b0de6) (w 0x169a366c6510d25 0x110a51ec57b0a3a 0x292e111833d1a72 0x16a42d380c50359)) (q (w 0x21d41b7886c94cf 0x1bcc39e4a6b93ee 0x1cf625e857b0a3a 0xce4281850f19e5) (w 0x2c439e8a4d0202 0x15ec28e84f30de6 0x74c47e870f097a 0x172c7668a7e8a1f)))) (q (q (q (w 0x74c47e850f01d2 0x1fda287c5d30882 0x2e4c5e387c30cd2 0xea42bd851d149b) (w 0x143c47c84bd074e 0x20cc0e988fd0882 0xb7c599450f91d6 0x404786855085bf)) (q (w 0x169c32881ad0976 0x1bcc5e385a90f86 0xea41d0857b0a3a 0x33cc25dc4bd074e) (w 0x20cc28788ef0e1e 0x143e0e988fd11d6 0x120a15cc2b91119 0x2f84444448386e2))) (q (q (w 0xe340ad8a8f0906 0x1b2449588a90612 0x1bcc6798e190e1a 0x74c1cd857b0a3a) (w 0x24aa241c4bd0742 0xe8441d89190976 0x29e625e848303a6 0x364c2798e9d0975)) (q (w 0x29ee379851d0af6 0x135c525804f020d 0x40439e84ff068a 0x29ec44488c71636) (w 0xdbc241868d03a6 0x13cc53c83710a82 0x15ec25e83390882 0x120e74786f30a3a))))))))) (q (q (q (q (q (q (q (q (w 0x1cf64f58ccd13b5 0x17f42fb860309f1 0xce41d383a9189a 0xce427b45f78af6) (w 0x222408088590a06 0x3a3c7608371118e 0x1474379892b0612 0x21642fb850289ef)) (q (w 0x17da2fec57b0202 0x12f428784830f86 0x1bcc2bd851d1c32 0x276e54388948bef) (w 0x292e7ae82051049 0x246c5258a4d1109 0xdc443583091636 0x1bdc07c8a6b13b6))) (q (q (w 0x364c70c85fd0bee 0x147427986f31d3a 0x120c27b83a70736 0xe841d481d30a1e) (w 0x143c747857b097a 0x213432786928907 0x1b2440c8cf30c06 0x2c5427f8503014e)) (q (w 0x15ec444810110b2 0x74c25e83a70752 0xbf4379851d1966 0x17f227bc483066a) (w 0x74c2c384bd0976 0x386419a82fd1966 0x1474241857b09ee 0x1f0c32644bb8de6)))) (q (q (q (w 0x15ec19a82fd1966 0x147425d84bd0de6 0xdd453644bb8906 0x32cc0938a6689ef) (w 0x1bcc241833505fa 0x12f41d083a9074e 0x12f625d851d0af6 0xf3e12885cb079d)) (q (w 0x9a436d86d51651 0x13c221834b0446 0x94417e86f3066a 0x13cc21d80e90d1a) (w 0x38ca1e7c4bd079e 0x3a4221834b0492 0x143e2b089708697 0x19943b684d31399))) (q (q (w 0x17522e5c70f1ace 0x172c019879b01c6 0x1584454870f111e 0x1bcc29d899b044e) (w 0xbf40938827112e 0x2c0428781cb0c66 0x195a287c8a516e2 0xf3c28745cb8e2a)) (q (w 0x133461543cf897a 0x226c45285d58a7e 0x272c27c8e950b72 0xf3c058862d045e) (w 0xbf425e84f30de6 0x1b1c27d8740879f 0x8bc305860713ae 0x227a27cc6f30c5a))))) (q (q (q (q (w 0x13c2af86210aaa 0xf3c27c82510632 0x223a1e7c4bd0a1e 0x288227cc0831c8a) (w 0xb941f9853b0fba 0x143e1ba81cb111e 0x143c44a89711471 0x12f41e7888d09f2)) (q (w 0x22521e7c827112e 0x72c1e9876d05c6 0xf3c44884bd06e2 0x1cbc33487ec89f3) (w 0x22943198cdd1726 0x2ba458d8aef03ce 0x16047478373111a 0x2cb43a18309111e))) (q (q (w 0x1bcc27c88950742 0x1c3c1e78891112e 0x12f42b043cf9152 0x2821e7c3cf09f3) (w 0x19a433386bb0d1a 0x12cc44d88a5099a 0x67409b805f00ca 0xbb44b383f9111a)) (q (w 0x225c332876d09a6 0x40444a870f104e 0x148c25e86f3178e 0xf3c43584f91152) (w 0x1fe322807e8143 0x223a050c0a1111d 0xcd405083d31e5e 0xb2050c3cf0612)))) (q (q (q (w 0xcd40ce888f0eda 0x187c68a839b112a 0x21ac08080a11122 0x1062016c4bd079e) (w 0xfda269c7310926 0x17c09b819d0eda 0xcd4128877d06f6 0x187c1cd8b15112e)) (q (w 0x238227cc89110d6 0xe64256450f8eda 0x25145da889e8733 0xa1c13c8a2b0412) (w 0x1aac139829e8bef 0xe24166869b0bee 0x6ec05c888f050e 0xbcc287890507ea))) (q (q (w 0xb409b80570eda 0x3c407984f9111a 0xea41d38223017a 0x187c58a88950736) (w 0x148c05088911a2a 0x209c1e7886b0202 0x12f42b1402d897a 0x2f60ba87988143)) (q (w 0x26c21e7c0f91629 0x188c34685f90c36 0x8f431444f98446 0xaac3cc423d8b9a) (w 0x17e6272840c8bef 0x2ab435380b11091 0x6e405c45fd80fa 0x124422446218392)))))) (q (q (q (q (q (w 0x1c0c4ac464d8926 0x14232bc52d09c2 0x15142ce405186be 0x4fc1d884f686bf) (w 0x1dc55e83f28d4f 0xfa444182750d57 0x1d340a743e986da 0x8fc599836d0fba)) (q (w 0x220a1f4c6a707d2 0x561f4801505be 0xd5a16fc64711f1 0xdb41328077157a) (w 0x2ccc0a54265802a 0x23521f4c36d142e 0x2352353c0150412 0xbe4353880f03f6))) (q (q (w 0x1a9e00a826706da 0x41c1a9813f07e5 0xdb435386d907d2 0xfa209fc01504e2) (w 0x7fc09f4271821e 0x84409f4353802a 0x541388353101e 0x72c29d8154827f)) (q (w 0xdb447688da86a7 0x5410480531b96 0x25dc6a346a780a2 0x1a9c47246f799ae) (w 0xd4c00a898d0412 0x23b2353c13f06da 0xd4c028874d86da 0x7ec46d435386da)))) (q (q (q (w 0x4fc00a83531082 0x9c402880531b96 0x263447240518d4e 0x207209fc01503f6) (w 0x1a9c028813f131a 0xfca028c64b04e2 0x44c3ae827d06a2 0x2854599836d07d2)) (q (w 0xfac166405180a2 0x4ec355413f9666 0x144137836d04ca 0xf141ab4015802a) (w 0x8ec4dc8aa70226 0x1cc702405186da 0x226c2b6895e8277 0xb6479a4265872a))) (q (q (w 0x58452f80b884df 0xb663b7814a84e3 0x3bc1e286d906b5 0xc4c52f82710172) (w 0xd461e280b884e3 0x21021a9c2b51139 0x2eb439d80b91e1e 0x22841b68a5f14ee)) (q (w 0xa742ad8f3e87d3 0x2342b58209163e 0xe0c089884105ce 0x228446d83e914ee) (w 0xfae17a8ae087d3 0xb62353cbad1121 0x1dc47986a7027a 0x19641e28e290172))))) (q (q (q (q (w 0x3b14385836d022e 0x2e216cc3e906da 0xf0c1b683c50d4e 0x2264272811887d3) (w 0x2244353873b0172 0x28741ab823f06da 0x38d208cc36d07d2 0xfa638283cd1f16)) (q (w 0x1bdc13a86511d85 0x15f41f480bb00ee 0x351c281868d0ae6 0x2a9c57e84310446) (w 0x13cc1b688ef1892 0x46408980f91066 0x1bc4311873911f2 0x196632582d90a3a))) (q (q (w 0x119444c823b01b1 0x1dc1b6853d1546 0x88c17a827c88cb 0x2c423288ef15fa) (w 0x46408784f306da 0xbd603b88f905b2 0x46408984f31892 0xfa2232c65905b2)) (q (w 0x226403982bf06be 0x119405c83cd15aa 0x13cc1b687050cb2 0x464089810f05b2) (w 0xdb4553827c857f 0x23b4341427d847e 0x1cc21d88ef1132 0x13cc1b6827d00fa)))) (q (q (q (w 0x192c477427d85b2 0xf0c1e6c93d11da 0x43c1b6827d061e 0xafc47f81190226) (w 0xe6c1e6427d85b2 0x13fc3648745061e 0x1bc408c80f906da 0xafc47f857b0a3a)) (q (w 0xbd442e42bf85b2 0x9f405c8077057e 0x9f608c811306da 0x2a9c0288ae11131) (w 0x9f432382bf86da 0x46608c810f0226 0x226213ec36d0d4d 0xdb416f805104e2))) (q (q (w 0xafa028c27d0ba6 0x144087811305be 0x6e40a540518ba6 0xdb416f82bf0226) (w 0x1cc00b85d30232 0x2a9c13a405180a2 0x5540e480b9047e 0xdb408c853b1b7e)) (q (w 0x1046be8e2884e3 0x544087801904e2 0x36fc0aa81c90172 0x7261b681190a76) (w 0x72444c8a551195 0xdb40a88dbf021e 0x281a0e4c1190a76 0x7ec14281e5085a))))))) (q (q (q (q (q (q (w 0x2cc173823f0622 0x22642728eec83f7 0x14ec02888cb03f6 0x724039807d0232) (w 0x44c0dc814e80a3 0x72403b80510172 0x14608c853b06da 0x339a08cc43b08b1)) (q (w 0x35a477941b985d2 0x4a0e4c53d0846 0x56404041fb8ae6 0x5c010822104ea) (w 0xfec7cb81cd0312 0x38c20acc36906ae 0x27b20c4c30f0962 0x28d447942218a5a))) (q (q (w 0x39c08084de84e3 0xa1663d88ca84fb 0xafe28086c90e65 0x1df2173c1970b3d) (w 0x49452e42f581e2 0xdcc03c81bd043a 0x9447078ca0824b 0x26bc092837d0246)) (q (w 0x2b9c74783e70796 0x1d7c1af85628247 0xe2c0ad81db166e 0x1c941848123071a) (w 0x15ac4ec8c36843b 0x8721e1c4e106bf 0xc242ad83c308f6 0x76c2ce8dfe843b)))) (q (q (q (w 0x1c941c6838b02b6 0x48c107837c879b 0x14e429e83cd07ce 0xf0c5738e8f043a) (w 0xdf2091c3090ab6 0xedc46781fd83fa 0x14e429e83cd10de 0x2b9c747855b0612)) (q (w 0x4940fe886e843b 0xf2c1db89af119e 0xe2a092cae71d1e 0x11ec09287571ebe) (w 0x48c2b688e3043a 0x156c18487250786 0x158c75088e28247 0x6a42d441fd8ada))) (q (q (w 0xf0e4668363119e 0x27740cb859f0ac5 0x14bc27084390c7a 0x48c47281fd11b6) (w 0x27c44d343e98ab6 0x28a2216c1fd11b6 0x4941e644658822 0x269c20884f109c2)) (q (w 0x23942b6856311c6 0xc240f384b7085a 0x238a1f4c3e90ab6 0x239410e842d8ada) (w 0x15ec1e1421d8a5e 0x21bc46d821d0976 0x146429c853d0a5e 0x236a10ece8f07d2))))) (q (q (q (q (w 0xf0e29781fd83fa 0xc6c0928f171941 0x40430e856d11c6 0xf0c4728705119a) (w 0x236c29e886f043a 0xedc78b41258a5e 0x81410c837d102a 0x23943828125041e)) (q (w 0x874747853d0786 0x186c0fe88e4824b 0x237c20889a711e2 0x87409284b71afa) (w 0xb1c124412583ce 0x60410eca0d04d2 0x7f44728ae7119a 0x13845828ca10876))) (q (q (w 0x41c37186df09ca 0x235418481e711be 0x10ec1a542c7824a 0x233432f831b0c36) (w 0x3e41a682c30722 0x2d542f48eb91dee 0x13c47818a731e56 0x22b440a84e502ba)) (q (w 0xc2410782050432 0xb1c0928e8f0ab6 0x2334652821c841f 0x237c46a830915ce) (w 0x1b7c371843b11b6 0x8762728ca1160a 0x1b4c28080e50efd 0x28a4218868f0452)))) (q (q (q (w 0x97c11184590b72 0x1604437868d00ca 0x1c3c596853b0e86 0x1464378882f1d42) (w 0x874472842d0c62 0x135c36c84e51942 0x83c46a81e70dc6 0x49421d88db11be)) (q (w 0xb0e2b58c3681cb 0xb1e2ad861d06bd 0x22b46c3837310dd 0x23341638ca50862) (w 0x3940fe88e515ce 0x1464747830911b6 0x49446a88df041e 0x57410687ac81cb))) (q (q (w 0x3f3c1c888cf06fa 0xb1c37481e303ba 0x3a3c57387250e06 0x78e43784e10612) (w 0x1a442a88c4f0cf1 0x1d0c3338a910aee 0x15b4471870f165a 0x20bc5148a9b0826)) (q (w 0x3eb20fec6ed11a2 0x186c161816d82da 0x21bc0f188e503fa 0x39427085310a5a) (w 0x156c18481e711be 0x83c28c812511aa 0x30dc2848bf681cb 0x5142b1856b0a82)))))) (q (q (q (q (q (w 0x2054272815d14e6 0x83c07282050432 0x3a3c184855b024a 0x18f417389dc81cb) (w 0x14bc2ad81258872 0x15b444741e38c36 0x8163b18c1483fb 0x30aa106c6b11195)) (q (w 0x133429c893f0162 0x8663b1891e841f 0x13c425b8411134d 0xb0e270852f03c6) (w 0x158c161851f11b5 0x79c0728b4307ae 0xc1c573833111ca 0x238c106886f1196))) (q (q (w 0x8f2161c88f119e 0x1b043a3423d8c26 0x1a4411683a31c06 0xd2e1e381de85cf) (w 0x1c643b08aab0e6d 0xd7e573888e869b 0x2392161c1fd0585 0x2814228435f86be)) (q (w 0xf0e156806505a6 0x2c6a1afc35f1195 0x10b644783e981ca 0x223c58d8d1719d5) (w 0xf545a144599196 0x10b458d81e71792 0x238c467835f1196 0x2354106886f03fa)))) (q (q (q (w 0x8364658f550586 0xe6c03b89b304e9 0x1804121893d015e 0x22b41b6830f119e) (w 0x14cc79d835284eb 0x9d42dc8afd0862 0xc8401881e703da 0x148419a88d10646)) (q (w 0x83409e88ad05b2 0x2bf41a9853284eb 0x2bc0ca89848587 0x38e416186010486) (w 0x9d436782ff0602 0xdb4187833511a2 0x4f445682d90c62 0x7f44ba4195841a))) (q (q (w 0x656106819504eb 0x2a8a161c2750419 0x2c411d88150c96 0xdb44fc82d909e6) (w 0x10446db435380fa 0x9ee13d846303ce 0xbfc1808035184d 0xd7e1908db71ada)) (q (w 0x14f41a9864b04f5 0xdb410686250162 0x235403e82d909e6 0x9ee16188ad032a) (w 0x90c30989c5015d 0x65446a827b0c02 0x376a0cac8ad06da 0x90c17c80af105a))))) (q (q (q (q (w 0x9ee1b686010c2e 0x376c52482111029 0xdb417c80af00ee 0x22b41b689c48423) (w 0x297c1a883568587 0x20540ff823886a3 0xd44089810f0172 0x84436b8ab30586)) (q (w 0x65446f88ad06da 0x22b40ca88df0c8e 0x65432388de8423 0x2acc40a4239915a) (w 0x188461885b7166a 0x9ec16c836d11da 0x8ec111819511be 0x8e44568211047e))) (q (q (w 0x9ec2fe88d484f7 0x9ee0ca88df115a 0x33a471a83eb1029 0x8ec11c827b11ca) (w 0xdb40ca88df0422 0xcba0cac30f115a 0x6a419583e308ee 0x65443788d11382)) (q (w 0x233c471820d12ea 0x385459b838a8423 0x1c9418782110ec6 0x8464728705078e) (w 0x8442b48559186d 0x239438288ad1866 0x138c2f74211861e 0x8442e481ff14d2)))) (q (q (q (w 0x7fe47288ad0c8e 0x39e444e82ff1b2d 0x37940598b168423 0x25d45a141218242) (w 0x7fc10681fd11c6 0x182415a823483ff 0x8ee21982398c0a 0x14a413dc563111d)) (q (w 0x3dd2161c19510de 0xf72197c2350566 0x1a521a8c2b7055e 0xcbc30383511686) (w 0x7d40f687750f72 0x110431285b906be 0x39e47e2881319a6 0xd82197c13d072a))) (q (q (w 0xb541cd80bf1a62 0x20bc3f783e307be 0x654437830f119e 0x198205fc7c70586) (w 0x2d0c26688e50ec6 0xb0e16782ad1382 0x239416ac7250409 0xf74649839b0746)) (q (w 0x180412180bf0586 0xe5473c8fc5065e 0x83419a88d1105e 0x65443788ad119e) (w 0x238a161c1ff11be 0xb0e161832f83fa 0x90a1a8c3510d29 0xf721a9c22317ca)))))))) (q (q (q (q (q (q (w 0x16e43038dbb0566 0x93478d843a87d7 0x298405f83eb1326 0x18c4456835106a6) (w 0x39e47e2881319a6 0x1c14468882f027a 0x2d0c4728725078e 0x23540fe88e312ea)) (q (w 0x21bc0ff88df0586 0x2fe467820d032a 0xeac3b98c1f07bd 0x2f2417f8bf105a2) (w 0xc8401a852b00ca 0x9d479b8cbf06be 0x18cc0f888d1105e 0x65610680bf119e))) (q (q (w 0x234441782751e79 0x83405f863303e2 0xb441d54195832a 0x20bc1ef83dd1e3e) (w 0x138453441ff91a2 0x1a3430382710b6e 0xa545f188450c5a 0xd64111870504a2)) (q (w 0x36f46494295861e 0xa543b185290352 0x32fc78f860d11ca 0x4f4468882f03fe) (w 0x94418c812706fe 0x233c1068275017e 0x10c432641ff865e 0x372c46d8521052b)))) (q (q (q (w 0x11e40f3870700a6 0x1c4438983210cca 0x18dc3998a850e6a 0x21bc05f88d10882) (w 0x9d40ca88df03fe 0x138c61b40bf841a 0x2a9477584f10cfa 0x235432284210a7a)) (q (w 0x237c0ff886f017e 0x223a05fc32f032a 0x7fe05f8195808a 0x8363b287211b91) (w 0x1aea13aca8f07f1 0x1d943a88595151e 0xc461888dfc8587 0x76c74d8f9b186d))) (q (q (w 0x2f1c47243538526 0x32c446f435983fe 0x18dc319862d11aa 0x10ec75c83ba885b) (w 0x1c1c2f5844d12de 0xc640748cb1009e 0x3c43bb83aa88c7 0x3e4567813701e6)) (q (w 0x88c114822d06c2 0x14ac0328bc904be 0x20bc5e5870b10de 0x3c2a1d5c0bf11a2) (w 0x25e432684790b02 0x11ee46885210862 0x212c07980f10d49 0x143407c852d159e))))) (q (q (q (q (w 0x8b40c1857306c2 0x1d0c3a082230452 0x4f432986510c0e 0x12de38584e10e1e) (w 0x135e2498491089d 0x2fc426e8df30be1 0x79c0f78e671d36 0x150c40683ab17ee)) (q (w 0x12dc26b84790cd6 0x372c437852b00ca 0x11ec46d84e10e16 0x234441788d500a6) (w 0x1994216870f027a 0x4840ef44b78ba6 0x86c75f8a070a5e 0x1b5c36e81dd089a))) (q (q (w 0x3b6c5528e570be6 0x118c25b86450842 0x19944568319061e 0x2a443488a4c8243) (w 0x14743878cf30af6 0x1fdc34886ac83bb 0x21bc2948fb11522 0x158c0ee88db1796)) (q (w 0x4f4468882f0882 0x10b40ff88e50e1e 0x2fc33386690cca 0x16043bf41dd8b72) (w 0x21fc45d830107a2 0x38e446d8afd0452 0x28a40ee88d50756 0x1994216870f0b72)))) (q (q (q (w 0x22b446f888f0cce 0x4845c2830f105e 0x4f40ff88e506b2 0xb3c5e4886e83bb) (w 0x2fc3b6893306ca 0x337454887908437 0x14846798ea104c6 0x1e4459643658e1e)) (q (w 0x3ec412f82ab188e 0x2f2c43780651792 0xd9429288db1522 0xcd4468882f0436) (w 0x1c3c05f813d07a6 0x49210dc6670cd2 0x1fda092c4e10a5e 0x14741318cdd1522))) (q (q (w 0x158c09288db19e6 0x774300821b11aa 0x19a4333888f17e6 0x10b409088df170a) (w 0x4f4468882f115a 0x7fc472870f017e 0x169a090c3590cca 0x15ec34686b90972)) (q (w 0x148c332870f19e6 0x86e3b6892483bb 0x77446d870b05e1 0x1994325821b111e) (w 0xf4c500801510de 0xbc444741dd817e 0x56210dc70b017e 0x189c2e9876d0446)))))) (q (q (q (q (q (w 0x236c218847b11da 0x77446a862b0436 0x5450083691416 0xc641e983590242) (w 0x7fc47280bf027a 0xec405f4121865e 0x2fe05f82850242 0x2a3a090ca8f07e5)) (q (w 0x1db41fb83f50376 0x6ee31b8c8282b3 0x278a0eec5530d45 0x6ea0ffc6f30c5a) (w 0x1144ba421b83ce 0xa1602288e484c7 0x97a178c3051691 0x2392015c02b0062))) (q (q (w 0x11ba1acc1bf1622 0x4221b2c7110e26 0x98c46543ab8f4e 0x886381822084c7) (w 0x1d6c1c785910875 0xe3e3b1824d0c32 0x1cac18c8263111d 0x157c72d8c3684c7)) (q (w 0x16443b18cd5049a 0x1c0c4ee80530e06 0x149428c84410b22 0x9ea1e8c52111b6) (w 0x1db4467442d8a4a 0x118e126875e889b 0x71e0e382f701b5 0x98c44780a111c9)))) (q (q (q (w 0x28647180bf119a 0x1ba223dc29317bd 0xc5437444b7890a 0x1eec23645098b92) (w 0x215c05084368bd3 0x89c3ba877d0fc6 0x3ac46e685fb197a 0x22b45c28b7100ca)) (q (w 0x18c421688d1105e 0x2fc46682fd132a 0xd9474345ef91be 0x36cc2d288e508aa) (w 0x288c09c826303da 0x1bcc468882f0646 0x233407d82fd132a 0x2a5c2d445fd817e))) (q (q (w 0x98c333872d11ca 0x7b42de83210bbe 0x233417e86f3105e 0x16ec3c145bd817e) (w 0x98c4728e870aee 0x1dec22a83650e66 0x17f409485bd0eee 0x10b4468882f01f6)) (q (w 0xbf437989950c62 0x15ba2ddc0bf119a 0xbf44ca80610262 0x1cbc33484ac8263) (w 0x1b4c26e856f9726 0x1ef438782370b72 0xacc25580a70d6a 0xd3c51f861f1096))))) (q (q (w 0x340788eb701f6 0xd3e17e85250de6 0x16ec36682311629 0x1204098881b0eea) (w 0x3a1c5968e190956 0x2a5c3e185a70b52 0x2e4c3978a910cd2 0x1bcc4ca84bd0e1e)) (w 0x9441a782fd0a4a 0x233439585d30bde 0x4c641788d1017e 0x1a7c1a10af1))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(9,9445732883617782431840),(10,106115154387097),(13,128657491853445),(14,468396903785332753),(15,19949674379627129561587718),(17,128657491853459),(18,128657491853475),(19,115462748315847),(21,468396903785209861),(22,85770430505015),(26,37937178124293),(31,125357748953229),(32,108312969625746),(34,17114341533),(39,15638241382),(40,824257699197952052),(41,13423403111),(42,819747502366670951),(51,5354813653491273922465216791248900),(52,141574580498257781551788840026116446011396),(53,9740205152083120300036),(55,70124191570778093304029317),(61,70125113921492577663877265),(63,8449581673792694190232),(64,900803498022609028),(65,17249050677),(66,584376915744717109950485201029),(72,108312365498509),(77,14610384314610603278396),(80,1135001669936324661),(81,9445732883617312669792),(82,9445881501855260352608),(83,1823983139865886726),(84,1144045712696524903),(87,9076626847213192265872),(88,14362927207),(90,15089873537195483340806),(91,628939432797476824949797724286),(92,11678236816),(94,14811038570896117249212422),(95,1499308),(104,5152044032257279179542126351687710),(106,633902075611568393511297671332),(108,8560230603689764896913),(114,815246101628297278),(116,15369789542),(127,10201563160),(131,1026939476390772901),(132,688330328327437770552456183826),(133,10256777044239291965461),(134,10671562899),(140,74357719574409956944035942),(142,968374536876777616),(143,819742003801809042),(144,869299194036486302),(145,631423776389856603625665831014),(146,76775866325516147449708641),(151,1148524020133961767),(152,425889761521084514362561306649),(157,70124486732196270763614341),(158,974901),(159,636373118400188471189978751129),(161,118208037331091),(171,38085258972476226149040174),(172,106115624271968),(181,106114483232925),(182,1108014715043725414),(187,572022027553349663),(189,571991241227755547),(190,64684910749630317695008790),(192,3800484182882397790244),(196,7121298997548439355544),(197,101167351996575),(200,1126019765556846755),(202,17114341548),(210,14462540113055049785350),(214,19344510362924130062434310),(215,4538430527368699109414),(216,436897547534540832),(217,12148088985),(220,7416419875081774465177),(221,328785315336847385),(224,131406874599526),(226,106113677893728),(227,7674714813513627435144),(228,60755828175034758819020933),(229,106113677860960),(230,106113677795424),(231,5940563246247708852321),(232,135805726416998),(233,1139480531223371831),(235,3726467505962992566307),(236,1108009767845380251),(238,533583855219952354190711391382008640880644),(239,75566940379783134308384871),(241,76774722591347080904360033),(251,722987208302009462235521679394),(253,9445705857618749947999),(254,2072748),(255,495452590436704297),(258,1148555356684468320),(262,140203504705719),(263,1031441975902380128),(264,1338787602968178620470389259837444),(268,1148555358362910816),(269,743134073442320409),(270,5172579014274406867713112176631965),(272,1148536115768246368),(282,10846928735012546469922),(283,10847144907794660253730),(284,5963320608758734235036160794886178),(285,443777057987330707907093976387748037460002),(286,968384432145981542),(288,972895730502508646),(289,100616656707686),(290,100616522457190),(291,100617059360870),(292,819750800968704165),(293,783718705347706983),(294,17114718310),(295,819750800901554279),(297,128657491468421),(299,9113754549483296104617),(305,1148512471368572981),(306,900759512255275061),(308,100067035119783),(309,534841180249096177518981341234),(310,16980271260),(311,55617339998828973620756616),(312,9408803349079480680600),(314,1153027620230922398),(317,1409120),(318,14647120164125271072791),(319,38388006922701498422321205),(321,737844303674773939675023573027),(322,106114416091262),(327,1153027619828375705),(330,32947065971185122567364681),(333,139650124685438),(338,8671001145072640360604),(348,9445602264933125554216),(349,819752450236145829),(350,69825498636320),(351,37783285690923157826273302),(352,130306759041148),(353,77078282328929733648588896),(354,9445764386822726983849),(355,9408785331381698011238),(356,1126006021661474960),(357,76168968148188647481917488),(362,140200484061280),(364,100616656592982),(365,869295345007591577),(366,11879686302),(367,1049437680566042676),(369,140750441873568),(371,4685941425712683933737),(375,16845611132),(376,531454995149791251),(378,10967246628987793886212243917952385028),(380,9076626847212990832787),(389,1144020419835306110),(392,9224480048271284691107),(397,463904850170945558),(405,37782843009586240235675673),(407,1409148),(412,35666780062882018242256947),(413,35667149065308140458106903),(415,34088551759894),(419,572022030372397118),(421,77078245480455589585928295),(422,2089213),(423,436899197539835929),(424,13503584176538449879100),(425,8449626719133071925411),(426,20856405628815200040976390),(427,855785096552431766),(428,7121271969351860428926),(430,17281708413190526589696146536373886992),(431,31435797876575409948360710),(434,1783494180170465346),(449,11611168925),(452,12752076954),(455,9408740301982292295776),(460,37480611523162883175743549),(469,982960057677358275978447749138),(471,2555893124389703650842717131579408),(476,129204428808259),(477,1126024166086426726),(481,20937125966416439449999501024957767686),(486,42374132378213233430072806899493085281),(487,83016819318822),(488,140199275995209),(496,112710814679172),(500,99517346324542),(501,292187098568775840801403404335),(511,89070240825411),(516,108312768168068),(517,109412279795844),(518,116009349562500),(519,124805442584708),(523,1459208065542299652),(524,1459221259950268420),(526,1062975419899781222),(527,1139539361471127648),(530,7969898751338826875013),(532,1044961021390069893),(534,11543453769),(537,179226167279687),(538,12953493673),(539,179227241136199),(540,118210990497894),(541,14362935495),(542,9076843043636752203878),(543,9076870068534930358374),(545,1071984267951915110),(550,141298787680320),(552,38083487850833777065590790),(553,19949231608209971139887108),(554,163424709612943488351884935172),(556,1126025813676097588),(558,118210989703264),(561,9408965512753543888998),(562,108308808376356),(563,7969957324525483360392),(564,170159296342070068353355981294128169271300),(566,1783450743219552262),(567,1783483732595408962),(568,1751925545827958790),(572,4021867644610805334082),(573,1148547110549209251),(574,1053969871523299533),(576,1765436344710070278),(577,572010484828921908),(578,14698307716),(579,129203489095812),(581,100067035111527),(588,1153052362061488304),(591,31435797948640151952490501),(592,15906676860),(595,869295345208893593),(596,1805968741356404742),(597,1841997538375368710),(598,1837526928123854914),(599,1769972933713297474),(600,74658179952714309864571032),(601,15369412781),(602,19949194638158980586717188),(603,9224480046622621450372),(605,684616968858951735),(606,69825498636343),(608,1513254010118275088),(609,905329639316308121),(612,14027432032),(614,14027399264),(615,1806001730732261442),(617,97927603624297525290696708),(618,941364485729419361),(619,4021858630813608386568),(620,77378373754332715907547288),(623,1787978535861379090),(627,609132695986992818824632541237),(628,1031442526329282738),(629,4990007617582793217391283436707893),(635,869299193029853337),(636,1031442519617773607),(642,1751958535203815490),(643,67405547480326508163293320),(644,1126035162142490787),(647,869299193029853280),(650,123615100264523036400721926),(653,31133418946813199529615398),(655,572010484828733465),(662,14564384864),(665,4353927053985891147849),(666,119311441272928),(668,14564270176),(669,14563876960),(671,119310501748832),(672,977398780306587745),(675,1108005919353659590),(678,120407396073604),(680,262470491963644309505084358662),(681,14462819345579271913478),(682,1794144),(683,8052418702966253915166232799387654),(687,1679456),(688,2072672),(689,1286240),(690,1148518521904537744),(691,139654956302432),(695,15053106181177403457602),(696,1135026966556278881),(705,101167217803411),(707,1134976933005123634),(708,1062975417752035430),(709,12913288357382577635358),(710,122610245099616),(711,140202699612256),(712,140202699579488),(713,122609976205408),(714,140202699120736),(717,1144036915530088545),(718,1004422578033639521),(719,1144036915529629793),(720,1144036915530088606),(721,1157564759123951713),(728,17248804960),(729,7121298991500185804953),(730,125907236135081),(737,15053020601789300105250),(738,15638012006),(741,4686004480508332490802),(742,15235047526),(744,7010587004609315913830),(746,1031434828875243616),(754,77076953956156205796925593),(756,1328587180855132166),(762,9445876990556903710823),(763,1807961084651121016838),(764,14161297540),(765,3800358072196287201305),(768,16577388646),(774,14610393299268996825094),(775,139652339302519),(776,1049464070926041191),(777,128106594902118),(778,131404995551334),(779,128108473950310),(780,15637749862),(781,16577650790),(782,17114783846),(783,34088551882774),(784,95668317397088),(788,8560307181928007909478),(791,463922444504809545),(794,2089338275129389171431023705268230),(796,140203773485158),(797,16040452198),(798,7969961829224621981798),(799,1031442525658071142),(800,70125667499472766603804774),(801,8560226105037402456160),(806,4021858630813608386630),(811,140202162569312),(813,77380587633872727027957938),(829,109962437927015),(832,8560226109437932511365),(837,1053962173263577112),(841,1648378493627318318),(842,1648386740300103726),(843,1071967224515027046),(846,9408902454660233035878),(847,7121267469051036377190),(849,2393487760056462351299445629517828),(852,1153061709117907046),(854,160631556181250641397687499302824799502342),(856,12282405017),(857,631420753780200194819241025624),(858,38083524784854321131028486),(865,807168341448910074680627986440),(866,1148547110884655206),(870,1648378493828644910),(885,19647369106215931717222406),(891,1405107578398996510662667724559684396912869382),(896,139103590449254),(899,129757741351014),(900,1108014716520022118),(910,140754468774052),(926,828761848581161000),(931,69826371108926),(932,3837319124235667931153),(933,129207046316134),(934,453137137139603599034868752457),(935,17614238560733868625210678562731196422),(937,8560262138234951311496),(938,1153061709118423142),(941,1153061708313116862),(945,17249067104),(947,141304358510688),(948,106114281889949),(950,17248559200),(952,247607956609005874137090015236),(953,10967348041037323117371441203246055428),(954,14499438098204019703812),(955,14647012050793696116740),(956,139103590490214),(958,163424709428498568361369796612),(959,262473817026188621641226010630),(960,15089733908562725355524),(962,436897544514183177),(963,137451906982058),(964,1062977070777794662),(965,3318025),(966,3350793),(967,19607451737810179669983394804158087177),(968,19345137646807024857645062),(969,25993897577256564964868112),(970,269902968419188930727979065381),(971,1837518131762454546),(972,1807988106798641053702),(973,19948530510336330769154052),(974,3219733),(975,3252501),(976,8781695138458540515430),(977,3350805),(979,3252503),(981,3350807),(982,729663412841750553),(983,125905692598374),(984,140202632290479),(986,3219749),(989,3252519),(991,3350823),(992,3219755),(993,53332622901265),(997,3350833),(998,3219773),(1000,3350845),(1001,125906229502054),(1004,89070240825351),(1005,9076766468696171503718),(1007,32039854976034099578814468),(1010,3252551),(1011,9445881521096176820326),(1013,9076766462650938220691),(1014,33551602663466231138893870),(1016,125907840114851),(1017,2576128490155725788161253572739078),(1019,172881056634392521548083735157587268730886),(1020,3187055),(1021,3219821),(1022,255035597656455968619560566788),(1025,2109620689871344523598971118075908),(1026,106115154485288),(1027,3285359),(1029,2072810),(1031,900808995714924616),(1034,94568872820868),(1035,756693807639068712),(1038,1144003375592931454),(1039,1026909785281298532),(1040,89070912028804),(1042,729666712316706840),(1044,31435318297265438485389329),(1048,9408965512753543913662),(1050,95119098536038),(1052,15772000358),(1054,864759854777475125),(1056,963859390498111574),(1057,125907571679334),(1058,94019519832167),(1061,436889297707253777),(1062,16913350780),(1063,262470491963644302907209203716),(1064,32039854998554296940249104),(1066,1744463027303781914697658664108048),(1067,3837359656632313913361),(1071,9445804952204587901030),(1072,633902376551498977442360238116),(1074,100617059221606),(1076,968384433085423718),(1084,1134996176338190460),(1086,2089338273013363050635665013391369),(1087,11419342047735680983725718614041396517654359195654),(1091,8707732492637753712773),(1100,810737003167514676),(1103,128657491853468),(1105,455617247499204227614418591817),(1107,609136625364764877852272533606),(1115,864780198695960640),(1118,2072678),(1120,2089328376143321511229624991162374),(1122,140750441873565),(1129,819744202422255670),(1131,1967611628950800628667345623220230),(1132,20770526234121376706567396709663637510),(1134,1144036911503073377),(1142,55617339782617703767531593),(1147,579426064126848921316006887557),(1149,122060220735590),(1154,1153027620230799456),(1156,9224389965831564861542),(1157,95119232712848),(1159,17046683744),(1161,119687235102965552768163846),(1165,104464141959315),(1167,9445881521097653338208),(1168,756693258285949060),(1170,9445795925764081000544),(1172,75566940379783685070979175),(1176,8043699256026075586624),(1178,1139536611417333862),(1179,65893098789592479042961548),(1180,941364485729673313),(1182,7010587004609315938406),(1184,9445732883614561083488),(1186,120407396147332),(1187,106114550341728),(1188,1026913084486623269),(1190,55617303037778584379998344),(1192,16846094532),(1193,986407080079990886),(1194,69827377741886),(1198,9076870068531105128550),(1201,1004417622379003936),(1202,9445795929614049452201),(1204,75566940577953064261402786),(1205,106115154387040),(1206,9372081002112122069045),(1208,1135012669683114037),(1209,77379296208644286757478569),(1210,1135012670756855861),(1213,37783285776500347980292156),(1215,6752301057431114416230),(1219,540385181999502115706661357786036221034500),(1220,7971279148033941493983188487290884),(1221,4575283480919508877378),(1226,454892702778204165),(1228,117657945514073),(1230,905324691513933977),(1231,1148545463496261734),(1232,3579060208551909056537),(1233,4058752127206357917737),(1234,8412688190593211760821),(1236,10779734354274032176319467837779868041422905065476),(1237,9298023804337721360437),(1238,609131789255658049714836103320),(1239,17114325136),(1242,139101174169624),(1243,3837377653436489867269),(1245,32989040254996),(1246,619031984101509871056360349820),(1247,247727119315181573),(1248,436884902144081945),(1249,454896551270432809),(1251,127558718234797),(1252,90713736273973),(1253,463904850171019305),(1254,1153027620231028896),(1255,35666780062882019517390879),(1256,33551602663442038795665414),(1257,70125409069397757016703121),(1258,1049448671051579432),(1259,4058752127205888016406),(1261,138551350525993),(1262,1108007568621101254),(1263,117661167190105),(1264,9445777926758532939921),(1265,35667370430758769427669033),(1266,1004372544080232558),(1267,572010484896292896),(1268,100065961246871),(1269,12349513875),(1270,1108004270018969750),(1271,17047232638),(1273,106115154387046),(1274,122606016749714),(1275,833265447134036008),(1276,7416419880578258722952),(1277,8412440461270913384512),(1278,97866870866067),(1279,20771297054824950507587474640863526918),(1280,11879653440),(1281,7416370333286648807560),(1282,396351403905458184),(1283,15235481796),(1284,101167217877148),(1287,17631493394354690183359002147226361029023408472070),(1288,1148547111690059878),(1289,32989040255012),(1292,99517749108869),(1293,42374213577183543791383223695531622422),(1295,137451705639066),(1296,12953575568),(1297,30240126828564),(1298,70125667436400930001584260),(1299,31435871632023757810442248),(1300,56631627382820),(1302,125909249630372),(1303,16577446042),(1304,139103590260789),(1305,16979959861),(1307,105563585749045),(1308,38385830035749170777071622),(1309,4686036009554215968823),(1310,69825498636368),(1311,562985691106394132),(1312,89070240825468),(1313,1062977069368344687),(1314,7121298997547969486944),(1315,1148536666665304214),(1319,1135006073687121981),(1320,1062949029674328227),(1321,9298023787845046935576),(1323,1107991623554752662),(1324,8560118009301034098824),(1325,77380661420849020255346832),(1326,905311496300576904),(1328,140200014823574),(1329,923333042776555660),(1330,572024229395619902),(1331,240188780625039929755849392134),(1333,833265441161150488),(1334,869299194036560032),(1335,8191210140627843129494),(1336,137451235827885),(1337,10335994003),(1338,12148121769),(1339,100615851286675),(1342,125907571679401),(1344,137451235696797),(1345,1126000523767685264),(1346,8389099571),(1350,35667370430758769427734575),(1351,12953460894),(1352,4686022498754461630495),(1353,69827377856572),(1354,9408947493956786569394),(1355,1416263397510015110796392331513835558891732996),(1356,212945636025510547506212257796),(1357,59380540940324),(1358,436900846807425041),(1360,477902285856014068528362815640),(1362,129208187396292),(1363,11879653534),(1364,12214337590),(1365,2072813),(1367,9445881521099734106305),(1368,12215148598),(1369,1044961022799323269),(1373,106115020128409),(1375,137451906982042),(1377,981870491076845714),(1378,7010564482212260143250),(1379,3800484172986323378212),(1380,4612172464368527048740),(1381,64874877435911),(1382,8191327264458147430550),(1383,328785314464317460),(1385,8707786537483153735837),(1390,90713266470932),(1393,3246955742287815188500),(1394,9224480020230516654212),(1397,8052374130776946088850201212289028),(1399,125906229543085),(1400,125909249663177),(1401,68723839246372),(1402,968371786755547283),(1404,531485236082286662),(1406,463926292795432998),(1407,391847256133091353),(1408,454893802491289620),(1411,7121298997547969659037),(1412,9261121310098747441318),(1413,972885284001063076),(1414,1108007568553853081),(1416,140200686059680),(1418,30240126844950),(1420,9076653868811560337447),(1421,1482916),(1424,85771571798148),(1425,824253850907336857),(1426,65289927187899670831825049),(1429,14351864145614343290884),(1430,572025880072405054),(1432,68723503702036),(1433,106114550341785),(1436,1144045712361414830),(1437,4161200135),(1438,1031419433430794380),(1439,75566940577960761782321298),(1441,8523849788),(1442,68723503702052),(1443,1153061705292841120),(1445,129208187396260),(1446,129207985578148),(1449,981896881704902803),(1450,12751970451),(1451,860244157367992361),(1452,140754468774089),(1453,95668317429913),(1455,9371810785588483047585),(1456,1076430138118160446),(1457,118209782194323),(1458,128657491828933),(1460,534845713462633770903849590834),(1461,74357129233564152391721113),(1462,9076798002144061104275),(1463,8560262142083443769353),(1464,454896551404675113),(1465,62870636617056572025176197),(1467,4611978786491718869033),(1468,34088551882790),(1469,15905824890),(1470,137453651869874),(1471,14698397874),(1472,463904850171043881),(1473,1031440325292630162),(1474,1026915284315185189),(1476,292180448849484069200078495783),(1479,436897546729144337),(1481,8389484645),(1482,9445881521099733614736),(1486,75566940577945366874570893),(1487,140200686010522),(1488,2576128491667288936085706539925510),(1489,8670825496439829004434),(1490,572010484896112671),(1491,1153061708850094270),(1492,129205368406189),(1493,129205368447149),(1495,477900472245684997228256231511),(1497,9297969753445880012840),(1498,112711754424490),(1500,1126006021661343888),(1501,828762947421708441),(1502,130307900031154),(1503,137451705573539),(1505,9076820519591300816919),(1506,3984965149811403989012),(1507,8523849836),(1508,328789163828871193),(1509,118210453495961),(1510,16912449638),(1511,8449410519962276364451),(1512,1058471818326024355),(1513,1148543263399403623),(1514,1112518865702125732),(1515,4353823444802960932889),(1516,119988322837214792702394374),(1517,8449590678241492107427),(1518,140203706269879),(1519,140200686010538),(1523,968389382095683686),(1524,12148121763),(1525,17114259626),(1526,1026939476390772917),(1527,120409476751519),(1528,14647012061241271173124),(1529,120409476751517),(1530,7416383839136856023180),(1531,1108014716319056050),(1532,1071965574308085862),(1533,109961364119641),(1535,1144024266716463193),(1536,999917878961954963),(1537,9445764404414980137129),(1539,968375087236792473),(1540,1031419433027993733),(1544,7969822202790015131801),(1545,1031432627436093586),(1546,1153061709118160998),(1547,140203101831270),(1548,57430765657768411845165206),(1550,125909316288644),(1553,3579091737047500054589),(1556,117659959255191),(1557,1031443075883933894),(1559,1648386740300103743),(1560,463924643527991334),(1562,140200082071718),(1563,128657491853484),(1564,999917878961684551),(1566,1053962173263904832),(1567,1053962173263806516),(1568,4686035998007867662401),(1570,3579064689608527872017),(1571,2576128492272046993798200480104454),(1573,463926291654434857),(1575,2576128492272047016320048250077190),(1577,7342614845350193201204),(1580,87421711753356),(1583,486445391383273513),(1585,941305654743334944),(1586,1053962173263708200),(1587,101167217877125),(1592,292768063391211537),(1593,141304223744064),(1596,864790645533081752),(1597,12953510069),(1599,48380659310599),(1600,869295895434543206),(1603,468400752277372933),(1604,1062975421309026341),(1605,396351403905458196),(1606,12953493657),(1607,486445941138989091),(1609,436884902009765913),(1610,139104126992484),(1611,125908578656457),(1612,1062975421308764229),(1613,1135035763589218428),(1614,9224435015574619504751),(1615,1148524020133961894),(1616,99516876472360),(1617,15369691337),(1618,3800484190580187258921),(1619,3837377657284981891077),(1620,1062975419295498403),(1622,247607957051727731906119254020),(1624,129757741654118),(1625,100063477383175),(1626,99517815881782),(1627,31433584114150981452881941),(1630,3579064697305511960584),(1631,292766963879583761),(1633,3246847647099859902472),(1634,752698978318211617057430175752),(1635,1819489437118480400),(1639,2109588495269298967992738181750792),(1640,47152018080079915230937104),(1641,68726658211900),(1643,292185285143085369019565654038),(1644,33551602663466231138893873),(1645,5922721126019523259307649279262724),(1646,499956736397221924),(1647,1153027619090071615),(1648,53332219781143),(1649,7084369478953727197336),(1650,8707732492637753811089),(1653,1031423832014233746),(1654,1044961020786155693),(1655,139103926264005),(1657,572024230268117079),(1658,572024229194113079),(1662,8043699250527443386422),(1663,4353931535042644164655),(1664,14499438109751106387972),(1669,531485236149411907),(1670,4686004479955556556838),(1671,16846094541),(1672,38387305919409498479984711),(1673,1135000025098584116),(1675,137451705442451),(1676,76171550863537540275667068),(1678,212947450041573385342862540804),(1679,160627567726412864958653021312499385942020),(1680,7121222428656917520524),(1681,436884902009823263),(1683,115462211403929),(1685,1026920232185438308),(1689,436884902143983641),(1695,118761350307973),(1696,572022031244836955),(1700,67103352950386161659338793),(1704,12148162597),(1705,125908443381812),(1706,240189082819596846065216782342),(1709,8389492835),(1710,1108004270018969695),(1713,10256632915856673923093),(1717,563009334029361220),(1720,982962172559717876276528357382),(1721,436884902009708561),(1723,1053962173263970376),(1724,4686004453566807679023),(1725,8389353532),(1726,16577659076),(1729,973056536625205464232729034756),(1730,139103792046273),(1733,905319193217540233),(1736,436897545655156753),(1742,3800358068347996520473),(1743,436900846807162889),(1748,900805694293991495),(1749,923333042709495965),(1753,119989614136321549866778630),(1754,91882088771732427979923472),(1755,3837377668281373466660),(1756,454917992216961065),(1757,4353900032388126613551),(1758,119687235206549993062400006),(1759,972878685253345416),(1761,7416383844085396471847),(1765,118210789040281),(1766,454892702174224403),(1767,1148524020201087152),(1768,972888032578666629),(1769,106115020038291),(1771,16845996156),(1772,3578997135614587117588),(1774,1031429879932010560),(1775,495452590638030889),(1776,128106528039079),(1778,117658147291287),(1779,3578997148809330630676),(1783,17181941996),(1784,7084364974254185283648),(1786,318540521038896236604414160520461632536580),(1788,1148555360443310255),(1789,1044961021390069924),(1793,572024229798092847),(1795,8560118007651766509701),(1797,41542594117089027226949866251921531013),(1798,1026939476390772868),(1804,572025880072536158),(1805,9298190421031528144920),(1807,12148121733),(1809,31435650374687562141933576),(1810,436897547266039825),(1811,999917328065290387),(1812,1107986675685253289),(1813,140754468823269),(1814,8707894651363880632489),(1815,17047724158),(1816,1107991623554752678),(1820,3837377684774920298501),(1821,139650930237566),(1822,125908578615497),(1824,129204563058842),(1825,900812295256481924),(1828,139650124816510),(1831,869287647083937937),(1832,125909316739225),(1833,101167217811496),(1834,1062977070777958596),(1838,4685936917165052977193),(1839,463901001746030614),(1840,1135006622973837436),(1842,74356059205296692592320662),(1843,119988322805682997972582406),(1844,68727664549941),(1845,68726255362108),(1846,9371972910221762240575),(1849,129204965777545),(1850,1126020316118007965),(1851,120409275383965),(1852,32988905807891),(1853,12953501750),(1856,1126029112412356783),(1857,38085258972452033805811718),(1858,3579064689608527888401),(1859,572024230804963375),(1862,15771918490),(1863,1507509),(1867,31435650374687562276347921),(1868,140754468946125),(1869,128658230165701),(1870,7895778485578060464195),(1871,53199119402182096639008866),(1872,572025878663061566),(1873,1148548761561784510),(1876,125357748199465),(1878,1053962173935091798),(1881,125908578615429),(1883,531454995149824019),(1884,16846201029),(1886,139654957187198),(1887,115462211051653),(1891,12282405033),(1892,68726725025845),(1893,1482789),(1894,15905841277),(1895,69827377504309),(1896,563009334029361188),(1899,1917052),(1900,6789217063576871780484),(1901,129757741859017),(1905,3006759),(1907,531481937547378695),(1908,9445881518898898723006),(1909,129757741654169),(1910,8412688190591131132041),(1911,1126029112211030179),(1912,11611119763),(1913,7969822190145161535621),(1915,75566940555442764048277682),(1922,1053967671761666148),(1928,7969898764533436194961),(1930,1062975421308838021),(1931,140200484511891),(1932,468422745127460871),(1934,1153049061714403473),(1935,982962172559717876276863901702),(1937,119307481849942),(1943,7084369478954398359704),(1947,3837377668281373466665),(1948,35667149065323534627414051),(1949,4353827965996116385811),(1952,257522055983544829412792008710),(1955,101165270728728),(1956,92918933520408),(1959,125909249630317),(1960,12147900456),(1961,12148088995),(1964,1026915281429946428),(1965,529870376669163829950157144080),(1970,8633995065285605040261),(1972,9224480051020600803506),(1973,4989948188904125261088249311592598),(1979,7231902892548143808645),(1980,427876053152079903),(1985,128656552067229),(1987,8227927965295285297222),(1992,14430011545),(2000,77078318979195461024882713),(2003,139103590424740),(2007,216058330325044),(2008,31435650374669967808471057),(2009,139105000063169),(2017,9076770979995400216723),(2018,8052426128187346711626014378835974),(2019,130307497607301),(2023,140200686035114),(2024,8389492827),(2025,99516138307731),(2027,860252403705200662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2469771 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ddc3bf805b0895 0x3adc1a084370606 0x11bc15a86910fca 0x311c1d385770e86) (w 0x149431886f3097a 0x15e60c988dc80b7 0x187a2ddc0370125 0x3a020a5c14b01f2)) (q (w 0x1c9c40a8d8b062a 0x30dc510891b18b2 0x297403c80930ab6 0x6fc29e856b084a) (w 0x1d7c3b4859c8127 0x1874362863904d2 0x12f446088e5076e 0x2fc46688d1105e))) (q (q (w 0xdd446d8727115a 0x236c25e835884d3 0x30dc13480bf119a 0x235421d855b0ad6) (w 0x146429d85310a7a 0x15ac06585ba86b3 0x187c1cd817107e6 0x232a065c0bf119a)) (q (w 0x30dc06585bb9ce6 0x2fc614855b0ad6 0xd640a780f902aa 0xe6c09040cb837e) (w 0x15ac61b85bb0c3e 0x55405f88cd0ab6 0xd640a7811501f2 0x2052065c0cb037e)))) (q (q (q (w 0x3a0418a84f10076 0xee393815b0172 0x20542bc831508f5 0xec03c806d159a) (w 0x156c61b856306b2 0x138406581410ad6 0x5c401b88148077 0x6fc0a1803b1d1a)) (q (w 0xde2b5855b186e 0x24c46a843b04d1 0x50401b88db0a3a 0x156c61b85630196) (w 0x10bc50d40378ad6 0x8bc36286390c3a 0x187c58a839b0446 0x147425e88e50e42))) (q (q (w 0xee05f88cd0de6 0x299a03cc6390ebd 0x2f1c1d4864d188e 0x18dc74b807911ca) (w 0x10bc21c850b11aa 0x233432788d1105e 0x1e630d839b017e 0x1e44ee86c50b3d)) (q (w 0x8ac117861b0e4e 0x233430f8b150446 0x3e401d88db017e 0x397c3a588d480f3) (w 0x236c08a8079085a 0xdc0a680f90076 0x156c2b588e3186e 0x2fc466856d0ac6))))) (q (q (q (q (w 0xd640df812707a6 0xdc44658375115a 0x12ec14240378196 0xdc29c852f11b6) (w 0x119a01dc0bf119a 0x34fc01c84d109c2 0xa4440a80410172 0xe341c5815b03b6)) (q (w 0x15ac5aa8c370e4e 0x2c6c2ad80e50736 0x13c201cc8cb0612 0x3e841be407988ca) (w 0x24e05f88cf10de 0x3f40bd857f0309 0xf6c1ec801e8197 0x1dd46d9828281cb))) (q (q (w 0x5fc240846d0f82 0x48617e8b1516f2 0x33fa0a0c39f0685 0x156c4474269873a) (w 0x30dc2b5888e8507 0xa0c2108645154a 0x22b45ab8458850b 0x13c32381e70642)) (q (w 0x2fc4668aa50be2 0x18ac14a43598b8e 0xc5c0a18a1111b6 0xd6421584ed102a) (w 0x171c331886f06a6 0x30dc2b881a90d32 0x1c4c23c848d0362 0x199432a88e50e1a)))) (q (q (q (w 0x1cd45a18a850e66 0x238c14185d311a2 0x50e14288d503fa 0x33ac1f4839b16a9) (w 0x7f4527888f1636 0x325c46d41438286 0x1464292851d11aa 0x23920a1c27b0286)) (q (w 0x23341cd83a1040a 0x30c05e4205817e 0x187c1ee83df0556 0x232c5278b7116f2) (w 0x50c46f882f07d2 0x2fc46681fd111e 0xf3427082c6817b 0x18741848b1b1cee))) (q (q (w 0x2dc46ef88cb040a 0x237c41787991d06 0xe741cf839b111e 0x2f41d088e50e4a) (w 0x7f447181431eb2 0x158a102c0bf119a 0xf6410280c70b5e 0x158a102c0bd111e)) (q (w 0x1cd438986690e9e 0x237c468882f0e66 0x8140a18f59111e 0x2fc46681fd11c6) (w 0x3e44091821c840b 0x2b1c020861d058e 0x79c650809303b6 0xc2458d8e8f0716)))))) (q (q (q (q (q (w 0x81452783d51a2e 0xe6c1d088e50e4a 0x2fc46683d3017a 0x223c0a188df03fa) (w 0x10b401c88d48127 0x2f60498519111e 0x48e0fe83d312ea 0x2344417801f0071)) (q (w 0x146444780bf119a 0x24c1e888d50246 0x2d6c2f242058736 0x88c13c82e1154e) (w 0x192c03e879b05e2 0xc40f38b8503da 0x234441789bb1426 0x237c05f88cd0de6))) (q (q (w 0x236c10281230286 0xe4294886f0a3a 0xf4446a851904f6 0x13aa049c88f0126) (w 0x2f20a1c4e10c36 0x24c47283a1003e 0x2334468882f0246 0x1dd40ee4093817e)) (q (w 0x48e5a1832e817b 0x2392092c61b0249 0x24c4678123032a 0x280432586b68247) (w 0x7760c9859c832b 0x254c09242058a9e 0xa0e2ac8124843b 0x24c467803b111d)))) (q (q (q (w 0xa1601c888e8077 0x744d4403b8076 0x340415b81eb068a 0x10cc3f189890eea) (w 0x8bc6ef8c4b1d6e 0xd120f5c6330de6 0xea406542958672 0x24c22640cb8342)) (q (w 0xa1618c82848343 0x10842b58aa51f05 0x20bc0f5821c858f 0x26fc279844111a2) (w 0x233c447803710de 0x87605f88cd0126 0x87446f8645058d 0x22b414288cb111e))) (q (q (w 0xb1c447421d8e72 0x283c58342858c96 0x30dc33487271d02 0x2344417856b178e) (w 0x24c467870f0de6 0xbf450080bf119a 0x237c05f88cd0072 0x238c10e888f050a)) (q (w 0x68404988cf0ed6 0x20520d0c88f0ab6 0x87618a83171a7e 0x345c1c582931029) (w 0x34fc2b58c370e4e 0xa16270821d1cee 0x223c10e81a107ce 0x68604988cf09c2))))) (q (q (q (q (w 0x233c0d0876511c9 0x17d445641a18126 0xe40d081431702 0x1c3c44780bf119a) (w 0xe6c1db8a2111ca 0xa1404988cf11c6 0x14bc447856d111e 0x28605088ca8073)) (q (w 0x48a0d0c31f1da1 0x7f401c88db0142 0xe418c803a8073 0xee76581ba8073) (w 0x235405f88cd0456 0x22b401b886f0072 0x24c467888f086a 0x20bc7d784808143))) (q (q (w 0x232c05080930246 0x69c25f85ae8143 0x21bc0328cbd0142 0x223c21a88ad006e) (w 0x233404988cf1196 0xe446a842d017e 0x3bba050c88f0ac6 0x345c40a8727062a)) (q (w 0x239210ec727111e 0x48c46f813104c6 0xe446a803710de 0x2844478093119e) (w 0x22b2091c8e304f6 0x191c02781e70bf6 0x21bc3378aa50be2 0x233404988cf006e)))) (q (q (q (w 0x87421585c7017e 0x223c2b5855b186e 0xe6091803911aa 0x172c2ff81d50b85) (w 0xad425587970da6 0x1c3c59687430aee 0x239405d80fb01fa 0x288457f8b790686)) (q (w 0x174c01c839b076e 0x28417e827b0246 0x20bc471803710de 0x233c05f88cd0de6) (w 0xde0fe888f0126 0x23d201cc9e90a2d 0x462049c8e70906 0x173412286010d2e))) (q (q (w 0x53c72181508143 0x19c3c587bc817f 0xacc11a40678472 0x48e15b8a8c8233) (w 0x4c60d181ab0901 0x22fa0a7c5771a81 0x22020a8c2d91b96 0x15b445241d58a5a)) (q (w 0x1cf210ec98f03fb 0x322c3c8423984a2 0x1f0c74387f684c7 0xa1678e803684f7) (w 0xda149c2dd126d 0x1c9455742c785da 0x3a1c3e1848085c3 0x1bb42c28744865f))))))) (q (q (q (q (q (q (w 0x14a42b188908673 0x13c42088d6a86a7 0xf36310801286b3 0x1b1c3648b891861) (w 0xf4621885210de6 0x273a062c0c51051 0x1d9c1fd43db8afa 0x1bbc0d743e98396)) (q (w 0xfa61ba83e8835f 0x10b61f0854d0ae1 0x93a21dca6f0171 0x36405680d314b2) (w 0x82c01b40d389aa 0x82e2e6840e81b3 0x260c4c8863f12c1 0x10e41268442889b))) (q (q (w 0x188c60b895b12fa 0x13e43a144598c6e 0x2602232c70f0742 0x102a233c95f0c7e) (w 0x9400d84798046 0xfb61f682a288f7 0x4d474280f305e9 0x128c59f425984b2)) (q (w 0x38f437384e509c6 0x80e101803685eb 0x3b6a241c5cd03c9 0x3a431489811d9a) (w 0x3f1c01284788977 0xeec75c87290f12 0x12ec4ab847d0612 0x1134311843d0e12)))) (q (q (q (w 0x88c074863308b2 0x22821ddc22f0c6e 0x3b6c3378ead0ab6 0xeec30d895715e2) (w 0x3614117863701d2 0xe41c643bb8c46 0x1d0c3a0839b0ae6 0x113437983350e1e)) (q (w 0x186c093863708b2 0x18a437286e30dba 0x25f421c84430d1a 0x8bc1dd8ea90c66) (w 0x325201cc2230c46 0x1dac39b865b0aba 0x110c01c8479931e 0x18a421c86dd0dca))) (q (q (w 0xeec754897d0c36 0x88c11786330c46 0x1b7407484788073 0x18cc3118443087a) (w 0x3aa421c897c8777 0x361423344798c66 0x18a437283ba88cf 0x119c754897d08f2)) (q (w 0xeee31b86330c46 0x1172233ccef0e01 0x18a437188a503c6 0x11643118ea912fa) (w 0x78e111822f0c66 0x161c294825918a5 0xea419e833702b2 0x10fc34687430736))))) (q (q (q (q (w 0x1c3c0f180e9087a 0x1bcc31183bb0e56 0x18dc3198459089a 0xe41bd8223045e) (w 0xe61288335024e 0x25f40f1c843006d 0x18dc01c861b12ae 0x260201cc22f0c66)) (q (w 0x257a12cc9570ef2 0x186c31f870908ce 0x96631b862304b2 0x25f44c7828308b9) (w 0x18cc22c82591d52 0x39b45b0844284b3 0x1c3c311892708f2 0x18dc3198459089a))) (q (q (w 0xe845bb8d528507 0x1164141844d08ca 0x1bcc01c82590c66 0x8bc31b8223066a) (w 0x247431f8922866f 0xe412c8283066e 0x8bc31b86f3066a 0x3c5440740398446)) (q (w 0x19fc44d8ef10706 0x18dc11780e9006e 0x8bc111863f04b3 0x18dc0f189568507) (w 0x2e2141c22f0506 0x207c08a80750ea6 0x3f0c32085cd0c76 0x14dc30d86290886)))) (q (q (q (w 0x3aa4442897d08f2 0xe414186330c46 0x78a01cc22f0446 0x82a03ac259045e) (w 0xdc75f88a51de2 0x3aa401c8101110a 0x88c311899f0dc6 0x4563198075045e)) (q (w 0x15cc3688fd708c5 0x1bcc08a85030a02 0x267c36e861d0072 0x8bc1268443085e) (w 0x8a08ac2230c46 0x1d54105858f0abe 0x147444287631d7e 0xe431981150a46))) (q (q (w 0x1b7430e87091d52 0x8bc311899f0dc6 0xb208ac0750446 0x4544c884bd0ac6) (w 0xe601c863300ea 0x33840bd81770309 0x1af203ac57f0752 0x1d54553857318c6)) (q (w 0x28e208ac24d0d52 0x191c12b4177872a 0x14602888e682f7 0x2be20c2c4cd0799) (w 0x278401b420b8dde 0x96633f803684af 0x21aa141ca75006d 0x209219bc68b0ab6)))))) (q (q (q (q (q (w 0x21c41c18e1f1de2 0x2d0c529803710d6 0x3fe07f83d30e56 0x10b210ac215006d) (w 0x1174297811b1a7e 0x1d521d4c4e117ce 0x2f721ddc7630b22 0x21c60443cd849a)) (q (w 0xe340b189450172 0x171432141638e4a 0x79c03d442d899a 0x73a03dc64b10c2) (w 0x21d2221c0ad0166 0x1a34686444d81fe 0x186c21e87a10446 0x7743af443d8872))) (q (q (w 0x14c32b41dd952a 0x11663b680a5814a 0x3522107c20f13bd 0x222c232c70f13ca) (w 0x2224379820f08b2 0x14646ef8885136a 0x266464b887a841f 0x221428c820f0a4a)) (q (w 0x13a4289420f9bbe 0x38644458703135a 0x221419a8d490ae6 0x1b3c1a280f91bbe) (w 0x2224305842f03fe 0x1bcc316822f136a 0x17426b866a88b3 0x4243d287fb0eea)))) (q (q (q (w 0x3c545f4882488cf 0x199423380dd006e 0x221441188771ab6 0x21ec37986cf0b6e) (w 0x377c27984590a5e 0x7fc11785bf0b82 0x26d4444862d041e 0x16dc7a78d5a88b3)) (q (w 0x12ee577803688cf 0x119c43d44d7861a 0x21dc22c88811182 0x7fc6ef88851046) (w 0x83e4da8889041e 0x1fa22cc2f11a3d 0x279444544678a72 0x22040ea86571a92))) (q (q (w 0x83c233887b0862 0x7fc363860b085e 0x9443798ddf110a 0x3d1a0eac22f0c5a) (w 0xcd40ea837d0632 0x28cc01b41d584a2 0xe0c78a8824841f 0xdc435891b0cfe)) (q (w 0xac178879a88cf 0x7fc2db846689d3 0x2e0472f839b01f2 0x1e6a0eac1d510e2) (w 0x37c0ff802b0b82 0x8bc3168e5f0646 0x377c442446785fa 0xab422a41d583aa))))) (q (q (q (q (w 0x4ac094802b199e 0x36746438d1c8253 0x13ae36387328257 0x71445244ed83fe) (w 0xb3c1cd876d07f2 0x275c080860b0256 0x250c0ff85c110b6 0x18b44d1822f1d6e)) (q (w 0x2b8a27cc9270de6 0x1f943bb84330056 0x3312285c5291b7a 0x69c09680a70f92) (w 0xf5415684f90a16 0x170408080fd0256 0x7fc4d189d70c16 0x377c4a1885b1d6e))) (q (q (w 0x13b4117862d0de6 0x377c10e412d83aa 0x12ac0158c44843b 0x13b63f187e90eea) (w 0x326a096c12d0439 0x10842aa8aa50abe 0x8762b0895f0c8a 0x109c74d8b531745)) (q (w 0x1b6c5ea89cd02d6 0x144c01b84a10eda 0x3e42c9858d1256 0x275c6a4839b0742) (w 0x4b4117862d1346 0x13840ea85fb03ce 0x14c32b89970a5a 0x4b410e89810882)))) (q (q (q (w 0x29c663416b8ac2 0x7e418f84d2843b 0x1e0459587e10f66 0x31c571844f0056) (w 0x2b8a269c0650186 0x134c094821d07b2 0x124117862d0bf6 0x330a27cc2ad01fa)) (q (w 0x1dd425580590056 0x13e421987e30fd2 0x12409582ad01fa 0x2ffa27cc62d045e) (w 0x2b3411085730e82 0x1fc28c89df09c2 0x170421784f90a32 0x182c4d180f90d8e))) (q (q (w 0x3adc4eb8d0b03fe 0x8bc31682510de6 0x7540b5812d0ba6 0x18b408089d680ff) (w 0x174c27c416b845e 0x17044d186c7025a 0x14a43058eb703fe 0x1bcc685816b00fe)) (q (w 0x8bc31689d703aa 0x4a46f3821c8443 0x4a615680fd0092 0x4a427ccc991c45) (w 0x17ec0f382210942 0xab4276843300ca 0x3f42db85c10256 0x7fc30589a30092)))))))) (q (q (q (q (q (q (q (w 0x1bcc75b89d71a16 0x14a4096822f0c5a 0x1fe0ea816b00fe 0x1cdc5bf8bbd1e09) (w 0x1c643b083091d32 0x18b44d1839b1bbe 0x39b464689268253 0x377c03f83350252)) (q (w 0x23e2094c62d1346 0x4a66ef8129041e 0x1fc093839508cd 0x1243798d0b025b) (w 0x5ae117862d13ae 0x2e43d980bb08e1 0x321c143815b03f2 0xe2c452803704ba))) (q (q (w 0xc2439983d5071a 0x39b4392816b11f2 0x5fc0248335073a 0x1704363822f13ae) (w 0x18b44d1839b03fe 0x4a66ef8129131e 0x53c21981b10aa1 0x1f5c1d681ad097a)) (q (w 0x49c25584a90fd2 0x1bcc3058d0b00fe 0x8bc4eb817f0092 0x7fc2df862d1346) (w 0x114452416b8252 0x6b61d38991124e 0x23462c890b1a41 0x22941c1891b103e)))) (q (q (q (w 0x79c55d88f9170a 0x6b40b580bb003a 0x275c07c807f04a2 0x18b44d1839b045e) (w 0x4a66ef8129124e 0x74c1d383ab08d9 0xcc40f38c73003a 0x1bcc6ee80dd061a)) (q (w 0x1cdc093822f0c5a 0x375c68c416b8e3e 0xa9c4548ad3011a 0x268c1cd892b05da) (w 0x6b6094867f0c5a 0x38642b982870875 0x6fc67286b313de 0x275c07c807f0de6))) (q (q (w 0x18b44d1839b045e 0x4a433f82ed053e 0xc5c0b289fc83a7 0x3c542f888211d36) (w 0xa7c0e9828d0512 0x275c07c89db05da 0x7fc2db822f0c5a 0xdc0d681290cfe)) (q (w 0x74156821c835b 0x5ac47441d384ba 0x6b47d3871d0106 0x1fc33f81d303ce) (w 0x8bc4eb817f0092 0x7fc367862d1346 0x289a041c0370252 0x111c66d416b8f0a))))) (q (q (q (q (w 0x16bc08484330006 0x12ac3d487b70fd2 0x8bc0b584a9014e 0x321c3da81f88007) (w 0xc1ec813104ba 0x1dda001c39d045e 0x321c489832305e2 0x39637980e507ae)) (q (w 0x111c4dd83d504c1 0x16bc084843301be 0x12a425587a90fd2 0x18b437980e502d6) (w 0xe740bf8049045e 0x342c03f81270006 0x124379860b1bbe 0x1b3c11789d702fe))) (q (q (w 0x268c04181ff0b82 0x367c23640038c5a 0x39664382610eee 0x13ec07283d90b51) (w 0x20c1ce80030206 0x268c024817f0b82 0x275c68581ff0c16 0xe117862d0de6)) (q (w 0x35244be8a2d12ad 0x377c2db85ab0ae6 0x9740f3851903fe 0x149428e822f0c5a) (w 0x30416980b50006 0xe74255862d144e 0x10cc3f4839f009a 0x182c00185250a3a)))) (q (q (q (w 0x268c117862d0de6 0x18b44d140838c5a 0x2c2c5c184f08183 0x79c51640e586e2) (w 0x108407288f51446 0x14644be892312ae 0x3742db8ddf0106 0x1fa43d5810901be)) (q (w 0x49c292860b0866 0x7fc36786f300fe 0x18b44eb80030a3a 0x2f6c01b40e5845e) (w 0x27b438189ee8207 0x275c30580f9085e 0x15cc3a0822f0c5a 0xc28c80e51a92))) (q (q (w 0x6b60ff86c70de6 0x1d040d68a471259 0x7fc3638d490ae6 0x10bc4eb80f901ca) (w 0x1bcc316822f0c16 0xe00185190106 0x1a2041cddf1321 0x182a015c1f10056)) (q (w 0x23d447780698862 0x6b65558dee81cb 0x28a20eac0030ac1 0x30ac4c741f99d96) (w 0x257c29f84cd1bbe 0x1bcc0ea898100d2 0xc03f822f0c5a 0x27ec4e641d58162)))))) (q (q (q (q (q (w 0x1db4001807f124e 0x377c1cd812d124e 0x30ac5c08cb31a16 0x1bcc19a853f099a) (w 0xbf4001807f0c5a 0x247413f89608443 0x4b213fc76d0ec6 0x8bc034892f108e)) (q (w 0x2e02096c6f30c5a 0x24740e5827f19be 0x18b41178069025a 0x88403f80030de6) (w 0x7bc22c412d806e 0x88617e83211376 0x248c0e5876d1399 0xe6c2e08221072a))) (q (q (w 0x8bc3798b8103fe 0x24ec001807f024e 0x2c40968853006e 0xdc40ac412d83aa) (w 0x1fc00189a30736 0x12cc01b41d58c5a 0x9fc6ef897c84ff 0x562176c12d11ea)) (q (w 0x4c58885a10332 0x4c2a2876d099a 0x377c4ad853f099a 0x8bc176806906e2) (w 0x1fc0e586f30c5a 0x23e20ccc0030eda 0x66609681991bbe 0x754072c5d501c9)))) (q (q (q (w 0x8bc31686f30332 0x4b4058800300fe 0x18b437980e48333 0x2c4001807f045e) (w 0x532072c27f025a 0x18840c285951b16 0xdc07c838b050e 0x1d8c4eb83090e4a)) (q (w 0x256c493853f1cda 0x3046ef839b11f2 0xbb4034819901ca 0x18b43798335025a) (w 0x396001807f045e 0x35f44a8867705e9 0x108419081e70be2 0xf4c2b3896c825b))) (q (q (w 0x72c3b68274829b 0x8843a0814d125a 0x17042b985910b26 0x342c0ff8d490d8e) (w 0xcd40608cb30736 0x49c117862d0de6 0xc072853509e6 0xc820a6c2fd00fe)) (q (w 0x61617e822103d2 0xe8447f87250431 0xc07280c10736 0xc3b64199829a) (w 0x352436389e483ab 0x39429a86f303fe 0x30fa0ffc07f0006 0x4c3908723092e))))) (q (q (q (q (w 0x7fc47f8591123e 0x39429a80c10736 0x1fc00181cb029a 0x5340cc88e903aa) (w 0x54c07c89d68027 0xfec167826100ae 0x8bc31680c10736 0xc0e580e50a6a)) (q (w 0x53603f801306e2 0x4e041827f0025 0x24aa041ce2b083d 0xe84493808308ca) (w 0x53400980c11bbe 0xc07285350de6 0x14d46a4401380fe 0x4c2c8807f0107))) (q (q (w 0x392009c00301ca 0x1fe03f80030106 0x1fc00980030b61 0x21ac08088a08027) (w 0x20e717899680ff 0x30602f8a9d199d 0x39620184070c11 0x319c5f48dd310f1)) (q (w 0x27bc4b6414d86e2 0xb6445941538e56 0xa7401b41999202 0x7fe0f88a2883ab) (w 0x224c2b5855b19f9 0x243448384e11d7e 0x1474294852510e6 0x8bc0158b008433)))) (q (q (q (w 0xae17e813d1596 0x38c110c7a301e9 0x1cb420b86d30fc2 0x2a6c1af80330926) (w 0x2b2c2dc8a231452 0x38e17e813d0c4a 0x24bc03e82231405 0x9d645a887701ca)) (q (w 0x10cc38981570415 0xbc43f285570466 0x9d43cd8b430136 0xbf4565851d0cd2) (w 0x7b40f380370056 0x38c18f8cd303ea 0x189409e85250a52 0x14a4071831f0e6a))) (q (q (w 0x1a54105409b8a4a 0x20043f288070866 0x26404b858b0ffe 0x38e0c18f788133) (w 0x55e15a82b716f1 0xfd213ac287006d 0x294401b4287876e 0x3e461c833a853b)) (q (w 0xda15ac9cb0636 0x81c01b42eb85d6 0xba61748036840f 0xda10bc217006d) (w 0x80401b42138426 0x82610480368403 0xda176c687006d 0x19cc01b42f58d0a))))))) (q (q (q (q (q (q (w 0xa9e1538036863f 0xda14fc29f006d 0x22c01b433b8d12 0x23e04780368117) (w 0xda151c2a3006d 0xb9401b42a18542 0xa26144803685cb 0xda046c08d006d)) (q (w 0xa2c01b43ab8cee 0xa3614680368517 0xda14bc297006d 0x21c01b42998532) (w 0x2260448036810f 0xda1fdca83006d 0x29c401b441797d2 0x10ee5d58036883f))) (q (q (w 0xda16ec2dd006d 0x2ed401b42db85b6 0x11665918036888f 0xda232cc19006d) (w 0x24c401b446796a6 0x12a6676803688e3 0xda259cd19006d 0x36ac01b450b939a)) (q (w 0x14fe70380368a6b 0xda2a2c7f1006d 0x2efc01b45579c16 0x157674f80368ab3) (w 0xda2b3cbd1006d 0xb0401b458b926e 0x10a621480368583 0xda1c1c383006d)))) (q (q (q (w 0x1ebc01b458d94c6 0x16766fd80368b27 0xda2d0cb3d006d 0x271c01b45b19812) (w 0x16f649a80368b77 0xda2dfca19006d 0x29f401b45c39c82 0x16d62da80368b97)) (q (w 0xda2eacef1006d 0x26f401b45df9eee 0x17be79780368bcb 0xda2facc03006d) (w 0x217c01b45b38b66 0x17fe3e980368bfb 0xda302c839006d 0x2ea401b460b906a))) (q (q (w 0x1be03780368c43 0xda2c4c589006d 0x64401b42c5858a 0x189e70f80368323) (w 0xda314cc67006d 0xa3c01b40b7816e 0x15962b28036851f 0xda31cca31006d)) (q (w 0x3c5401b463f910e 0x190e4b280368c83 0xda152c2a5006d 0xc2c01b46539412) (w 0x6e60dc80368617 0xda137c26f006d 0xa4c01b413b8276 0xfb61f680368527))))) (q (q (q (q (w 0xda0bdc17b006d 0x4b401b416382c6 0xde0a68036825b 0x17e2020c2010081) (w 0x17e4083414d8426 0x209232ac2130402 0x8c00d86578f5a 0x105c0a683308cb3)) (q (w 0x189c0c885f8829b 0x8042fc465b8dbe 0x84c6e8465f8426 0x19ce0d385528cc3) (w 0xbb610a82ed0be1 0x19de20684091a4d 0x105c6468627116d 0x19de33b880e8cf3))) (q (q (w 0xa2e2e7828b0cc5 0x3b9c17e83d110fd 0x224c2dc8625027a 0x19621e8c89b1142) (w 0x32fc42a45cf804a 0x8441ef8137140a 0x82c30381a5088a 0xd44295853307d6)) (q (w 0x1dd4409879b06be 0xd417f80e117e2 0x28a419383210802 0x334c2dc8ee71426) (w 0x38609e8625072a 0x46661781190c0d 0xf7c6dd80c31b69 0x1ee408c81a587ba)))) (q (q (q (w 0x2fc43ba87c71026 0x189409e8ee70602 0x7c40f681f50b72 0x18942dc81a486a3) (w 0x37941a541a5827a 0x11ba1f5c30f071a 0xa34150444589be 0x4140a042a1863e)) (q (w 0x50612c8e54820b 0xc5c53981651ded 0x2ce435c44df9d72 0x1ccc73583648a57) (w 0x28840e682e286cb 0x1966146829285c7 0x19fe1e982fd1551 0x16b2341cfc506c9))) (q (q (w 0x39dc2e7468590a2 0x39e434146878876 0x322c03087988d07 0x1861568ae30272) (w 0xa7a09cc9ef1259 0xb4c1d7468984ea 0x24b41f189c105a2 0x243c0418d7b13de)) (q (w 0x3544e984d48d2f 0x3642fa8259084e 0x264432385cb0b6a 0xf8c34185a3059e) (w 0x23244a7886707a6 0x243c71789970d2e 0xc2e185892c81ab 0x20a06ac8ab01aa)))))) (q (q (q (q (q (w 0x23fa06ac0d502a6 0x26da34bc0d504fe 0x7ae31981eb045e 0x253c4338961024a) (w 0x35447f8e491192 0x6ea092c983121e 0x1a962ed80330efa 0x145c0f386db0661)) (q (w 0x1a94225842f06ba 0x4dc06f80f909c2 0x4940328ae3097e 0x260c34b89910c66) (w 0xd3c2d485730aea 0x23244a78fd10b5e 0x14a406a88ff1c92 0x4960418543121e))) (q (q (w 0x84c32b8b631155 0x31ec20b8c79125a 0x15d44c18e49024e 0x23fc09289170b52) (w 0x496487852901aa 0x376425fc8510b5d 0x26442846a5988a 0x13c412085af0b52)) (q (w 0x13844a789610a5e 0x28a436140999306 0x37c07b8031082a 0x1a9404c8065026e) (w 0x494237879f0fca 0x18cc4a7890f0a52 0x35447f8e491192 0x4dc03284be8133)))) (q (q (q (w 0x253c72488c91d0a 0x246c40e424191fe 0x34cc20b85bf0736 0x392446480d11156) (w 0x34463d892c81a3 0x15f40808917060e 0x90407c80990b52 0x23fc4878529024a)) (q (w 0x1b9425d409981aa 0x1a5c4c840d18c82 0x2e4c4c840998132 0x193c75e41258d2e) (w 0x90409289968483 0x26443198d6a824b 0x16bc248848f0d2e 0x243c2948e491192))) (q (q (w 0x49404c80d511fe 0x80c08140998106 0x40e11281d681ab 0x26448781a90271) (w 0x33432284d48133 0x1aec35b82a70936 0x85412c8765058e 0x854001868d19c6)) (q (w 0xcd412881270bfe 0x9a40b583ae824b 0x1bcc36587131396 0x4e60d4862d0a52) (w 0x1a5461782d10595 0x194433588090ff2 0x1cac2d7872f0922 0x174c09381a90272))))) (q (q (q (q (w 0x4e62948099024a 0xa0b5c72b13b5 0x5ac12c87070272 0x1644d4878e8273) (w 0x17ec66e825f003a 0xc316822f01ca 0x24e435c41d78de6 0xaec1248427044b)) (q (w 0x305c02787891962 0x4e40f381d7049a 0x9440b581a918fe 0x26412c8529066a) (w 0x75e027869c8273 0xb82120c8c51135 0x113c0f3841117aa 0x191412080650376))) (q (q (w 0x1a3435d86b70972 0x75c001862d045e 0xdec09c8765058e 0x2640938259024a) (w 0x496294833504a2 0x944093837b050d 0x360c3e24139866a 0x11c02c82d71352)) (q (w 0x337412f801d04ba 0x18b411786f301ca 0xc6c0c1887c83af 0x32b4095810109fe) (w 0x3adc072805904b6 0x1b3c30483030da2 0x404742412b845e 0xabc276821d0866)))) (q (q (q (w 0x18240958cbd04c2 0x3adc07286cf0606 0x15cc060412b845e 0xfe43ad86b5033a) (w 0xd141cd817f056e 0x8bc1e9812b1396 0x312c42d40c18d1a 0xc64060412b809a)) (q (w 0xb1c04c87650272 0x1bcc095862d0006 0x2ec26a40c18a52 0xabc10e86bd0932) (w 0x1946ce8611197a 0x1a3411782510882 0x4e406081d68273 0xf4c29480030256))) (q (q (w 0x30616380990eca 0x304126861d05c1 0x30609280990eca 0x1cd438887950641) (w 0x1e4a092c733150a 0x4dc16884f319c2 0x11040328bc90a82 0x17bc2d783350982)) (q (w 0xf4c0d480dd1f62 0x2c6c1cb865703ce 0x21ac28c83090c4e 0x1f443fa8891082e) (w 0x2e4c399856f0a0a 0x157c24688970c66 0x13c209cc47f1dae 0x2f4c1e641d78cbe))))))))) (q (q (q (q (q (q (q (q (w 0x16a42b985771156 0x49c4ed85ef0352 0x3ebc2a942418a52 0x2aa437980c1068e) (w 0x4e412083d306c6 0xca432f81d71f62 0x1ccc3298b1b03ce 0x209c44886330a52)) (q (w 0x49c2e98569093a 0x4e623f8ed70abe 0xd1c2bb8e870f21 0x33445f881028483) (w 0x2a44120846f109e 0x7c409e8827112e 0x1d942ab8b948207 0x40c45587250e0a))) (q (q (w 0x2e4c7d8821f0052 0xc3c1d8828103b6 0x111c3198529066a 0x125c24682c706f6) (w 0xc6409382510ba6 0x7c473488951b9a 0x11fc76b855f0272 0x373c08181528607)) (q (w 0x74a081c895066a 0x30435180750efa 0xa40818aa90cfe 0xa9c0ed8303043e) (w 0xa045c987331f62 0xb1c22386330a52 0x7c46e68e69112a 0x225c09c8319027a)))) (q (q (q (w 0x128c252848d104e 0x11fc76b85d30abe 0xc3c34f402984a2 0xf414f410385b6) (w 0x152c1c441398546 0x2ccc13a83b303a7 0x4fc6f086b883b7 0x14dc14780530c76)) (q (w 0x22845b68517028e 0x126c7328aa9097a 0xbd40a985790daa 0x3b45ef838b0b1a) (w 0x59c18b80eb08ce 0x9d41d9838903b6 0xf4c0e58b33036e 0x1294233413f858e))) (q (q (w 0x227c5c08604836f 0x2884727808b111a 0xb6c55481b70736 0x6de07583d3027e) (w 0x5240168acd1141 0x1d940e3857902a6 0xfcc2658bf50eda 0xe0444f80b907f2)) (q (w 0x6dc151828d04ea 0xb1c07580ed02c2 0xf4c09f82db1552 0x208436a855881db) (w 0x14c456684250a22 0x54c01688a109c2 0xed40c783f90eca 0x2aa416389f502ce))))) (q (q (q (q (w 0x59e1e9813f05b6 0x3b418f82f5113d 0x130c44640ed82ce 0x14c40a18acd045e) (w 0x3b62a580ec82cf 0x13c4083803f054d 0x2bd201fceb31d7e 0x14c401f8821062e)) (q (w 0x54c01688a109c2 0xfe41c487650512 0x4fc16d8aa9058e 0x59a076c0ed07a6) (w 0x2cb4450857309c2 0x88c07c870f005a 0xedc5bc834302a6 0x2aa433f813d0736))) (q (q (w 0x59e1e9813f05b6 0x19940c7cbc702a5 0xfe407681b78eca 0x3b6163813f02ce) (w 0x4fe16381b707f1 0x59e31981a11789 0x1abc29f41b7911a 0x22341b481c787ea)) (q (w 0x107c4a280b902ce 0x19941638abf17de 0x1ca42ac8259114a 0x59e18f82f5113e) (w 0x11520e3c2c7038d 0x1ff409981ed0246 0x18640d08a9b0b72 0x76e294813d0c46)))) (q (q (q (w 0x2c540e8851700fd 0x1bc111824f0c2a 0x71c1f781db0d7a 0x153c0e780bb01ae) (w 0x225c163818713d2 0x2aa439485590cca 0x59c33f899507a6 0x6742718259114a)) (q (w 0x227c076886b027e 0x27920c3c31f05ea 0x1fc0a985170e1e 0x2c5408a868d0c2a) (w 0xfbc111824f0d7a 0x35c0e3806f023e 0x1564163813d0156 0xf4c0b38aa90e52))) (q (q (w 0x6742718529002e 0x227c076886b027e 0x61c517831f05ea 0x1994418818e80df) (w 0xc7c17a889f0e52 0x76c0374115945e 0x4540c681cf0176 0x2aa43328897030e)) (q (w 0x59c33f899507a6 0x4fc0ce8259114a 0x3b422180ed10d6 0x9d40e9406f827e) (w 0xbd444f806f128e 0x6da037c13f063e 0x45612c88a50cca 0x1bc4a284850719)))))) (q (q (q (q (q (w 0x227c3948559022a 0xcba037c31f05ea 0x14a454884af152e 0x4562378bf1027a) (w 0x206409082310d25 0x1f0c05387750f22 0x15dc0a782b7065e 0x14a45488115068e)) (q (w 0x48c3a14115827a 0x334422484370d22 0xcbc0d385a500d6 0x4cc09a878d0fc6) (w 0x1374073856f095e 0x17642ed86d309b6 0x3c46e683250bae 0x4f454881150602))) (q (q (w 0x199c3968827112e 0x2082035c5290cd2 0x13ec54c411f8512 0x4d63b581ac8243) (w 0xe6c1d88b811125 0x49c0768184827f 0x20820b3c897104e 0xbfc1904187853a)) (q (w 0xba4492418f83d2 0x160c3148ed8836f 0x22820e3c20706e6 0x187430d88ab005a) (w 0x74e076897083a3 0x28920edc595151d 0x184c03e823d0fb6 0x1d640ed8b46847b)))) (q (q (q (w 0xedc3928767128e 0x93e2708be683b7 0x1a12140c1d11125 0x6a46bd85290786) (w 0x118c16a85731926 0x19a45a188ab0e4a 0x32fc58d81e71592 0x18cc44b882719a6)) (q (w 0x18041cd85ff114a 0xa444f42ff9126 0x1c34181c7290053 0xd841d48de5143e) (w 0x9745e482231136 0xf54198860503ce 0xc1c1b3886b05fe 0x18cc45488930c02))) (q (q (w 0x9761cd85ff114a 0x77429887db020d 0xb540a68821143e 0x189c58d8725049a) (w 0xe841be88ab0612 0xe6c12e833503a2 0x9442ff88951d1e 0x5240a380da83bb)) (q (w 0x1784265841103ae 0xa642db889f0172 0xe2c374894504ea 0x2c6c0f38309143e) (w 0x189c410810d05ba 0xb47918d0e81b7 0x1c9439488ab113e 0x2514223889e828f))))) (q (q (q (q (w 0x5140a4cfd30702 0x16dc2f0841103ae 0xb740a386e901b6 0x53441081e7021a) (w 0xc2430286271636 0x3a3c19a81d106fa 0x17fc452863304a2 0xd2416e814881b7)) (q (w 0x5263138821078a 0x24242e281c10d71 0x6ec26583871136 0xb7411180b9088e) (w 0x3ac0b0836110ca 0x128c58d81e70c02 0x15420e0c307029a 0x2f1c2c08cdd0cce))) (q (q (w 0x22ac19c89550e86 0x1c3439288a10c1e 0x7045398a1f0236 0x18cc44b8827091a) (w 0x79c63885ff114a 0x251450f41c19636 0x5240e0889f0e52 0x21ac30286271042)) (q (w 0x77406d889306ce 0x36e4548e8f112a 0x36e06d82831119 0x36a0a4c6051dad) (w 0x1c1a06dc417117a 0x7464a481c184b2 0x79412288931426 0x173445e828912e2)))) (q (q (q (w 0x36c448860b062a 0x22a44b88b4483bb 0x22440ee81e7117a 0x9440e841dd81b6) (w 0x7460f380db1122 0x22ac386861d096d 0x227c2fc8a930e62 0x167433288a912e2)) (q (w 0x16242de8b4b1566 0x36c44880e90c2e 0x8dc17841dd83ba 0xa020f2c7bb1b66) (w 0x1a0c45442458c02 0x9dc1b6886b117a 0x90c0f3861905d2 0x28dc44b8827111a))) (q (q (w 0x36c44881c1114a 0x9760e881e7112a 0xe740f681e506c9 0x209c0ee801f114a) (w 0x22340f3813d112e 0x224444a89bb03a2 0x83c45441d181b6 0x36c44881d103bb)) (q (w 0x224451b825d1126 0x22f445441d181b6 0x22540e88af283cb 0x36e0f280db1122) (w 0xa9a0e8c6470b75 0x2e42338aa70116 0xe3413a816502c2 0x3d20b2c3170716))))))) (q (q (q (q (q (q (w 0x8c41e741e5801a 0x103c06e877109be 0x10ac01886e30b92 0x5ec50989bb0bda) (w 0x96451b86470b6a 0x174c06d8897104e 0x74444880d904a2 0x277c6d482be84bb)) (q (w 0x3e408d810f1142 0x1bbc10784df1152 0x10ac37185c9081e 0x191c2da817b0bda) (w 0x36c2e58259146e 0x224c0e8889101b2 0x8bc27441d184ba 0x32fc22a425d9376))) (q (q (w 0xe740f481ef09d2 0x284c117801f1cbe 0xa0631686ef1376 0xd2c0b180eb1585) (w 0x1c1420f8559071a 0x23620b1c30f0e4a 0x358c5ec419f833e 0xa6623686f70f4e)) (q (w 0xa640ba817902f9 0x22846d4852112f6 0x3bac44d80531b96 0x9645a1819f10d6) (w 0xf7c1ee82d105a6 0xa04449862d0dde 0x225406d81d1111a 0x5f20bcc827112e)))) (q (q (q (w 0x2284290818302fe 0x2d0c228417d9136 0x3bac0298dcb02fa 0x5f612c8893104e) (w 0x27d412586a117b9 0xe4c27087eb0622 0x1c1461a884504e2 0x3c7c30688ab0e4a)) (q (w 0x225c413886b06fe 0xc6444a888d01b6 0x22820bfc39b061e 0xadc1598dcb00d2) (w 0x3bac0be889b00a6 0x224c31686ef02fe 0x225c44a80db0502 0x22340ee8179104e))) (q (q (w 0x312034c25903a2 0x372c4508da90a42 0x21ac775889b00a6 0x1a41698cbf07c6) (w 0xa04449862d04b2 0x225406d81d1111a 0x1a651b8827112e 0x1a6034827f1121)) (q (w 0xc8c6698b4306a1 0xe544dd8897064e 0x36c03488a5112a 0x5e60ee8890818b) (w 0x5f644a83951af5 0x247c0db833507a1 0x1d8c0f6839b0232 0x384386888d034a))))) (q (q (q (q (w 0x1efc3e588111156 0x12bc5a18733024a 0x225c3328669095a 0x36c2dc86250dde) (w 0x229444a839519a6 0x22440bc817d00d2 0x22440bc83950e6a 0x31c37540e1912a)) (q (w 0x2d43a7809b0b5e 0x7b40d281230232 0x2d0c542832103e2 0x12b425787cb1022) (w 0xd946bd8e6b0f76 0xe540628cd301c2 0x225c413889102f2 0x16e431286ef112a))) (q (q (w 0x2d603488a501b6 0x1a44528ecb1535 0x2d2062c0b501b6 0x349c44d40e19636) (w 0x28a408cc1810822 0x1ac40f3888d1126 0x229406d80e1038e 0x17ba092c0b500d2)) (q (w 0x16a42bb88ab17a6 0x49443585290352 0x1a406d85430cb6 0x5e605a88950612) (w 0x12bc7d88ba50901 0x1c3c70186670cd2 0x79c44688ab1536 0xcc414185ef17a6)))) (q (q (q (w 0x209c0938529029a 0x1a44528625112e 0x2d444a830901b6 0x534092417982f2) (w 0x2d4184817910d6 0x7e40f3811882f3 0x2234449826d1636 0x229406d81c70d62)) (q (w 0x46605a88a900d2 0x16a47d8864f188d 0x28a417384931dae 0x79c44688ab1536) (w 0x2c6c14185ef17a6 0x225c413830904da 0x36c03488a50c4a 0x6a429480b51152))) (q (q (w 0x22540bc811910d6 0x5e61738c468233 0xdf20bec1190ac1 0x2d432983350506) (w 0xc1c0a68bd282ff 0x36c093817f1126 0x60e4558069016a 0x2d4070865f0249)) (q (w 0x224c183814c81c3 0x49605a80e102fe 0x30041a4811f1589 0x2284385852d0a22) (w 0x31c43a285731742 0x4643778897104e 0x31433486670ca6 0x380c1838069114a)))))) (q (q (q (q (q (w 0x21ac0c180db0e1e 0x223444a817d1152 0x3840bf88931d8e 0x31605a8627024a) (w 0xe6c21d85550051 0x1c3c763888d018a 0x21ac0bf81831126 0x2d403488a501c2)) (q (w 0x1a60be88a90232 0x11f444f40b598f6 0x914074804f02da 0xcec32083e0818b) (w 0x138c272857101aa 0x1cac7288d2701b7 0x281c06d40e18842 0x116c21440db89e2))) (q (q (w 0x2a3a021c2170086 0x4fc153838d02c2 0x12ec448411980d2 0x1b94324888d0232) (w 0x10842f8859d0dba 0x2a8208cc33b083a 0x379414b892103be 0x179c1c6838b08c2)) (q (w 0x36405886d70dba 0x1fc72f411f842a 0x4fc08f8af0824b 0x8544468891062e) (w 0x10c410811901b2 0xcec24b84a5083a 0x36c29780e100d2 0x38b2021c72b0842)))) (q (q (q (w 0x22ac4468b9f0dca 0x2afc449802d024a 0x32c4450842100d2 0x135c06888208233) (w 0x152412c81191122 0x38402185710a96 0x1cac21080db0a5e 0x22ac18a8b9e8087)) (q (w 0x32a42a58665178e 0x1a4021820301aa 0xeac44f40438842 0x35441086410676) (w 0x35637184e309ca 0x1e4c5308ea11155 0x224c13180f902ea 0x288c5678dd9188a))) (q (q (w 0x149403483d3104e 0x6ec1118bc90556 0x3a6c2a084f081b7 0x29cc1b089450e16) (w 0x13c2070c3170bf2 0x3ac2a0838d1d72 0x17e421d80e10236 0x6c420c40e1862e)) (q (w 0x1df40ce87e11c46 0x89c65e83f30a2a 0x3cc070889306f6 0x194167822301b6) (w 0x209c4358bc90376 0x18dc29285d3112e 0x854448806901ba 0x223410182171042))))) (q (q (q (q (w 0x10c44d81e701b2 0x5b40a386e881b7 0x284a08cc24501d2 0x107a08fc72b03a6) (w 0x43c52b84650daa 0x36c08f889306d6 0x208410a889100d2 0x79c06c8203042e)) (q (w 0x21ac4df877c81b7 0x2cb408c8b790afe 0x4fc45588930176 0xe6c1db83b11442) (w 0x17e406e831701b6 0x80c44688211122 0x225c06c8217042a 0x17ec38340db80d2))) (q (q (w 0x1df407484f8821f 0x1c3c2694125845e 0x2c5415683ad08aa 0x1f54092826116f2) (w 0x32f40878e6703d2 0xf4c44b8827137e 0x18dc29285d300d2 0x48474b410f80ca)) (q (w 0x22aa090ce85153a 0x7040b181af0e86 0xec412882af055a 0x484236412580d2) (w 0x48404b82d68243 0x399c0f487c7024a 0x209c130825f03de 0x149403483d3112e)))) (q (q (q (w 0x25e44980650c6e 0xec404b822301c1 0x8406e810f1126 0x36c021889b002e) (w 0x212010c86b00d2 0x18fc36b86dd173a 0xc3c1d880190c82 0x20841448bce8033)) (q (w 0x1a415282510032 0x644104085861e 0x984167829f0512 0x18dc12880850446) (w 0x21ac0328069054a 0x3c407d8ace8033 0x8400c8893021e 0x36c021889b10d6))) (q (q (w 0xb24175829e8033 0x32a414483151d72 0x281c4608f228043 0x209c320842b01d2) (w 0x347a042c525112e 0x7bc0f488c1045e 0x37418b811f0232 0xbf404288210bf2)) (q (w 0x49c2928897104e 0x2ccc1f88688810b 0x224c1b582db051e 0x1a400c8021010a) (w 0x6606d80431136 0x96400c8b1b1121 0x1d94295401981b6 0x24412b85ed019a)))))))) (q (q (q (q (q (w 0xb9415385b50c8e 0x36c14f82750087 0x1a400c888d05ca 0x31ec449401984b2) (w 0x1a409e86f31122 0x1c943f381da810b 0x21400c80690ece 0x1ca40624091848a)) (q (w 0x190204bc6e10dbe 0x1ba418b882116f6 0x1c3c07482450a12 0x304a048c0911156) (w 0x138c27280d50322 0x24604b80910dce 0x25e3b682e302b1 0xe6c1db8b2d1155))) (q (q (w 0xf459040c580d2 0x251c13a83ed053e 0x224409f89050a16 0x223412c82c70eda) (w 0x61a01ec069012e 0xb1c01e862709ae 0x21400c825900d2 0xb14021403d8122)) (q (w 0xb1c12c803d01b2 0x1a404280190eda 0x1c7c7d980688033 0x202c00c88a90cea) (w 0x1a200cc0191152 0x1c94418403d858e 0x1c1403483bd0087 0x1d944a383f8810b)))) (q (q (q (w 0xf6034803d077a 0xf46fc82f50585 0x163c44f84c90e0a 0xf6034820d010a) (w 0x251c1bd82751f9d 0xedc0ac83f90396 0x94401e80690eca 0x28a042c069058e)) (q (w 0x2944508da90a72 0x251c346824d0416 0x6445287b10eb6 0x25ca048c0690eca) (w 0x28e3b28539099a 0x140c0518da9071d 0x1644450807f0a46 0x21ac04885730b1e))) (q (q (w 0xf444986f307d2 0x1a4042888d05e6 0x8e201ec069076e 0xedc034408586de) (w 0x1c0c17080688123 0x10e02180688147 0xa140458273054d 0x296c44f828705ea)) (q (w 0x28c02187510b2e 0x1c0c3b28091174e 0x3ba2021c06905e6 0x33c285408b8e06) (w 0x1afc308852f08be 0x317c51486650822 0xbdc021888d1292 0x22c44f8a5b0996))))) (q (q (q (w 0x1a34105842f174e 0x1d9460a87030eae 0x22e00c88a500d2 0x181c448812f1125) (w 0x1a3404586ef13c6 0x1d9460a87570b72 0x2234319870300d2 0x1c9400c88a50086)) (q (w 0xe32021c069076e 0xb843ad86db040a 0x1a43b28725076e 0xae2045c03d0086) (w 0x327c4498ddf076e 0x181c11180690eca 0x10c45086f10b72 0x22c12686250d1a))) (q (q (w 0x1dda048c019114a 0x69c3ea813301e2 0x2e40b986b5075a 0x1fc57f899500f6) (w 0x223417984c310d6 0xbf46ef82330462 0x1ce41e98897104e 0xf428e80690eca)) (q (w 0x88c1058da90d42 0x228437885b90c0e 0x934312868d0086 0x224400c88a50116) (w 0x3d8122 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,495452590369595433),(9,60480052191273),(10,106115154387097),(12,1876124),(13,128657491853445),(14,468396903785332753),(15,19949674379627129561587718),(16,1062975419094171811),(17,128657491853459),(18,128657491853475),(19,115462748315847),(20,70730203930500562942238745),(21,257522661737780766182893494296),(22,85770430505015),(26,37937178124293),(27,1135013221117403260),(28,57728051781671),(29,815191667480248345),(30,17114038327),(31,8707836095770953719941),(32,108314043392146),(33,17114521756),(34,17114341533),(39,15638241382),(40,810740851927334964),(41,13423403111),(42,819747502366670951),(45,11602029736067659326807038243826720089420366741510),(48,217899512134945342627692838918),(51,10779734354278352613563353190779681377038584971268),(52,1573020),(53,212357300988669788654607020751440861929476),(55,71635976111148929984733237),(58,4686004472810475806751),(60,972892975145984036),(64,900803498022609028),(65,17046683772),(66,106115020169372),(67,9731940485),(68,10537279629),(69,17114710172),(70,10537246853),(71,13758603405),(73,7896026217644439642164),(75,12953518176),(76,17046683673),(77,309516143387879346411172962325),(80,1071974371340607590),(83,1823983139865886726),(84,1144045712696524903),(87,9076626847213192265872),(88,14362927207),(90,12282405020),(91,76774833087143597474619518),(92,11678236816),(94,1416257944351127874002426289137878434924511236),(95,65289373785574159936569476),(96,58335319938915715913162777),(98,860273299124306014),(101,572010482681241625),(104,129757741490309),(105,38551851406509712621966464366888673377),(108,15369314469),(113,52230493741087),(114,531481937547124774),(116,15369789542),(118,7121145858114785353781),(127,83571407069208),(129,106115154255974),(130,4353823450300854714399),(131,1026939476390772901),(132,688330328327437770552456183826),(133,10256777044239291965461),(134,10671562899),(138,11602029736067659326759993499687226645786191249412),(142,968374536876777616),(145,4353900032388126728239),(148,68912830465654172898746409),(149,1026877343580626951),(150,69219342074146861426843698),(152,14462684238689358585862),(154,2072769),(156,129754184630405),(157,8560118009301034016901),(158,974901),(160,127558718521540),(161,534855081420111055030581649461),(164,1015910),(165,55616491349502043032576053),(166,14161453234),(167,572022031244861531),(168,891813341801660456),(169,1143983582973763637),(171,61026586763311),(178,9224434990831782625427),(179,32070789833056700401398743584840425510),(181,105561505398825),(187,38388006756056216910602246),(188,1416241617112322320978191464731873665345519622),(189,135805525598377),(192,3800484182882397790244),(194,19607857388479644271332590757890686982),(196,7121298997548439355544),(197,101167351996575),(199,32988905938979),(200,137453584662691),(202,9445804952206466949184),(204,7084238822330750910504),(208,37782916828106973650526229),(214,2097405),(216,436897547534540832),(217,12148088985),(220,905324691513966745),(221,328785315336847385),(224,15369273446),(226,106113677893728),(228,60755828175034758819020933),(229,106113677860960),(230,106113677795424),(231,5940563246247708852321),(233,9297861658812512444469),(234,96768433094796),(235,118760410620069),(236,1108009767845380251),(241,15369576550),(242,1243012740218527748),(245,2089338279058619450611052665053190),(251,722987208302009462235521679394),(252,99512715354180),(253,9445705857618749947999),(254,16980410468),(255,463926291520200745),(256,12148056227),(257,15369281699),(259,12148088997),(260,11342749829),(261,60480052568134),(263,2072629),(264,1338787602968178620470389259837444),(265,12148056197),(266,15369412773),(268,100062068416566),(269,743134073442320409),(270,2361403943107344596998),(272,1841985443143499780),(274,589330793883406368461481697377),(282,10846928735012546469922),(283,10847144907794660253730),(285,443777057987330707907093976387748037460002),(286,609131789255671553365013200998),(288,21103969179240354066210739760404758534),(289,100616656707686),(290,16577167462),(291,100617059360870),(292,819750800968704165),(294,17114718310),(295,118210990096486),(297,128657491468421),(300,1941733),(302,160630559239879774058284962843299999318022),(306,900759512255275061),(308,4353931536691911606319),(309,534841180249096177518981341234),(311,6789226074075533967496),(314,1433771),(317,1416263397510015100891965064611677453733314566),(318,14647120164125271072791),(319,1876149),(321,1482921),(324,1400995),(325,1126030764565946531),(326,1925291),(329,8043591157540055138444),(330,292182262275129493440568803350),(333,139650124685438),(334,129754520223907),(335,129754184630436),(336,129204428767372),(337,129754184630412),(339,129754184581260),(346,4503229787091758822713750058360873),(349,819752450236145829),(350,69825498636320),(352,15906586748),(355,1581233),(356,1126006021661474960),(357,76168968148188647481917488),(364,100616656592982),(366,1450142),(367,1049437680566042676),(370,12953460905),(371,4685941425712683933737),(372,1450153),(373,12953460881),(374,1139536614974324917),(375,16845611132),(376,531454995149791251),(378,1941709),(380,9076626847212990832787),(385,75868728959673095640391705),(389,139648513851456),(399,1941739),(405,37782843009586240235675673),(407,7951019038278024659525578971660294),(411,128656551903256),(415,34088551759894),(419,572022030372397118),(422,2089213),(423,436899197539835929),(425,98962019614745),(426,20856405628815200040976390),(427,855785096552431766),(428,7969939264490999447653),(430,17281708413190526589696146536373886992),(431,31435797876575409948360710),(434,1783494178693988412),(449,1335453),(452,12752076954),(460,37480611523162883175743549),(469,15906726117),(471,2555893124389703650842717131579408),(476,129204428808259),(477,1148555358362189920),(481,20937125966416439449999501024957767686),(493,35666890743346461774700575),(496,112710814679172),(501,5172633493307652616791786362437735),(509,137451235680400),(511,89070240825411),(516,108312768168068),(517,109412279795844),(518,116009349562500),(523,1482915),(527,16778715311),(534,905329638778912864),(537,179226167279687),(538,12953493673),(539,179227241136199),(540,118210990497894),(541,15772139703),(542,4706078641932123497665996790415415),(543,9076870068534930358374),(546,32039855021076143636234258),(550,105563317854232),(552,38083487850833777065590790),(553,19949231608209971139887108),(554,163424709612943488351884935172),(556,100616656674969),(558,118210989703264),(561,9408965512753543888998),(563,119860459192467),(564,170159296342070068353355981294128169271300),(566,1783450743219552262),(567,1783483732595408962),(568,981896881839104064),(572,8412611571668608532521),(573,128657491853511),(574,1053969871523299533),(576,1765436344710070278),(577,6567806593447725654118),(579,129203489095812),(581,100067035111527),(591,31435797948640151952490501),(592,15906676860),(595,869295345208893593),(596,127558718357685),(597,1841997538375368710),(598,1837526928123854914),(599,1769972933713297474),(600,74658179952714309864571032),(601,9298285017520598450300),(602,19949194638158980586717188),(606,69825498636343),(614,14027399264),(615,1806001730732261442),(618,941364485729419361),(619,15369412755),(620,77378373754332715907547288),(627,609132695986992818824632541237),(629,8389419068),(635,869299193029853337),(643,67405547480326508163293320),(644,1126035162142490787),(645,140750441922720),(647,869299193029853280),(653,31133418946813199529615398),(655,572010484828733465),(662,14564384864),(665,4353927053985891147849),(666,112711284588701),(668,14564270176),(669,14563876960),(672,977398780306587745),(674,15369609379),(675,1108005919353659590),(678,120407396073604),(680,262470491963644309505084358662),(683,5071117445933719143913678680760453),(684,16778772643),(686,6494019602855209246818),(689,1286240),(690,140200014749840),(691,129207985635491),(695,15053106181177403457602),(707,1134976933005123634),(709,8043591160838724321420),(713,15369314406),(717,1144036915530088545),(719,1144036915529629793),(720,125905088528524),(721,1157564759123951713),(728,125904685727877),(729,869299193029828761),(730,15369535657),(737,15772041370),(738,15638012006),(741,15369576617),(742,15235047526),(743,1053962173263577153),(744,7010587004609315913830),(746,1286291),(751,882798445429096581),(754,75565427746766340607746172),(756,1328587180855132166),(759,864791196161425560),(762,1153047412648313001),(763,1807961084651121016838),(764,14161297540),(765,3800358072196287201305),(766,1153052362329628774),(768,16577388646),(770,1925222),(773,11342733414),(774,14610393299268996825094),(780,15637749862),(781,16577650790),(782,17114783846),(783,34088551882774),(784,15772139698),(787,1482885),(791,463922444504809545),(794,2089338275129389171431023705268230),(796,16980418613),(797,16040452198),(798,7969961829224621981798),(800,129757741858949),(801,1153051260939215017),(806,4021858630813608386630),(809,12349513884),(810,1026939475719528613),(811,729666712316706881),(812,8670951598329578111116),(816,118760746164357),(825,970583377773463007312172228614),(827,729667262072520776),(828,99516071166016),(829,109962437927015),(831,106115086327859),(832,8560226109437932511365),(833,309515537633553322805788090374),(835,61662227387350696420638785),(837,1053962173263577112),(854,160631556181250641397687499302824799502342),(856,12282405017),(870,1648378493828644910),(885,19647369106215931717222406),(931,69826371108926),(932,3837319124235667931153),(933,129207046316134),(934,453137137139603599034868752457),(935,17614238560733868625210678562731196422),(941,1153061708313116862),(950,17248559200),(953,10967348041037323117371441203246055428),(955,14647012050793696116740),(958,163424709428498568361369796612),(963,137451906982058),(969,25993897577256564964868112),(972,1807988106798641053702),(973,19948530510336330769154052),(974,3219733),(975,3252501),(981,3350807),(982,729663412841750553),(986,3219749),(989,3252519),(991,3350823),(993,53332622901265),(998,3219773),(1000,3350845),(1004,89070240825351),(1005,9076766468696171503718),(1007,32039854976034099578814468),(1010,3252551),(1014,33551602663466231138893870),(1017,2576128490155725788161253572739078),(1019,172881056634392521548083735157587268730886),(1021,3219821),(1025,2109620689871344523598971118075908),(1026,106115154485288),(1031,900808995714924616),(1035,756693807639068712),(1038,1144003375592931454),(1039,1026909785281298532),(1042,729666712316706840),(1054,864759854777475125),(1056,963859390498111574),(1058,94019519832167),(1061,436889297707253777),(1062,16913350780),(1063,262470491963644302907209203716),(1064,32039854998554296940249104),(1067,3837359656632313913361),(1076,968384433085423718),(1084,1134996176338190460),(1100,810737003167514676),(1105,455617247499204227614418591817),(1107,609136625364764877852272533606),(1115,864780198695960640),(1129,819744202422255670),(1131,1967611628950800628667345623220230),(1132,20770526234121376706567396709663637510),(1142,55617339782617703767531593),(1147,579426064126848921316006887557),(1149,122060220735590),(1161,119687235102965552768163846),(1170,9445795925764081000544),(1172,75566940379783685070979175),(1182,7010587004609315938406),(1184,9445732883614561083488),(1186,120407396147332),(1187,106114550341728),(1190,55617303037778584379998344),(1194,69827377741886),(1198,9076870068531105128550),(1201,1004417622379003936),(1204,75566940577953064261402786),(1205,106115154387040),(1206,9372081002112122069045),(1215,6752301057431114416230),(1219,540385181999502115706661357786036221034500),(1220,7971279148033941493983188487290884),(1221,4575283480919508877378),(1226,454892702778204165),(1228,117657945514073),(1230,905324691513933977),(1232,3579060208551909056537),(1234,8412688190593211760821),(1237,9298023804337721360437),(1239,17114325136),(1243,3837377653436489867269),(1245,32989040254996),(1247,247727119315181573),(1248,436884902144081945),(1249,454896551270432809),(1252,90713736273973),(1253,463904850171019305),(1256,33551602663442038795665414),(1258,1049448671051579432),(1261,138551350525993),(1267,572010484896292896),(1268,100065961246871),(1269,12349513875),(1270,1108004270018969750),(1273,106115154387046),(1275,833265447134036008),(1276,7416419880578258722952),(1278,97866870866067),(1279,20771297054824950507587474640863526918),(1280,11879653440),(1282,396351403905458184),(1283,15235481796),(1289,32989040255012),(1295,137451705639066),(1296,12953575568),(1297,30240126828564),(1299,31435871632023757810442248),(1300,56631627382820),(1308,38385830035749170777071622),(1309,4686036009554215968823),(1310,69825498636368),(1311,562985691106394132),(1312,89070240825468),(1313,1062977069368344687),(1314,7121298997547969486944),(1323,1107991623554752662),(1330,572024229395619902),(1331,240188780625039929755849392134),(1333,833265441161150488),(1334,869299194036560032),(1337,10335994003),(1339,100615851286675),(1344,137451235696797),(1346,8389099571),(1351,12953460894),(1352,4686022498754461630495),(1353,69827377856572),(1358,436900846807425041),(1362,129208187396292),(1363,11879653534),(1364,12214337590),(1365,2072813),(1368,12215148598),(1375,137451906982042),(1378,7010564482212260143250),(1380,4612172464368527048740),(1381,64874877435911),(1390,90713266470932),(1394,9224480020230516654212),(1397,8052374130776946088850201212289028),(1400,125909249663177),(1406,463926292795432998),(1412,9261121310098747441318),(1414,1108007568553853081),(1418,30240126844950),(1420,9076653868811560337447),(1421,1482916),(1426,65289927187899670831825049),(1430,572025880072405054),(1432,68723503702036),(1433,106114550341785),(1437,4161200135),(1441,8523849788),(1442,68723503702052),(1445,129208187396260),(1446,129207985578148),(1452,140754468774089),(1453,95668317429913),(1455,9371810785588483047585),(1458,128657491828933),(1460,534845713462633770903849590834),(1461,74357129233564152391721113),(1463,8560262142083443769353),(1464,454896551404675113),(1465,62870636617056572025176197),(1467,4611978786491718869033),(1468,34088551882790),(1470,137453651869874),(1471,14698397874),(1472,463904850171043881),(1479,436897546729144337),(1481,8389484645),(1490,572010484896112671),(1495,477900472245684997228256231511),(1497,9297969753445880012840),(1500,1126006021661343888),(1501,828762947421708441),(1502,130307900031154),(1505,9076820519591300816919),(1507,8523849836),(1508,328789163828871193),(1509,118210453495961),(1510,16912449638),(1515,4353823444802960932889),(1523,968389382095683686),(1525,17114259626),(1526,1026939476390772917),(1528,14647012061241271173124),(1529,120409476751517),(1531,1108014716319056050),(1532,1071965574308085862),(1533,109961364119641),(1539,968375087236792473),(1544,7969822202790015131801),(1547,140203101831270),(1550,125909316288644),(1553,3579091737047500054589),(1559,1648386740300103743),(1560,463924643527991334),(1566,1053962173263904832),(1567,1053962173263806516),(1568,4686035998007867662401),(1570,3579064689608527872017),(1571,2576128492272046993798200480104454),(1573,463926291654434857),(1575,2576128492272047016320048250077190),(1580,87421711753356),(1583,486445391383273513),(1586,1053962173263708200),(1592,292768063391211537),(1596,864790645533081752),(1597,12953510069),(1599,48380659310599),(1600,869295895434543206),(1603,468400752277372933),(1604,1062975421309026341),(1606,12953493657),(1607,486445941138989091),(1609,436884902009765913),(1614,9224435015574619504751),(1616,99516876472360),(1617,15369691337),(1618,3800484190580187258921),(1619,3837377657284981891077),(1625,100063477383175),(1626,99517815881782),(1627,31433584114150981452881941),(1641,68726658211900),(1643,292185285143085369019565654038),(1644,33551602663466231138893873),(1646,499956736397221924),(1657,572024230268117079),(1658,572024229194113079),(1664,14499438109751106387972),(1669,531485236149411907),(1672,38387305919409498479984711),(1673,1135000025098584116),(1675,137451705442451),(1681,436884902009823263),(1683,115462211403929),(1685,1026920232185438308),(1689,436884902143983641),(1695,118761350307973),(1704,12148162597),(1706,240189082819596846065216782342),(1710,1108004270018969695),(1717,563009334029361220),(1720,982962172559717876276528357382),(1721,436884902009708561),(1723,1053962173263970376),(1724,4686004453566807679023),(1725,8389353532),(1726,16577659076),(1736,436897545655156753),(1742,3800358068347996520473),(1753,119989614136321549866778630),(1755,3837377668281373466660),(1756,454917992216961065),(1757,4353900032388126613551),(1758,119687235206549993062400006),(1759,972878685253345416),(1761,7416383844085396471847),(1765,118210789040281),(1766,454892702174224403),(1771,16845996156),(1772,3578997135614587117588),(1778,117658147291287),(1779,3578997148809330630676),(1784,7084364974254185283648),(1786,318540521038896236604414160520461632536580),(1793,572024229798092847),(1798,1026939476390772868),(1804,572025880072536158),(1805,9298190421031528144920),(1810,436897547266039825),(1811,999917328065290387),(1812,1107986675685253289),(1815,17047724158),(1816,1107991623554752678),(1820,3837377684774920298501),(1821,139650930237566),(1822,125908578615497),(1832,125909316739225),(1833,101167217811496),(1838,4685936917165052977193),(1839,463901001746030614),(1840,1135006622973837436),(1843,119988322805682997972582406),(1845,68726255362108),(1850,1126020316118007965),(1851,120409275383965),(1852,32988905807891),(1853,12953501750),(1857,38085258972452033805811718),(1858,3579064689608527888401),(1859,572024230804963375),(1863,1507509),(1867,31435650374687562276347921),(1869,128658230165701),(1870,7895778485578060464195),(1872,572025878663061566),(1873,1148548761561784510),(1876,125357748199465),(1878,1053962173935091798),(1881,125908578615429),(1883,531454995149824019),(1884,16846201029),(1887,115462211051653),(1891,12282405033),(1892,68726725025845),(1893,1482789),(1895,69827377504309),(1896,563009334029361188),(1899,1917052),(1901,129757741859017),(1905,3006759),(1907,531481937547378695),(1909,129757741654169),(1910,8412688190591131132041),(1913,7969822190145161535621),(1922,1053967671761666148),(1928,7969898764533436194961),(1931,140200484511891),(1932,468422745127460871),(1947,3837377668281373466665),(1948,35667149065323534627414051),(1949,4353827965996116385811),(1952,257522055983544829412792008710),(1956,92918933520408),(1960,12147900456),(1961,12148088995),(1965,529870376669163829950157144080),(1970,8633995065285605040261),(1972,9224480051020600803506),(1973,4989948188904125261088249311592598),(1987,8227927965295285297222),(2008,31435650374669967808471057),(2017,9076770979995400216723),(2024,8389492827),(2025,99516138307731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2469771 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38c41b5836907d5 0x1c9401e88930e0a 0x181c1118069076e 0x10c45086f10b72) (w 0x22c12686250d1a 0x1a201ec019114a 0x1c6c76b4043810a 0x19c476b407b9152)) (q (w 0x22a43b5807b0e6e 0x2dfc014407b80d2 0x1ec3878019114a 0x10ec187803d1156) (w 0xdac43580690762 0x1ac0d0407f80d2 0x164294813306be 0x2ccc12f886b00ca))) (q (q (w 0x88c12380f9033a 0x25c6408a5707e6 0xf4c413824500fe 0xb1c01e88ab00f6) (w 0x7c403483b10c66 0x6445280b51122 0xe240758ac4810b 0xec47188a57108a)) (q (w 0x2ccc0c4408b861e 0x1b543c3841f108a 0x1fc1d883f30116 0x94403482c7010a) (w 0xdc40b3889080ff 0xb403d86ed00d2 0x7aa042c03d1156 0x225c4138b1b0436)))) (q (q (q (w 0x22ac0168019114a 0x21ac1bd822f007a 0x224c128822f010a 0x2f9c01d889a810b) (w 0xb445084e113d2 0xf4455807f1126 0xc0c50f403b90d6 0x1ec387803b0117)) (q (w 0xf44558019114a 0xdec43580850c0a 0x229201dc07f04a2 0x1ec38780190116) (w 0xa2045c03d1156 0x229403d870f128a 0x189c01e88ab0032 0x80414484828053))) (q (q (w 0xec111808b0052 0x944435837b0612 0xa603f80850c0a 0xdc444880ed16e1) (w 0x6445280690052 0xa603f889300f6 0x21ac4df806b178d 0x194c4488b7103a6)) (q (w 0x1cac03483d3012e 0x224c00c88a500f6 0xee01e88ab00fe 0x1c3c042c3470add) (w 0x14b44a0408b8fa2 0x22c1cb8b428123 0xf4c44b837b0632 0x64452825100d2))))) (q (q (q (q (w 0xf445586ed00f6 0xad40a188908117 0x244045853106e2 0xf9c1f280c50ae6) (w 0xec014839b1442 0x1fc449802d1142 0x6445280690c66 0x22ac03d870f0dda)) (q (w 0x225c0424029807a 0x55c2558019114a 0x209c387839b0e86 0x1ec37680c501c6) (w 0xec4449803d1156 0xee0348a210176 0x1db429681cd1281 0x15cc01688a10076))) (q (q (w 0xec451080c51126 0x22ac03d86ed00d2 0x41c14f403b807a 0x251c0378275124a) (w 0x1db4296850f0e66 0xb1c03d870f0032 0x10c448803b00d2 0x22842708029111a)) (q (w 0xb601e88ab005a 0xf4c399806b0e5d 0xbf44ca870f00d2 0x10c4488019114a) (w 0x22ac03d8029111a 0x1cca00cc02d007a 0x1ec387806901da 0xa444680431122)))) (q (q (q (w 0x21aa016c03d1156 0x1ae200cc02d0032 0x2a4a016c2a704ce 0x35c016866500de) (w 0x8fc0e780a90192 0x10ec53681890316 0x25ac4f98369002a 0x224401d80191126)) (q (w 0x1ec014888d0086 0x1a4163803d1156 0xdd44fb88ae8033 0x264445402987a6) (w 0xee0e28018805b 0xf604c829b1115 0x2a3a021c21518f1 0xdac00c84a71776))) (q (q (w 0x245c71d892c80d3 0x23462c85b080d7 0x641c18a77103a 0x18cc1aa8db680df) (w 0x1bc4c8807b83e2 0x253c433856d12da 0xf447f83d30032 0xb40358917024e)) (q (w 0x1be2b1801880d7 0x22477984ef0bbd 0x29dc1fd881d037a 0x54c399870d08b2) (w 0x245c03588c906da 0xf447f8e2f132e 0x1ae00c80991116 0x345c40e855b016d)))))) (q (q (q (q (q (w 0x1c341c181e70736 0x219c3998a13003e 0x23fc00c8153129e 0x64185806b007a) (w 0x1dc0a5407f8106 0x8f2042c39b1442 0x9740e0408b8c36 0x4f44a788670c6e)) (q (w 0xc840f481e7024e 0x1ac5b8899105fa 0x23fc03f88c902a6 0x39440964091807a) (w 0xbf404889610a7a 0x54c0358b711322 0xf447f807f1192 0x32dc58a403d8106))) (q (q (w 0x1ae0f482271446 0x102a016c03d0059 0x2ec510403d80e6 0x22c27388f680e7) (w 0x192c3a5861b0872 0xcc203fc53700fa 0x2a3c52240838d02 0x2462188cd68117)) (q (w 0x6204bca210711 0x26658d8ca10baa 0x198a051c69b16b5 0x1b8437280a3063e) (w 0x22ca051cb5b0522 0x156c12940a593b6 0x8240ea40a38146 0x316405ac293154e)))) (q (q (q (w 0x5c42a583850612 0x239a051c08d0146 0xb205bc13d0df2 0x48c3a34045808a) (w 0x299c74386910d8e 0x27242f840c59966 0x1cfc5c040c98dca 0xe03a8003018a)) (q (w 0x1d645b83b70b65 0x39ac00f86eb0e9d 0x79c33285f1103e 0x1ccc19087350e22) (w 0x10241ca8e251af6 0xb403a87d907fe 0x14642988841097a 0x349c52084f1101e))) (q (q (w 0x1b9c17d86e504a2 0x226418788d30812 0xc2418b83150146 0x210425e804480eb) (w 0x102437384f10a62 0x28c18b830f11a6 0x9646444045862a 0xe545b88321103e)) (q (w 0x102417d86e51482 0xc2444c830f11a6 0x11445b8075102e 0x158c18b80a3062a) (w 0x189431688c2808b 0x18042e88f6a80eb 0x3162e08f388147 0x22a066c52900dd))))) (q (q (q (q (w 0x255c28e81cb1822 0xdac28c83b11796 0x35da045c0cd10f6 0x1143108e770ad6) (w 0x13d44ab40cf8032 0x272c30f8b2d0286 0x4f428c80cf0736 0xbf4066887b0e1e)) (q (w 0x16ca067c08b120e 0xdd400c81bf010a 0x22c48380cf1172 0x62042c0cd10f6) (w 0x214477408b837e 0x138c5528eac810b 0x62067c42115e2 0x1c3c67940d58ab6))) (q (q (w 0x36e13288ee81af 0xcc2020c04103ad 0x386184861b114e 0x173468b808315c9) (w 0x3c1426280e10dba 0x186c00c839b1cee 0x1d12041c3090e96 0x20c21e833f1786)) (q (w 0x12f44be861b0e1e 0x62041c6ed1222 0x1cac05240e197e6 0x2fe08880be81c7) (w 0x3ae15d82250491 0x46c27081d901dd 0x43e1d5864081db 0x4463a782d10aa1)))) (q (q (q (w 0x2c2208cc6e70299 0x14047ad411f8dc2 0x27404f8ee70776 0x11a4024804d012a) (w 0x7c409e86690bb2 0x1c4c016873503da 0x1c3436386c90e1e 0x39e419089950e66)) (q (w 0x97a026c39519a6 0x2a12023c0470096 0x173a026c04d072a 0xba41dc85350ab6) (w 0x79c0f88019116a 0x1341ca81270642 0xb2026c395150a 0x334026409d9686))) (q (q (w 0x4f438786d2809b 0x14a463f86828243 0x48e02683950352 0x16b409b84b916dd) (w 0x10e431e857301f2 0x14bc27085c511f6 0x16b43818d5c824b 0x9e425c85a308ae)) (q (w 0x22d432586b90d6e 0x79c34682230cca 0x342c07285dd1e6e 0x14bc09286251452) (w 0x14a42038401027a 0x30bc7718234825b 0x189468580e51e6e 0x11d42008011027a))))))) (q (q (q (q (q (q (w 0x118c37080a28023 0x15cc48187050022 0x13f44d0802d01f2 0x49c49d8e9d0a02) (w 0x1014201813d0632 0xeba008c39b0a52 0x1d246db831d0b0e 0x4b4497863100c2)) (q (w 0xf8c16782ad0022 0x1344e081a90a52 0x100c41f840108e6 0x4f439583d30246) (w 0x342c1264011872a 0x19f42e7404d8d1a 0x3a8c35c80618cde 0x12e445a8647009a))) (q (q (w 0x49c225844900ca 0x22d2026c4010806 0x13431b862b0b26 0x27041cd80111286) (w 0xe540d483e3059e 0x24bc04e813d0a52 0xe5400889431946 0x1c9405d83fa809b)) (q (w 0x2684016890308a2 0x13449d8e9d07b6 0x6441f84050806 0x27040d483e3055a) (w 0x1bc09e8529072a 0x27618780a2809b 0x28e24784910bc5 0x376409b80df0f25)))) (q (q (q (w 0x186409d40e580ca 0x114c190412385d2 0x1c94016412d864e 0x4ee126802c825f) (w 0x4c209fc7610059 0x4c656583410556 0x2a9c0438209054d 0x2c5441b41438156)) (q (w 0x11f20a3c0490096 0x35ec088414b88fe 0x11400c41119cd6 0x78c07581c0829b) (w 0x305c126804f04b2 0x94402780e90296 0x39dc12940eb866a 0x374022838315ca))) (q (q (w 0x1dcc73388850032 0x1c943028d731226 0x7c1cd839f073a 0x7a40f7894310b6) (w 0x3ac30e8a1303e2 0x1141ca8148808b 0xe845bb8148808b 0x3d92022c045005a)) (q (w 0x2d2075c5e50c42 0x21e4046855b0632 0xa3400c83830baa 0x2d7a05ac395109a) (w 0x2a041c48171135e 0x2d405980ab02b6 0x234177884d051a 0xe0c1ca85d510f2))))) (q (q (q (q (w 0x2ae107801907a6 0x263a059c56d0031 0xb405580b31686 0x245421d884c816b) (w 0xe6c1d080b30293 0xb405581a907be 0x2d400885630297 0xb0415340b58032)) (q (w 0x12cc509808d03ce 0x4400c87250292 0xf7c1cd82cf069a 0x156c0d480ab07c6) (w 0x4605a801900de 0xa9c32e82f51e09 0x155a0a9c08d03aa 0x2fac343895b09a2))) (q (q (w 0x244417d83c30aca 0x82450983211186 0x156c40f815303ce 0xb3c39283831e2e) (w 0x14a44e083e30736 0x6409380ab0352 0x2d4008885b0e72 0x1cc2008c0190ac6)) (q (w 0xcac30387110ca2 0xe7c502825b0422 0x324c4e082ad11b2 0x3cc00881e70382) (w 0x6a463f804d11ae 0x2ac037813d019a 0x3340d48c931b22 0x2ac27580ab00de)))) (q (q (q (w 0x3ce6b88dbc816b 0x13464989c1016a 0x1bc06681a918fe 0x3cc4e040b58156) (w 0x6a463f804d1926 0x136055806f019a 0x3a6c36e86e51ce9 0x79c2f98b4b0bda)) (q (w 0x96405a8623009a 0x27041cd80190022 0x42026c0ab00de 0x32407540b58c72) (w 0x1c940a484b30856 0x6a40a583df0736 0x4405584a100de 0x4600c80b5009a))) (q (q (w 0x1366698d230221 0x18609380610c81 0x198a031c063144d 0x4f40c240b5851a) (w 0x3ae30d87da8193 0x43a079c25902f5 0x2ac509410f8b8e 0x52604385de8223)) (q (w 0x6420a5c2e90be9 0x18b423c4153862a 0x586387874282b3 0x1f7a038c0710391) (w 0x80c01041638802 0x41637f81048043 0x2420b3c6fb0a65 0x1b8c06740918df6)))))) (q (q (q (q (q (w 0x5b61d38d78819f 0x3b20b9c6ed0e81 0x1bfc14a40ed8626 0x5ee29088a282eb) (w 0x1ab20becb3b1311 0x18dc1ae417f9dce 0x61617e81f68307 0xcba0c3c6fd0569)) (q (w 0x149c07241899522 0x62e382802c81cb 0xb20c8c7030059 0x1874016419f8e42) (w 0x6963b2802c8343 0xb20d7c3c70059 0x1a8401641b78d32 0x7061de802c837f))) (q (q (w 0xb20e2c3b70059 0xefc01641c78b32 0x72e1e0802c8393 0xb20e6c3cb0059) (w 0x1d6c01641cf8792 0x74e3ab802c83a3 0xb20eac7590059 0x1ce4054402d8ebe)) (q (w 0x75e39c859a8153 0x168a0ecc7390b3d 0x57400c41db8e72 0x5a60b4801882bb) (w 0x620adc15b0031 0x15ac00c415f82be 0x23e047801883bb 0x620dec1bd0031)))) (q (q (q (w 0x23400c41c38386 0x5be0b78018811b 0x62044c0890031 0x5c400c41b5836a) (w 0x5c60df81d28033 0x66e1e2815b0335 0x24a20efc1af1279 0x5742e141e3835e)) (q (w 0x7be14488b683d3 0x65e289819703b1 0xa240a9815f0721 0x74e0d781d283ef) (w 0x1d0a100c13b17f1 0x70c05c40b7816e 0x30f20c6c18d040b 0x72405c420d8b9e))) (q (q (w 0x4c48a41c98396 0x10342784211918e 0x74e0c581d2842b 0x260429884e11349) (w 0x85e3588915097a 0x260429884e117d9 0x85c1b38915097a 0x14ec32a8b1a842f)) (q (w 0x1e4a10bc441042e 0x15045e484f305a6 0x46458d8e0d03ce 0xe8c1d283a10c4e) (w 0x6a409b8de701be 0xa0c463806500de 0x110410b8889019a 0x3942bf85a88437))))) (q (q (q (q (w 0xc3427985ef066a 0x31e40838e610a82 0x31c469982d10232 0x33403781a90436) (w 0xf4c22082171112 0x492066c283118e 0x3544294852f00f2 0x49469f81eb196a)) (q (w 0x279c4c0852f09c2 0x14a44af894b10c6 0x2224463806f0352 0x1e60668283131e) (w 0x2c6c0fc80eb1cc1 0x26042708d270822 0x1bc3588915097a 0x263c066895f00f2))) (q (q (w 0xfc70640798166 0x3362478162807f 0xe6c1d0809d11cd 0x5b43cc409d87a6) (w 0x25fc48a82fd020a 0xf7c1ee82cf0186 0x1f405588630dda 0x18c44af807f1302)) (q (w 0x18941e980111112 0x1fe47e8633118e 0xe8448a830f1279 0x231c03f80e58736) (w 0x4444486330c4a 0x1b3c71c407f91fa 0x2bc03b897e81d7 0xf74167836d0486)))) (q (q (q (w 0xd7a03bc6010156 0x3d02057c12d1c72 0x1e62082c0110156 0x257a083c17b0b0a) (w 0x16e46dd8107133a 0xf740ce80c300ee 0xdb416c86ed07be 0x28e448a8105118e)) (q (w 0x2ac431894b00fe 0x1de47e80111112 0x21e46df80710171 0x79c4fc826f08b2) (w 0x257c1af853d00fa 0x59a038c36d10c6 0x2c4038817b0e7e 0x13cc03b80e50b72))) (q (q (w 0x41446382d906da 0x222403f8a39122a 0x263c47e80ab0022 0x1e405988631296) (w 0xc5c0ae8bb880e3 0x234510855910f2 0x12c471440778112 0xe2a03cc30f047e)) (q (w 0x2dcc153407f84ea 0x21e04384a3092e 0x2c618b83151131 0x128c18f80d50035) (w 0x23410482e9054e 0xa3464e812881cb 0x18400d8605063e 0x1b9406a81dd00de)))))))) (q (q (q (q (q (q (q (w 0x22bc18788e70dc2 0x441a980b101ca 0x3a5c4af40618612 0x1f8c4c0824f086e) (w 0x252c19e822f02fa 0x1df2083c10101f2 0x40412f8183093e 0x3f603280fb01fa)) (q (w 0xe6c1d0812f0ab1 0x10842544125922a 0x2ac68941298c8a 0x2341508ed682c7) (w 0x79c553812510f2 0x2c340888fc3038e 0x24540d988fd0a62 0x26040c888c705b2))) (q (q (w 0x3e1c016412580e2 0x62c1b6811f06ae 0x38e43cd89ba823f 0x6cc28088fd09b6) (w 0x245419e823102c6 0x88c105868d023e 0x49c0928afd0862 0x231c1cd894b10c6)) (q (w 0x14c29285d300e2 0x189437785b90882 0x4414188fc823f 0x47e463811f1112) (w 0x1bc437982d91229 0x110402986cc824b 0x1f0c05387f71032 0x14442b987411d0e)))) (q (q (q (w 0x29e54884e113da 0x4220b1ca9104f5 0x1f8c3f48d010f56 0x44e089819a8213) (w 0x5ee18f82f5187d 0x2ddc5bc85f707b9 0x7940c2417d8156 0x26ec08880310022)) (q (w 0xe7424087b50f3a 0x1120c1c0ab1a46 0x244c73380df1cbe 0x26ec088885b1286) (w 0x15cc2d540458156 0x16ba06fc0c70356 0x6160c8897d0a3a 0x207a0adc15b0719))) (q (q (w 0x2e4086855901ca 0x37c0c2802d037e 0x2ec0d583e3018e 0x44442839b0306) (w 0x11409788c30156 0xb642d894302ee 0xf741ef80c302f9 0x216c0558d23005a)) (q (w 0x207c1468138805b 0x1160af815d1e0a 0x1c4061c13f0359 0x73c03f40df931e) (w 0x7340ad407f825e 0x5744fe40e5825e 0x3a82086c5410236 0x1e7c1c6812f0c1a))))) (q (q (q (q (w 0x4cc742805901ee 0x3f4c07c8349026e 0x434297897d02ba 0x230c06f831910b6) (w 0x84c32b80dd065a 0x14a420b83070662 0x1ac4442806f0352 0x38340f48b6480b3)) (q (w 0x46402c80d509e2 0xc1c19882130cae 0x383202cc6b1082e 0x51406a84f116ca) (w 0x5c0ae8a7303d2 0xc344f585ef002f 0x1661e9811900b2 0x105c02c8627103d))) (q (q (w 0xcc4030888480b3 0x16602c82071a56 0x37e0c581af06b5 0x3de02c81c5124d) (w 0xfe2086c6f317ad 0x39454780b90386 0x4ea09cc30900fe 0xfe209fc68d0026)) (q (w 0x15dc0b1403b8076 0x1db401d41458e1e 0xee02c8927058e 0x3ec45e4816d0439) (w 0x1bcc184833103ce 0x56e4ad80cb0a52 0xdbc46180c110b6 0x249c1b189110076)))) (q (q (q (w 0x119a0b6ce8f00b2 0x198440f80d503ba 0xa7425e897d0a5e 0x5b41638bc70cca) (w 0xdbc461803b0182 0x249c74783631222 0x61c47d403b80b2 0x230c42d815b0a5e)) (q (w 0x15cc25e897d06de 0x1c3c01d839b0e8a 0x3a3c1b189110de6 0xec07b8059124e) (w 0x7ec0ba403b80de 0x148c080833f0a72 0x133422e842d12fa 0x230c01c8ea90eda))) (q (q (w 0xec03a83631222 0x1644938e8f06de 0x12f40ac808281ef 0x230c01c8ea90c46) (w 0x3dc1b7803b00ea 0x249c74783631222 0xdbc46180c100b2 0x3a3c1b1891101ee)) (q (w 0x2a3a01cc059124e 0x22c1fb83fd0396 0xe464688848077 0x249a01cc059124e) (w 0xe44c78059026a 0x16618a81f68073 0xa8c0228089012d 0x1c9c146831f02a6)))))) (q (q (q (q (q (w 0x77406a82c71e0a 0x6bc21d4045924e 0x1d4016891080eb 0x263c0ee80d51e0a) (w 0x23e4022806f03fa 0x7f44c78b430072 0xe447c80450156 0xe618781de805b)) (q (w 0x11609781cf02e1 0x4bc02c815d1131 0x25e09780588107 0x2ba060c12f03a5) (w 0x446dc88771046 0x2be31980ab03e2 0x17ba03fc07f0171 0x27dc19940f78612))) (q (q (w 0x56611182f08203 0x7a03fc0e500fd 0x71409c401f8156 0x56e0e2850a8273) (w 0x1320b6c1bd00fd 0xffc44c88d30156 0x5744a6806d0fb2 0x1fc05d80890032)) (q (w 0x5340b6809701ca 0x1340578870809b 0x884256404d86ee 0x35ec18080330802) (w 0x19a44e183271b6e 0x2ac0f88ac90cce 0x57c61f40338c66 0x4bc03a838d03ba)))) (q (q (q (w 0xb4019830f035e 0x294037802d009a 0x6846528840809b 0x234c57286770a62) (w 0x189c184812f0082 0xcb400b84171636 0x106184802d0232 0x1b602680f7009a)) (q (w 0x287a057c04d0d62 0x5c609781af02ba 0x105c19882130cae 0x1340368307015e) (w 0x2ac03d404d814a 0x252c431802d11fa 0x1b4358804080db 0x106052804d1112))) (q (q (w 0x6bc21d81dd18c9 0x5b4788807e809b 0xc5c75f881680db 0x25c29e806d0dce) (w 0x19a4712855080db 0x1c4c388839d073e 0x1ccc292801f0e6a 0x22d4415806d1172)) (q (w 0x1b645788b106ee 0x6bc1878b7d0099 0x21b45d9806d025e 0x1bc02088c7005a) (w 0x7a47a8404d814a 0x77406a8c650612 0x12d2020c041009a 0x4dc07d80fd03e6))))) (q (q (q (q (w 0x18cc00880651bb2 0x13629481a918fe 0x16bc5c980cd1ad5 0x13476881f31fa2) (w 0x23ac31981a9191e 0x4da026c5290022 0x1b6319806501fa 0x21442e2857503d5)) (q (w 0x1ae40f3806d11de 0x4fc16e84b9054e 0x199c33485af0b52 0x2ec044804d0cca) (w 0x18447380e500fe 0x23ac29481a918fe 0x141c47d404d8022 0x173c47784c70836))) (q (q (w 0x57c6f2805700ca 0x1d407c838d026e 0x1fc0f180df035e 0x1840088127025e) (w 0xdfc026806d8316 0x13629481a9024e 0x105c10981710f59 0x49c02685ef0662)) (q (w 0x2940378061005a 0x5c4730404d8082 0x4447e80610662 0x23f409380610bde) (w 0x134020892b0022 0x1ee04c88ae809b 0x10402688b30022 0x108c0a440418186)))) (q (q (q (w 0xd6437385f900fe 0x1fa026c0970a7a 0xa8c33180890dca 0x11c418f81b7015f) (w 0x4bc0ee80d5187a 0x37c419840cd9402 0x37e153808d1ea6 0x3f60ee80d50419)) (q (w 0x23ba09bc0cd0081 0x4c2026c1b3009a 0x20c00c413187b2 0x1fc0b680890292) (w 0x1cd420880ab029a 0x3d22041c1b31ad6 0x2baa041c0831d92 0xe742a8846d0806))) (q (q (w 0x35ec6918acb02fa 0x4fe292813d0156 0x23403f830f11a5 0x52604b82a70112) (w 0xba43cf80f501ba 0x240c033803881eb 0x4fc07a83650806 0x38e40f385db03da)) (q (w 0x1ccc54286c70642 0x94409e80ab1662 0x389433486670cca 0x22403f40398a4a) (w 0x6dc14680ae80cf 0x4bc0ee80d5187e 0x199401c80af85d2 0x52201cc1b30106))))))) (q (q (q (q (q (q (w 0x7d42ed80dd027e 0x27fc7128db303ce 0x14940558a8506ca 0x21dc33386690cca) (w 0x20c01c8f491046 0x13201cc2e904a2 0x1367648f491d92 0x8dc063809b0b5d)) (q (w 0xbc41ce86eb0262 0x1e6c00f874f0f76 0x2cc46bd8365095e 0x2b2c19081ed03ea) (w 0x20e09e80ab150a 0xa9c13c816f04d5 0x24bc29e807d0c96 0x199c17482510106))) (q (q (w 0x2a1419081e70cd2 0x6cc057813d0156 0x19a04dc04d0cca 0x26c0a482a7062e) (w 0xba4542832103ce 0x19940d980af0156 0x522033c039009a 0x35ec42780dd0106)) (q (w 0xd7c0f381f503da 0x19a433386650156 0x9447a4882310ee 0xba401c804d00ce) (w 0x80401e82788073 0x257406e82f10446 0x2d1201ec1a10276 0x1360558ec90bb2)))) (q (q (q (w 0x77406a8605187d 0x13631281b3009a 0x79c6d9815904ed 0x2ac09e89bb0222) (w 0x2ac411887706ca 0xc64174833506f2 0x199401386b880cf 0x80421f86e30e6a)) (q (w 0x2ac03388730486 0x4ec0d0862305d2 0x18c4026887b0c4a 0xe4026828310e2) (w 0x4dc020806f005a 0x7b401e879a804f 0xc8c08881e703ea 0x4944a588630c32))) (q (q (w 0xe617e80ab1112 0x257c178807d1b85 0x7d40f6811f0f36 0x4444dd801f03ce) (w 0x6cc47e80ab0072 0x4944a5886304a2 0x21e201cc2e91112 0x284121812305f2)) (q (w 0x13cc1b6818b0276 0x68c3cc403d85b2 0xf7c1ee82af0356 0x16e4431811f02ce) (w 0xd7c0f381b8809b 0xf4312804d12be 0xb6476388fd0156 0x222401c891506da))))) (q (q (q (q (w 0x1bc016802710c6 0x9e09b804104a2 0xe60ee80d50b9d 0xa3401c403d8c0a) (w 0xf42dc86250aba 0x49c174807f0112 0x9c020802d00c2 0xc5c0f44027826e)) (q (w 0x940118df48073 0x9e06180268047 0xf6439801111cd 0x752020c3d30201) (w 0x71402283f9031a 0x722022c1a5025e 0x1361fa83fd0386 0x9a033c1b50409))) (q (q (w 0x22c16383f9038a 0x1f601381a5004e 0x21b2041c1a50271 0x69401d804d05ca) (w 0x2860d2815a8137 0x70c03f40af8116 0x69402284d90db6 0xa343454045838a)) (q (w 0x30e1c6838b02be 0x21b417283690089 0x9c04d802700fa 0x18cc0c0802a8137) (w 0x21c1f0402b83e2 0x30c0ae82eb0386 0x25c1878abf00fe 0x1f41bd81c1025e)))) (q (q (q (w 0x1f604d8251004e 0x1360d282c70099 0x11203ec02700fa 0x6fc06082c7024e) (w 0x2840da81c30172 0x5a41c44045834a 0x1f40228026810f 0x1067298040808b)) (q (w 0x29ac020843510d9 0x20c013404187a6 0x69401d4027808a 0x1e40338a6c8077) (w 0x2f2022c3690762 0x1bb417e806b137e 0x8dc42585e880f3 0xe6203eceb701f6))) (q (q (w 0x37a041c0270e2a 0x65c286409b840e 0x1cfc1a140a18a8e 0x11bc688827d0416) (w 0x2e4c334814502c6 0x1bb42dc86d3178e 0xbf4013870f005a 0x30613a82cc817b)) (q (w 0x234a03bcdd700ed 0x1c9c0a940c39562 0x1de0478076818f 0x62047c5770311) (w 0x5745dc80890386 0x6602c88990162 0x9c1e984bd1551 0x186c05040b180de)))))) (q (q (q (q (q (w 0x11ec756853109c2 0x9c03780d50c0a 0x23c26740df83ba 0xe5c33487cf0f9a) (w 0xb43998bc71726 0x9c387806f0dda 0x37a07ac3d3011f 0x77419b40b18162)) (q (w 0x2c6058860501bf 0x4061d8843b01bd 0x87a058c0b10206 0x31c14f858b011a) (w 0xac5544103851a 0x62088c3d3005a 0x1b546be88ef0846 0x138407a80a10a4a))) (q (q (w 0x1bc01388f50a62 0xdc44f586788033 0x3b9c625842f0032 0xf4c0888e7b097a) (w 0x1bc01386f50b72 0x66058802d0c4a 0x245401b802b11f9 0x66058802d0032)) (q (w 0x1112015c10318c9 0xe6c1a1834701ce 0x1994334802b09ee 0x77406a8bc71726) (w 0x1bc01384bd0116 0xbf436982c7005a 0x1c3c01686f50b72 0x3bb40aa402b804e)))) (q (q (q (w 0xa447a853109c2 0x2da2014c08b115e 0xdd427b85310736 0xac17e88c71302) (w 0x10473d84bd0052 0x1bd4037808b0032 0x42200cc0b1004e 0x97c06e8433005e)) (q (w 0x79c4128a290302 0x189c58d84171896 0x1bd4088822f10e2 0x12f401686251046) (w 0x64439806f0162 0xc5c1644029804e 0xa8c1048089104a 0x1c9c14680c7053e))) (q (q (w 0x37c1728489063e 0x2cc00c802910da 0x6408080690033 0x9d404382a28033) (w 0x70c5478a210172 0x3ec403c4029836a 0x7c46e681471552 0x1bc319852907a6)) (q (w 0xae0138019005a 0x25404f86050045 0x23c00080090016 0x32c29481dd01aa) (w 0x64015802700de 0x4ac047400187a6 0x1bc29483d30002 0xf4c554802b0032))))) (q (q (q (q (w 0x4cc339861e8003 0x51407880fb095e 0x2f1c5c98669022a 0x265438785290dda) (w 0xb4013806f05fa 0x1f41d3861e8013 0x1bc013800d01f6 0x2e4c33481148017)) (q (w 0x9c037870f178e 0x24005800d805a 0xbf44ca80cb0dda 0x26016802700de) (w 0x137442582330aa1 0x3433480fb1d6e 0x26540658bc71726 0x16e43698529017a))) (q (q (w 0x1c3c01686ed00de 0x2600482fd004e 0x641e981471552 0x1bc294808e8017) (w 0xf4c00c80010016 0x20ac21a88328047 0x6000800b0046 0xc2443c81e91099)) (q (w 0x2f32005c4170c4e 0xa3476b40238002 0x16e431280770aba 0x446382e50046) (w 0x41c00e4023805a 0x7c46e680791d0a 0xbf44ca80230c66 0x218c48a800b11fa)))) (q (q (q (w 0xb437685290002 0x600c806f004e 0x640938045115d 0x22fa00ec001100a) (w 0x9c2b9857b11f6 0x112011c8b900de 0x8c0b1402b824e 0x2652011c06f004e)) (q (w 0xa2440b402f81d6 0xde153829f011a 0x3c401b830115b9 0x18c4017800d01ba) (w 0x19a4163802b0046 0xf4c3978b930cca 0x14a4376802d0002 0x1bc00c801d0e1e))) (q (q (w 0x1144154023804e 0x6400081270046 0x1471c823a8047 0xac00c40058b72) (w 0xc940f380368057 0x345f880dd01e2 0x1f940c4857b000a 0x15bc23784af0f7e)) (q (w 0x19945c982c70a52 0x1c3c1e9872f0cd2 0x16e437686251dce 0xb4013806f0032) (w 0x15dc3e18240800b 0x3b9c548802b000a 0x7401185b90c4a 0x419a83d3005a))))))))) (q (q (q (q (q (q (q (q (w 0x6403785290dda 0x23ba002c0270e1e 0x23a00ec8f511f6 0x1bc29483d31066) (w 0x26da011cc7b0032 0x9042a88ca70556 0x2a447d8800d0cd2 0x3734023872f1726)) (q (w 0x14319802303e2 0xb4000833507a6 0x6403785290dda 0x3112002c0270e1e) (w 0x15443d58e850216 0x14a45488b930ade 0x1bc387872f0cd2 0x3601680270dda))) (q (q (w 0x40938045118d 0x257a011c019000a 0x1d0c47d82ad1792 0x15cc2bd8cdd1302) (w 0x1bb454881890aa2 0x14a40138fb110c6 0x12bc037802d0c66 0x1b2c04189c28057)) (q (w 0x193c4264037805a 0x7c41e980370056 0x140008c7b11fa 0xae01680230032) (w 0x257c0328413089d 0x28f42b9898111f6 0x14a401380a30b4e 0x106016863300de)))) (q (q (q (w 0x53c1a78e8713a1 0xac23b87170aee 0x3ec443186ed0082 0x23f4294802703e2) (w 0x64002800118f6 0x1bc01680230c66 0x11b401787768057 0x33cc116822902fe)) (q (w 0x2a444c5868f0c0e 0x37340378027006e 0xbe0168c5f0b72 0x15dc33687fb0311) (w 0x124c01784770e2e 0x3ec40158c5f1452 0x23f4011863303e2 0x14a4002886318f6))) (q (q (w 0x1bc013802d0dda 0x4d4000801907a6 0xbf414188ea8003 0x1bb420384050da6) (w 0x23aa002c903004e 0x1b4c17e88031d96 0x1c41f84050c66 0x11ac2038401001e)) (q (w 0x9c376802d08e6 0x1445a40199206 0x9c38780010032 0x18cc0f88802800b) (w 0x1c41f89f3116a 0x11cc2358401001e 0x1463d88eb005a 0x112003c0011296))))) (q (q (q (q (w 0x56002800f802a 0x1c00a81ff1169 0x252c0028c7b11d6 0x4d40008401005a) (w 0x15cc141801c8003 0x17f434680d71c32 0x1601386ed00de 0x14003c0f7115d)) (q (w 0x5600081270cca 0x440a380091201 0x16c3f989008013 0x11bc3f2843710ae) (w 0x35c0b9814f1e32 0x1afc34684b902c2 0x14a417486190bfa 0x9c387806f0dda))) (q (q (w 0x54003802d0c62 0xb433386690012 0x1e09386650002 0x5601380711255) (w 0x1a344748a3b11cd 0x1bb403d85fd0366 0x54013806f03b6 0x20f45a1401d8002)) (q (w 0x1994003844d003a 0x54013806f03b6 0x2f1c00a40078002 0x1c00ec0270002) (w 0x2dc1a38cd8800f 0x17bc47383a10596 0x1c3c093801100c2 0x9c376806f13b6)))) (q (q (q (w 0xb43348667000e 0x261a011c001002a 0x8ac1588305190e 0x33643f6846f04d2) (w 0xe8459d8161068e 0x9c376806f0c66 0xae01686690cce 0xc2431380170185)) (q (w 0x5e47381191d1e 0x8c22680330056 0x276c0138015005a 0x545e38001000e) (w 0x26a003c0270002 0x199405288e91402 0x2e3c3cc40238002 0x239c1d080cb0596))) (q (q (w 0x8c70180610bde 0x49c29480091dce 0x9c387806f0dda 0x5400386250b72) (w 0x2e3a004c02d0002 0x1adc32588ef0a4a 0x2554701868d188e 0x239c41983a102c2)) (q (w 0x1ec01181b305d2 0x1c3c03781db0dda 0x19a43338665000e 0x242268015005a) (w 0x3862015c0270002 0x654346820b1a22 0x9c376806f123a 0xb433486670cca)))))) (q (q (q (q (q (w 0xbc220803e805f 0x12f449184e10a62 0x2ac4d580a51402 0x24226802b1686) (w 0x1c013806f03b6 0x2600080150cca 0x239c25e863503d5 0x41409380610bde)) (q (w 0x1bb42dc806f1dce 0x40168625004e 0x311c0318d108057 0xb41d08c4b1cba) (w 0x5c01382e700de 0x3b9c082802b089a 0x199c334800913b6 0x400a80270dda))) (q (q (w 0xb400386250b72 0x212a003c0b3003a 0x53c3f9809d01f2 0x17f4002868d02c2) (w 0x199c33281db115e 0x31fc00080150cd2 0x6a4294802d0dda 0x1bc011802701fe)) (q (w 0x3b1c02840058132 0xcd4002800980f6 0x2d0c0134005800e 0xe8c1688d32802f) (w 0x147c2d48577001a 0x1bc29481a918fe 0x14c45b5400d804e 0x255447a857309c2)))) (q (q (q (w 0x9c387806f14ca 0x1bc15e80268057 0x23bc29280a6806f 0x23d42988869022e) (w 0x5c01583d7006e 0x3422686b11066 0x1bc3768601000a 0x9c3878007066a)) (q (w 0x5401686690cce 0x23ba002c0230002 0x313c04c88af0c86 0x380c2d485af0972) (w 0x3fc29481a91dce 0x1c3c03781db0dda 0x8c3338665004e 0xb400286250b72))) (q (q (w 0xcd40048001002a 0x1cfc1054009800e 0x1fdc0b18d11171e 0x189437685b91dce) (w 0x1bc0138ba5005a 0x5e46118954806f 0x199c38780371c4a 0x3b9c00b82e70cd2)) (q (w 0x1bb401686250b72 0x182201bc06f004e 0xac217839b1632 0x23d438581171b96) (w 0x1ac40a680370a3a 0x1894004800d089a 0xb401180050b72 0xcd403780270dda))))) (q (q (q (q (w 0x160008015000e 0x47408d8143116d 0x182c0b0839b0ba2 0x1bb406b8923061e) (w 0x1bc0528015004e 0x17f4346863b0002 0x1bc052802703b6 0x2340f740098002)) (q (w 0xc940f382a7053e 0x45406e830101e2 0x19940378027005a 0x662006c0011076) (w 0x38e4006844d0e9a 0x1c3c0ed8335005e 0x276c3348667004e 0x16e403780a505d2))) (q (q (w 0x400a80090c4a 0xb40038665000a 0x1c0558016800f 0x740008015000a) (w 0x18cc2f040058166 0x3b1c63c88b503ce 0x4403088eb0bde 0x101c200802d01fe)) (q (w 0x9c00080051232 0x6cc00c88b4800f 0x2464038870f0d62 0x40038027000a) (w 0x301c28e8e9c8013 0xbf4481836d05b2 0xcc09088b505f6 0x1c093800911d6)))) (q (q (q (w 0x1014203891900e2 0xb400086ed000a 0x174c000c06f004e 0x1e13f8000800b) (w 0x2fa004c0430001 0x64c0ec400d8a62 0x5e2108000802b 0x200cc6470001)) (q (w 0x171c000401d84b2 0x9e2e480008047 0x2015c5f10001 0x17ac000402d8bda) (w 0xce2158000805f 0x201bc4270001 0x144ea403f8c8a 0x10e2a280008083))) (q (q (w 0x2022c5670001 0x3a6c00040478942 0x16e759800080a3 0x2032ceeb0001) (w 0x2d2c00040698b42 0x1de70d800080e3 0x203ccbf70001 0x16d4000407b8b96)) (q (w 0x20e0a5800080fb 0x2043ceb90001 0x3a4000404f809e 0x23e5ac8000811b) (w 0x204acedb0001 0x1416f4099954a 0x26e2848000800b 0x204ece3d0001))))))) (q (q (q (q (q (q (w 0x1904000409f8406 0x29e07980008147 0x2058c0d90001 0x328c00040b785da) (w 0x2f60a080008173 0x205fc4d70001 0x2d3400040c381a2 0x860108000818f)) (q (w 0x2067c0cf0001 0x4a400040d1821e 0x660e800081af 0xbc06a860500a1) (w 0xbe027808d003a 0x142027c7290135 0x1494042408d81aa 0x2fc20b8408810b))) (q (q (w 0x26e55580a3016e 0x3ba05bc0ed0a99 0x2dc08d8e27002a 0x266200ac31309c2) (w 0x2ebc75640b78172 0x354163803f0132 0x2e400b870f03ba 0x1b940118f6881b3)) (q (w 0x36402640dd8dba 0x2de05b807b06f6 0x8bc08680b91301 0x23f448a88c705fa) (w 0xbc03d80b71112 0x30fc0118094816f 0x3660ee80d502f6 0x37e63283b10875)))) (q (q (q (w 0x10ec00d80010129 0x2f1c33283b108ce 0x1d40978f6881cf 0x354073818b061e) (w 0x2ef404a40e783ba 0xec41878ed70046 0x25606b80b701ce 0x17c0d38dbd04c1)) (q (w 0x3adc0ab84550eee 0x8bc0098b811cbe 0x1bbc31689bf00d6 0x2a3c060405f805e) (w 0x70c0da80671442 0x1540f08b7e816f 0xa405b8a2102f6 0x19202ac02f0386))) (q (q (w 0x44c5474065803a 0xec407081d707e6 0xdac01d808b1796 0x1bc03280948077) (w 0x2543b5808e812b 0x2fc0618000811f 0x9e2000caab0136 0xa7c044848b0102)) (q (w 0x1f405882a70066 0xbc179808f003a 0x299a002c0050103 0x2a44327844f189e) (w 0x30fc20880570552 0x13c40aa8b2503ba 0x1bd41e9808b01aa 0x23bc315883311d6))))) (q (q (q (q (w 0xdd409384e1011e 0x24c002802f0a62 0x23f404780850e1e 0x15e00c8080800b) (w 0x2de411180b104ed 0xf4c55484f70736 0xbcc00c808b06ea 0xfca002c057000a)) (q (w 0xb1c02a821d00e6 0x32c34686911b3a 0x23bc4388013045e 0xf4c41988af11ce) (w 0x311a02ac02f011e 0x1a4434786030c9a 0x2cb405d8bc71172 0x28845c0816116f2))) (q (q (w 0x1bd401483f30736 0x74017808f0cf6 0x2aa4163808f17f6 0x19fc2c3814707a6) (w 0xdec02a802f0dea 0x1cfc54e8d9c8053 0x2e0472f822f08aa 0x231c03589bf0d22)) (q (w 0x257c48a88890422 0x15433f85870052 0x1bd4047867b17f6 0xa6002802f06f6) (w 0x1b5c36a831f0169 0x2840ee868d187e 0x14c400984e101aa 0x14c45788e70126)))) (q (q (q (w 0x205a02ac02f011e 0xc63280d10072 0x19ec37a83d30042 0x7401781dd011e) (w 0xf4c554808501aa 0xe633f808f024e 0x231c29282fd0005 0xf4c01c895f122a)) (q (w 0x1bd4047867b024e 0xa40028055005e 0x160078003826a 0x3e013809f0059) (w 0x3740688015090d 0x14c0ee80d5187e 0x37a013c02f0e16 0x82014c1dd01aa))) (q (q (w 0x8b410e4021803a 0x3ec40dd8bc91522 0x21e43ec81e70e1e 0x54015880f104a) (w 0x28406e84ef0146 0x1c2c01081dd01aa 0x7402983d309c2 0xbc37a808f17f6)) (q (w 0x14400d8214802b 0x7741d8843b08ce 0x114012401b81aa 0x15040ee80d50036) (w 0x19ec1638029002a 0xbc0018005011e 0x23bc47688f4800b 0xec0024015805e)))))) (q (q (q (q (q (w 0xdea001c1350006 0x16001804d00ae 0x6fc35d896303a1 0xb1c1fc819d00ce) (w 0x23c5fd81a5003a 0x1600180050382 0x1bc0028003015d 0x12c04888468007)) (q (w 0xa002c02f0092 0x12540694003800e 0x1ec041807d05d2 0x247200dc02f0032) (w 0x8600188ef0022 0x4c031868f02f1 0x23ac41988af0362 0x440d4803d19ea))) (q (q (w 0x8433d85290e1e 0x4e001802f089a 0x20ec459805f11d1 0xc29489011232) (w 0x4c05c80928053 0x76c00d80290022 0xc3958379089a 0x44495401380de)) (q (w 0x6e059800311fa 0x4e001844d0026 0x1adc26a80ad0151 0xba403d8037018e) (w 0x74041807d0162 0x38a014c02f0032 0x13c01240398006 0x138403c80270086)))) (q (q (q (w 0x18406c80150e16 0xa41bf80390022 0x1cac009844d03b6 0x113400d806f0006) (w 0x5614180138006 0xc00a80090025 0x1f4038808c8013 0x294009c0190162)) (q (w 0x3f200ac0030166 0xc01f80170132 0x79c0448068802f 0x239c2fd807f01ca) (w 0x84036802f115e 0x4c457837f002e 0x4403085290352 0x4600180150012))) (q (q (w 0x78a00bc25d005d 0xf4017818b025e 0xdfc316818f002e 0x21c403b801310da) (w 0x2400888771046 0xbc37780150166 0x26003806f0006 0x59c618822d1d05)) (q (w 0xbc39986c70e22 0xcc50380a28023 0x5609380088027 0x6e00180291165) (w 0x6c0148ecf115d 0x6e001872b03b6 0x6c45980030199 0x67c14540218006))))) (q (q (q (q (w 0x13c42048051036e 0x14c402d8fc301aa 0x14c00e819109c2 0x96017800900ca) (w 0xe6c42086dd02c9 0x7c0078033005a 0x243400c807d0162 0x23d4429893b117e)) (q (w 0x194029801d02a2 0x35da00fc009005e 0x2c401b80c701aa 0x2403288b900fa) (w 0x12e45218166804f 0x104401684490b6e 0x64174807d0162 0xbc218862b003a))) (q (q (w 0x3cec062879a8053 0x1b2c51f83210062 0x22bc5d988b50e66 0x18ac21880050052) (w 0x1cac377801f004e 0x54017802500ca 0x6e010801b0012 0x7e00185251239)) (q (w 0x3c0538fc30811 0x1044ab88b9017a 0x7428c851d0a4a 0xbc004806500a6) (w 0x6c28c801d0026 0x4e001816a801f 0x6bc03a81dd12d1 0x62c0978097061e)))) (q (q (q (w 0x5c4838ecf0037 0x211c497862d0dde 0x36c0c7802f002a 0x24032801311de) (w 0x1640068408803b 0xddc278805b010e 0x23d46e584e10a62 0xc004806500a6)) (q (w 0x6c486400d805e 0x94429893b002e 0x34055818f1d9e 0x4c377862d04a2) (w 0x360178015001e 0x44364857d0c5d 0x30fa008c02f0e66 0x77406a80890cb2))) (q (q (w 0x31040a6807f01ca 0x6e004801304a2 0x6c0558ecf0021 0x3421880051d2e) (w 0x7403280130c5a 0x16004802f001e 0x372c10c822f0191 0x23bc497884701b6)) (q (w 0x1474029801f12ae 0x2401780150a4a 0x2e401f80ce801b 0x3c28e800d013a) (w 0x1600380050a32 0x14474820f1255 0x1c476b40038006 0x2cc46380190162)))))))) (q (q (q (w 0x35542d44007800a 0x35cc1f183df05a2 0x18b4292818f002e 0xbc00a86ef0156) (w 0x146c12a812c801b 0x112422585a500ba 0x3e01780150862 0x21340f380230055)) (q (w 0x3c2088035025a 0x24546e58981001a 0x2ac292818f002e 0x23f4431894b12be) (w 0x18b437780050166 0x2400a8053000e 0x140328047005e 0x2a001c0090006))) (w 0x1bc00180050002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h14 h22 h28 h56 h58 h60 h64 h74 h93 h94 h106 h110 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469771 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3754,(R u1 Z3 1),(R u1 Z3 1)⟩,Z895,(R u37 (R u1 Z1666 1) 37),Z2610⟩,⟨⟨Z189,Z3952,Z189,Z189⟩,Z1023,(R u101 Z1895 101),(R u120 Z2793 120)⟩,⟨⟨Z503,Z4035,Z503,Z503⟩,(R u57 Z1245 57),(R Z2194 u171 171),(R u121 Z3036 121)⟩,⟨⟨(R u7 Z723 7),Z4145,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u93 Z1487 93),Z2394,Z3327⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,Z915,(R u106 Z1752 106),Z2646⟩,⟨⟨(R u7 Z314 7),(R Z3972 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1125,(R u101 Z1938 101),(R u120 Z2841 120)⟩,⟨⟨Z541,Z4069,Z541,Z541⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u60 Z2231 60),(R u121 Z3142 121)⟩,⟨Z765,Z1560,Z2434,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3912,(R u65 Z71 65),(R u65 Z71 65)⟩,Z950,Z1818,(R u120 Z2680 120)⟩,⟨⟨(R u7 Z341 7),Z3992,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1167 71),(R Z2034 u56 56),(R u57 Z2919 57)⟩,⟨⟨Z580,Z4090,Z580,Z580⟩,(R (R Z1363 u28 28) u155 155),(R Z2274 u124 124),(R (R Z3232 u64 64) u191 191)⟩,⟨Z797,Z1589,(R u57 Z2503 57),Z3519⟩⟩,⟨⟨⟨Z159,Z3930,Z159,Z159⟩,(R (R Z995 u28 28) u148 148),Z1867,(R u101 Z2745 101)⟩,⟨⟨(R u1 Z395 1),(R Z4012 u22 22),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u120 Z1215 120),(R u121 (R u106 Z2093 106) 121),(R u121 Z2941 121)⟩,⟨⟨(R u93 Z637 93),Z4113,(R u93 Z637 93),(R u93 Z637 93)⟩,Z1393,(R u110 (R u106 Z2367 106) 110),(R u120 Z3292 120)⟩,⟨(R u65 Z851 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,Z902,(R u101 (R u65 Z1692 65) 101),(R Z2618 u179 179)⟩,⟨⟨Z287,Z3958,Z287,Z287⟩,(R u93 Z1054 93),(R u101 Z1901 101),Z2798⟩,⟨⟨Z515,Z4039,Z515,Z515⟩,(R u121 (R u93 Z1268 93) 121),Z2206,(R u121 Z3040 121)⟩,⟨⟨(R u71 Z736 71),Z4151,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R u93 Z1494 93) u94 94),Z2406,Z3353⟩⟩,⟨⟨⟨Z35,(R Z3898 u14 14),Z35,Z35⟩,Z921,Z1757,Z2651⟩,⟨⟨(R u71 Z319 71),(R Z3978 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1129,(R u37 (R u7 Z1962 7) 37),Z2858⟩,⟨⟨Z547,Z4074,Z547,Z547⟩,Z1316,(R u60 Z2242 60),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z777,Z1572,(R (R (R Z2458 u46 46) u64 64) u176 176),Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3916,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z964,(R Z1839 u164 164),Z2689⟩,⟨⟨(R u71 Z362 71),Z3998,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1174 71),(R u120 Z2051 120),(R u57 Z2924 57)⟩,⟨⟨Z592,Z4094,Z592,Z592⟩,Z1373,(R u110 (R u101 Z2310 101) 110),(R (R Z3236 u64 64) u191 191)⟩,⟨Z802,(R u93 Z1594 93),(R u121 Z2523 121),Z3550⟩⟩,⟨⟨⟨Z163,Z3938,Z163,Z163⟩,Z1001,(R u37 Z1873 37),Z2770⟩,⟨⟨(R Z410 u137 137),Z4019,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u120 Z1221 120),(R u121 Z2106 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z680,Z4119,Z680,Z680⟩,Z1425,(R u110 (R u106 Z2372 106) 110),(R u120 Z3304 120)⟩,⟨Z866,Z1641,Z2583,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3820,(R u1 Z17 1),(R u1 Z17 1)⟩,Z906,Z1712,Z2633⟩,⟨⟨(R Z295 u69 69),(R Z3962 u14 14),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u93 Z1064 93),(R u37 Z1908 37),Z2824⟩,⟨⟨Z523,Z4044,Z523,Z523⟩,(R u121 Z1276 121),Z2219,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z745 71),Z4157,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R u93 Z1498 93) u94 94),Z2414,Z3384⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3902 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,Z932,Z1773,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z327 71),Z3982,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1145 7),(R u101 (R u71 Z1988 71) 101),(R u120 Z2903 120)⟩,⟨⟨Z557,Z4080,Z557,Z557⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),(R u106 Z2253 106),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z782 u14 14),(R u93 Z1580 93),(R u110 Z2464 110),Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3920,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z970,Z1845,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z366 71),(R Z4003 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1187,(R u120 Z2056 120),(R u57 Z2928 57)⟩,⟨⟨(R Z596 u74 74),Z4102,(R Z596 u74 74),(R Z596 u74 74)⟩,Z1384,(R u101 Z2320 101),Z3251⟩,⟨Z808,Z1604,Z2537,Z3604⟩⟩,⟨⟨⟨Z180,Z3942,Z180,Z180⟩,Z1009,(R u37 Z1880 37),(R u120 Z2781 120)⟩,⟨⟨Z443,Z4023,Z443,Z443⟩,Z1225,(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4123,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,Z1432,(R u110 Z2379 110),Z3317⟩,⟨Z879,Z1652,(R Z2592 u122 122),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,Z910,(R Z1737 u42 42),Z2642⟩,⟨⟨(R u7 Z305 7),(R Z3967 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1108,(R u101 Z1934 101),(R u120 Z2834 120)⟩,⟨⟨Z531,Z4065,Z531,Z531⟩,Z1288,Z2223,(R u121 Z3132 121)⟩,⟨(R u71 Z751 71),(R (R (R Z1524 u14 14) u22 22) u29 29),Z2427,Z3390⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3906,(R u65 Z64 65),(R u65 Z64 65)⟩,Z944,Z1799,(R u120 Z2674 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3987,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1158 71),Z2011,(R u120 Z2908 120)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4084,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1353,(R u106 Z2260 106),Z3211⟩,⟨Z791,Z1584,(R u57 Z2490 57),Z3500⟩⟩,⟨⟨⟨Z155,Z3926,Z155,Z155⟩,Z980,Z1852,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z370 71),(R Z4007 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1209,(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨⟨Z626,Z4107,Z626,Z626⟩,Z1389,(R u110 (R u106 Z2361 106) 110),Z3260⟩,⟨(R u65 Z840 65),Z1614,Z2554,Z3613⟩⟩,⟨⟨⟨Z185,Z3947,Z185,Z185⟩,Z1019,(R u37 (R Z1888 u5 5) 37),Z2788⟩,⟨⟨Z493,Z4028,Z493,Z493⟩,Z1229,Z2185,(R u57 Z3012 57)⟩,⟨⟨(R u7 Z714 7),Z4131,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1443 u124 124),Z2386,Z3322⟩,⟨(R Z889 u22 22),(R Z1656 u94 94),Z2601,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,Z897,(R u37 (R u1 Z1672 1) 37),Z2613⟩,⟨⟨Z190,Z3953,Z190,Z190⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u101 Z1896 101),(R u120 Z2794 120)⟩,⟨⟨Z509,Z4036,Z509,Z509⟩,(R u57 Z1250 57),(R Z2195 u171 171),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z725 7),Z4146,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u93 Z1489 93),Z2398,Z3328⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,Z917,(R u106 Z1753 106),Z2647⟩,⟨⟨(R u7 Z315 7),(R Z3973 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1126 u94 94),(R u110 (R u101 Z1939 101) 110),Z2843⟩,⟨⟨Z544,Z4071,Z544,Z544⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u60 Z2233 60),(R u121 Z3143 121)⟩,⟨Z768,Z1562,Z2435,Z3420⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3913,(R Z87 u74 74),(R Z87 u74 74)⟩,Z952,Z1819,Z2683⟩,⟨⟨(R u7 Z342 7),Z3993,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1169 71),(R Z2035 u56 56),(R u57 Z2920 57)⟩,⟨⟨Z581,Z4091,Z581,Z581⟩,(R (R Z1364 u28 28) u155 155),Z2276,(R (R Z3233 u64 64) u191 191)⟩,⟨Z798,(R u93 Z1590 93),Z2511,Z3545⟩⟩,⟨⟨⟨Z160,Z3935,Z160,Z160⟩,(R (R Z996 u28 28) u148 148),Z1868,Z2748⟩,⟨⟨(R u1 Z396 1),(R Z4015 u22 22),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u120 Z1217 120),(R u121 (R u106 Z2096 106) 121),(R u121 Z2942 121)⟩,⟨⟨(R u93 Z641 93),Z4116,(R u93 Z641 93),(R u93 Z641 93)⟩,Z1421,(R u110 (R u106 Z2368 106) 110),(R u120 Z3298 120)⟩,⟨(R u65 Z856 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3811,(R u1 Z10 1),(R u1 Z10 1)⟩,Z903,(R u101 (R u65 Z1698 65) 101),(R Z2619 u179 179)⟩,⟨⟨Z289,Z3959,Z289,Z289⟩,Z1056,(R u101 (R Z1904 u69 69) 101),Z2799⟩,⟨⟨Z519,Z4040,Z519,Z519⟩,(R u121 Z1270 121),Z2214,(R u121 Z3041 121)⟩,⟨⟨(R u71 Z739 71),Z4152,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R u93 Z1495 93) u94 94),Z2408,Z3357⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3899,(R u1 Z37 1),(R u1 Z37 1)⟩,Z922,(R u106 Z1758 106),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z320 71),(R Z3979 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1971 7) 37),(R u120 Z2886 120)⟩,⟨⟨Z548,Z4077,Z548,Z548⟩,(R (R Z1336 u94 94) u122 122),(R u60 Z2243 60),Z3158⟩,⟨Z778,(R Z1574 u29 29),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3917,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z966,(R Z1842 u164 164),(R u120 Z2692 120)⟩,⟨⟨(R u71 Z363 71),(R Z3999 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1175 71),(R u120 Z2053 120),(R u57 Z2925 57)⟩,⟨⟨(R Z593 u74 74),Z4099,(R Z593 u74 74),(R Z593 u74 74)⟩,Z1374,(R u110 (R u101 Z2311 101) 110),Z3240⟩,⟨Z803,(R u93 Z1595 93),(R u121 Z2525 121),Z3551⟩⟩,⟨⟨⟨Z164,(R Z3939 u14 14),Z164,Z164⟩,Z1004,(R u37 Z1874 37),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨(R u65 Z424 65),Z4020,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1222,(R u110 (R u106 Z2144 106) 110),Z2999⟩,⟨⟨(R u110 Z682 110),Z4120,(R u110 Z682 110),(R u110 Z682 110)⟩,Z1426,(R u110 (R u106 Z2373 106) 110),(R u120 Z3305 120)⟩,⟨Z868,Z1642,(R Z2588 u122 122),Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3821,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z907,Z1724,Z2638⟩,⟨⟨(R Z296 u69 69),(R Z3963 u14 14),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u93 Z1067 93),(R u37 Z1911 37),(R Z2829 u56 56)⟩,⟨⟨Z525,Z4045,Z525,Z525⟩,(R u121 Z1277 121),Z2220,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z746 71),Z4160,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u93 Z1499 93),Z2415,Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3903,(R u1 Z44 1),(R u1 Z44 1)⟩,Z935,Z1787,(R u60 Z2662 60)⟩,⟨⟨(R u71 Z330 71),Z3984,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1146 7),(R u101 (R u71 Z1997 71) 101),(R u120 Z2904 120)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4081,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2254,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z785,(R u93 Z1581 93),(R u110 Z2477 110),Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3923,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z971,Z1848,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z367 71),(R Z4004 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1199,(R u120 Z2057 120),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z597,Z4103,Z597,Z597⟩,Z1386,(R u101 Z2322 101),Z3253⟩,⟨(R u1 Z814 1),Z1606,Z2541,Z3608⟩⟩,⟨⟨⟨Z181,Z3943,Z181,Z181⟩,Z1011,(R u37 Z1882 37),(R u120 Z2783 120)⟩,⟨⟨Z454,Z4024,Z454,Z454⟩,(R u120 Z1226 120),Z2170,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z705,Z4128,Z705,Z705⟩,Z1434,Z2382,Z3318⟩,⟨Z880,(R Z1653 u94 94),(R Z2593 u122 122),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,Z911,(R u106 Z1749 106),Z2643⟩,⟨⟨(R u7 Z306 7),(R Z3968 u14 14),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1121,(R u101 Z1935 101),(R u120 Z2836 120)⟩,⟨⟨Z535,Z4066,Z535,Z535⟩,Z1294,Z2228,(R u121 Z3136 121)⟩,⟨Z754,Z1553,Z2429,Z3412⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3909,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,Z1813,Z2676⟩,⟨⟨Z334,Z3988,Z334,Z334⟩,(R u71 Z1161 71),Z2022,(R u120 Z2909 120)⟩,⟨⟨Z577,Z4087,Z577,Z577⟩,Z1355,(R u106 Z2262 106),Z3225⟩,⟨Z794,Z1585,(R u57 Z2493 57),Z3501⟩⟩,⟨⟨⟨Z156,Z3927,Z156,Z156⟩,Z982,Z1864,(R u101 Z2729 101)⟩,⟨⟨Z386,(R Z4009 u22 22),Z386,Z386⟩,Z1210,(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨⟨(R u93 Z628 93),Z4108,(R u93 Z628 93),(R u93 Z628 93)⟩,Z1390,(R u110 (R u106 Z2362 106) 110),Z3261⟩,⟨(R u65 Z843 65),Z1620,Z2560,Z3632⟩⟩,⟨⟨⟨Z186,Z3948,Z186,Z186⟩,Z1020,(R u101 Z1889 101),(R u120 Z2790 120)⟩,⟨⟨Z496,Z4029,Z496,Z496⟩,Z1235,Z2188,(R u57 Z3013 57)⟩,⟨⟨(R u7 Z716 7),Z4140,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1444 u124 124),Z2388,Z3323⟩,⟨Z891,Z1657,Z2604,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R u1 Z6 1),(R u1 Z6 1)⟩,Z899,(R u37 (R u1 Z1677 1) 37),(R Z2615 u179 179)⟩,⟨⟨Z192,Z3954,Z192,Z192⟩,Z1050,(R u101 Z1898 101),(R u120 Z2795 120)⟩,⟨⟨Z512,Z4037,Z512,Z512⟩,(R u57 Z1251 57),Z2201,(R u121 Z3038 121)⟩,⟨⟨(R Z728 u143 143),Z4147,(R Z728 u143 143),(R Z728 u143 143)⟩,(R u93 Z1490 93),Z2401,Z3351⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3896,(R u65 Z33 65),(R u65 Z33 65)⟩,Z918,Z1754,(R u60 Z2649 60)⟩,⟨⟨(R u7 Z316 7),(R Z3974 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1127 u94 94),(R u110 (R u101 Z1940 101) 110),Z2847⟩,⟨⟨Z545,Z4072,Z545,Z545⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u60 Z2240 60),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z775,Z1563,Z2444,Z3424⟩⟩,⟨⟨⟨Z88,Z3914,Z88,Z88⟩,Z958,Z1822,(R u120 Z2685 120)⟩,⟨⟨(R u7 Z343 7),Z3994,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1171 71),(R u120 Z2049 120),(R u57 Z2922 57)⟩,⟨⟨Z582,Z4092,Z582,Z582⟩,(R (R Z1365 u28 28) u155 155),(R u110 (R u101 Z2304 101) 110),(R (R Z3234 u64 64) u191 191)⟩,⟨Z800,(R u93 Z1591 93),(R u121 Z2516 121),Z3546⟩⟩,⟨⟨⟨Z161,Z3936,Z161,Z161⟩,Z999,Z1869,Z2753⟩,⟨⟨(R u1 Z401 1),(R Z4016 u22 22),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1219,(R u121 (R u106 Z2100 106) 121),(R u121 Z2943 121)⟩,⟨⟨(R u93 Z644 93),Z4117,(R u93 Z644 93),(R u93 Z644 93)⟩,Z1422,(R u110 Z2369 110),(R u120 Z3299 120)⟩,⟨Z859,Z1638,Z2570,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3813,(R u1 Z15 1),(R u1 Z15 1)⟩,Z904,(R u101 (R u65 Z1703 65) 101),(R Z2620 u179 179)⟩,⟨⟨Z290,(R Z3960 u14 14),Z290,Z290⟩,(R u93 Z1058 93),Z1905,Z2806⟩,⟨⟨Z520,Z4042,Z520,Z520⟩,(R u121 Z1271 121),Z2217,Z3105⟩,⟨⟨(R u71 Z740 71),Z4153,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R u93 Z1496 93) u94 94),Z2409,Z3359⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3900,(R u1 Z38 1),(R u1 Z38 1)⟩,Z924,Z1761,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z321 71),(R Z3980 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1973 7) 37),(R u120 Z2892 120)⟩,⟨⟨Z551,Z4078,Z551,Z551⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),(R u106 Z2250 106),Z3167⟩,⟨(R Z779 u14 14),(R Z1577 u29 29),(R (R Z2460 u64 64) u176 176),Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3918,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z967,(R Z1843 u164 164),(R Z2697 u124 124)⟩,⟨⟨(R u71 Z364 71),(R Z4000 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1177,(R u120 Z2054 120),(R u57 Z2926 57)⟩,⟨⟨(R Z594 u74 74),Z4100,(R Z594 u74 74),(R Z594 u74 74)⟩,Z1377,(R u101 Z2313 101),Z3244⟩,⟨Z804,Z1597,(R u121 Z2529 121),Z3599⟩⟩,⟨⟨⟨Z178,Z3940,Z178,Z178⟩,Z1005,(R u37 Z1875 37),(R (R Z2777 u22 22) u56 56)⟩,⟨⟨(R u65 Z431 65),Z4021,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u120 Z1223 120),(R u110 (R u106 Z2148 106) 110),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u110 Z687 110),Z4121,(R u110 Z687 110),(R u110 Z687 110)⟩,Z1428,(R u110 (R u106 Z2374 106) 110),(R u120 Z3310 120)⟩,⟨Z873,Z1649,(R Z2589 u122 122),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3822,(R u65 Z19 65),(R u65 Z19 65)⟩,Z908,Z1728,Z2639⟩,⟨⟨(R u7 Z303 7),(R Z3965 u14 14),(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1072 u69 69),(R u101 Z1932 101),(R Z2830 u56 56)⟩,⟨⟨Z526,Z4048,Z526,Z526⟩,(R u121 (R u93 Z1279 93) 121),Z2221,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z748 71),Z4161,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1513,Z2418,Z3386⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3904,(R u1 Z45 1),(R u1 Z45 1)⟩,Z938,Z1788,Z2663⟩,⟨⟨(R u71 Z331 71),Z3985,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),(R u101 (R u71 Z1999 71) 101),(R u120 Z2906 120)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4082,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1341,Z2256,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z787,(R u93 Z1582 93),Z2486,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3924,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z973,Z1849,(R u37 Z2708 37)⟩,⟨⟨(R u71 Z368 71),(R Z4005 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1205 u22 22) u56 56),Z2059,(R u121 Z2935 121)⟩,⟨⟨(R Z598 u74 74),Z4104,(R Z598 u74 74),(R Z598 u74 74)⟩,Z1387,(R u110 (R u106 Z2356 106) 110),Z3258⟩,⟨(R u1 Z827 1),Z1608,Z2547,Z3609⟩⟩,⟨⟨⟨Z182,Z3945,Z182,Z182⟩,Z1017,(R u37 Z1883 37),Z2784⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4026,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,(R u120 Z1227 120),Z2177,(R u57 Z3010 57)⟩,⟨⟨(R u7 Z710 7),Z4129,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1437,Z2383,Z3319⟩,⟨Z884,(R Z1654 u94 94),Z2594,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z913,Z1750,Z2644⟩,⟨⟨(R u7 Z311 7),(R Z3969 u14 14),(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1123 u94 94),(R u110 (R u101 Z1936 101) 110),(R u120 Z2837 120)⟩,⟨⟨Z538,Z4067,Z538,Z538⟩,Z1296,(R u60 Z2229 60),(R u121 Z3137 121)⟩,⟨Z758,Z1558,Z2430,Z3413⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3910,(R u65 Z67 65),(R u65 Z67 65)⟩,Z947,Z1814,Z2677⟩,⟨⟨(R u7 Z339 7),Z3989,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1163 71),Z2026,(R u120 Z2910 120)⟩,⟨⟨Z578,Z4088,Z578,Z578⟩,Z1358,(R u106 Z2264 106),Z3226⟩,⟨Z795,Z1586,(R u57 Z2497 57),Z3505⟩⟩,⟨⟨⟨Z157,Z3928,Z157,Z157⟩,(R (R Z992 u28 28) u148 148),Z1865,(R u101 Z2736 101)⟩,⟨⟨Z387,(R Z4010 u22 22),Z387,Z387⟩,(R u120 Z1212 120),(R u57 Z2083 57),(R u121 Z2939 121)⟩,⟨⟨(R u93 Z631 93),Z4109,(R u93 Z631 93),(R u93 Z631 93)⟩,Z1391,(R u110 Z2365 110),Z3262⟩,⟨(R u65 Z847 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3633⟩⟩,⟨⟨⟨Z187,Z3949,Z187,Z187⟩,Z1021,(R u101 Z1891 101),(R u120 Z2791 120)⟩,⟨⟨Z499,Z4032,Z499,Z499⟩,(R u57 Z1239 57),(R Z2191 u171 171),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z720 7),Z4141,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1445 u124 124),Z2389,Z3324⟩,⟨Z892,(R Z1658 u94 94),Z2606,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3774,(R u1 Z7 1),(R u1 Z7 1)⟩,Z901,(R u37 (R u1 Z1678 1) 37),(R Z2616 u179 179)⟩,⟨⟨Z285,Z3955,Z285,Z285⟩,(R u93 Z1051 93),(R u101 Z1899 101),Z2797⟩,⟨⟨Z514,Z4038,Z514,Z514⟩,(R u121 Z1265 121),Z2203,(R u121 Z3039 121)⟩,⟨⟨(R u71 Z733 71),Z4148,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u93 Z1493 93),Z2404,Z3352⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3897 u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z919,(R u106 Z1755 106),Z2650⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3975 u14 14),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1128 u94 94),Z1958,Z2850⟩,⟨⟨Z546,Z4073,Z546,Z546⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2241,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z776,Z1571,(R (R (R Z2456 u46 46) u64 64) u176 176),Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z961,Z1825,(R u120 Z2686 120)⟩,⟨⟨(R u7 Z344 7),Z3997,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1172 71),Z2050,(R u57 Z2923 57)⟩,⟨⟨Z591,Z4093,Z591,Z591⟩,(R (R Z1366 u28 28) u155 155),(R u110 (R u101 Z2307 101) 110),(R (R Z3235 u64 64) u191 191)⟩,⟨Z801,(R u93 Z1592 93),(R u121 Z2519 121),Z3547⟩⟩,⟨⟨⟨Z162,Z3937,Z162,Z162⟩,Z1000,Z1870,Z2758⟩,⟨⟨(R u1 Z402 1),Z4017,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1220,(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨(R Z647 u69 69),Z4118,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1423,(R u110 Z2371 110),Z3300⟩,⟨Z864,Z1639,Z2571,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3818,(R u1 Z16 1),(R u1 Z16 1)⟩,Z905,(R u101 (R u65 Z1704 65) 101),Z2630⟩,⟨⟨Z293,(R (R Z3961 u14 14) u22 22),Z293,Z293⟩,(R u93 Z1060 93),(R u37 Z1906 37),Z2817⟩,⟨⟨Z522,Z4043,Z522,Z522⟩,(R u121 (R u93 Z1274 93) 121),Z2218,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z742 71),Z4156,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R u93 Z1497 93) u94 94),Z2411,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3901 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z926,Z1765,Z2657⟩,⟨⟨(R u71 Z322 71),Z3981,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1974 7) 37),(R u120 Z2896 120)⟩,⟨⟨Z553,Z4079,Z553,Z553⟩,(R (R Z1338 u74 74) u122 122),(R u106 Z2251 106),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R Z780 u14 14),(R Z1579 u29 29),(R (R (R Z2461 u46 46) u64 64) u176 176),Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3919,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z969,(R Z1844 u164 164),Z2700⟩,⟨⟨(R u71 Z365 71),(R Z4002 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,Z2055,(R u57 Z2927 57)⟩,⟨⟨(R Z595 u74 74),Z4101,(R Z595 u74 74),(R Z595 u74 74)⟩,Z1381,(R u101 Z2317 101),Z3247⟩,⟨Z806,Z1598,(R u121 Z2532 121),Z3602⟩⟩,⟨⟨⟨Z179,(R Z3941 u22 22),Z179,Z179⟩,Z1008,(R u37 Z1879 37),(R u120 Z2780 120)⟩,⟨⟨(R Z436 u74 74),Z4022,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u120 Z1224 120),(R u110 (R u106 Z2154 106) 110),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u110 Z693 110),Z4122,(R u110 Z693 110),(R u110 Z693 110)⟩,Z1431,(R u110 Z2375 110),(R Z3313 u124 124)⟩,⟨Z878,Z1651,(R Z2591 u122 122),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z909,(R Z1734 u42 42),Z2641⟩,⟨⟨(R u7 Z304 7),(R Z3966 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1103,(R u110 (R u101 Z1933 101) 110),(R u120 Z2833 120)⟩,⟨⟨Z529,Z4049,Z529,Z529⟩,(R u121 (R u93 Z1280 93) 121),Z2222,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z749 71),Z4167,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R Z1521 u14 14) u22 22) u29 29),Z2420,Z3388⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3905,(R u65 Z62 65),(R u65 Z62 65)⟩,Z940,Z1791,(R u60 Z2667 60)⟩,⟨⟨(R u71 Z332 71),Z3986,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1149 7),(R u101 (R u71 Z2000 71) 101),(R u120 Z2907 120)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4083,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1352,Z2258,(R (R Z3206 u94 94) u122 122)⟩,⟨Z790,(R u93 Z1583 93),Z2488,Z3495⟩⟩,⟨⟨⟨Z141,Z3925,Z141,Z141⟩,Z976,Z1851,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z369 71),(R Z4006 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1206 u22 22) u56 56),Z2064,(R u121 Z2936 121)⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z4106,(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z623 u5 5) u14 14) u29 29)⟩,Z1388,(R u110 Z2358 110),Z3259⟩,⟨(R Z833 u145 145),Z1609,Z2548,Z3610⟩⟩,⟨⟨⟨Z184,Z3946,Z184,Z184⟩,Z1018,(R u37 Z1885 37),Z2786⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4027,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,(R u120 Z1228 120),Z2183,(R u57 Z3011 57)⟩,⟨⟨(R u7 Z713 7),Z4130,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1442 u124 124),Z2385,Z3321⟩,⟨(R Z887 u22 22),(R Z1655 u94 94),Z2600,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,Z914,Z1751,Z2645⟩,⟨⟨(R u7 Z312 7),(R Z3970 u14 14),(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1124 u94 94),(R u101 Z1937 101),(R u120 Z2839 120)⟩,⟨⟨Z540,Z4068,Z540,Z540⟩,Z1305,Z2230,(R u121 (R u93 Z3138 93) 121)⟩,⟨Z764,Z1559,Z2432,Z3415⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3911,(R u65 Z68 65),(R u65 Z68 65)⟩,Z948,Z1817,(R u120 Z2679 120)⟩,⟨⟨(R u7 Z340 7),Z3991,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1165 71),Z2029,(R u120 Z2911 120)⟩,⟨⟨Z579,Z4089,Z579,Z579⟩,(R (R Z1362 u28 28) u155 155),Z2267,Z3231⟩,⟨Z796,Z1588,(R u57 Z2499 57),Z3506⟩⟩,⟨⟨⟨Z158,Z3929,Z158,Z158⟩,(R (R Z994 u28 28) u148 148),Z1866,(R u101 Z2742 101)⟩,⟨⟨(R u1 Z389 1),(R Z4011 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1213,(R Z2086 u42 42),(R u121 Z2940 121)⟩,⟨⟨(R u93 Z635 93),Z4112,(R u93 Z635 93),(R u93 Z635 93)⟩,Z1392,(R u110 (R u106 Z2366 106) 110),Z3263⟩,⟨(R u65 Z849 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨Z188,Z3950,Z188,Z188⟩,Z1022,(R u101 Z1892 101),(R u120 Z2792 120)⟩,⟨⟨Z500,Z4033,Z500,Z500⟩,(R u57 Z1244 57),(R Z2193 u171 171),(R u57 Z3015 57)⟩,⟨⟨(R u7 Z722 7),Z4142,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1446 u124 124),Z2392,Z3325⟩,⟨Z894,Z1659,Z2607,Z3753⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
