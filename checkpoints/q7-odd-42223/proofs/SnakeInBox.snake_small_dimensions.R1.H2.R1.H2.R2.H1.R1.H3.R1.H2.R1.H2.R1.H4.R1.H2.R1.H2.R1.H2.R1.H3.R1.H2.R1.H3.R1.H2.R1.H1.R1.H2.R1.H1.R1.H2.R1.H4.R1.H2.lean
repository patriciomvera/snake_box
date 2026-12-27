import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080701492) (lf 155653) (lf 155653)) (lf 88253503491431971867082756) (lf 127008023060679) (lf 9076870068535266394278)) (node (node (lf 918828891648401540) (lf 13087604776) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118009301034123400) (lf 1712335) (lf 17114718439)) (node (node (lf 47830433718291) (lf 1695939) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766673) (lf 6510288921) (lf 8523833435)) (node (lf 14966579355) (lf 4362575917) (lf 436900847076180048) (lf 3227943))) (node (node (node (lf 4630814725) (lf 14362001415) (lf 4630814725) (lf 4630814725)) (lf 125906229502117) (lf 114912455614601) (lf 15638257893)) (node (node (lf 1302663) (lf 11543371820) (lf 1302663) (lf 1302663)) (lf 59927477723149) (lf 14027399313) (lf 1153052362330144944)) (node (node (lf 6715326495144419672198) (lf 117661166649416) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482931) (lf 14967087323) (lf 69827176611950)) (node (lf 106113677910173) (lf 2089119) (lf 6913040483) (lf 3178821))) (node (node (node (lf 1368199) (lf 10201096216) (lf 1368199) (lf 1368199)) (lf 100616656707747) (lf 1695949) (lf 16040960235)) (node (node (lf 10805715085) (lf 117659824472116) (lf 10805715085) (lf 10805715085)) (lf 3288719399) (lf 48384216547396) (lf 2056439)) (node (node (lf 14564139161) (lf 17047347326) (lf 14564139161) (lf 14564139161)) (lf 1499191) (lf 12839366271999406669900) (lf 3227907)) (node (lf 8265006124671624741008) (lf 1153027619828400288) (lf 59930430971941) (lf 3211601))) (node (node (node (lf 110512261111941) (lf 1278019) (lf 110512261111941) (lf 110512261111941)) (lf 57727112241189) (lf 7315628109) (lf 15906726061)) (node (node (lf 14161240211) (lf 139650191573046) (lf 14161240211) (lf 14161240211)) (lf 35737416622121) (lf 48934106603593) (lf 8523800663)) (node (lf 121506572230797) (lf 106115288719513) (lf 105785658223678075989245982) (lf 3326223)) (node (lf 24741763391523) (lf 55531042086981) (lf 61029942616103) (lf 3260783)))) (node (node (node (node (lf 1204357) (lf 12886007872) (lf 1204357) (lf 1204357)) (lf 99517145063587) (lf 1646665) (lf 9076870067985174806694)) (node (node (lf 385041) (lf 11274977320) (lf 385041) (lf 385041)) (lf 11745468587) (lf 1712209) (lf 131407411994799)) (node (node (lf 47832446984211) (lf 14362894422) (lf 47832446984211) (lf 47832446984211)) (lf 12953460905) (lf 119311441666201) (lf 2056427)) (node (lf 1318945) (lf 1581231) (lf 123710025212121) (lf 3178801))) (node (node (node (lf 1155205) (lf 15301640199) (lf 1155205) (lf 1155205)) (lf 1368103) (lf 8560262142083443769540) (lf 15638257833)) (node (node (lf 1695919) (lf 123156845821996) (lf 1695919) (lf 1695919)) (lf 95119232770189) (lf 6107603027) (lf 1153051262549885104)) (node (node (lf 48380659310614) (lf 139651399532616) (lf 48380659310614) (lf 48380659310614)) (lf 12282388643) (lf 14967070931) (lf 17249067255)) (node (lf 123708011454623) (lf 1581121) (lf 6913024035) (lf 3211591))) (node (node (node (lf 40133852209157) (lf 13892780056) (lf 40133852209157) (lf 40133852209157)) (lf 127005875314855) (lf 1794255) (lf 16040943843)) (node (node (lf 11879456905) (lf 139650057355316) (lf 11879456905) (lf 11879456905)) (lf 11879702695) (lf 4353854988144777773126) (lf 2056419)) (node (node (lf 155037179559963) (lf 15435874388) (lf 155037179559963) (lf 155037179559963)) (lf 64874877435926) (lf 123160135155868) (lf 3293443)) (node (lf 2886000675) (lf 680003) (lf 486445941139456036) (lf 3277149))) (node (node (node (lf 110512261243017) (lf 1695900) (lf 110512261243017) (lf 110512261243017)) (lf 216195324652584968) (lf 14832738501) (lf 15906480301)) (node (node (lf 10537345157) (lf 12885549120) (lf 10537345157) (lf 10537345157)) (lf 35737416572945) (lf 53332287348761) (lf 7986667575)) (node (lf 990879889489084556) (lf 101716973658265) (lf 140202833862871) (lf 3326231)) (node (lf 55528357404707) (lf 125907840344261) (lf 4353927054535982596166) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 1597575) (lf 1335431) (lf 1335431)) (lf 125906229436579) (lf 44535120437257) (lf 57731273498665)) (node (node (lf 385055) (lf 126455112319016) (lf 385055) (lf 385055)) (lf 15771984035) (lf 12396576851988690042896) (lf 16040960209)) (node (node (lf 84023517546408279781031942) (lf 15302418532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1466419) (lf 119311374549144) (lf 8255152189)) (node (lf 35736342700049) (lf 12953510047) (lf 141302345441441) (lf 3309873))) (node (node (node (lf 13221798021) (lf 17046683655) (lf 13221798021) (lf 13221798021)) (lf 56628003282983) (lf 8560262142083443769480) (lf 128108474212521)) (node (node (lf 2214731785) (lf 100067638165556) (lf 2214731785) (lf 2214731785)) (lf 130304007577741) (lf 14698602707) (lf 974899)) (node (node (lf 10805780631) (lf 14362992726) (lf 10805780631) (lf 10805780631)) (lf 1482805) (lf 9224371956933029675162) (lf 17249067233)) (node (lf 106113677893777) (lf 4362469408) (lf 15369789603) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 125354526933016) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 1925339) (lf 7315742821)) (node (node (lf 7674638256168252833928) (lf 109963377180726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433771) (lf 9076798002144061571270) (lf 1728691)) (node (node (lf 14698127515) (lf 126458199326806) (lf 14698127515) (lf 14698127515)) (lf 12416639127) (lf 53332690034775) (lf 3211529)) (node (lf 11208532131) (lf 1728707) (lf 130307497435301) (lf 3318163))) (node (node (node (lf 95117487743109) (lf 15302099044) (lf 95117487743109) (lf 95117487743109)) (lf 468400752277372936) (lf 14832738445) (lf 69826438324327)) (node (node (lf 85772108710020) (lf 123158187999296) (lf 85772108710020) (lf 85772108710020)) (lf 106114751783085) (lf 53332287332425) (lf 16577781975)) (node (lf 2080595991) (lf 864792845495894168) (lf 8265145767599913156766) (lf 3244321)) (node (lf 55528357437477) (lf 918844288368394372) (lf 4353927053985891008550) (lf 10201653272)))) (node (node (node (node (lf 873787397950718084) (lf 1105999) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517145063557) (lf 3837319128084159971336) (lf 7047258185)) (node (node (lf 1187975) (lf 105564659515436) (lf 1187975) (lf 1187975)) (lf 33538393350181) (lf 123709085556881) (lf 17248919729)) (node (node (lf 118208171548823) (lf 17047249022) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 6241869907) (lf 8188035132)) (node (lf 10625612834976808763408) (lf 1499311) (lf 9445746397716005126304) (lf 3277117))) (node (node (node (lf 319495) (lf 94568200896536) (lf 319495) (lf 319495)) (lf 56628540203047) (lf 745551) (lf 7449976939)) (node (node (lf 5436088337) (lf 109963242962996) (lf 5436088337) (lf 5436088337)) (lf 1062946280693907596) (lf 51132995625029) (lf 811091)) (node (node (lf 119307280507017) (lf 15302516836) (lf 119307280507017) (lf 119307280507017)) (lf 4026966052) (lf 6241869909) (lf 141304291655872)) (node (lf 123705863905425) (lf 17248559289) (lf 8634112179769926238370) (lf 3260747))) (node (node (node (lf 79791760605864921497911300) (lf 11544002604) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8486322024707295297670) (lf 6241787981) (lf 7315693613)) (node (node (lf 369322658980085779) (lf 117659958689846) (lf 369322658980085779) (lf 369322658980085779)) (lf 1958063) (lf 9076798002144061472918) (lf 974951)) (node (node (lf 981871590655615122) (lf 139653010145376) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719541) (lf 69825364451415) (lf 3211535)) (node (lf 12013854883) (lf 55530505183301) (lf 1044961022799544484) (lf 3178861))) (node (node (node (lf 95118293049477) (lf 98967321215016) (lf 95118293049477) (lf 95118293049477)) (lf 6789194545579406164104) (lf 663631) (lf 13503516619794991923246)) (node (node (lf 98966516727940) (lf 13422362691) (lf 98966516727940) (lf 98966516727940)) (lf 12953460911) (lf 48933972287513) (lf 1040507)) (node (lf 10805829783) (lf 2056363) (lf 1843297) (lf 3178789)) (node (lf 29140078338053) (lf 56630687899719) (lf 135805726941383) (lf 11275395112))))) (node (node (node (node (node (lf 286725) (lf 12214255623) (lf 286725) (lf 286725)) (lf 88255274378863047984037892) (lf 7896134315035445444742) (lf 8781695141208057757862)) (node (node (lf 918828892453707908) (lf 109962437656616) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560118009301034107016) (lf 1695943) (lf 16040911023)) (node (node (lf 30238650343447) (lf 688195) (lf 30238650343447) (lf 30238650343447)) (lf 12953460909) (lf 5973286937) (lf 17114816747)) (node (lf 1302679) (lf 4094074925) (lf 436900847076180000) (lf 3309863))) (node (node (node (lf 9463472261) (lf 14362402902) (lf 9463472261) (lf 9463472261)) (lf 125905692565637) (lf 128107668906183) (lf 128108608659657)) (node (node (lf 1433735) (lf 13892943916) (lf 1433735) (lf 1433735)) (lf 3984766962290204688396) (lf 15101206673) (lf 1071986469257216176)) (node (node (lf 7895918115861830975622) (lf 123158724870216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148170915) (lf 14832853203) (lf 69827176611934)) (node (lf 123705863954589) (lf 17114259631) (lf 7181475939) (lf 3195205))) (node (node (node (lf 1630343) (lf 13087473688) (lf 1630343) (lf 1630343)) (lf 127004935774371) (lf 1679555) (lf 15906726115)) (node (node (lf 11879456909) (lf 123157382692916) (lf 11879456909) (lf 11879456909)) (lf 7449485359) (lf 50583441154116) (lf 2023651)) (node (node (lf 101715631349897) (lf 14362001492) (lf 101715631349897) (lf 101715631349897)) (lf 30239992635415) (lf 123709890977949) (lf 3252619)) (node (lf 1335331) (lf 1597507) (lf 57731139018789) (lf 3342673))) (node (node (node (lf 92919001391241) (lf 1597596) (lf 92919001391241) (lf 92919001391241)) (lf 26940786663433) (lf 14027432133) (lf 130307900350637)) (node (node (lf 10537345171) (lf 12885450816) (lf 10537345171) (lf 10537345171)) (lf 35737416605737) (lf 5973401685) (lf 8523800631)) (node (lf 10805813389) (lf 101717107875993) (lf 123710025195735) (lf 3211543)) (node (lf 29139809902627) (lf 55531042021381) (lf 61029808365607) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 548871) (lf 1335429) (lf 1335429)) (lf 125905424130211) (lf 44535120453701) (lf 1908841)) (node (node (lf 647185) (lf 117659019165736) (lf 647185) (lf 647185)) (lf 11611234467) (lf 53331750395977) (lf 9372022478413690945710)) (node (node (lf 47832447049751) (lf 15033172035) (lf 47832447049751) (lf 47832447049751)) (lf 11879653521) (lf 123709622395033) (lf 2056411)) (node (lf 35736342749209) (lf 1581215) (lf 123710025212113) (lf 3211569))) (node (node (node (lf 13221601413) (lf 15301927012) (lf 13221601413) (lf 13221601413)) (lf 30239321546787) (lf 7969930299079227113608) (lf 128108608430249)) (node (node (lf 927837191354318982) (lf 125355869110316) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739125925) (lf 5704933395) (lf 1007735)) (node (node (lf 48380189523976) (lf 688207) (lf 48380189523976) (lf 48380189523976)) (lf 12282388627) (lf 16846151899) (lf 17249067231)) (node (lf 88521223381137) (lf 35738221944865) (lf 106993846205060452603936802) (lf 3227975))) (node (node (node (lf 40134925950981) (lf 10201235480) (lf 40134925950981) (lf 40134925950981)) (lf 100617059360931) (lf 1925327) (lf 16040943787)) (node (node (lf 11879587985) (lf 105565330604086) (lf 11879587985) (lf 11879587985)) (lf 1450159) (lf 4353854988144777773078) (lf 2056403)) (node (node (lf 10671595675) (lf 17046683732) (lf 10671595675) (lf 10671595675)) (lf 531454995955236886) (lf 121510666272924) (lf 3326211)) (node (lf 3422871587) (lf 811075) (lf 468429893160960036) (lf 3211615))) (node (node (node (lf 6198790635083801870468) (lf 1278036) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 468400752277372964) (lf 15906480325) (lf 130307497500845)) (node (node (lf 12147990681) (lf 13893107776) (lf 12147990681) (lf 12147990681)) (lf 11215841098488869093392) (lf 5973401673) (lf 17114783975)) (node (lf 1302559) (lf 106115288604825) (lf 123710025162911) (lf 3277083)) (node (lf 55528894275619) (lf 112713432342661) (lf 4353927054535982596134) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 13422362631) (lf 1335443) (lf 1335443)) (lf 99517413531813) (lf 3837319128084159971396) (lf 7047274569)) (node (node (lf 647199) (lf 139649252048936) (lf 647199) (lf 647199)) (lf 1053937981860438178) (lf 12396644407632502292496) (lf 16040960177)) (node (node (lf 100615582834835) (lf 15435874371) (lf 100615582834835) (lf 100615582834835)) (lf 3691421747) (lf 123159866572952) (lf 7315628093)) (node (lf 53328528744465) (lf 17114341559) (lf 9445746397716005191888) (lf 3277107))) (node (node (node (lf 1105927) (lf 17046757502) (lf 1105927) (lf 1105927)) (lf 56628540153895) (lf 8560262142083443753096) (lf 15638012073)) (node (node (lf 3288473609) (lf 105565196386356) (lf 3288473609) (lf 3288473609)) (lf 130303739076749) (lf 14430134419) (lf 1007715)) (node (node (lf 10268893321) (lf 15033172047) (lf 10268893321) (lf 10268893321)) (lf 32988906012708) (lf 1810525) (lf 17249067201)) (node (lf 123705863938193) (lf 35738154827808) (lf 15772475619) (lf 3162443))) (node (node (node (lf 40134926082057) (lf 126454038577176) (lf 40134926082057) (lf 40134926082057)) (lf 6715398561535624495238) (lf 1053962173398220994) (lf 59930565189677)) (node (node (lf 1204243) (lf 12214460470) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 8191327264458147414166) (lf 1126035161941164210)) (node (node (lf 10671579283) (lf 139652339056726) (lf 10671579283) (lf 10671579283)) (lf 12282388647) (lf 69825498701915) (lf 3227913)) (node (lf 11476967587) (lf 1859779) (lf 1062977070778040516) (lf 3342687))) (node (node (node (lf 95118293082253) (lf 15436316774) (lf 95118293082253) (lf 95118293082253)) (lf 468400752277356552) (lf 15906480269) (lf 69826438324271)) (node (node (lf 98966516727954) (lf 125357211287616) (lf 98966516727954) (lf 98966516727954)) (lf 11879702701) (lf 6510288981) (lf 16577781943)) (node (lf 6375596059) (lf 864792845361676440) (lf 9371954918371161129118) (lf 3277089)) (node (lf 29139809902597) (lf 1026930679425286276) (lf 135805324288167) (lf 1277959)))) (node (node (node (node (lf 1089541) (lf 1695879) (lf 1089541) (lf 1089541)) (lf 125906229469349) (lf 3837319128084159954952) (lf 7047258153)) (node (node (lf 1302673) (lf 11543273516) (lf 1302673) (lf 1302673)) (lf 59926672416805) (lf 14027432081) (lf 17248886993)) (node (node (lf 118209782161559) (lf 13422420040) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 8255152219) (lf 7248511036)) (node (lf 10625756950164884619280) (lf 1499295) (lf 9445746397715736690848) (lf 3309885))) (node (node (node (lf 581639) (lf 98966247473176) (lf 581639) (lf 581639)) (lf 88858040197222780681601030) (lf 876623) (lf 7315742819)) (node (node (lf 5436219409) (lf 12080242740) (lf 5436219409) (lf 5436219409)) (lf 1062944631225090188) (lf 51133264076869) (lf 811059)) (node (node (lf 10805780617) (lf 15435874383) (lf 10805780617) (lf 10805780617)) (lf 12416622771) (lf 6510321749) (lf 3162371)) (node (lf 123708011454617) (lf 17248559281) (lf 1876069) (lf 3293515))) (node (node (node (lf 92918464454789) (lf 12080873524) (lf 92918464454789) (lf 92918464454789)) (lf 1384489) (lf 7315529805) (lf 7315497005)) (node (node (lf 1237139) (lf 123157516910646) (lf 1237139) (lf 1237139)) (lf 1450033) (lf 9076798001593970114710) (lf 974935)) (node (node (lf 10805813403) (lf 126459138850916) (lf 10805813403) (lf 10805813403)) (lf 101717107974313) (lf 69825364418591) (lf 3244303)) (node (lf 15235113123) (lf 55531042054213) (lf 1062975421309026468) (lf 3260781))) (node (node (node (lf 112711552835717) (lf 100066832859176) (lf 112711552835717) (lf 112711552835717)) (lf 8560118009301034123428) (lf 647239) (lf 13503584176538449985582)) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 5973385241) (lf 1007723)) (node (lf 1319071) (lf 137450900242586) (lf 53332690051153) (lf 3195173)) (node (lf 55528894341157) (lf 98530627489893313900199942) (lf 135805726941351) (lf 11543085063))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12214919222) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274414894044026257412) (lf 8486430125394151096454) (lf 9076843046387410583718)) (node (node (lf 139271) (lf 11274936360) (lf 139271) (lf 139271)) (lf 1342130966025822242) (lf 1827023) (lf 17114718383)) (node (node (lf 47830836387863) (lf 1597524) (lf 47830836387863) (lf 47830836387863)) (lf 11879686289) (lf 123709622509769) (lf 17114816731)) (node (lf 14966579351) (lf 1423172670715232300) (lf 436900846807679008) (lf 3326247))) (node (node (node (lf 1122437) (lf 15033171975) (lf 1122437) (lf 1122437)) (lf 125906229436549) (lf 128107668971721) (lf 128108608659625)) (node (node (lf 1433759) (lf 11543412780) (lf 1433759) (lf 1433759)) (lf 97318390292621) (lf 1728595) (lf 1153052362329948336)) (node (node (lf 1253401) (lf 125357748158536) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 16846135515) (lf 69827176546398)) (node (lf 106113677910169) (lf 17114259615) (lf 6778806307) (lf 3227973))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 1794253) (lf 16846266603)) (node (node (lf 14026940557) (lf 125356405981236) (lf 14026940557) (lf 14026940557)) (lf 7449468967) (lf 1761367) (lf 2023635)) (node (node (lf 7969822190145161576584) (lf 15033172052) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 30239925518358) (lf 123709890863261) (lf 3260675)) (node (lf 2617548835) (lf 565315) (lf 59930162274341) (lf 3227987))) (node (node (node (lf 110511187435657) (lf 13423050824) (lf 110511187435657) (lf 110511187435657)) (lf 57727112241161) (lf 14832771277) (lf 15906676941)) (node (node (lf 12147957907) (lf 13087801408) (lf 12147957907) (lf 12147957907)) (lf 26941055115281) (lf 48934106603545) (lf 7986798679)) (node (lf 14832378013) (lf 106115288703145) (lf 140202833862875) (lf 3227927)) (node (lf 55528088969251) (lf 97926090784102505085681668) (lf 56631493189671) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 1597447) (lf 1597573) (lf 1597573)) (lf 99517413499043) (lf 40136939708425) (lf 7047274597)) (node (node (lf 253959) (lf 123156577386536) (lf 253959) (lf 253959)) (lf 15772000427) (lf 53331750395921) (lf 16040960233)) (node (node (lf 84022336846697872777953286) (lf 15033983072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12953460881) (lf 123159866687688) (lf 8255283293)) (node (lf 53328528793625) (lf 2089153) (lf 141302345474265) (lf 3244337))) (node (node (node (lf 1351813) (lf 15435874311) (lf 1351813) (lf 1351813)) (lf 56627600613411) (lf 8560226109437932765320) (lf 15638241481)) (node (node (lf 1187857) (lf 126455380754476) (lf 1187857) (lf 1187857)) (lf 130303739125901) (lf 6107619411) (lf 974947)) (node (node (lf 396334361072549896) (lf 1695828) (lf 396334361072549896) (lf 396334361072549896)) (lf 1466531) (lf 14967070875) (lf 17114718431)) (node (lf 106113677893785) (lf 4362567728) (lf 15504023779) (lf 3260743))) (node (node (node (lf 22541666230281) (lf 117657945423896) (lf 22541666230281) (lf 22541666230281)) (lf 127005338427555) (lf 1794243) (lf 9224444023324234498218)) (node (node (lf 14027071633) (lf 12214362166) (lf 14027071633) (lf 14027071633)) (lf 16040468655) (lf 4353827965996922093590) (lf 1859795)) (node (node (lf 120407194837147) (lf 123159664394326) (lf 120407194837147) (lf 120407194837147)) (lf 64874877337622) (lf 123160135041180) (lf 3350935)) (node (lf 3422904355) (lf 1614019) (lf 486444291670442020) (lf 3244383))) (node (node (node (lf 7379382255801213173892) (lf 14362574934) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3837138962656239321096) (lf 13758931085) (lf 1067481769849749676)) (node (node (lf 12147957893) (lf 12885590080) (lf 12147957893) (lf 12147957893)) (lf 11215908654132681342992) (lf 48934106505241) (lf 17114783959)) (node (lf 2214846487) (lf 864792845495992472) (lf 140202833862815) (lf 3178785)) (node (lf 29140078370853) (lf 125907571875973) (lf 4353900032388126785574) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 13422878792) (lf 1597587) (lf 1597587)) (lf 95119098552453) (lf 3246987285079943315464) (lf 7047274537)) (node (node (lf 647215) (lf 98967589650476) (lf 647215) (lf 647215)) (lf 1417261) (lf 14027432137) (lf 16040927441)) (node (node (lf 118207768879251) (lf 15436636262) (lf 118207768879251) (lf 118207768879251)) (lf 3557187619) (lf 1794139) (lf 8188166236)) (node (lf 53330676293657) (lf 17114341551) (lf 8302034753247350751392) (lf 3195197))) (node (node (node (lf 73735) (lf 10470227992) (lf 73735) (lf 73735)) (lf 30239724199971) (lf 647245) (lf 1049465172316979368)) (node (node (lf 5435957257) (lf 12080144436) (lf 5435957257) (lf 5435957257)) (lf 792728653582860428) (lf 14698569875) (lf 1007699)) (node (node (lf 12416393367) (lf 15034081376) (lf 12416393367) (lf 12416393367)) (lf 4026966066) (lf 53332555817045) (lf 141304358772929)) (node (lf 123708011454621) (lf 12953526449) (lf 15504007331) (lf 3195211))) (node (node (node (lf 79790579942186610048679940) (lf 139648178307096) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8486285992611741450374) (lf 1679437) (lf 7315742765)) (node (node (lf 3422740499) (lf 13893025846) (lf 3422740499) (lf 3422740499)) (lf 1433767) (lf 9076798002144061571222) (lf 2023543)) (node (node (lf 14698143899) (lf 125359358771296) (lf 14698143899) (lf 14698143899)) (lf 12282290327) (lf 69825498701911) (lf 3326217)) (node (lf 15235063971) (lf 1613893) (lf 1062977070778040484) (lf 3195235))) (node (node (node (lf 112710479126669) (lf 17046929534) (lf 112710479126669) (lf 112710479126669)) (lf 101716168335497) (lf 8707854109071898083468) (lf 69826438291503)) (node (node (lf 98966248243332) (lf 126456722931776) (lf 98966248243332) (lf 98966248243332)) (lf 106114751783081) (lf 53332287332377) (lf 16577650871)) (node (lf 6375596055) (lf 1466523) (lf 9371954918370892693662) (lf 3293473)) (node (lf 55528894308389) (lf 1026932878448541828) (lf 131407143526599) (lf 1278087)))) (node (node (node (node (lf 2483101701) (lf 688135) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 114912455614661) (lf 57731139051561)) (node (node (lf 1433745) (lf 13087637548) (lf 1433745) (lf 1433745)) (lf 59927477755949) (lf 15101206729) (lf 17248886961)) (node (node (lf 118209782145171) (lf 13893173320) (lf 118209782145171) (lf 118209782145171)) (lf 11289650596080848748562) (lf 6376087635) (lf 2089087)) (node (lf 10625756967207516225552) (lf 2089143) (lf 9445746396616225063072) (lf 3326269))) (node (node (node (lf 1122439) (lf 100065759117336) (lf 1122439) (lf 1122439)) (lf 88859811084653856798556166) (lf 876611) (lf 7449960547)) (node (node (lf 2951695242168969035784) (lf 13893009460) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1062946280693858444) (lf 414379549934633028) (lf 679987)) (node (node (lf 12416393353) (lf 15436734566) (lf 12416393353) (lf 12416393353)) (lf 12416622757) (lf 6510321741) (lf 3187075)) (node (lf 123708011454609) (lf 141300197695665) (lf 59930162520101) (lf 3342667))) (node (node (node (lf 92919001325701) (lf 12215091254) (lf 92919001325701) (lf 92919001325701)) (lf 26940786663461) (lf 6241755205) (lf 13429720636300764741676)) (node (node (lf 1269907) (lf 125356540198966) (lf 1269907) (lf 1269907)) (lf 26941189365801) (lf 1777753) (lf 974903)) (node (node (lf 10537361549) (lf 139653278580836) (lf 10537361549) (lf 10537361549)) (lf 101717107974297) (lf 105784551419033653416149022) (lf 3260687)) (node (lf 8338730055520019054755) (lf 46734143692805) (lf 1062977070777794724) (lf 3211631))) (node (node (node (lf 112711552966797) (lf 105564391079976) (lf 112711552966797) (lf 112711552966797)) (lf 8560081976655523119240) (lf 778319) (lf 16040943847)) (node (node (lf 17044108140563) (lf 1695811) (lf 17044108140563) (lf 17044108140563)) (lf 97318390276241) (lf 6510288969) (lf 1007707)) (node (lf 14966595743) (lf 35738221977645) (lf 53332690051105) (lf 3309861)) (node (lf 55528357404677) (lf 98531217785703672605851654) (lf 131407143297191) (lf 11543830572))))) (node (node (node (node (node (lf 1106053) (lf 12885426183) (lf 1106053) (lf 1106053)) (lf 95119098552483) (lf 8486466157489704943750) (lf 9076870068535266164902)) (node (node (lf 253969) (lf 13892911144) (lf 253969) (lf 253969)) (lf 1342130966160039970) (lf 1958095) (lf 140203773485287)) (node (node (lf 47832447000599) (lf 14362001475) (lf 47832447000599) (lf 47832447000599)) (lf 106114751733905) (lf 123709622509721) (lf 2089211)) (node (lf 1826975) (lf 1581239) (lf 436899747296051232) (lf 3309867))) (node (node (node (lf 13221568645) (lf 15033491552) (lf 13221568645) (lf 13221568645)) (lf 8412526037914533249156) (lf 128107668906121) (lf 15638257865)) (node (node (lf 1695903) (lf 117659287601196) (lf 1695903) (lf 1695903)) (lf 130304007577771) (lf 5839167571) (lf 1153052362061512880)) (node (node (lf 18143619768329) (lf 126457259802696) (lf 18143619768329) (lf 18143619768329)) (lf 1499315) (lf 14832853147) (lf 69826908110942)) (node (lf 123705863954585) (lf 1144019870683611294) (lf 7181492323) (lf 3342661))) (node (node (node (lf 22541666164741) (lf 10201194520) (lf 22541666164741) (lf 22541666164741)) (lf 127005338443943) (lf 1925325) (lf 15906726059)) (node (node (lf 10805715081) (lf 126455917625396) (lf 10805715081) (lf 10805715081)) (lf 495422350444281894) (lf 52232641372183) (lf 2023603)) (node (node (lf 1269787) (lf 15301640276) (lf 1269787) (lf 1269787)) (lf 64874877435942) (lf 123160135155916) (lf 3285391)) (node (lf 2885984291) (lf 581699) (lf 486445941139456068) (lf 3277139))) (node (node (node (lf 110512261177481) (lf 1278031) (lf 110512261177481) (lf 110512261177481)) (lf 26940786647049) (lf 15906513101) (lf 15906676909)) (node (node (lf 12147990675) (lf 109964048269376) (lf 12147990675) (lf 12147990675)) (lf 35737416605713) (lf 6510288983) (lf 7986798647)) (node (lf 14832345229) (lf 106115288703129) (lf 123710025195679) (lf 3277079)) (node (lf 29140078338083) (lf 97926681079912863791333380) (lf 61029808136231) (lf 3342703)))) (node (node (node (node (lf 1204359) (lf 1105987) (lf 1204359) (lf 1204359)) (lf 125905692565667) (lf 57729259986953) (lf 57731273498697)) (node (node (lf 385031) (lf 125355600674856) (lf 385031) (lf 385031)) (lf 11745452195) (lf 53331750363153) (lf 17248936173)) (node (node (lf 84023517438318590189256710) (lf 15301640259) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7084346957107568115856) (lf 123159866687640) (lf 8255283261)) (node (lf 53330676293663) (lf 12953510063) (lf 141302345474257) (lf 3260721))) (node (node (node (lf 1613957) (lf 15436144742) (lf 1613957) (lf 1613957)) (lf 30239724216359) (lf 8560262138234951729288) (lf 15638241449)) (node (node (lf 2214731789) (lf 139649520484396) (lf 2214731789) (lf 2214731789)) (lf 97318390243469) (lf 102157552558725185994768402) (lf 974931)) (node (node (lf 48380659310600) (lf 14362001487) (lf 48380659310600) (lf 48380659310600)) (lf 1466515) (lf 14698569883) (lf 9445881521099734106334)) (node (lf 123705863938201) (lf 4362567712) (lf 15772459235) (lf 3293511))) (node (node (node (lf 40133852274697) (lf 123155503644696) (lf 40133852274697) (lf 40133852274697)) (lf 127005875298467) (lf 1925315) (lf 1941613)) (node (node (lf 14027202705) (lf 13087719478) (lf 14027202705) (lf 14027202705)) (lf 11745452199) (lf 119311441748167) (lf 1859763)) (node (node (lf 10537361555) (lf 125358687682646) (lf 10537361555) (lf 10537361555)) (lf 12416639143) (lf 1826911) (lf 3178761)) (node (lf 3615787041520735256611) (lf 1630403) (lf 486445941139210276) (lf 3277151))) (node (node (node (lf 7379454317793297612932) (lf 15033663584) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 468396903785332744) (lf 15906611405) (lf 1957999)) (node (node (lf 12147990661) (lf 117660629778496) (lf 12147990661) (lf 12147990661)) (lf 97318524526761) (lf 5973401625) (lf 17114783927)) (node (lf 6375612447) (lf 833265998702641304) (lf 140202699612375) (lf 3211553)) (node (lf 24741763391493) (lf 1026932878649893058) (lf 4353927054535982366758) (lf 10200743943)))) (node (node (node (node (lf 1597603) (lf 1695751) (lf 1597603) (lf 1597603)) (lf 125905692598437) (lf 3837319124235667931144) (lf 57731273269289)) (node (node (lf 9961593105864873607174) (lf 100067101294636) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 33538124898341) (lf 15101206733) (lf 17248919785)) (node (node (lf 100615985504407) (lf 17046683715) (lf 100615985504407) (lf 100615985504407)) (lf 3557187603) (lf 6376104027) (lf 8188166204)) (node (lf 53330676293649) (lf 17114341535) (lf 9445746397716005191840) (lf 3244349))) (node (node (node (lf 188423) (lf 92369177608216) (lf 188423) (lf 188423)) (lf 56628540137507) (lf 745549) (lf 1925227)) (node (node (lf 3288604689) (lf 13087703092) (lf 3288604689) (lf 3288604689)) (lf 1062946280693907620) (lf 981902380672499858) (lf 1007667)) (node (node (lf 14563877015) (lf 15301640271) (lf 14563877015) (lf 14563877015)) (lf 3557179428) (lf 6510321755) (lf 17248821441)) (node (lf 106113677861009) (lf 12953526433) (lf 15772442787) (lf 3244363))) (node (node (node (lf 79791760533807327459983364) (lf 11275567144) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486322024707362447494) (lf 5436448837) (lf 7315693645)) (node (node (lf 5570224147) (lf 12214501430) (lf 5570224147) (lf 5570224147)) (lf 16040452263) (lf 9076770979996205891734) (lf 1040503)) (node (node (lf 14698111123) (lf 126458870415456) (lf 14698111123) (lf 14698111123)) (lf 9076626847213796245654) (lf 69825498701855) (lf 3162383)) (node (lf 11476983971) (lf 46734412161093) (lf 8707908163813707907236) (lf 3228003))) (node (node (node (lf 112711552868493) (lf 94569274638376) (lf 112711552868493) (lf 112711552868493)) (lf 101716705222793) (lf 1695823) (lf 13503584176538450182222)) (node (node (lf 98966516678788) (lf 139650862661696) (lf 98966516678788) (lf 98966516678788)) (lf 11879702697) (lf 5973385289) (lf 2056315)) (node (lf 423355959239458838) (lf 1400987) (lf 9371950412022486253726) (lf 3326241)) (node (lf 55528088969221) (lf 1630279) (lf 131407143526567) (lf 11274616839)))) (node (node (node (node (lf 4630585349) (lf 1106004) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 119311039013063) (lf 7047028777)) (node (node (lf 1695889) (lf 109962706092076) (lf 1695889) (lf 1695889)) (lf 59927477723173) (lf 123709085524113) (lf 1153052362330144976)) (node (node (lf 118209782210711) (lf 13422461000) (lf 118209782210711) (lf 118209782210711)) (lf 12282405043) (lf 8255168603) (lf 572024230805094494)) (node (lf 88521357631641) (lf 2089135) (lf 1859683) (lf 3350935))) (node (node (node (lf 1237127) (lf 105563317338136) (lf 1237127) (lf 1237127)) (lf 88859811120685952352403462) (lf 12175328519692063703106) (lf 4501501009324950700074)) (node (node (lf 9731940489) (lf 12080283700) (lf 9731940489) (lf 9731940489)) (lf 1433647) (lf 50583441154130) (lf 549504032302579762)) (node (node (lf 14563877001) (lf 17046683727) (lf 14563877001) (lf 14563877001)) (lf 101167217918116) (lf 6241820749) (lf 3195139)) (node (lf 8264866511433774596240) (lf 141300197630113) (lf 59930430971973) (lf 3178833))) (node (node (node (lf 110511187370117) (lf 12886179904) (lf 110511187370117) (lf 110511187370117)) (lf 22542605918217) (lf 7315497029) (lf 15906726117)) (node (node (lf 1728659) (lf 126456051843126) (lf 1728659) (lf 1728659)) (lf 35737416622125) (lf 53332287348821) (lf 8523800679)) (node (node (lf 14832345243) (lf 139653412798566) (lf 14832345243) (lf 14832345243)) (lf 106115288719529) (lf 105785658228184424664121374) (lf 3293455)) (node (lf 1351717) (lf 55530236715013) (lf 1892455) (lf 3244399))) (node (node (node (lf 918820095555379332) (lf 11274838056) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118005452542083208) (lf 909391) (lf 17114718443)) (node (node (lf 30238247673875) (lf 1597519) (lf 30238247673875) (lf 30238247673875)) (lf 11879686313) (lf 53332287234073) (lf 8523833451)) (node (lf 1302683) (lf 4362575925) (lf 53332689952801) (lf 3211559)) (node (lf 55528894275589) (lf 98531217821735768159698950) (lf 9076870068535266394310) (lf 12080021511))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25864a284e71285 0x258e27384fd1241 0x259626586bd0691 0x8cc2f586bb068d) (w 0x113e227801892cf 0x25a631482490501 0x25ae10482190031 0x25b60d981a30155)) (q (w 0x18d24b7c3770571 0x25c615e82130442 0xbac3ab87eb0f11 0x25ce05b8789812e) (w 0xdea4bac3a10155 0xdac1e0497782a2 0x143a6874a92f3 0x128c18586a692f7))) (q (q (w 0x25fe16d83ac92fb 0xa0414181d104b1 0x1d043f487b69303 0x12fa4c1c005087e) (w 0xc4c19a49858a66 0x262625884da930f 0x1d0e00287430e81 0x25c39f87ed0eb1)) (q (w 0x7c42e4498b800a 0x1b4a4c7c5a1131b 0x1cc15e4991896a 0x265625185989327) (w 0xcca4cbc195075d 0x1b9c4b3499983ea 0x199c11085d492cf 0x26761ea84c09337)))) (q (q (q (w 0xc2405580631301 0xd1a4c0c36b072e 0x75c12c499f8466 0x268e1bf83349343) (w 0x26961c181fb0665 0xcca4d3c07301a1 0x1d343b049a983da 0x1d863d8874d812e)) (q (w 0x193c4d5c5330e35 0x26be3178924935b 0x1b9c2f586bb0695 0x41c27781289363) (w 0x1d5c3f5874e9367 0x21924dac09700b2 0x26e642289b781d6 0x249a4c0c3931301))) (q (q (w 0x6e405549bb8c2a 0x26fe190833e937b 0x15144e0c54308a5 0xaf406286a89387) (w 0x17aa4e2c667060a 0xcac00c49c78466 0x16b431286009393 0x8cc30a826a9397)) (q (w 0xd5c0c18122939b 0x1d643f687b4939f 0x9fa4e8c097087e 0x274e31883690436) (w 0x23124d7c9af1105 0x20544b549d58c5a 0x24b4055496b91f6 0x127421849d7903e))))) (q (q (q (q (w 0x2416482801893b3 0x276e1b4836b1165 0x22524eec2131155 0x9fc13e836905fe) (w 0x85c318827c93bf 0xbfc184889893c3 0x84c1b2827893c7 0x1cdc35449e585f6)) (q (w 0x199c18189e7893a 0x27ae25384c093d3 0x118c1fa49ed89c6 0xcfa4f7c431085e) (w 0x82419f49f18646 0xbd617a80aa93e7 0x27d624084830861 0xb2c4fbc17b0155))) (q (q (w 0x27ee1c580aa93f3 0xad415b847300fd 0x27fe189833693fb 0x28061e683cf085d) (w 0x18342e54a038032 0xca41ab4a058b42 0x84c1414a078482 0x196438b4a0985f6)) (q (w 0x135a506c6f91417 0x1eb2507c4010de2 0x14c422947ad8fc6 0x284e124827e9423) (w 0x285610982ff0505 0x174a50bc20d067d 0x82c13f4a198b5a 0x287616880aa9437)))) (q (q (q (w 0x287e197832d0031 0x288617f82170505 0xa0a511c28b056d 0x2aa512c28103a2) (w 0x1672513c395072e 0x1c6a514c49d0a16 0x2aa515c3810cb2 0x5ec50e4a2d85de)) (q (w 0x15543914a1d86f6 0x27ee1c489fa945f 0xdea518c15108a5 0x14ec2614a338516) (w 0x272619489c8946b 0x25d251bc49d0b29 0x18cc1404975873e 0x28ee1c088a89473))) (q (q (w 0x175251ec7b5087d 0x100426d4a3f8b62 0x290e33385dc9483 0xa02504c3651411) (w 0xe6c0554a4585aa 0x2aa524c399148f 0x1adc38c4a4b8ad6 0x293e0758856949b)) (q (w 0x29460d681af11e1 0x294e34282f70d4d 0x295635886b70e45 0x1c9639386ab0e49) (w 0xd8c01180bf00d9 0x1302393c27b04fa 0x13e452bc3350d7a 0x105c05a841294b3)))))) (q (q (q (q (q (w 0x297625384ca94b7 0x6060c0852d0ae5 0x14b631c863d0b8d 0x297e05980b10761) (w 0x298624084870d45 0x100450786cd0c09 0x299637c871694c7 0x299e203862b0805)) (q (w 0x1722534c7ed0e7d 0x100426b4a6b8b42 0x12e42e34a6d8236 0x1ecc21f4a6f8d7e) (w 0xb34055473d8e7a 0x12840554a718196 0xc3417c80aa94e7 0x29d61ea89ec85f3))) (q (q (w 0x29de32f85af0ba5 0x167253cc2f70155 0x134253dc7370376 0x17fa53ec5630962) (w 0xbe253fc67d0b66 0x32c0554a81872e 0x87413f417d82fa 0x2a161b389be9507)) (q (w 0x2a1e06e852702b1 0x9ba544c3830665 0x9aa545c2330c2e 0x1c5a546c6110466) (w 0xd2a547c5c90d66 0x267a548c0370072 0x188c3024a938dce 0x2a562d686f10802)))) (q (q (q (w 0x272254bc11b06ad 0x46c1ab8145004a 0x26f60d389bc9393 0x1764235802707e1) (w 0x2a6610e827f0baa 0x4aa54dc3ed0bb1 0xaf254ec0530a06 0x1d1c3dc4a9f80fa)) (q (w 0x1ee63e48747887e 0x1aa2550c1ef04e5 0x18942ea4aa38c66 0x2a9e31885d4954b) (w 0x4ba554c6d912bd 0x2ab627c8aab80a6 0x130a557c3d50985 0x2ace2788ab187b6))) (q (q (w 0x2ad62e586b90981 0x2ade27a81950251 0x135a55cc22904d5 0x16842e34abb8236) (w 0x2afe25384bc957b 0x23823dbc7b7087d 0x4741ab4ac18dba 0x2b1607588749587)) (q (w 0xcfa563c6210ba9 0x174a564c21b06ca 0x12fa565c3e90c5a 0xb8c1d94acd894e) (w 0x2b462d085e8959f 0x1a923acc759012d 0x131c20c4ad38cde 0xc0417880aa95ab))))) (q (q (q (q (w 0x2b5e1fc85ec85e3 0x2b6608386e90691 0x114a56dc241139d 0x9c256ec7090e16) (w 0x153c26d4adf8452 0xcdc35e84be95c3 0x2af61ed8abc95c7 0x262a572c1f513fd)) (q (w 0x2a22573c10301fe 0x1ad425f4ae98626 0x17fc2d9845295d7 0x12fa576c40114fa) (w 0x1a42174aef8a76 0x2bce363833e95e3 0x3a457ac0e30031 0x1140ef827895ef))) (q (q (w 0x182257cc12f066e 0xb544fb4afb8d9a 0x123c20c49f786ae 0x2bfe189834a95fb) (w 0x23da580c7bd087d 0x4ec0364b0386fe 0x15ca09dc0c7004a 0x2c1626b84d90962)) (q (w 0x2c1e37586810bfd 0x4aa3a9c7e90ea5 0x1a41404b0981fe 0x2c36083812a9617) (w 0x1e92587c2c1068d 0x1cec00247a58fd2 0x1be4391473b8fd6 0x12b42a884c89623)))) (q (q (q (w 0x2c4e3138600895b 0xa0258aca4d0669 0x27fa58bc30b00ce 0xa2c0ee4b1983be) (w 0x81c14582b49637 0x12641468452963b 0x16c10a80d1056a 0x2c7e0398b1d0032)) (q (w 0x1a2a325c64b0525 0x1352590c5ad0b5e 0x232a591c0fb0a9e 0x2c1a592c8f7073a) (w 0x1be438c4b278b5a 0x2cae35883349653 0x1522541c0611505 0xf022a4c54d088a))) (q (q (w 0x29344d4454d860e 0x11342a349a98706 0x129c2664b2d8886 0x2cc635a84bc965f) (w 0x12043534b338e32 0xe0c58a4b35890e 0x16bc2ea4b378a66 0x18c0684b398cbe)) (q (w 0x2cf608c80aa9677 0x23ba59fc11b0289 0xe940554b41959a 0xa40414b438746) (w 0xbd618382f48107 0x220a5a2c3130665 0xf3c21449bb9376 0x184c4484b47879a))))))) (q (q (q (q (q (q (w 0x1cba4ddc9bb0c3e 0x7b44474b498d96 0xe3c0554b4b83f6 0x11942144b4d8722) (w 0x2cf426c4b4f88d2 0x114c2c5849f0d12 0x29f45a7843115da 0x1a2628586f10802)) (q (w 0x134253ec6d71551 0x151c554c5230a42 0x14243788401169e 0x2cf6337872095db) (w 0x2d460d681bb0a91 0x1aa4237864108a5 0x9445254b538d4e 0xd844e484d900ca))) (q (q (w 0x2bb4200811b0d12 0x23843138b510a12 0x2464419885512a6 0x1b6c36e8a7d1282) (w 0x17721b0c6d50dae 0x19bc35349c98c5e 0x29f608d84d49497 0xb5c3458649154d)) (q (w 0x278435486a30e62 0x23cc24e82170cce 0x1a2447a860d13c6 0x23c4477883f00d2) (w 0x239427984e309f6 0x2cdc44c880911d6 0x16b42eb46498c16 0x193c2ee45d7842e)))) (q (q (q (w 0xf5447987150d13 0x130c0ef85c30d6a 0x182c29989ff097e 0x1cba2e1c8cb0c92) (w 0x114c21986410b1e 0x150c376856900d2 0x13ec47888ef107e 0x12fc26e84f309c6)) (q (w 0x217c2e388f707aa 0x1bdc35986b50df2 0x23ac47285330e2a 0x163e319846f0c9e) (w 0x22642c7866711e5 0x45426a458f966e 0x2a9e35a87148c93 0x27fc26184bf0b8a))) (q (q (w 0x287c1bd4b5589e6 0xaec0b0c07902c2 0x15142a18453051a 0x23944ff81df10be) (w 0x17725abc80911d6 0x130c4798b5987aa 0x27fc0ef84f316aa 0x2d76384845296b7)) (q (w 0x23c45ab85450a86 0x2394299885f16b6 0x163c59b889911d6 0x163e31988cb0b86) (w 0x23cc2ed846916b9 0x77c0fa86c90a4a 0x23ac47289ff16ae 0x2d5e0fa83368b87))))) (q (q (q (q (w 0x170e59b85c31131 0x11bc42f86611381 0x226447588e50b86 0x1e7c3d345c3966e) (w 0x1422f874b07ce 0x12fc35a84ab0e2a 0x27fc0f181f30986 0x170c47884f316aa)) (q (w 0x238c40384090a66 0x163e2c7887d1196 0x170e25384e30979 0x1a924e0c1bd144d) (w 0xdba5adc67f0cc2 0x6d41e0859b0a16 0x121459a88690c66 0x1a9a5aec49d0606))) (q (q (w 0x1c8a5afc6270d02 0x14142cd8b618a9e 0x21640da8acd114e 0x1be424e87370a66) (w 0x2b944554b638dae 0x2d4c319862d10ee 0x166c290856b05f2 0x13ec453883916a2)) (q (w 0x225c5b184dd09c6 0x22bc44e87fd1146 0x2d8e1c6849d0e6e 0x17dc5b2ca1f0da5) (w 0x113429185250bf6 0xacc038854b04fa 0x19c34580d100e6 0x11bc04c809d037a)))) (q (q (q (w 0x2d1c1fa84328bef 0x17d42fc8b6496cf 0x2d4c20385230a4a 0x17d635383cf0086) (w 0x10b21fac3cd07e9 0x2d9c28283f50bea 0x127431986a908de 0x17d400389fa8beb)) (q (w 0x1a9c4f486610bee 0xcc45ae86330d52 0x17d639b849d0606 0x17dc2fa803d13f5) (w 0x18cc35486a70cc2 0x1cdc5ae8303093a 0x1cc2a545f58662 0x2d4a2fbc0d108e2))) (q (q (w 0x20cc4fd45f9968e 0x14842fb89e99622 0x142c1b0859b0a9e 0x127439b812516a2) (w 0x6f41e045f78606 0x2d4e33486a4968f 0xc0c5b2c7370781 0x6d43fa89fa96cf)) (q (w 0xcc41b78b4716ce 0x27a25a3c3030e6e 0xd842cd80650a9e 0x4945a8850b0bee) (w 0x2d8c5ae85f5168e 0xcc439b849d071a 0x17de10a8af48beb 0x225c57ac313068d)))))) (q (q (q (q (q (w 0xf0439983610bee 0xa0c51282290082 0xc24319836b0502 0x2d440928b2d0a92) (w 0x17de25089a686c3 0x269e36d86dd11b1 0x2cb622084490a8d 0x25325a3c3f70859)) (q (w 0x2a4a5aec4f309c6 0x189c5764b638626 0x2da659689fa95db 0x2da25b5c46f0a8d) (w 0x2d4418185490bee 0xaf4333882a8bef 0x59c4ff81df03ea 0xc0c2fb88050ff2))) (q (q (w 0x17de2fa83610a92 0x22b25a8c4f31599 0x2bb61898aed1526 0x21dc5768b51114d) (w 0xd842fb88971152 0x130a1b0c5f50a66 0x1945b445f796b2 0xd862fa8361007a)) (q (w 0x2bb627984fb109d 0x1c52560c6d71581 0x77c35a82bd0c9e 0x14cc0b38ae3097e) (w 0x2d662a48aed16a3 0x2d625b4c1df15c5 0x193c15e4b598606 0x17725b6c71503be)))) (q (q (q (w 0x193c2e288ab0c5a 0x130c35a83d50e2a 0x225c4ff81df097e 0x17d41b08b5915da) (w 0x131c2f643618a66 0x17d63f1875c898f 0x152a3aec28b15ed 0x136257bc4410892)) (q (w 0x1dea5acc6f10802 0x2bdc4fd477b8fda 0x134c36284d895ef 0x136618089fa89a7) (w 0x163a5b7c4fb1069 0x23ca1b0cb3706c2 0x2dc6317858f96aa 0x1ce4390866f0d41))) (q (q (w 0x13dc5a84b7391ee 0x1bc43004b758a92 0x1884477866f16ef 0x2c442aa87210b5a) (w 0x23dc47a82290df2 0xe844798a93068e 0xbcc43e80ab16aa 0x2cdc5ba89e3060a)) (q (w 0x1b741898809165a 0x1db25bac8f10a66 0x6643b6c7570fd6 0x2d442a44b79812e) (w 0x232c5ba88e696f7 0x8ac0e74b7586c2 0x13dc2798922839f 0x2dee1b08b7b16fb))))) (q (q (q (q (w 0x2dfe2d686f10c11 0x2dd65ba830316f5 0x1a823b6c76d012d 0xa025bdc7330d02) (w 0x18bc1a380630452 0x10fa5c0c36b13f6 0x1ef411985eb0c72 0x1d2c310879f115a)) (q (w 0xf541eb80050bba 0x78c35c84ab0952 0x2bbc26181df03e6 0x228444d87fb13fe) (w 0x193c5aa88ab0dba 0x177431788770c3e 0x2bbc35a87150c9e 0x77c44f8b551156))) (q (q (w 0x225c26183d513fe 0x14cc5ba8b7d1152 0x2da23a5c361166e 0x198415d47bd89ee) (w 0xa3438481610f7a 0x2024473885f1386 0xd8429988e511d6 0xc0c5a847bd8e96)) (q (w 0x19bc32786a496eb 0x128c37c87210e2a 0x14cc5ba8af710ea 0xc0c39b838d0dba) (w 0x2bdc5a887f495ef 0x58415c4af78606 0x5864e1828d0e12 0x78c25584a91305)))) (q (q (q (w 0x2dd657184bf03e6 0x2bde3de8af70e95 0x20545bec66102c1 0x13dc48e88fb1386) (w 0x13dc40a891d09b2 0xd8457b84f710ca 0x2df21b0c7bd0e96 0x235446789c3100a)) (q (w 0x217446a880509b2 0xd863a587bd06c2 0x1b4a3dec62f110d 0x128c56941d983b2) (w 0x2b4e39b89fb0e42 0x193c569838b05f1 0xe3445786f90e2a 0x225c36e87fd0a66))) (q (q (w 0xd8444c874b1146 0x128c3524361966e 0xc14524474b861a 0x20245968b5115ef) (w 0x2d461b088f109e6 0x2d465a8838706c1 0x202447588e502c1 0x23ac47289c30cc2)) (q (w 0x291c1b0416196a2 0xb2c182880911d6 0x46c269416182c2 0xd841c381609387) (w 0x13ec571416190be 0x138c27d884c948f 0xd841c3816096a3 0x2df62a784d082c3)))))))) (q (q (q (q (q (q (q (w 0x20e59d84710105 0xd840b083871131 0x2b544774161966e 0x165c2cc85070912) (w 0x25d447b43618a9e 0x182c47383611622 0x9ec022806300d2 0xd2458c822904f2)) (q (w 0x1b7440488eb068e 0x2b5652888f10626 0x3a413c82070031 0x2ac0a282d5022a) (w 0x23bc0c3849f00d2 0x138c2cb859d11ce 0x58456a84dd09ee 0x23c440488eb11ca))) (q (q (w 0x5042cb4ad594a2 0x2ac0718b1e9707 0x2c4447b839f0aca 0x23945c1854f030e) (w 0x23c436e880911d6 0x12744734b1f94a2 0x2e0e26e84f70b3a 0x58429d8b1f15a9)) (q (w 0x1e3c3f18772970b 0x8a45b8827a8f1f 0xc4c36e83471632 0xad256acb8515aa) (w 0x2e260b48b8786ee 0x8a45b8813d04f9 0x1b7418988f1068e 0x2dc65c28ad51632)))) (q (q (q (w 0x2b545b88579163d 0x2c645c44ad582c2 0x97c4ff4b1f80e6 0x142c473861f06c2) (w 0x23dc588854f0b2e 0xd1c1a48b1f12ea 0x1b7440488eb02c2 0x23c456a887d0626)) (q (w 0x29445c1853b14a2 0xd860b0853b11e2 0x1b745b986210b1d 0x23dc37c87150c9e) (w 0x23d44ba858f91e2 0x23ac0b08a93163e 0x2b5443e83131012 0x141c5a04b7186c2))) (q (q (w 0x23dc588854f0b2e 0x2dc45c18b1f12ea 0x1b7440488eb02c2 0x163c47a4b4186c2) (w 0x6bc0d589751526 0xc4c40488eb1682 0xd861b08ad510fa 0x178c47a86290c05)) (q (w 0x100c25386bf0b3e 0x202447588e511de 0x18022c7c66f0452 0x1a6c37884d50d9a) (w 0x141c2698595080a 0x202447588e50b1e 0x28da2c7c66f0452 0x1fb43ee45e38a16))))) (q (q (q (q (w 0x1a6e21f86790f6a 0x16b43108b7711dd 0x29bc35f88f3094e 0x23d434d86390c7a) (w 0x163c43e8a930c3e 0x19bc16285e311ce 0x1be458887210a9e 0x8a407d897511ee)) (q (w 0x5841a38349163e 0x202447588e911c6 0x14e41b083130dba 0x14ec52888f10a7e) (w 0x2c7c4ba4a379196 0x202447581610e72 0x157421b8b7494a3 0x1f843f187cf159a))) (q (q (w 0x163c43e8a930cf2 0x5d416286390bc6 0x1c8438a80fb0a9e 0x5841a383491622) (w 0x1b7447488e3100e 0x23dc37c85790626 0x239c5b085e28b1f 0x23dc37c858f09ee)) (q (w 0x1cc446586dd02c2 0x28dc465836114a2 0x6ac4ba87388b1f 0x2024475858f035e) (w 0x3421b0c8cb06c2 0x1cc251859d027e 0x287c56e837a8b1f 0x5a403e82a500f2)))) (q (q (q (w 0x2aa152c17b02fe 0x23ac47282a5060a 0xd840b082cb1012 0x1cc3ae82b88597) (w 0xc1417980aa86c3 0x7cc338823c8ebb 0x1e043da8005087e 0x1f2c3f487ed0e82)) (q (w 0x14e429f855d0f9a 0x28423a0c2c5038a 0xadc1bb8379051a 0x1c5425f864f094a) (w 0xde429d874086f3 0x1be43908b110a9e 0x1f4039897511ee 0x40c07f81df1712))) (q (q (w 0x2b641a3834913fe 0x238c472880702c2 0x1b7440488eb11d2 0xde641f84fb0626) (w 0x8a412f8af910f9 0x1b741a3812f13fe 0xde40c484fb0626 0xa943ae4379907e)) (q (w 0x23ac472816106f2 0x2a9c57742a59012 0xdb415243798a76 0x217c46583310596) (w 0x19a43308a30854b 0x2ac039836102d2 0x58442f83990736 0xa9440488eb11ca)))))) (q (q (q (q (q (w 0x172435d83368597 0x23ac0d58a4886c3 0xb2c152885f1012 0x1fac3ec865c8597) (w 0x3d23d9c43f0f66 0x2e240b4802d029e 0xe6c05587b580e6 0x23ac0b083310732)) (q (w 0x217c16582a51012 0x14ec5b68a468fb3 0x25b437c80c111e2 0xe741cc88f70156) (w 0x217c152880911d6 0x1f640bd82cb107e 0xb2e37c87148183 0xae23ecc6bb0b91))) (q (q (w 0x23ac57b47e18cd2 0x30606082a51012 0x2b8a065c0cb13f1 0x236a152c53b09e6) (w 0x163a4fcc1df13fe 0x77c15289f90e6e 0x163e4fd80731712 0x104a4fcc3db0b9d)) (q (w 0x5842c74a1187b6 0x18842ff458f8182 0x28c629d8714943f 0x2c4251bc53b16a9) (w 0x9ba528c34902ea 0xe1c2c74a6f8466 0x2d5449c458f8182 0xd1c114827b0c5e)))) (q (q (q (w 0x14ec189836b1632 0x2a4c49e4aa78dba 0x24e43338a610c42 0xc4c5538887146e) (w 0xf6c20b4a37926a 0x2a9e39b859894c3 0x28de2408485146e 0x163c51b838711a9)) (q (w 0x27ea2c7c0c102c2 0x1be451847b58f6a 0x2b563278a30946f 0x3040b083310f69) (w 0x1cfc00247b58b1e 0x2b7636185da8e7f 0x1e400c80db09b6 0xadc15e89390516))) (q (q (w 0x28c4498864f0b8a 0x129435a84a707aa 0x121429d8aef0986 0x2bde0ef84831202) (w 0x2c4439080ff0e81 0x1d0656c83470692 0x27fc57b8aa71269 0x120446a884909f6)) (q (w 0x3040b087b5090a 0xe1c060458f8b1e 0x1d0a2c7c58f0f6b 0x2a9e18b831503e6) (w 0x21d257bc7371451 0x3042c78af9871a 0x2d0636e885c963f 0x2e0429d8b5510e1))))) (q (q (q (q (w 0xdac1e0873710de 0x271c4394b558626 0x2dd430586210c72 0x1ae41ea845f0bba) (w 0x14ec5188aef0986 0x21c43338ad310de 0x1be44ff81df03ea 0x2b4e43388610fe6)) (q (w 0x29a60028a690ec5 0x215a2fac5f5012d 0x2d0442e8b5515a6 0x219457b886e96ab) (w 0x2bc257bc4f309ee 0x2bdc5aa4af18802 0x163c0608161163e 0x1d0257bc0c1070e))) (q (q (w 0x219c43087f30a76 0x21c23a0c6f90626 0x193c1ea85c51392 0x215c3a082cb0986) (w 0xe3443a8a5115a6 0x20d44ff81df0626 0x129c08384ca8e83 0x1bc420085fe94a3)) (q (w 0x30457b874095a7 0x163c5a0885d0b1e 0x1ed457b858f16de 0x1c62060c58f10d2) (w 0x16842f5458f95d6 0x60624281808e83 0x4ea3dac15f150d 0xb4c325413b807a)))) (q (q (q (w 0x1be01e806e8c97 0x1a2a202c3cf0809 0xf3c201468b890e 0x101e1e784068807) (w 0x15c22bac4850ae9 0x12142bb4571890a 0x16e61e985b88aef 0xfba1f9c3cd07e5)) (q (w 0xf4425b43ef879a 0x15ce2428572896f 0x9624b0cb5d12c1 0x10412942598082) (w 0x956020825484a7 0x268212bc04104ad 0xfc09049a1859e 0x48e01f81228243))) (q (q (w 0x1aa036c03d00d9 0xf341f8406b807a 0x5f6242817c87e3 0x2c82538c48714e1) (w 0xdc0874a87890e 0x44601b8110821f 0xfea249c4790925 0xec1fe43fb8076)) (q (w 0xffe01d83fe87fb 0x15a02ac03500a9 0xd402c4057806a 0xf961e283e480b3) (w 0x15722afc47d0abd 0x11f42b0455d88fa 0x19de23f86768ac3 0xf9a33cc47f0cf1))))))) (q (q (q (q (q (q (w 0x11e424843e7878a 0x19ee23f867a8923 0x12ba2d5c3cb0b55 0xe411e44af8792) (w 0x43601b810c847b 0x8fa11dc0390475 0x1a44e9423f8072 0x28863178a2093a7)) (q (w 0x29aa533c3cf14cd 0x18942eb4a6b8c1a 0x2bde3198b168baf 0x4ba531c6f114c5) (w 0x13945284b1789f6 0x26d601a89b494a3 0x27ba4c7c611131d 0x138c56649ef9402))) (q (q (w 0x1a6e23f869a9403 0x2b9a54cc00d1531 0x2cd42fc4ae7806e 0x1d163a280048bf3) (w 0x25a002c7490009 0x1d5c04b47498eb6 0x25e3af80968eaf 0x10fa18ec7930639)) (q (w 0x1f1c257443f8f76 0x12be3e284ae8eb7 0x16aa3afc7d50b55 0x1fac3ab45ab8fae) (w 0x1e4e3f687948eaf 0x1cfa3cac7ed0f45 0x1fb451e473f8fda 0x1d7e3f6875e8f47)))) (q (q (q (w 0x1d923d5c7e90f55 0x1fa43c047658fd2 0x12be3f484ae8f03 0x1f6a2d5c7e90b55) (w 0x1f8c3a247bb8fc6 0x1ebe3e887ae8e8b 0x123bac7d10ee9 0x1f4404b40058fa2)) (q (w 0x10fe3e8843e812f 0x1da23aac79f0ea9 0x1e7c3bb47698f3e 0x1e163cf87848eef) (w 0x623cec79f0f39 0xf3400c43d387a6 0x110e2218018879b 0x621e8c3d10031))) (q (q (w 0xf3c00c43c38786 0x11362268018879f 0x623cfc80d0031 0x240400c47c591fe) (w 0x1f4647d80188f8f 0x623eac89d0031 0x246400c47d79102 0x1f8e48880188fb7)) (q (w 0x623f4c8630031 0x242400c47eb922a 0x203645b80188fdb 0x62431c8e50031) (w 0x210c00c4881919e 0x6648680189087 0x114a00ac01508a5 0x5c229400d801a))))) (q (q (q (q (w 0x114e4088452802f 0xff21fdc3c707f5 0xf1c1ff43fd878e 0xfee23d83fa87ff) (w 0xffa1fec47b07f9 0x206c3e343ff88f6 0x101624184048f8f 0x101a201c4830805)) (q (w 0x1044d044078906 0xf0e40783c29023 0x1e7a1e7c043079d 0x20643e2479f8066) (w 0x114e40d84528f8b 0x1f4244ec48314cd 0x1ff43ea47d1902a 0x1f5e3fc87d68fab))) (q (q (w 0x1f8a3edc8330fb5 0x1fd43f447e39056 0x1fae41787ea8fd3 0x24123f6c8230fd9) (w 0x200440647f5903e 0x203640488628ffb 0x210a40fc8051101 0x209c00c48438fe2)) (q (w 0x218e3748a508033 0x2032440c3951301 0x23ac145828d002a 0x22de475828d001a) (w 0x199c00b800d044d 0x89e15c82b50cc2 0x1de43db86570405 0x2aa101c73b0e86)))) (q (q (q (w 0x233e144828b0f8e 0x1132472c0150fe9 0x1b0c30348fb82ae 0xcbc1bd46038c06) (w 0x23fe385844d11f6 0x21c2480c3130691 0xdea482c85703ea 0x1c2c47f8909865a)) (q (w 0x169435f48ff8a4e 0x2c043a3875b12f6 0x342486c5530aaa 0xc5c3a1405b80b6) (w 0x12840684911862a 0xcb4226491580ca 0x158c2984919865e 0xae24c0c70b02ae))) (q (q (w 0x24c21ddc3770776 0x1c2c29849a189ce 0x247427e8934947b 0x26864d0893494cf) (w 0x2c7e49a85011091 0x2ac03182fd04f1 0x1b0c1ab81170732 0xa2c103824103ba)) (q (w 0x1d343e94b21864e 0x145c2ae80b71683 0xebc1d6871902de 0x1aa25aac6f91622) (w 0x16725aec4a30e62 0xad25b6c4a30e62 0x186c4464b6f80e6 0x1a1c2ff4b7192aa)))))) (q (q (q (q (q (w 0x7c413946878dd6 0x175423583f096e7 0x1d841ff4b758bb2 0x784137476188f6) (w 0xf742614b778456 0x8bc1158ae69703 0x239600b88e49707 0x2e1600b80150fd1)) (q (w 0x1f525c4c6cd09a1 0x134a5c5c015002e 0x18745304b8d87ee 0x54006880c971f) (w 0x343fe4b91802e 0x12fa5c9c017002a 0x345c54b958956 0x12ac07f80d89717))) (q (q (w 0x2e66023826e972f 0x4bc094804d15cd 0x2bee57d84da9737 0x2e760268193025d) (w 0x2e7e2a9855713a1 0x2e8630e83db1569 0x8cc30885a10bd9 0x1eac1fe4ba38dce)) (q (w 0x1b845174ba58e92 0x123c2458b9e974f 0x2eae1ed85ca9753 0x9525d6c31f067d) (w 0x5440f4baf85aa 0x2ec646a8017001a 0x48a5d9c19510dd 0x48e1ab818301b6)))) (q (q (q (w 0x1efa5c9c8bd1725 0x17225dac4910e7a 0x17fa5dbc5a10c22 0x4aa5dcc3f70cde) (w 0x2e125ddc037006a 0x182449e4b85801a 0x2e464758b90977b 0x1802472c00d11c9)) (q (w 0x1724135859f0452 0x12a429a84be977f 0x2f0e24485849783 0xbe25e2c0dd01e9) (w 0x543eb43918722 0x2f1e443800d002e 0x2f2626083e30e7d 0x2f2e1e483cb0d7d))) (q (q (w 0x2f3623f847d0e3d 0x1c8a5e7c76d0339 0x11741f34bd182de 0x1cfc25584bf0982) (w 0x2f4e3ab87590f42 0x12ac088ca690221 0x145c25f4a69894e 0x5d40944bd58952)) (q (w 0x6441d84bd78316 0x1f2c2ae4bd985d2 0x2f7616d826a97b7 0x2f7e1e483c50981) (w 0x1c8c5f0cbd50ab9 0x12fc22e84c097c7 0x2f9e22f84c297cb 0x2fa623c847d0b09))))) (q (q (q (q (w 0x2fae1e883d30da5 0x130a5f6c047025d 0x4b25f7c45908ae 0x17b25f8c037006a) (w 0x14d42c145a98b52 0x2fd6029826e97e7 0x2fde07380ef1085 0x2fe6135801d04e1)) (q (w 0x2fee1068a9f002d 0x2ff60268191025d 0x2ffe18f8359067d 0xd82600c1e50b91) (w 0x1b744584c0383ea 0x301e24e8598980b 0x166252ec6db14b9 0x24b44724c09892e))) (q (q (w 0x13ec07e812891cb 0x302e03e847481fb 0x303613981c504e1 0x9ca607c18b075d) (w 0x176a608c04703ee 0xfec2f64c138b62 0x305e0c88748982b 0x30661a38b830691)) (q (w 0x306e0f0822b04d5 0x1d0c550c0471541 0xe441e04c1d9836 0x2f944c1439186b2) (w 0x29063788a40983f 0x165a610c4b10da5 0x20a44e84c238a0a 0x2742612c937121e)))) (q (q (q (w 0x1752613cbbb17be 0x176a614c5ad0c46 0x30ae3278713155e 0x200a600c5a51801) (w 0xf1425e4a919522 0x11f42c04c2d8792 0x39c42c4c2f88f2 0x8841088c318faa)) (q (w 0x30d619f8c33844a 0x6261bc0530831 0x30e643780e701de 0x247a3dcc7b90a81) (w 0x40c0964c3b8a06 0x6441d94c3d831a 0x245c4e84c3f85d2 0x12a425e4c419062))) (q (q (w 0x31163c882ec9887 0xbb46064c47812e 0x1d6404b873f0f22 0xf8c0fb8ab48f23) (w 0x312e110833e9893 0x1bcc2da824f0c01 0xeb2627c627189b 0x303c4e84c5185c2)) (q (w 0x40c0944c5398a2 0x2ca262bcbd118ab 0xc0c0604c598a76 0x308e2b48c2298b7) (w 0x31763f9886113a1 0x317e3db85a50e85 0x318607380ef0f89 0x318e33f87030e5d))))))))) (q (q (q (q (q (q (q (q (w 0x319654e816d1559 0x1a6a633c5a30b8d 0xb0c1354c698586 0x12ac35f4c6b858a) (w 0x31be3d383e698db 0x31c607780e70fe9 0x31ce0b681750b05 0x263263ac54f1621)) (q (w 0x30fc6294c778b46 0x314e25584c0987f 0x266a180c3011325 0x39c3f54c798b5a) (w 0x14ec38c4c7b90e6 0x248c200894c98fb 0x1274282859c98ff 0x32064ac892912a6))) (q (q (w 0x1a7a641c66f0e3d 0x10942cb4c85883a 0x13d45774c878b32 0x322e2538aee9913) (w 0x2b32646c63d0d7d 0x13944f54acd89ca 0x219407787d093d7 0x2174077881e991f)) (q (w 0x21cc0778c7a9923 0x324e29c871898f7 0x12f264ac5b11335 0x290a64bc5c70d72) (w 0xb5c1294c998442 0x327632c898c9937 0x1c7a64fc3030781 0x2ee637084c91772)))) (q (q (q (w 0x328637085550e3d 0x1be4651c6e30e45 0xc1424d8b52994b 0x329e0f88a8c96a7) (w 0x32a618c831b0e7d 0x32ae08281011315 0x32b6194832b0799 0xd5a657c29103b9)) (q (w 0x31da658c31f06ba 0x1adc3904c778ca6 0x32d624e84329967 0x26fa65bc1790241) (w 0xc2c53c4cb98426 0x32ee0eb829294f3 0x32ea65ec1ff066d 0x63c1d74cbb859e))) (q (q (w 0x33062d68604997f 0x2b6e191835b15b5 0x1532653c2e3194d 0x2407c454d8362) (w 0x6541d840f381e6 0x330e1fc85e881f3 0x3062662c03107e1 0x4ba663c6bd0d5e)) (q (w 0x7d45db4cc984ce 0x1a7c166868a976f 0x1af426542cd8d52 0x13a608384e915b2) (w 0x2742665c0fb09a5 0x129c2644ccd8e02 0x333637f8ccc999f 0x2c12662ccc50ba5))))) (q (q (q (q (w 0xfd2582c4d3030e 0x36c0904cd188d2 0x61626b84d1030a 0x1c52669c3810759) (w 0x12945774cd58d66 0x336611485ee99af 0x336e012802d04fd 0x2a9e19c8aa70669)) (q (w 0xcca66eccd50b8d 0x244419a4cdf8fb2 0x338e35985c699c3 0x339617481970765) (w 0x1a6a673c19713a1 0x9741994ce98a2e 0x14dc3db425d868e 0x33ae38c871708c2))) (q (q (w 0x33b629b86fd0e31 0x1b8c302822915e9 0xc4c12e83ac99df 0x33c63718af484bb) (w 0x2cba679cca90695 0x1b9c0838cf587f2 0x19440f2898299ef 0x33ee35e84cc99f3)) (q (w 0x160a67ecca90eb1 0xd2a67fc4f50a76 0x13b41fc84cd0d7a 0x4aa680c6e7020e) (w 0x8ac4c54d0384be 0x1f2c2af498b845e 0x341e29e89d09a0b 0x34263a387cf0ac1)))) (q (q (q (w 0x342e37d86550e2d 0x2962686c2ff0d41 0xfe42644a5987b6 0x344611985ee9a1f) (w 0x344e05a80b10b09 0x1a0437581870e5d 0x15a4398872e9a2b 0x338e67187169a2f)) (q (w 0x29ca593c621164d 0x1752539cb5f1a2a 0x34662d68667042e 0x16b454a8c9b15a5) (w 0x34760d080aa9a37 0x9ea54fc2ff153d 0x2b4a68fc30906ca 0x3472690c67d0b66))) (q (q (w 0x188463c4d1d8362 0x348e0fd82ea98f3 0x348a692c1eb0e85 0x1aec2e54d2383ea) (w 0x1aec4cc4d278666 0xb0c16085ea9333 0xd8c08b81449a53 0x284e1b18a129a57)) (q (w 0x1cee39d87a107c9 0x2a243d0c6b70e2d 0x289a696c1fb0cb2 0x34be3998b5f0942) (w 0x317a698c3071699 0x75c13c4c5f8b46 0x1d6c37f86be9a67 0x1ae42e3475b8f6e)))))) (q (q (q (q (q (w 0x1f645444d358982 0x1c5a69bc65903f6 0x1c5269cc6fb0ca2 0x340c1a54d3b95d6) (w 0x12d406e85309a07 0x134428381209a7b 0x1fb42b486ed09b6 0x5400b83d1079e)) (q (w 0x1bb44c44d3f88a6 0x11343f683cf007e 0x27c610889f09a83 0x121c3768b4909b5) (w 0x30825a4c483090a 0x772610c7050dda 0x14c26a1c2d105aa 0x351625286b516c2))) (q (q (w 0x34ec35a8c2b18f9 0x4ba6a3c53b15de 0x181a6a4c05309fe 0x181e378862b0802) (w 0x352e12986f304a9 0x1812434c8691709 0x16b410e820b079e 0x2b0e1958ac2970b)) (q (w 0x353613d80c904fd 0xfd26a7c329079d 0x940a24d51804e 0xca412783569aa7) (w 0x35260ca8d489aab 0x10a26abc0670505 0x110424084831aa2 0x356e27288ee9ab3)))) (q (q (q (w 0x1cba6aec6410d15 0x1c8a6afc487090a 0x1b8c3ac8d618aae 0xf402082809ac7) (w 0x359e073885e9acb 0x10ba6b4c2d10525 0x11ac1fa4d6b8802 0x35be351842d1adb)) (q (w 0x21c26b8c3811419 0x20326b9c7e301ce 0xc8c4f94d7581de 0x35de23586a893e7) (w 0x1846bcc21d0505 0x1b7c33a87209af7 0x17c40e4823a9afb 0x1944338863f0f02))) (q (q (w 0x1b7c37c89d10e92 0x19c5a641c98b42 0x10b26b2cd650502 0xa0a6bfc06107da) (w 0x1041ab4d81842a 0x8641e84d83807e 0xe5468e4d858412 0x3bc6b94d878782)) (q (w 0x1be438f4d7390e2 0x20ec1bf883e9b13 0x363601783f09b17 0x260a6c7c18306ad) (w 0x33aa6c8c3d907be 0x168456b4d939a72 0x136a6cac60f15af 0x9626cbc4b3023a))))) (q (q (q (q (w 0xa0c2ec82c90b5a 0x2c0128cdb005e 0x366e36884d09b33 0x36766a6806d04fd) (w 0x273a201c0430805 0xf5420949cf9b06 0x33063128cc09b3f 0x35926d0c6310ba5)) (q (w 0x2a0a6b2c2490c56 0x108c26a4a838c62 0x34c46b2442389b6 0x368e1ed84c09acb) (w 0x33026d2c3071aad 0x17526d3c2490de6 0x35a41bd4da98d86 0x55c197801308a2))) (q (q (w 0xdec0e982929b57 0xdfc58a4dad8712 0x1f6a6d8c53b1b5f 0x36ce4a08017002a) (w 0x36d61ef81ff0b95 0xdea6dbc0e70fb5 0x183c5d54db9851a 0xb441d34bab8b42)) (q (w 0x1340238cfc9b77 0x36f62858cb499fb 0x36ce4a0800d1b65 0x101a202c0430809) (w 0x10c44e44078086 0x2e2e4518b8a913b 0x2fda343c5b30d0d 0x189c6904bf781d6)))) (q (q (q (w 0x365e37a8d969a43 0x2602561c6f51585 0xec3b049818966 0x29762718a5c8ec3) (w 0x32ba565c6651595 0x16b45634caf865a 0x2aee37a8aba958f 0x35ea68bc6ed1a2d)) (q (w 0x18c46bf4d7b8c62 0x35666ac89f49aff 0x36aa55ec60f1579 0xc6c5cb4dab8e16) (w 0x324e37e8c92972f 0x346a6dfc4f51915 0x19a454f4d1b8c46 0x33de2708cf6953f))) (q (q (w 0x29b25c2c6251709 0x2a0c54c4a6d8a12 0x27de6c189f69507 0x317254cc3631641) (w 0x24fc6204b2190ce 0x29a601b8a689883 0x1cea56dc01315b5 0x188468c473b878a)) (q (w 0x34661c08d6698bb 0x2e7a6b2c35f1ac9 0x1b8438f4b9f88fa 0x32ae01b8caa9acf) (w 0x331a274c6e909d1 0xe44c54cc78792 0x259637489649317 0x35125d4c47d1751))))))) (q (q (q (q (q (q (w 0xf146c84d458d5e 0x33f601a8cfc9b23 0x2f4a6e0c4df1915 0x11f44864bd397be) (w 0x120c2438602921b 0x104021860297bf 0x32be2db8cae9b87 0x2a62536c6f514d9)) (q (w 0xf245344a998022 0x2b6e0088ada94d3 0x28f2486cbcb1219 0x19f43264bcb82a2) (w 0x36ea6e2c28d0cc2 0x2dca6ddc37b030e 0x81c58d4b738c3a 0x2a4a6e3c32d0b6a))) (q (q (w 0x1db40cd4dc994aa 0xe4c1ca82528edb 0x1bac30185ff0b6a 0x7cc0f187429b97) (w 0x373e1bf83389b9b 0x195c6e8c53d0e35 0x375635b83329ba7 0x32726ebc1f51b9d)) (q (w 0x12cc3244dd98c22 0x376e29982ca8c93 0x235a6eec2890569 0xea407788b102c2) (w 0x39c0b088b09bbf 0x23fc14588d7103e 0x201423786611762 0x22c452388d69bc3)))) (q (q (q (w 0x207c07180e7107a 0xae415e828b03be 0x59c29983a91bc2 0x5826efcddf0606) (w 0x1c244844de18752 0x22c46f088d69213 0x3bc40288fe9bc3 0x24245d848ff9bc2)) (q (w 0x237432c82ca9bc7 0x189c3454de593e2 0xd9435486a500de 0xbe40688de50772) (w 0xe2c1c489fb11c2 0x111c2378465071a 0x39c40f88ff1bc6 0x23546f080ef01d6))) (q (q (w 0x57c0b38533100a 0x5966ef889702ca 0xb2c32c8c2b11b9 0x23fe27d88e11652) (w 0x207c0ed81d3071a 0x3ac07388d7107a 0x377c44b853301de 0x2cdc44b416582ca)) (q (w 0x5960b288b11bbe 0x2372540ca810781 0x25c3f24b378cb2 0x64c026812c9bbf) (w 0x378e03c82bc9bc3 0xbe26f2c79d0709 0x1ccc6c38a810342 0x201446a89fa8343))))) (q (q (q (q (w 0x379e1c18d2c9b0f 0xe0c6f4c53b1629 0x38c073836e9bd7 0x3244074836e9bdb) (w 0x2026f6cded103e 0x13dc69a4def8052 0x37ce30c8df187b6 0x37b4148c2911211)) (q (w 0x1aa4310862f0d16 0x193c5324ded8d4a 0x379c46e8ded1beb 0xe0c04e815d018a) (w 0x361c18688e1112e 0x772062c8b1071a 0xdbc2d8820b04ea 0x4f401288dd103e))) (q (q (w 0x22c418680d11bce 0x33ac0fc8910827b 0x2ca429d88d684eb 0x4f425188db1bdb) (w 0x5a406e837706ea 0xe0c6c38165018a 0x22c41c688e1112e 0xce46858274818b)) (q (w 0x1cdc46d813d866a 0xe3447086f9018a 0x200c46688b10706 0x2652062c89711a6) (w 0x237213ac73718ea 0x28c447f86590b62 0x1b5c13a88db0a76 0x238213ac71d0df2)))) (q (q (q (w 0x235c41e8275071a 0x3ac073833d103e 0x225c0b280c501de 0x2cdc51840c59b0e) (w 0x39c40f88d713e2 0xe0c09e427581de 0x233413a88b1027b 0x236c37c88d31006)) (q (w 0x6841e088e10e6e 0x225c40288d5018a 0x28c2062cd87061a 0x19845d841a18cb2) (w 0x5a44b781510cd2 0x201446a89fb00e6 0x316062830302ca 0x28320b2c38314c9))) (q (q (w 0x119c35042758706 0xe0c19a43758d4e 0x2cde0738c9091ff 0x235406281b113f5) (w 0xc8c64840c5900a 0x129425f4c91867e 0x36608080d89b0f 0x54438589191465)) (q (w 0x2bf60288afc9467 0x4a2355c6ab0e2d 0x19ac00b4df79956 0xae433482268cd7) (w 0x350c0bf80aa844f 0x1f400b85b71212 0xcb41038b1d16de 0xa2c008800b1466)))))) (q (q (q (q (q (w 0xb64159864c9bf3 0x5fc52483a71a86 0x25d42db89090e12 0x1f4039801713f6) (w 0x440058a33065a 0xdfc41d45b78516 0x2b62326c195075a 0xdfc1d64dfb8626)) (q (w 0x37fe46188f11bfb 0xec2331c6630cd5 0x1be45d3464d8c9a 0x1d746fc82268cd7) (w 0x16dc008800b1466 0xcb4145837b02fe 0x21e454688c69bf3 0x38066fe88c51162))) (q (q (w 0x198e10786630575 0xad432781df0b91 0xbf45164e038572 0x371a516c011163a) (w 0xdfc4654dc78486 0x2c8e59187229c0b 0x381e35d86ad068d 0x382625381070999)) (q (w 0x89a705c46f02d1 0x371c2db82b5041a 0x2c519828b09b2 0xb0c1364e0d8022) (w 0x186c4a3426d858a 0x16dc1134e0f9112 0x371c008800b1466 0x16d412781dd041a)))) (q (q (q (w 0x3162708c32d0516 0x1d747084e1386fe 0x23b2708c0110736 0x5a46e78e1582c2) (w 0x19a415d80cb03be 0x1c243ae80170296 0x2c5198df9044e 0xcc42db828b0022)) (q (w 0x66a6fcce0d1b8e 0x1ac41a24e178ee2 0x49c1384345869a 0x198400b4127868a) (w 0xd36008800b1466 0x52c1a6875d0571 0xa2c2db80171212 0xd36008800b1466))) (q (q (w 0x3802484c2c904ad 0x2a344654e0184b6 0x83470088f311ea 0xa2c2db866303be) (w 0x4416d800b1466 0x386633482ba9c03 0xd3414585b71c02 0xa2c2db87e09c03)) (q (w 0x1f82700ce01069a 0xa2c3f04e1b8eba 0x8346fe88789c3b 0xb6c43e86690576) (w 0xa2c1a68e011c3a 0x52c7054e018b6e 0x38041038a2d0576 0xa2c2db8e1d0196))))) (q (q (q (q (w 0x1f82516c34d0022 0xa2c2db8a2d09b2 0x386a3f0c34d0022 0x16dc1a687e10736) (w 0x38623f0c0110516 0x19445cf4a2d841a 0x14cc2a287151bfe 0x9cc0b48c6b14be)) (q (w 0x77c0658b110e42 0x1b8c15d814b05b6 0x19a470d82270df2 0x231443c88b31192) (w 0x28b445887ff116a 0x16dc331834d08aa 0x440058a330516 0x37e47088e0d1b8e))) (q (q (w 0x186c43c42278fc2 0x89c5168dff918a 0x28cc14585b70cc6 0x371c1a680110016) (w 0x386a113c7e11bf2 0x16dc1a682270742 0x1c6a113c0110516 0xe64055434d8a76)) (q (w 0x4ec64f45b79b1e 0xd944f286330d2e 0x6b4434413b9a3e 0x198e224844b0882) (w 0x11041bb816910d1 0x279629984490896 0x2bea516c6cd09b5 0xb147034a338de2)))) (q (q (q (w 0x14fc63385c70d36 0x2c4428b892d07b6 0x23f437c87150e42 0x189c48e861b0dba) (w 0x357a57dc93d17be 0x25043838df98dd6 0x94c5ef869715f6 0x24f432780a904b6)) (q (w 0x16ec336828b11aa 0x24b257dc44b0882 0x1adc1a34e019462 0x1b7439889351c02) (w 0x3802705cbdf0452 0x356448e4e0d8df2 0x384649684dd09ee 0x6bc49881071091))) (q (q (w 0x1204242859509a6 0x1f1a70cc0fb0906 0x386e0b4814f01de 0x386c2c88e190689) (w 0x23ac1bf88bd10d2 0x110470689350e6e 0x14cc53284490896 0x24d270cc6f90e2a)) (q (w 0x386270ec7371c02 0x382c4a08bdf0452 0x18a424384810d4e 0xa9c1568afb110e) (w 0x11042dd866d0516 0x235449e864f0896 0x188465d8bde95f7 0xcfa705c44b0cce)))))))) (q (q (q (q (q (q (q (w 0x17240fa88bd069e 0x9242cf88870c36 0xc9c2418bdf0bfe 0x24b270cc4870de6) (w 0x247449c8e1f9be2 0x386430586270c9e 0xaac49c864f15f6 0x110449e8e0b0cda)) (q (w 0x2af44964afb8896 0x37da705c633123a 0x6bc498884917fa 0x321c2c985050312) (w 0x12ec0fb8533126a 0x171c60087151c02 0x21a44968d7d14d6 0x120424284410c6a))) (q (q (w 0x23f423b84490896 0x182c49c85a10bbe 0x382c643c8870df2 0xe1c4754df79272) (w 0xe744a08df71c33 0x11dc25d8b9a9bef 0x3fc1a544bb91fa 0x12ec39d8b9b8636)) (q (w 0x27940c486631092 0x1be433a871508ba 0x7dc11986e7102e 0x17ac53585c71802) (w 0x16842ef86350812 0x2504373860b1272 0x12ee4438233071a 0x41c25787450eb5)))) (q (q (q (w 0x2124533812901fe 0x21a40c48663036a 0x7ac1ec89e50a32 0x2af42e38db50e2a) (w 0x22f418986bf14d6 0x12ec319813b123a 0x11041c689410df2 0x205c23b84490896)) (q (w 0x24e42d082ad11fa 0x235437388110c16 0x199c34b85df1bee 0x21a209dc64f0556) (w 0xd14498810717ee 0x25043838d5f0dda 0x8cc5db88bd190e 0x4ec4758e0b110e))) (q (q (w 0x110434b8df711aa 0x2bec32784490896 0x4ee33389390516 0x10b409f802500d5) (w 0x171c48e83d51ab2 0x120c04f8481157a 0x221c308892d0b42 0x386c434413f9272)) (q (w 0x11045b581c1095f 0x1124053809f0896 0x16442c684ae8383 0x112422584410382) (w 0xdfc3d083348383 0x1a40e088bd095f 0x24741ea8d59085a 0x12043068abd0b8e))))) (q (q (q (q (w 0x24e42d0864f0906 0x193c09f892d11d6 0x2cd4156828b0cce 0x383449a413f854e) (w 0x1ccc39b89410383 0x4ec59a813f0977 0x4ee57d864f054e 0x12ea09fc53b1259)) (q (w 0x6d42cc42a78c9e 0x110438a853310d2 0x11242258481090a 0xc2459a45918df2) (w 0x16440e046638c5e 0x1d6e1c689410383 0xeb2153c64f054e 0x341a3d0c38105c6))) (q (q (w 0x1bf43988935197e 0x1c6c38b8d0b1282 0xb7c17386a714ca 0x12042438cd305b6) (w 0xe0447e881708ee 0x27963d088870c5e 0x228c33682a711d6 0x193c22584410276)) (q (w 0x2bee0fd8a6a8277 0x24f25b5c62917bd 0x1bbc6af4bb794d6 0x357e1ad8bac9a0f) (w 0x1d626dac2db19a5 0xeb43d182df05ce 0x38360b288bc9bef 0x3886317821b1a3d)))) (q (q (q (w 0x198c39989411c1a 0x193c4f24e0d8c9e 0x11043368e0d11d6 0x2cd24f2c8a30896) (w 0x375438b4b3592fe 0x11042dd866c9bab 0x18bc59a4e0d8896 0x228c70689390702)) (q (w 0x23ac331866c966b 0x198e2258441166a 0x2cd649e824911a9 0x2504706c64f02c9) (w 0xd944df4e238e66 0x22f4713c21b1c4b 0x112c220866d1c46 0xb9c4e84e239146))) (q (q (w 0xe741a388d49c53 0x299438b89410d6e 0x228c32783810d56 0x198c711822911d6) (w 0x23aa331c88713ca 0x2352355c733095e 0xdfc475838715ea 0x193c355894114ca)) (q (w 0xd6c65c46ab8452 0xdec38383a713cb 0x388e19080a9014e 0x84c7128e2b82ba) (w 0x5645048e229c4b 0x38944fe80090046 0x1124053809f056a 0x282634b82ff0426)))))) (q (q (q (q (q (w 0x1aac36c86dd1669 0x282445e46ab910e 0x221c331813b0d56 0x18a4705893c8d57) (w 0xbfc24384810d4e 0x1be468389409413 0x1aac5044b358dee 0x199c49c88870c9e)) (q (w 0xdfc70c46ab8cc6 0x1b407589fc9413 0x84c1ad8279004a 0x1c5c04f8a09117a) (w 0x121c3538b350c66 0x2502504c2ff0902 0x22f259ac6f9073a 0xd7c1ad88eb06fe))) (q (q (w 0x1c5c53581df04f6 0x193c5048697166a 0x24f4333893905fe 0x64c5734a0996d6) (w 0x2c7c424812b025e 0x8e439b836b126a 0xdfc0f58af511d6 0x235436c88fd08ee)) (q (w 0x171c010813b1412 0x24f4306864f0b42 0x9ec333893916d6 0x1aac34b827d008a) (w 0x221c0ef866305fe 0x22f468f8e2a9c47 0x9f401189fd1c46 0xad4355809f0d2e)))) (q (q (q (w 0x221c33182ff03be 0x382c35340238276 0x12042438a6b0046 0x2dac49e82ff0c9e) (w 0x198c35586671272 0x8dc1a34023910e 0x1cf43bc89870402 0x171c38d802108ba)) (q (w 0x1c5c35b86fd0df6 0x193c47e847714d6 0x183436c85a1052a 0x199c49c8b6b127a) (w 0x8c4438a0911aa 0x8e331813b0d56 0x2992331cd491091 0x39c3e346ab86fe))) (q (q (w 0x1de64e189a08e7b 0x70637c8e1d0381 0x7060e0838d1281 0x228c0e087a111d5) (w 0x706011864f0cce 0x24f44fecab917bd 0x228c0f882e314d6 0x23ac49c861b0c9e)) (q (w 0x2ae607588489413 0x1e46b7891d00a6 0x9ac02281df056a 0x120c240848704e2) (w 0x21225b5cbdf0452 0x24740978d590a16 0x14fc34d8c6707b6 0x23f4133892d1c22))))) (q (q (q (q (w 0x70449c861b0c9e 0x117463442678046 0x99c2e485cf0b46 0xeac39187210a2e) (w 0x1a6439c8b6b05c2 0x21a438e813b11fa 0xdfc45e844b0882 0x23ac36b87150e2e)) (q (w 0x282437c89390c36 0x193c22480230382 0x6241d84267927a 0xb6c70089350b32) (w 0x121424382670d4e 0x23ac38a85330902 0x32aa133c64f0df2 0x114424812b17fa))) (q (q (w 0x1414216850b1262 0x384455e891d1ab2 0xf547008935125a 0x29ac6be85c703ee) (w 0x1be460082670b42 0x23f424184770902 0x23ac49c861b0c9e 0x1662133c0230382)) (q (w 0x21a4398837b02b6 0x380429989350e0e 0x120424284410e2a 0x235234cc4490896) (w 0x1a6435b8b35133e 0x7d445e83210db2 0xe74129469994d6 0x24f45838bdf0b6a)))) (q (q (q (w 0x2a413389410d32 0x96c09d864f0906 0x2a601181c11272 0x2edc49c861b13f9) (w 0xb6c18188a303e2 0x193c24084870d4e 0x70405484bb1272 0xe12054c0230c9e)) (q (w 0xa5433641c193fe 0x1b241aa860884cf 0x23544988d071692 0x1b7436d8941127a) (w 0x121c36a86d70db2 0x387c48e44bb8906 0x25024cfc60b0c4e 0x267c49e8699190e))) (q (q (w 0x1a5c12d813b0c9e 0xa9c47589390152 0x1d6c475413b8046 0x4ec33388a30f42) (w 0x193c01180a90d2e 0x121426e87788047 0x87c3e340a98906 0xe0c19c413b841a)) (q (w 0x3ec51942a783da 0xd1c1a4893d0452 0x120c24284871526 0x247402988488d33) (w 0x24e445e862d150a 0x9c40ef81f103da 0x228c16d860b04d6 0x3ac434475b8606))))))) (q (q (q (q (q (q (w 0x22f44cfc8490ef3 0x247469b8b7300a6 0x24f431086271272 0xc0c451875b0466) (w 0x1124225844105b6 0x87c45149fd8c16 0x32744df80e50f8e 0x1bc4304859f0b6a)) (q (w 0x121c1b3866b1262 0x144c2684a098906 0x24b2519c483090a 0x28cc542c9311b82) (w 0x120c24386090d9a 0x1bc45424a338af2 0xe344a08a091466 0x2b9445e4a099272))) (q (q (w 0x188431389391412 0x182c1148233127a 0x28264758e1911aa 0x228c43481ad0181) (w 0x1104496853b1352 0x23ac40d84490896 0x112c22087789467 0x28cc542c8bd0892)) (q (w 0x23ac70c88d513fa 0x7bc5ce8c4693fb 0x28ce40b847717f2 0x24e4029862d1239) (w 0x2b9c0f081e50f22 0x182c47e881708ee 0x28cc5ce80ff0206 0x28ce32c8a6a8f23)))) (q (q (q (w 0x11dc67e879104dd 0x1e46081860b11fa 0x9c431380531239 0x1e4433a82c3127a) (w 0xd1449887210d32 0x27f44248579163e 0x1b741c689410df2 0x182c4758e1911aa)) (q (w 0x27f44248345020e 0x1a6670c88d51412 0x188449e82330eb5 0x16444a0479191aa) (w 0x7c4546893d1bf2 0x23543c889390cb2 0xc0c45182db0e6e 0x8a41198bbc8b23))) (q (q (w 0x1b043648483090e 0x1a9446a85910eb6 0x386434c89350e6e 0x23ac0118481090e) (w 0x1a6629d8ab28b23 0x1d6e10a80290579 0x24b23c8c2151bc5 0x1cdc49a86998d32)) (q (w 0xc2449c891d0d4a 0x1644443862f0c66 0x8c240848711d6 0x9c420980568b23) (w 0x1d4c1ff81f70b8a 0x35f463582c50f56 0x195c3288b9f0f6e 0x154c2be857f0596))))) (q (q (q (q (w 0x6545888ba70e42 0x1b5c47e881708ee 0x1d4e16d83b10df2 0x1d4c0758b9d1091) (w 0x228c17f888710d2 0x112422584411ae2 0x21a407586628ea7 0x2474224844b0882)) (q (w 0x24e4317862d110e 0xd12331c60b0ea6 0x221c46a87538466 0x18cc05480fb127a) (w 0x268458f84d30c4e 0x1a9433184dd14ce 0x1214243871d0e72 0xea401184830902))) (q (q (w 0x267a054c5790b22 0x1124225844101f2 0xf6c599466385b6 0x1a6448e499f8a76) (w 0x1a6631786331272 0xadc03c80e7119d 0x206c053809f057a 0x83410f873c9343)) (q (w 0xe0445188691342 0x1cf6224844b0882 0x274459386571271 0x2a4c0cb82e1127a) (w 0x120c23b83af075a 0x1bec65f88fd102e 0x31f438d8a4d0dfa 0x221c46a892d0a76)))) (q (q (q (w 0x250433186990e7a 0x2a601185910152 0x2a459a8c7d1259 0x164401186630e7a) (w 0x1cc44bf86a48153 0x198e0118481090e 0x1a741d981890b31 0x1a66240848505b6)) (q (w 0x188448e8cc31279 0x18e432889390c5a 0x233a39ec60b0c76 0x27c11082b701de) (w 0x165246ac81b014e 0x30fc4248507035e 0x365c46a89390ca2 0x11dc24084851262))) (q (q (w 0x24d447e88170906 0x2cd438c84610a66 0x268661f8ab891ab 0x205c23b88d50e7a) (w 0x1a64230802311fa 0x24d459a87190a66 0x228c68589a08d33 0x24b429c88690d32)) (q (w 0x110438b871908c2 0x205c23b84490896 0x250234ccb3511fa 0x12ee36b84bb0e62) (w 0x24e417f8a0b1145 0x34cc15b473d8c5e 0x39c077806d0f8e 0x21a4109809f01d6)))))) (q (q (q (q (q (w 0x24e439e8a0b1146 0x221c317863306b6 0x112422584410d32 0x2cd449a84bb0046) (w 0x3bc50b87c680db 0x1e43e3469981ce 0xd3c1bb81dd0576 0x59c0b185988e7b)) (q (w 0x233c15b82bb0d3a 0x1a6419e80e701de 0x1b41c088a310d2 0x12042428441063e) (w 0x1124053809f0896 0x24d42c880231036 0xbfc15b406d8152 0x27c34c88cf06e2))) (q (q (w 0x834011881b014e 0x39c07787c70646 0x164403683a901d6 0x2f4405b89d080db) (w 0x18e416184610a2e 0x1c845328b29075e 0x250437c83ad0e46 0x23f440b84770cc6)) (q (w 0x1f1e5c486088d3b 0x1124220806d10d1 0x1a741c088a30896 0x164405489350976) (w 0x2a60fa833880db 0x22f449a813f1b5d 0x1c8209fc59100da 0x11dc34ec7b70c72)))) (q (q (q (w 0x1c8a23bc6f911fa 0xcd448884770a2e 0x118437c88fd102e 0xdfc33189410d56) (w 0x4bc00e833888ef 0x7cc3de89388cc7 0x12ec23b833903fe 0x22f41bf8daf027e)) (q (w 0x22f2036c59100da 0x233c1bd413f8ef2 0x16460f6833888ef 0x2a123bcc11306ad) (w 0xb6c18188eb1bfa 0x8c24084870d46 0x36d445147bd80da 0x14ec4d4813e91ab))) (q (q (w 0x24b4224844b0882 0x23ac18488871146 0x1a8c49a87bd11aa 0x121c240802300da) (w 0x4fe1bf813e8f7b 0xeb246accd31145 0x1ef439b88eb027e 0xb6c224844b0882)) (q (w 0x8c036869f0d46 0x24e209fc4870902 0x105c1ea83db1932 0x8a45ef893d07f2) (w 0x1ef6029861f04e2 0x32541f680e70799 0x1d1418e49a19932 0x29aa18ec8fd102e))))) (q (q (q (w 0x2e54095871304be 0xc76116831d01aa 0x9c4022899d0859 0x30442d086bf063a) (w 0xc7624184810c2a 0xc7449e834f17bd 0x1ef448e89a11272 0x1be416d881b094e)) (q (w 0xbfc44387311282 0x112422088690976 0x23ac1bf88bd0896 0x11da18ec3410e6e) (w 0x1b34365873d01de 0x206c053809f09b6 0x365c09d86f50642 0x24c41a884850906))) (q (q (w 0xc8434c86a3063a 0x23ac434837f117a 0x1204011869f0e6e 0x1104224844b090e) (w 0xc8434c8371125a 0x11041bf88bd10d2 0x4fc42484490896 0xbfc34f873711d6)) (w 0x1204243806d0d46 0x23ac16d83ad0046 0x1b4351869f0e6e 0x29e0118481090e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(6,1053962173398220933),(10,1053962173398220947),(11,1053962173398220963),(12,1008895386771816544),(17,1941711),(42,9740061028098951421956),(43,9740205143287027277828),(44,9740205152083120300036),(45,62870636635070970534658181),(53,756688309946753156),(54,1908943),(55,900812294652502148),(65,4482927558662444386088048768786577),(75,14942214005766452543494),(83,123708951076952),(84,55529364168745),(96,53199119357142800555049013),(98,106115087179830),(101,113261577248902),(108,3210102791484442091539),(121,12080873624),(124,53330676416537),(126,382823562593116179),(134,10256632915856673923090),(135,10256777031044749778962),(136,1744450650320982405170890815881220),(144,819742003801809042),(145,74356833941526190629372056),(147,31434100668023791245598745),(158,36875816517913547857305606),(159,1695897),(176,121501739647029),(178,69826236555309),(190,1004400035360940166),(192,139653010940059),(194,74356907868128918665347224),(208,549494686386659373),(224,11658630518499384328228),(228,95042092008905096180214940642416841966230317176061958),(231,29620711947609596695445539),(236,9224480046622017118371),(257,1215534907998890583072978362745919069040459780),(275,113261308829853),(285,10846928735012546469922),(286,10847144907794660253730),(287,10847144912193109418018),(297,819750800968704162),(298,1035923583082487970),(299,1035927981531660455),(300,1035927981531652258),(302,4353724368360273518633),(307,1067481769849749549),(310,4095645584566042001416),(314,69825766793261),(328,15771918490),(338,53332018634788),(339,3557138473),(357,8523710556),(358,77380624464303882124443856),(376,7600927850414807957638),(378,7600927850414539522182),(380,927847637989965958),(384,8707732492637753811089),(418,3691298838),(422,59380138156092),(432,486445941139087396),(442,1153052362061488304),(444,59380138180693),(456,77378853383189981060923526),(477,9482689409513252151436),(481,89070240825411),(486,887298196832829572),(487,109412279795844),(488,950348591616016516),(489,1022406185653944452),(498,11953868503918762827780),(499,11953940561512800755716),(503,125358017413317),(504,112163609419908),(505,125357748953220),(506,125358017388676),(509,179226167279687),(510,179227241021511),(511,179227241136199),(513,14362935495),(514,15436677319),(515,15436792007),(529,74357535088955371766227094),(543,14942340130748496445506),(545,923326993851793540),(550,986377388634980484),(551,1058434982672908420),(553,128657491853447),(584,1513254010118275088),(585,1513262256791060496),(598,4353868500592994476102),(599,7248289845),(603,119861130453138),(611,292185285143130409415026720791),(617,999917878962077846),(620,927847637990088838),(628,436900846740365337),(662,499958389490360388),(676,15034196124),(678,9445602261633785372817),(686,12913153249393756520478),(687,12913288357932669026334),(688,12913288357382577635358),(696,1008928926708973726),(697,1144037465621479582),(698,1144037465621446814),(699,1144036915530088606),(711,50583441154108),(712,32988905971753),(724,4353900032386247475235),(725,14647192232167689969698),(731,609128765797343324377466404998),(732,1053968771944571042),(737,50583374045252),(747,8707903660212067082409),(753,8302034753246343725209),(762,14794640053176776130566),(763,71335183677927803335671893),(764,633895425966095133300089233584),(769,1071984270166769830),(771,8781690628810659405990),(804,9076798002144061104275),(805,131403183644834),(806,810731502320492592),(817,3246897202089729138693),(821,8523620439),(827,1648386740300103782),(828,1648378493627318318),(829,1648386740300103726),(835,1148547113166889158),(836,1044961020786016365),(837,1144045712696983726),(845,33551602663466231138893870),(846,8032148676692631395262363811283010),(853,69826236653621),(914,8523726942),(915,4706014259377751952948559950749830),(925,207996898847158477818741964804),(927,14499438098204019703812),(928,4353927054535982620710),(929,14647012050793696116740),(931,14794766178158820032578),(932,14610172612439680614406),(933,9445804952208077758609),(934,15089787958356128956422),(937,56628540153878),(938,3350793),(939,14351918195407746891782),(940,14462598659850004201478),(941,1062946280693899397),(942,927838841628508294),(943,14499618279578013556770),(944,3763523139640452431888),(946,3252503),(948,3350807),(950,237708063293524588112805756934),(954,3318049),(955,3350817),(956,74355727132375418844422291),(957,3219749),(960,3252519),(962,3350823),(964,193133457167108237248782532614),(967,2498849),(968,8707655931444424056965),(969,3219773),(970,3219781),(974,3350845),(975,89070240825351),(976,4362444841),(977,14499618272979467206722),(978,3252549),(981,3252551),(982,3285319),(983,3318087),(985,269902968788186869195566759980),(986,14832353435),(987,14610298737421724516418),(988,262472305979671137239970709570),(989,3285357),(994,89070240825423),(995,609138438938069845619039060134),(1000,900808995714924616),(1002,774708206148550700),(1003,756693807639068712),(1004,486445941139071012),(1005,1144003375592931454),(1008,1035941175604043933),(1009,1026909785281298532),(1012,89070912028804),(1013,1035916984536039526),(1014,963859390498111574),(1018,89070240825428),(1022,810737003167514676),(1030,864780198695960640),(1032,126456052408487),(1039,819744202422255670),(1057,729666712316706840),(1073,423386199433338905),(1076,128657491853468),(1088,631419546219511710234533109894),(1102,128107467563177),(1115,8043699256026075586624),(1127,52292351196454935610835076),(1130,113810996731952),(1138,128657491853396),(1149,986377389238960260),(1151,3557179437),(1152,64874877460502),(1154,1026913084486623269),(1156,1035927981732987047),(1158,11602029752402043787644045980056605914803732529156),(1160,14647012061241271173124),(1162,7416383839136856023180),(1164,120408536825988),(1200,15034138713),(1201,117661166739545),(1202,423386749323370518),(1203,495453140528062505),(1204,8523224525002375504008),(1205,7379512873936181411912),(1206,8301962670360853979270),(1207,1062946280693784716),(1208,584378126958095135251296002188),(1209,193133457167108237248983973894),(1210,140201558147206),(1211,1126020315312636061),(1212,9445602257235738886297),(1213,15089733908562725355524),(1214,9445804950009054306449),(1215,11878801468),(1216,1013430877136019603),(1217,2150158270771006118228631549427716),(1218,121501941145682),(1219,4026982453),(1220,9076798003793328914582),(1221,1582191373794258791636246970105860),(1222,3984965149814423920681),(1223,486445391383207977),(1224,9224480046622621188243),(1225,8707655931444088512657),(1226,9445746397716004733073),(1227,53330676514841),(1228,454917992216961065),(1229,1044961022799421613),(1230,108307801612370),(1231,3726679200437400838204),(1233,4362510386),(1234,55528894382125),(1235,14362787959),(1236,50581092016169),(1237,14831943740),(1238,15906611260),(1239,1049448671051579432),(1240,4058752127205888016406),(1241,47832447057945),(1242,193140408490553001469529890820),(1243,109963310735432),(1244,109963310071832),(1245,126457260343401),(1246,8301962670360853946502),(1247,12349513892),(1248,9408852900770680676486),(1249,8191327264457341984921),(1250,9445777926758532939921),(1251,35667370430758769427669033),(1252,1062975419295539364),(1253,9076870067985375895718),(1254,463901001410486308),(1255,609131183648982553635815882898),(1256,2150158270771006118235229424582662),(1257,8449514108801221181593),(1258,1049449226176331828),(1259,95668115996756),(1260,8560302678878136615048),(1261,833258850064269364),(1262,8412530542063915925548),(1263,574455261469352872568051630124),(1264,69218419556783805007446152),(1265,97318120980524),(1266,100617462063273),(1267,8707908161613006905520),(1268,9371873837080227266654),(1269,47834460618777),(1270,5839167556),(1271,70126110225834137407783044),(1272,125906430894243),(1273,101167217844387),(1274,1044953874698936456),(1275,609128765797343324377130909840),(1276,3984965149813551734820),(1277,113262650851462),(1279,3691421732),(1280,6174728277),(1281,574469467638996418572978274436),(1282,56631627382820),(1283,9076626847213192241302),(1286,69825766850605),(1287,8523368657784919367830),(1288,31435797948646749693878342),(1289,70126220757662197494259848),(1290,8560118012050081652872),(1292,1062977070912282820),(1293,70126146975189502417723528),(1294,75565464586201946448330886),(1295,9076870067985376362694),(1296,1031425481348817032),(1297,1062946280693858467),(1298,8560118009301034098824),(1299,1148531167630327942),(1300,9445746396615218036889),(1301,55531511750701),(1302,9076820523440733208726),(1303,572024230804987991),(1304,67077457846357),(1305,56631627194404),(1306,53332220223556),(1307,69826236915797),(1308,7416419876731041923208),(1309,1008900880973963325),(1310,999920078253867162),(1311,1062977070777532579),(1312,8523395679382683590806),(1313,1044961020786090148),(1314,8560118009301436801160),(1315,414377898519330841),(1316,113261979762822),(1317,1153049061915754607),(1318,6174507059),(1319,99517077856296),(1320,4353854987594887520281),(1321,9445881511201578803369),(1322,8523595827),(1323,396363501016678453),(1324,3726625148993857298457),(1325,3837319124235667931153),(1326,51682885672982),(1327,4362215433),(1328,31435797948646749224091656),(1329,70126220906306276448059542),(1330,8523710524),(1332,25692736069540179337207812),(1333,59380540940324),(1334,8523364151435908800665),(1335,3837386668332527419400),(1336,1076457628526428294),(1337,5192928283521250221999108084056198),(1338,13221158997),(1339,129208187396292),(1340,927838841360072838),(1341,8302025743848535761049),(1342,74357129233564152391721113),(1343,1108014716520554694),(1344,77380661222661497512263814),(1345,70126147164348933305843845),(1347,1144045712361414830),(1348,29140413947940),(1349,3800358072196287201288),(1351,486445941139144740),(1352,100063477383175),(1353,56628540227625),(1354,1040457422434017446),(1355,74356870835014338048475289),(1356,7600882812219242602649),(1357,8560320698774203957381),(1358,40134926082070),(1359,923333042709495965),(1360,3837138964855463813125),(1361,9445795929614049476777),(1362,8707903660214080315556),(1363,14647012065089696374790),(1364,9076793500193768792262),(1365,396356902134743065),(1366,382846103252631577),(1367,108308070072405),(1368,454914145805574217),(1369,454916894853079113),(1370,3837377679278167588900),(1371,436895897461399574),(1373,7969961829224420925593),(1374,486445391383535689),(1375,414379550068875332),(1376,17047142519),(1377,968375087236694163),(1378,139650124685438),(1379,129757876101284),(1380,1031430429688086697),(1381,125909249663177),(1382,50583374045209),(1383,292766964148150304),(1384,4353927054535982620742),(1385,8781695141208057897161),(1386,130300315967573),(1387,35667149065325185036001318),(1388,47832447205401),(1389,74356833937021490886369432),(1390,1112518865702125732),(1391,752158315597078536),(1392,9076766473646993752159),(1393,414379549934395428),(1394,55529028624425),(1395,1582191373794443236556237485244420),(1396,30240126902308),(1397,67626139844693),(1398,123155503587413),(1399,53332220223570),(1400,574474001664461016664517189785),(1401,135802035544228),(1402,64874877460518),(1403,905324691513983121),(1404,12953288830),(1405,486445391383273517),(1406,31435650374687562276347921),(1407,531454996156563478),(1408,15053020595190753755202),(1409,1144019866924589109),(1410,628947897159993720095716720790),(1411,1148545463832297670),(1412,396347005456244744),(1413,70125113957525223174881433),(1414,396364599655604232),(1415,531454995955327023),(1416,8523792478),(1417,9076870067985174831270),(1418,6174507061),(1419,46731391868936),(1420,11073413173),(1421,8338730057169286496419),(1422,792728653515743372),(1424,47152018080079915230937104),(1425,609131789255712062669834862615),(1426,105561572507702),(1427,140203236565190),(1428,8523579452),(1429,7986446389),(1430,15034196175),(1431,4353827965997123420182),(1432,553993337607725124),(1433,414379549934518332),(1435,819754648856666166),(1436,129208187396260),(1437,62870636635070971071570060),(1438,131400163344502),(1439,65289927187904618030112904),(1440,12949965645805820968966),(1441,1148531166959239302),(1442,32989040255012),(1443,8560226109437798056007),(1445,1026913077574344741),(1446,927847638392504454),(1447,8560284664479895593158),(1448,117657945448533),(1449,1153052360249286801),(1450,2576158202530426355634464432177158),(1451,55528894382121),(1452,8523395679932774949014),(1453,9445881512850846253229),(1454,9408902454662380519569),(1455,9445881510651823202480),(1456,122604070322294),(1457,56628540252201),(1458,1013416031379914912),(1459,1013416031379890336),(1460,743144521957285941),(1462,9408852908468805566609),(1463,6494033130150792765585),(1464,1026943871617933408),(1465,3726571092053426774024),(1466,8560320698774136848516),(1467,3837170490052855488520),(1468,193137990638882247014325813254),(1469,9408902454662783312048),(1470,9076770979996205891679),(1471,8781690636508180562086),(1472,414379549934559237),(1473,1582191373794258791633498526580740),(1474,74357461333478982599090322),(1475,792728653180133516),(1477,1053962173263740972),(1478,999917878961684551),(1479,30528623955072464741277704),(1480,1053962173263904832),(1481,1053962173263806516),(1482,50583441154067),(1483,382836206641291283),(1484,3837107435809445978117),(1485,531454995149824019),(1486,436897545118228497),(1487,2576128492272046993798200480104454),(1488,3726638666390681493540),(1489,463926291654434857),(1490,252563344724350988826827685894),(1491,69827176439895),(1492,2576128492272047016320048250077190),(1493,463926292661215268),(1494,101167352160420),(1495,126455112851618),(1496,1053962173263822902),(1497,1008892082800304153),(1498,262470492148165809933201719312),(1500,40878466961410817424006821977403351122),(1501,5905784839),(1503,40878588658345829868817308748528033828),(1504,53332421574741),(1505,941305654743334944),(1506,98966449619076),(1507,1053962173263708200),(1508,7971237064722546470772627455754246),(1509,999920078253867165),(1510,69827176611919),(1511,237708063957665923211175526406),(1512,572024230804463647),(1513,136127570000526976178834296865758493327364),(1514,52232909946965),(1515,427890347474149401),(1516,35736879570961),(1517,14462679751585358856222),(1518,797194311400996900),(1520,105784551419032553904578590),(1521,7099157834924654497212896121626654),(1522,48384216547405),(1523,490942942824538189),(1524,53332220174368),(1525,75566940325728392431321220),(1526,396339309344661509),(1527,48384216539213),(1528,48380659310599),(1529,3579091738698311180320),(1530,3837251552646923583513),(1531,99516675235864),(1532,468400752277372933),(1533,4787228088294237820824163638861981),(1534,396352504088174609),(1535,106115154485412),(1536,486445941138989091),(1537,486445941139087401),(1538,100067638698036),(1539,9445746397716005068960),(1540,9445746397716005101728),(1541,71334740861516989100040349),(1542,468400752277348360),(1543,35738154688537),(1545,1062975419295498403),(1546,807172572763133262769930436646),(1547,980472087565787576298069237766),(1548,2393517471826331020040672383205380),(1549,3837170491702391414819),(1550,65965048824849939653355528919397318662),(1551,144294679174493008525923804766253923483652),(1552,1148542164492017842),(1553,77380661308244735919988896),(1554,564532698138107373520033136656),(1555,17614096578917603432241712414689796112),(1556,1062976521022021796),(1557,69219341839909105148010557),(1558,50583441154115),(1559,53332488683599),(1560,815246101426765868),(1561,125906229436460),(1562,1031425481885761580),(1563,31435318297265438485454873),(1564,123157450342496),(1565,109957136154649),(1566,3579064697305511960584),(1568,628911625031406149845175746576),(1569,414381199403425860),(1570,14905257468874591666192),(1572,3837377679278167367685),(1573,1031425481885761709),(1574,1071984270166646947),(1575,1071983718397567139),(1576,35738154819625),(1577,48384216432659),(1578,396347005926105113),(1579,38387896309791599660097561),(1580,69825498619964),(1581,58337054090504974547550261),(1582,127008962355369),(1583,2048768509300306193827614299308036),(1584,99516675235919),(1585,1153061708850094302),(1586,382846103252623385),(1588,33551602663466231138893873),(1589,499956736397221924),(1590,4501537032622934736915),(1591,15052993565896005427204),(1592,99516675235924),(1593,436899747295649815),(1594,14966317174),(1595,481942341511651369),(1596,127008962420909),(1597,126455985225830),(1598,67076719550524),(1599,8523404677778193956936),(1600,633902075020948267349203140680),(1601,1076430138118160478),(1602,77380034168492421826535621),(1604,53332018872345),(1605,53332220239957),(1606,4501537039771236974642),(1607,900819442149245000),(1608,6789221573774105788470),(1609,6107603004),(1610,1044961019779457187),(1611,32644834507276465109377092),(1613,1076460377775333538),(1614,468429893160771625),(1615,1153027619828375712),(1616,572024230268117079),(1617,69827176415287),(1618,8523595831),(1619,3800484178484351311913),(1620,14499438109751106387972),(1622,887309743919513732),(1623,129203757678755),(1624,9076622342513851834518),(1625,69826908110899),(1626,8560302678878136598664),(1627,819743653069250706),(1628,101167217877161),(1629,128654404575399),(1630,55528894382085),(1631,53330676514847),(1632,9076838541686392299686),(1633,35667370430758769427931209),(1634,71335183677961895713243301),(1635,25088088696799575236804612),(1636,3246847655897093898265),(1637,999917878962077719),(1638,2576170576490284032236265043787782),(1639,4353854988144777797702),(1640,125359158239364),(1641,4362469421),(1642,7248568412),(1643,116004987011157),(1644,6161744005855139651654),(1645,1044936279962468485),(1646,486445941139406916),(1647,3984965149811873849380),(1648,14647012065089696088068),(1649,486445941139210300),(1650,436884902009708561),(1651,144295842289536806560234485344763241545734),(1652,274854729019137892834475524142),(1653,119688157624837165476757564),(1654,6510305340),(1655,609136625549358428172275081269),(1656,69822679785510),(1657,973056536625205464232729034756),(1658,35667112104275346490728470),(1659,3800421139085892444185),(1660,148379895306585960579731324446134734209028),(1661,4353827965996116631574),(1662,1582191373794627758048966672064521),(1663,436900846605959193),(1664,3800421132487614578713),(1665,292180447668748317349927657494),(1666,14462814860124271362078),(1668,2555846082063747991168796903096350),(1669,7181140013),(1670,9445804952208547356841),(1671,35667112131297494145056841),(1672,35667370430758767548620841),(1673,436900846807162889),(1674,1153061709118496927),(1675,1148555359906701527),(1676,864790644122951725),(1677,69823915659915026832359586),(1678,7600927848764735201414),(1679,8560158544446459527332),(1680,129208120172745),(1681,91882088771732427979923472),(1682,982954919004746136508650536964),(1683,3837377668281373466660),(1684,4353900032388126613551),(1685,65288746528717261757423752),(1686,55529364168749),(1687,77077544324046700810731654),(1688,7600927853713611366534),(1690,3984965149813753159748),(1691,57181383073837),(1692,7181475900),(1693,59379802636373),(1694,1126021967399051411),(1695,42373889006630359676255567456345555030),(1696,77077212341178725563400278),(1697,1017911384065999011),(1698,9224362949179656364115),(1699,8449626689441224130645),(1701,1112484776747786402),(1702,8560118005452542083217),(1703,896316943174353028),(1704,125358017388681),(1705,7969822190145161576581),(1706,9076838516946373992598),(1707,70125113957525223174865041),(1709,7896071203610115440665),(1710,1144045712898310318),(1711,100617462030500),(1712,572024230804987935),(1713,7951019038277249810684646955024390),(1714,69823067046632843430404230),(1715,572024230268092503),(1716,128654404575394),(1717,70126220906306276448305288),(1718,130307430326404),(1720,69825766891565),(1721,125356473598052),(1722,7084364964908001017920),(1723,9445777915215808602288),(1724,70126146975193350909526149),(1725,8449514110450958409861),(1726,69827176489007),(1727,8449545644995675234437),(1728,70124486732196270763475077),(1729,1107986675685277831),(1730,7785341243557791547526),(1731,116004651466837),(1732,69826908110942),(1733,864790094702682136),(1734,13691846853),(1735,9076626847213796245663),(1736,2150185509078721673959301611405318),(1737,119688157602319167339905084),(1738,4353895527688249614374),(1739,999917328065290387),(1740,70126146975196649444638853),(1741,9076798002144061472947),(1742,574464631308560197744541761668),(1743,7268485587786690797638),(1744,8707894651363880632489),(1745,454911946580967497),(1746,70125113998062017867710609),(1747,1040457421293019305),(1748,1112518865903722660),(1749,14698250387),(1750,75566497671433415650746522),(1752,53332018733109),(1753,1144042962843959422),(1755,9371761230047985303678),(1756,1126029111405682842),(1757,76776013921974089604808858),(1758,8560302670631463493768),(1759,53332153114649),(1760,6510272597),(1761,130857454854279),(1762,1126029114962886829),(1763,127005204226211),(1764,572013783833567273),(1765,77077802695573816066187432),(1766,119988322805682997972582406),(1767,4362510372),(1768,59380138090556),(1769,55531847393340),(1770,59377654865956),(1771,55529699713065),(1772,463926293533401129),(1773,14832099436),(1774,792729753295814796),(1775,13540261456164526620678),(1776,3579064689608527888401),(1778,1842007436060688428),(1779,6778429485),(1780,53332018692149),(1781,53332018634797),(1782,819724957679845430),(1783,112161729937549),(1784,486445941139349577),(1785,59380406591561),(1786,15905841212),(1787,17614096554156082120668584333721976838),(1789,47832447229977),(1791,1026919682362122292),(1793,53199119402182096639008866),(1794,864791188107345973),(1795,6644228134),(1796,35666558697448435058401305),(1798,130300651151405),(1799,125355600715860),(1801,572010484694786101),(1802,121508920295477),(1803,14610253670086147768336),(1805,66498557846091724097822860),(1808,1031430429688012966),(1811,125907034874025),(1812,144294678971646624732516993322805295824902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27d4214802700d5 0x29c26e8503123a 0x1a8c241809f05fe 0x8c240848700da) (w 0x23ac46a813f1092 0x1a7c35182db0e6e 0x121c240802300da 0x6541c083b2804f)) (q (w 0x386a053c8a305b6 0x196449c89f11bde 0x21a44968b2d1462 0x250415388bd0df2) (w 0xefc1de8733110e 0x228c05388eb0612 0x112404f844b0882 0x23aa04fc9351092))) (q (q (w 0x212416d830301f2 0x1a8c013809f126a 0x1204011806d0d3e 0x94a011c13f090e) (w 0x37343db402783ae 0x143be820080db 0x27e17d80c0800b 0xd5a053c01f1369)) (q (w 0x11642c2413b864e 0x98c096413f8b06 0x31e063806a83af 0x8062a184b11795) (w 0xc762d987091b89 0x36721a8c52b0da5 0x18942d68b851506 0xefe1bf885e877b)))) (q (q (q (w 0x11061bf83831131 0x112603e802d0569 0xe9a225c383115d 0xfac6b544598512) (w 0xdfc47a43eb80c2 0x1206011896c88ef 0x2202055c0230155 0x8c4fd44838046)) (q (w 0x121e0118a48890b 0x26f225dc0231439 0x8c17c452b8046 0x16ce01189f685f3) (w 0x27a234cc0230eb9 0x8c4e0473d8046 0x1d760118a268e8b 0x2d0a3bec02312e9))) (q (q (w 0x8c06547bd8046 0x205e0118b4c8197 0x136200bc023002d 0x8c54c44d98046) (w 0xbc601182f09037 0x3200ac0230029 0x8c1c8400d8046 0x21260118bfa8723)) (q (w 0x3472440c02314f1 0x8c58248878046 0x22f60118a729147 0x34fa46ac0231a5d) (w 0x8c69848eb8046 0x24760118a8091fb 0x359217ac02305e9 0x8c3f0492d8046))))) (q (q (q (q (w 0x89e01182268fc3 0x1582011c0230b6d 0x18022dbc5870a2e 0x74412949318d02) (w 0x24e634280aa926b 0x24f601f804309ad 0x1b5c3588b030669 0x250600b87d08d63)) (q (w 0x273a4b6c627160d 0x10c5384975849e 0x268621486a90d3e 0x17e24dac6811a2d) (w 0x372a4dec30d0942 0x270620086810c4e 0x1faa4e7c5b10da5 0x27a600a8017001a))) (q (q (w 0x16024fac39311b5 0x186c49249f78922 0x27044a649fb8c3e 0x5c00c49fd92ae) (w 0x1fb2504c015001a 0x282e0068015002e 0x353a50bc5050b35 0xe1c3584a1d8656)) (q (w 0x31442e46b19582 0x29261bf88ec944f 0x2c0a533c37f11dd 0x3812539c6d7073a) (w 0x29ce5958a730dba 0x29e631486810c05 0x2276304889d0c01 0x1ac2540c4fb1875)))) (q (q (q (w 0x2032358ca73071a 0x18e46344a7381c6 0x32c01682789507 0x336a542c05d1aa6) (w 0x2aa546c3630492 0x90450d4a9980ca 0x2ae66c187bc9437 0x1a82582c24f0c09)) (q (w 0x25a258fc69f019e 0xfa400b49699102 0x23ae00688ea9657 0x3400a80170fc5) (w 0x2cd60d580aa965b 0x1cba5a1c0151085 0x34322b7c7050ade 0x6940554b498c52))) (q (q (w 0x88c2ed41a5836e 0x2dae50e8356969b 0x2dac6604b899146 0x2dae1b18249151a) (w 0x2e263148a8d1711 0xcca5dbc0e310e9 0x3a44064bbd86fe 0x150c2a28a0a97bf)) (q (w 0x1c0c382801697f7 0x3400b8b429823 0x30ee01785d89687 0x30fe20b8a5b00a9) (w 0x250a4bac01312e9 0x2c12623c94b0dc2 0x3a43fa4b058b6a 0x31644444c6781c6)))))) (q (q (q (q (q (w 0x363c09c8968990f 0x32660c785828273 0x21e2655c1f51741 0x8a45ee4cc186fe) (w 0xdfc1c0889497bb 0x341e3798d5499b7 0x341c686ce130ff9 0x46c0a080e301d2)) (q (w 0xf5c3d94d1d8a1a 0x1c6c37d86fd1352 0x2c0c63e853b1666 0x24fc44989291956) (w 0x137468e88c9122e 0x4dc6838c669a3b 0xdf42c84d2f8282 0x347668e8d2e9a63))) (q (q (w 0x319a4ccc9990b91 0x7943a14d2f844e 0x14f431c869a9a67 0x31644354d3f8a6e) (w 0x216c1df88751a93 0x1eda68ecd1d1a9f 0x2e9c5e08be50dfe 0x2cbc4104d55894e)) (q (w 0x1fb26acc0370076 0x11ec5d24d65800e 0x35ae2aa8cce974b 0x35be08680d50669) (w 0x2ca43558d3f1b11 0x240c444855518a2 0x252a69fcc591286 0xdfc69f8d9d9bd2)))) (q (q (q (w 0x34fe68e85090bbe 0x1e8a6d7c6ff174d 0x36d62c1813f0a6a 0x35ac1fe87ab1aa9) (w 0x22ec46488c1117e 0x10242848d3f116a 0x34762ef84dd1a3a 0xcd269fc37f1185)) (q (w 0x37160b78d5594aa 0x8fc1ff87af0f05 0x1db417483ac847f 0x209449981251b8a) (w 0x230c44683af18a2 0x1ebe68e89591a7e 0x2c0468ec6730e41 0x154c2bf841307ae))) (q (q (w 0x17d41ff86f90e46 0x1dc43b987770f56 0x23a426285df0332 0x137430f88e3100e) (w 0x1b4c2678a1e9a7f 0x2f4439286f70cde 0x1bcc1938d3f0aae 0x32ac47985ad0a1a)) (q (w 0x137447888e711ee 0x303411f8270899f 0x22405b805115fa 0x239c262861f099e) (w 0x13742ef83410a1a 0x2d5c1f3423f91e2 0x2f944f6800101aa 0x1ec43ca8769021a))))) (q (q (q (q (w 0x29741fe816d0f52 0x23bc2aa84a71ad6 0x49411f84090a12 0x23dc26e85df0682) (w 0x34743d9400191e2 0x1c8c2c385530916 0xa5437c853b1462 0x23a465580010882)) (q (w 0x23c447388f711c6 0x3a41e8410d89ba 0x161c31c8ba8847f 0x14ec5188b110e42) (w 0x201c000810d0df2 0x239c45988f711c6 0x1ebc26e88f110fa 0x1ea46d78db4821b))) (q (q (w 0x23bc2aa8d6b07fa 0x408684090a12 0x137447188e90bbe 0x23c447b887d1166) (w 0x63d788ed0f5e 0x23c40008c5911ed 0x1af419a40018f5e 0x1ebc00088ec821b)) (q (w 0x4ec6c181388003 0xd8c12486f3064e 0x3a43fe40018002 0x133e07580008273) (w 0x1da607280ed0fd1 0x41ae87959a0e 0x155452e4001899e 0x2267c86b10da)))) (q (q (q (w 0x3b44064001826e 0xb6444e47af81ca 0x227634c82b88f63 0x229250fc6990579) (w 0xf454c4b579a62 0x16141748bb49533 0x333268ec3b1027e 0x34fe0c7819717ca)) (q (w 0x347417083f90d35 0x34fc23d83b1027e 0x1c9437f87010cea 0xf1c2538555174e) (w 0xfe4432413f88f6 0x37a269fc8731a3b 0x36d67098daf9606 0x339e6858ce7159d))) (q (q (w 0x14dc6738d2f1149 0x2ca46288cbf0a7a 0x24ac40e89031492 0x36d66da894b19cf) (w 0x19c43d187631add 0x328429e85370996 0x2ca42aa810d197e 0x24ac4818a490df2)) (q (w 0x1322086c9491286 0xf1c1e489070aaa 0x321e6608c869b8b 0x136a6dacdb51126) (w 0x1014588854f19ae 0x1bd408d8509117e 0x370445f4cd789ba 0x36d44648cd71182))))))) (q (q (q (q (q (q (w 0x2d5266bcd4f0002 0x35f44128933098a 0x353e4ab89590df2 0xeb41d782e90ed9) (w 0xdfc588855b1b6b 0x24cc41286f91afa 0x255c0928d4f129a 0x230c1bf8959111a)) (q (w 0x2f7a66bc00119ae 0x1014391854f1b2e 0x217c3f086f90a12 0x2f7c51788ee97bf) (w 0x23b2517c6f90882 0x23dc4788a2f18b2 0x28be0008cd71166 0x287a5efcbaf0275))) (q (q (w 0x74419f4cd78cce 0x46c65882d504aa 0x3ac436835d063e 0x353c37a886c9a9f) (w 0x4fc4394d4f81d6 0x13146b58d5901d6 0x28bc00084dd1a9e 0x353e075886c827f)) (q (w 0xeba6f1c0eb10d5 0x4fc6f1457d8afa 0x293c517413f945e 0x3ac437413f827e) (w 0x4fe09f8a2f1bd3 0x625d7cbaf1961 0x217a6f7c2250422 0x4fc5178df981d6)))) (q (q (q (w 0x4fc5628a2e827f 0x136c1cd8572827f 0xd5c12083d1089a 0x3a419386f51b06) (w 0x2d8426d4a2f81c6 0x2aa6fec4a50d6a 0xefc6a44e0195ee 0x3a4705c85b1a93)) (q (w 0x1b443658d8317d6 0x2c442a784db1b2e 0x143437a811b140e 0x4fc1b18001080a) (w 0x38660748d0c9c23 0x343600380111a19 0x3806120839b1c01 0x67c59a4e1b8732))) (q (q (w 0xd8c70d8e18833f 0x3436071813f1a1a 0x343470cce1310b5 0x281c6334d0d9c22) (w 0x143443583630dea 0x1a7a708cd0d027e 0x274431981971786 0x299433786710c9e)) (q (w 0x14dc6c48d7d197e 0x155437c8b290a7a 0x24ac40e89031492 0x142445f89431292) (w 0x15f45944bc389ba 0x2c442aa88c106fe 0x2f0c708811b1c3b 0x343409f80010e72))))) (q (q (q (q (w 0x29ce0748a729787 0x343626486b50e45 0xf44708c0e910bd 0x281c20284db1b2e) (w 0x23bc37a811b0a12 0x2024588854f0aaa 0x4fc1b180011786 0x387e4f987689787)) (q (w 0x2f0c09f80eb06c6 0x82410c87ec9787 0x82410c87f49c47 0x82410c880c9c4b) (w 0x3a407180189c57 0x281c717c86f1c5b 0x8ea718c3630dea 0x38023bfc73f0efe))) (q (q (w 0x38061b18399104e 0x38be718850d1c5e 0x1db44aa85a11a51 0xeb416d80b71af6) (w 0x38c64128933075e 0xeb405b82df0ed9 0x220413c4e33875e 0x206c71988a89c6b)) (q (w 0xd8c0928e310032 0x38c647888251266 0x2f0c09f81371c5d 0x38be07680189787) (w 0x21d271bc5551621 0x101408d8363145e 0xbf40554a2f8a12 0x38e6103827905de)))) (q (q (q (w 0x3a40718e1b0fb5 0x20cc1b1850d10ea 0x2f0c000813f145e 0x4fe3ee867a8003) (w 0x2aea517cac51191 0x2fca50ec6d1143a 0x12242c34ac58aa6 0x2b2c5c84bc38d46)) (q (w 0x386e66d8c5897e7 0x3a407187fd0fc2 0x384c42d835d0bbe 0x110419c4e3b86ba) (w 0x38fe44c81ed1c7b 0x3a4071880d0fc2 0x21f4720c85f0bbe 0x38ee1ae8e3b1166))) (q (q (w 0x2d5e63387e116ad 0x7cc39f8ce50eb1 0x1fcc4338315062e 0x32fc19a833910c2) (w 0x177c5ab83bf18a2 0x22fc71d88891c76 0x38ec4768e3b06ba 0x2584709810c96af)) (q (w 0x3704460410d8bbe 0x38ee6f188be99cb 0x18542f686b915dd 0x6ac435885709e6) (w 0xe6c0558a99028a 0xfdc20282290496 0x228c6c1813b17be 0xc9c2ef86f50236)))))) (q (q (q (q (q (w 0x3ac71b886c8497 0x92c0868e3b19ca 0x2d5c0008341024a 0x92e2d08dd8821b) (w 0x21f46fc8e411165 0x1f84454410d821a 0x21bc6988b579c5a 0x37a44614ce58bbe)) (q (w 0x23c44468ce51bb3 0x384c673410d821a 0x1ff41138e1a99cb 0x3a40718ce5117e) (w 0x339470c886a99cb 0x228c68383ce99cb 0x1e52673c6f30236 0x21cc67384cf01f6))) (q (q (w 0xd7407280eb01da 0x133e086800119ca 0x133e2678a4f190e 0x8fa25bc52f096d) (w 0x23bc08d84d50966 0x11042a78555044e 0x1be462c8723077e 0x23d437988090002)) (q (w 0x23b426788b3021a 0x3b41e7410d899e 0x432297c0e5047f 0x38b2086c4cf1bf2) (w 0x1e5645484cf844e 0x230c1bf886f0b22 0x37a408688f1111a 0x46c451410d821a)))) (q (q (q (w 0x339e25084309147 0x2a7c521805d07e1 0x37e610b862f1442 0x4ea70dc3f91a19) (w 0x280a71dc03f0082 0x38c3188a1b01d2 0xf3a720c36300d2 0x46c4518a0701d2)) (q (w 0x3342d94e4386c6 0x280c6568113028a 0x286c218842f07da 0x32b603483630c62) (w 0x39161fc85551a19 0xe6c0a283991669 0x391e1ed89ec966b 0x39264a48951124e))) (q (q (w 0x390a686cd3f1a19 0x46c5c44d3f81c6 0x2e2612486f306c6 0x284a3d8c5b50f61) (w 0x9243798625170a 0x2e1608b89689427 0x437a8d3f1c15 0x34fa705ce1d021a)) (q (w 0x38dc4774d3f8dea 0x217c08680011a7e 0x38047164e0b9c16 0x2cd2700ce1b1246) (w 0x22a259ac82706c6 0x230c478837d1bf2 0x2e43b28e169bf3 0x25546fc83af1ade))))) (q (q (q (q (w 0x11420b841907b6 0xfe426680fb166a 0xd0409289230c26 0x38042ad84a706c6) (w 0x382c47888c3128a 0x2d5a6b7c001021a 0x38c7184b5786fa 0x39044aa4df98c1a)) (q (w 0x156c6b78b571bf2 0x230c47888271c02 0x34fc705894d12ae 0x34fc4b08001021a) (w 0x382c437810d0002 0xd5c195801896af 0x2aa6b7c6f31a0e 0x44c08b80190f62))) (q (q (w 0xd8c02e80631ade 0x1ec612486f3104e 0x209c1b18b851669 0x2d5c5c487b110de) (w 0x1ec608680011c16 0x258c4a78e451249 0x77c5d58e24966b 0x2b5a5abc22904f2)) (q (w 0x2d5a56bccb10452 0x2b5c08b8d951102 0x3ac432836301ca 0x18bc3058b351a9e) (w 0x2b5c724895a95af 0x16cc6954ad78c5e 0xd8c440830b022e 0x1fac72287d0966b)))) (q (q (q (w 0xa0c51282191c46 0x39418f8ad7166a 0x38ec3d8896306c6 0x4341b184051146) (w 0x281c7174ad78002 0x25841fc8b2f01f6 0x255c4a28923129a 0x1ec407288a315ae)) (q (w 0x1014000810d06c6 0x2d5e37a8d4e95af 0x86c31780ed16e9 0x15540758d0c970b) (w 0x1bd45ab89631713 0x2b5e3d88ad71bd2 0x46c4518a07047d 0x864141423f86c6))) (q (q (w 0xd8c3198b3513de 0x8fc2038cad063e 0xd8c3d880e51c76 0x8fe56b8001021a) (w 0x286c1f680410799 0x10bc4f7836313a6 0x3b4319842f81ca 0x2b5c11f86f5080e)) (q (w 0x8fe000810d0f62 0x92471d8d8f12d1 0x4341b1823f0de6 0xcfa11fc7b1063e) (w 0xc7c1b189ef8436 0x1fb40998a0695af 0x26da099c05d06c6 0x2cd62aa89631c36)))))))) (q (q (q (q (q (q (q (w 0x2cd43f582410045 0xf4099831f06c6 0x4ce034806300ba 0x258430683f914c1) (w 0x2514491894d12aa 0x2b5c099896192ae 0x101445180450f62 0x4086823f00d2)) (q (w 0x2e12099c7b101ca 0x353a451c6c300d2 0x228c4b089631712 0x4cc37a8069008a) (w 0x4ce086823f0f62 0x4cc37982490045 0xd8c11f803d00c6 0x4363d8831f021a))) (q (q (w 0x1f6a099c0e90fb5 0x89c11fc0e901c6 0x228e43a87b1915e 0x43447b88931a62) (w 0x254a4b0c10d145e 0x256443a8d3f1b82 0x252c086800112c2 0xba45fc4001821a)) (q (w 0x1d9c654810d8bea 0xf1c2ab810f0ec6 0x295401b847f0cea 0x259c70385ed0636) (w 0x25861198a930ea6 0x258e11282110fad 0x227a530c61512c1 0x172a56bc8ab07b6)))) (q (q (q (w 0x32a41a34b3587c6 0x19bc114860296af 0xd1c1178678970b 0x2e9c52a87250dfe) (w 0x43439f4b898aaa 0x19d408787630ece 0x259c18c831b02ea 0x8cc5498dc90ea6)) (q (w 0x1d4c70384c6821b 0x131e11986151b92 0x18142ff81d11935 0x32b623085ce92cf) (w 0x161c1fb8afd16f1 0x18e43378ba916fe 0x28c4588872118e6 0x32ac47986f90a76))) (q (q (w 0x23a428688e70c3e 0x2404476880711c6 0x8bc1148b6311ea 0x2e225bfc4dd15ea) (w 0x35ac1fe87ab0fbe 0x2dfc204850911de 0x232c45988ed16c6 0x1374000812519ca)) (q (w 0x8b41354b7f81d6 0x32ae07588b09713 0x1104686c22714e5 0x34fe4768c591a57) (w 0x34fe69f80eb1165 0x384c6b7c0eb10f1 0x2dfe5bf887d1112 0x37264788d310f29))))) (q (q (q (q (w 0x2dfc44680eb1186 0x9761bf825c96ff 0x37a601b80390689 0x21cc6fccc7910e1) (w 0x219430f89611566 0x1e8443688590a12 0x216c435853b1c6e 0x46a4812510ba)) (q (w 0x217c5bf885716fe 0x25865bf886f16fe 0x366a5bfc2331b29 0x384c65546c78d8e) (w 0x446b8d4990ba 0x38c07487ea9b37 0x19bc3e34e018fc2 0x1adc52a87210a9e))) (q (q (w 0x1bc41a283490452 0x382e3b1810e8f8f 0xec2643cce5190d 0x1faa672c18905d2) (w 0x1f1a70bc211044a 0x1f1e2008b5901f6 0x321a59ac1f71669 0x2acc6fc4c8781d6)) (q (w 0x216443987c710ca 0x1e844368a610a9e 0x386429d866b1622 0x366c643885710d6) (w 0x288a4b0c961024a 0x2ec3c44a23841a 0x321e659834694c3 0x25864b08d3f10bd)))) (q (q (q (w 0x332a69fc2330e81 0x18542f789b107ee 0x36e400a45ef8466 0x26424d8c32f029e) (w 0x8343f44ccb865e 0x5660bf81589b37 0x37e625384ab021d 0x328a70cc3ed0bb9)) (q (w 0x15f637c8b290afa 0x1a6c3f3848d0e99 0x5641bd448d8cf2 0x2c8e591890082b3) (w 0x43630a84c70219 0x25844468dc910dd 0x43a4b0c9611bb2 0x39c64847658eca))) (q (q (w 0x86440f4c9190ba 0x217464880e70412 0x37261778ddc9923 0x377623f847d0e49) (w 0x17d270ec9e30579 0x37e43908767058a 0x37e66ee84bf0d6a 0x387a711c36913dd)) (q (w 0x1fa270fc85b06d2 0x27cc3d74e2d81ca 0x276e4ed88b30f5f 0x38be07280ed0fe9) (w 0x161a718c36913e6 0x38de0cb83b10176 0xec42c382c314c1 0x32662ab8c9894c3)))))) (q (q (q (q (q (w 0x32641a38df90691 0x8644df4df99c6e 0x3944f980eb0fd2 0x18345684e4186d2) (w 0x3846708880c95a3 0x4e26a4cd491195 0x390e42d80e3044e 0x203403c82151c39)) (q (w 0xe0c327822701c6 0x217c62c8a310882 0x21624edc9db0df2 0x1af46fc4e1d81d6) (w 0x4946f48aef0a76 0x44ed84f31a92 0x3ac45f496192c2 0x21ac2be837f13b7))) (q (q (w 0x44b088d711da 0x1ebe1b487ae92c3 0xb0405b816d0ed9 0x21ba6a4c3ad075e) (w 0x33c46a4837d0f2a 0x209449981251202 0x44b088db11e2 0x33c2000c9611bb2)) (q (w 0x1e561bf89011a92 0x1f6a028c0511315 0xda44f980e501da 0x252c6d78a2e92c3) (w 0xeb2000c00112b2 0x28be65f8d0b1c52 0x300a678ccbf1bed 0x2bb44254d498c36)))) (q (q (q (w 0x11746564daf8a02 0xf142608902995b 0x154c39143c98792 0x1c826fcc7011bef) (w 0x244434e4a6194c2 0xce426086ab0042 0x2c5435e85390a7e 0x209457683350df2)) (q (w 0xdfc70989331216 0xe6c4eb469d8002 0x229415b89930512 0xce4327829b03be) (w 0x21ac6f682db0d56 0x29240ca857d0766 0x434e884b128a 0x121c18289928767))) (q (q (w 0x1a766858e288afb 0x124402c87550f85 0x4bc05a8bef0822 0x16627a84c30b0e) (w 0x27da05ac66f0d45 0x10463a68b9f0f86 0x1b23e1c2a511e1 0x1b627a8bc1172a)) (q (w 0x3624289840516f9 0x2b7431c86210c5a 0x117c47987b30bba 0x23bc25283d50b8a) (w 0x36fc5e08c890986 0x238c4748a310c9e 0x14ec58a83830df2 0x23c441f88ed09ea))))) (q (q (q (q (w 0xecc47687c303be 0xb4c34543b38002 0x1f0e27a8bf085a7 0x1a8a4fbc2e316e5) (w 0x17344874aed8c5a 0xffa2e6c3cb078a 0x105620a841b0c26 0x1f5a5b9cca91831)) (q (w 0x21dc11380e701de 0x3bc1e14b7d90ae 0x38d25f7c86101ce 0x89c61c4dbf9b1e) (w 0x384e454886f1bdb 0x2fda530cc9914c1 0xe0464cc839044e 0x316471ac8351c53))) (q (q (w 0x39261c089969c8b 0x1c52725cc991069 0x194438a4e4d8cae 0x14c30f82729c9f) (w 0x1c8c23e8a609ca3 0x12cc08e84d494c3 0x3bc07383d29ca7 0x2a1a72ac2271336)) (q (w 0x266c35182b70512 0x30c2543c2210cce 0x2df40168cb913e6 0x2fda618c381067e) (w 0x77c4df4e5793e2 0xea40008e449cb3 0x89c59b4e458e3a 0xd6c59bc89710ba)))) (q (q (q (w 0x116c5cf4e5b96fa 0x30b42c3863905c2 0xb2c39080f91c6e 0x1be40ca84f50e46) (w 0x29840ca87c30a76 0x13d43e180f99c92 0x14ec37c8e45032a 0x391601583f094c3)) (q (w 0x1ffc0ca84f501f1 0x1be429d8a611076 0x1c741d483b30002 0x75e0eb834481f3) (w 0x230a27ac211147d 0x1c7407c83b31c26 0x6443ac43b38752 0x29861618788947f))) (q (q (w 0xebc16f818b0d39 0x2ca429f853919a6 0x242c41289330702 0x1c741d48001109e) (w 0x1f5a07cc3b301f2 0xece43b821f041a 0x84c10482190fa9 0xbc65a42198766)) (q (w 0x86c4b143b3804a 0x129c2708d0e92c7 0xf1c1e585e889c3 0x384e07588709a1f) (w 0x156c32b8a5b0391 0xf6c55e83f90ab2 0x726438886110da 0x101c4ecc63313b1))))))) (q (q (q (q (q (q (w 0x3b407283d09cbb 0x46c55d8e3b140e 0x14ba55dc5070dea 0x1bd408d8abb140e) (w 0x226044819a8a5f 0xfc209cc0e30271 0x14ac0a243f1892e 0x22046ab80aa9577)) (q (w 0x91413d4d578c66 0x397e31988811aae 0x31441d7816f1b69 0x1f863f08c7a9cc3) (w 0x26c64d887090029 0x9c2731c5430a8a 0x12040b44e6580a6 0xf141e585c69ccf))) (q (q (w 0x305e0c58c169cd3 0x22b2735c16f0ed9 0x35923f0c8730fc2 0x229c72a8c9501ce) (w 0xb1434d4c9590da 0x11fc23e8d669acb 0x344a04d67925e 0x62c51f4941802a)) (q (w 0x2f2c03e8b92947f 0x39b6327869e9cab 0x2642737c5431795 0x1c2c40087fd1232) (w 0x3b46cd88589323 0x38d407580e5067e 0x2a5a6cdc31f0702 0x14fc7264a978dea)))) (q (q (q (w 0x398673087229c9b 0x31a42d18cc90b91 0x332672687150a72 0x862725ce4b1075) (w 0x4e2738cbad01ca 0x39c442d88951036 0x39c612d8e4b06c6 0x2162739ccab10b9)) (q (w 0x39d61b480eb1972 0x39de5eb8bd5184d 0x156c161869d12e5 0x2c4439083ad075e) (w 0x2ca429c853f0df2 0xeb41618b5492e7 0x1c8407c857912e6 0x32a41a449738df2))) (q (q (w 0xfc08f80aa96ab 0x39e618b8334823f 0x2c12013c2cf004d 0x1bb42b742cf8de6) (w 0x2c162bc8dae8adf 0x4e26d7c6f51ca5 0x1ac457a413981d6 0x2406358890095eb)) (q (w 0x36523a5c7370e95 0xec5d24d958dca 0x138637284e0974b 0x2bfa48ec7331239) (w 0x18ac1f54aff8d62 0x2bc62848af087d7 0x2ae24bac32912e9 0x4471c4ab986c6))))) (q (q (q (q (w 0x2dfe3748b7e9c73 0x34fa6b5c6e11ad5 0xd745d646118c22 0x34fe10e8d98975b) (w 0x267a011cd830045 0x18945b544f189e2 0x2a160038a84933f 0x14ba5b5c3cb18bd)) (q (w 0x1ac412e452f86ba 0x1abe3578dfc98bf 0x131a6c1cd831b7d 0x11fc24644c78dc2) (w 0x1b862798d46891b 0x2c8a3e3c6e30f8d 0xe045174b238d62 0x1a761c0869c945f))) (q (q (w 0x312a208cc2f0821 0x18ac5784c4b8642 0x25d6379897495e3 0x184255cc6ef1571) (w 0xc9c01146118dce 0x267e379899e8047 0x10ba6a3c61913f1 0x1b9c2f7442f80d2)) (q (w 0x1a7616f869c8bdf 0xebc1d680b71cd5 0x5c452a83489b33 0x1adc1a4417182e6) (w 0x2dd26dfc16d17a2 0x5c5f54c3b9876 0x38425b4dfd801a 0x1b8c6598ad881c3)))) (q (q (q (w 0x29e0c880a6896f 0x3262659c6570b8d 0x395c4284e538496 0x394e41a8e531caf) (w 0x1be438b86591ce1 0xc7c4f74e6b906e 0x392a4f7ce53106e 0x21447358e718702)) (q (w 0x17b24f7ce5313de 0x3984729c03b0072 0x185407c85790b42 0x1be470986d7179a) (w 0x3ac3d088589cd7 0x366c7358e7b9896 0x24840348e5c9cd7 0x2a6455d4e5d9116))) (q (q (w 0x38ec44183990736 0x397408d86f50a5e 0x2aee26e84e309ee 0x142c31983b3085d) (w 0x21b40e484e0885f 0x10bc4db861301d6 0x293c29784071ab2 0x177c55d8d7d179a)) (q (w 0x38b20e4c6d701f2 0x10be31780ed09ea 0x3ac53288570c9e 0x39ac37c81c91b36) (w 0x183449241c993de 0x16c43f4452f8c26 0x20d46b88c98936f 0x21ca4f7c8351cae)))))) (q (q (q (q (q (w 0x83458d4abb81d6 0x21643f485b5049e 0xc7c07580e501da 0x27bc7098abb1ae2) (w 0x8a4f7c9ef1cf6 0x18a412482091a9a 0x39407688570fd2 0x14258dc6f301d6)) (q (w 0xc41e640518096 0x2b1c2e982cf1933 0x286a167c5ad0c42 0x89c6384e3b8c62) (w 0x12dc5c283449caf 0xc8c6384b85820e 0x19a46054e5d867e 0x33ec56c4c0b892e))) (q (q (w 0x325664a88c099f7 0x33ea735c381112d 0x31d45e54cfb820e 0x305c1bf8aa69cf7) (w 0x1d5c3df8492982f 0xec408282e105d2 0x1f47334105825a 0x196c32a8b0085d3)) (q (w 0x39f623087b88f7f 0x2a0a73fc5370f7d 0x299459484610a2e 0x3a0633285dc9507) (w 0x28b2741c64706f5 0x1a62516c54f01f6 0x15542744e858736 0x3a1e526834889d3)))) (q (q (q (w 0xd12744c5c518d5 0x14fc3d94e8b8bce 0x3a3e31c87b29d1b 0xd2411c823715cd) (w 0x378c4254237868e 0x1e8c5ed87229bc7 0x390c66d4bdb979a 0x362e71a8d8a9d23)) (q (w 0xcc41ae81c913dd 0x407c884a93df 0x38d636b871d0752 0x27bc0e48b1b1575) (w 0x283472541c986ba 0x3c003884293df 0x20d471489ee9637 0x25ca4f7c83b10a2))) (q (q (w 0x392e37c86d71cc2 0x211c4f78e9386fe 0x38d42bc87ef1082 0x27bc1a081c893df) (w 0x22d47488e4a8393 0x15e40e488bb0ffe 0x66a0e4c9ef1c6a 0x2dc5e882eb0f1e)) (q (w 0x1c841d683af0586 0x1be41bf8a0d05d7 0x15e40e48dd70dae 0xb0c6cc478f9c6a) (w 0x24dc74981c893df 0x15e43c78829121e 0x18cc35341c99c6a 0x9747388e608f1f))))) (q (q (q (q (w 0x1fbc71a85790df2 0x97641e86d7108e 0x39c65ed80910d35 0x20d441d8e2912e5) (w 0x1b5c3f78841108e 0x1fbc36b85790f2a 0x38d441e825d108e 0x21746eb8caa84bb)) (q (w 0xebc6df8db48f2b 0x37a46ee86d718a2 0x4341e38ba298a3 0x2241d8410d8dae) (w 0x1d1c634869b0ee6 0x2266ee85590ab6 0x39c23b9c5391885 0x310e36b87210112))) (q (q (w 0x310c61687131cd1 0x13dc1ed852d0ee6 0x1be43908e4d1622 0x3ac45c4c438dae) (w 0x18dc5c54c6990ca 0x229c2a185450112 0x22b40d787c70bc6 0x142c2a7857910b2)) (q (w 0x178c67287589957 0x2cd435f85331952 0x19442d186730e2a 0x3934253855b0112) (w 0x2c442a786f90e42 0x43462f8c4318d2 0x186c6288ddd1bd2 0x178a044c5790dae)))) (q (q (q (w 0x21b40d7831d17f6 0x390c3f087c70112 0x2c442a78e4d1956 0x31a428586f90e42) (w 0x4343d08c5f1886 0x186c6288ddd1bd2 0x241a044c5790dae 0x39a43e387130b86)) (q (w 0x142c04483c51226 0x2c442a78c4318d2 0x4342bc8c5118be 0x1b5c30d8ddd1bd2) (w 0x22612e8e350f2a 0xea44b98e051ce5 0x233440188d30dae 0x4360e4808904ba))) (q (q (w 0x2c4439089ef0759 0x1be436b8de91bba 0x1c4c26145c38af2 0x13dc1ed8abd0bc7) (w 0x1f1e5be88788f2b 0x281411481df13bd 0x36f41fb83d50bda 0x142c319806913b2)) (q (w 0x16843ca87c718d2 0x1e5636b837f0702 0xda40758a1510b1 0x3a444b9c0690c66) (w 0x310c3e3cc690f8e 0xdfc1c085790f2a 0x18643e347958b86 0x170c1c0837f0f2a))))))))) (q (q (q (q (q (q (q (q (w 0x724044825d1c6a 0x10044604089821a 0x35bc42b410d918e 0x1e566dd8bca84bb) (w 0x170c1bf8e131189 0x72404488dd10a2 0x18cc35140899c6a 0x276a2e1c49d0393)) (q (w 0x1be473087c79492 0x207449585790752 0x1b5c71a884b10d6 0x28344a349d98112) (w 0x1b5c17549db8112 0x38d42bc89db05d7 0xea43e386f913b2 0x226044886b1096))) (q (q (w 0x2a223e3c3e91d01 0x79e3a1891103ce 0xce205ac0b50e3d 0x15e472549d983f2) (w 0x211c42087ef1c6a 0x277e1d48d8a93b7 0x202c3d149db93b6 0x2f440cd876d0ede)) (q (w 0xebc68582e705be 0x2ca429c853f075a 0x38d42bc86f90dae 0x66e37c86d7179a) (w 0x38d42bc86f905d5 0x1dbe36b8bcc85d7 0x202c3908e8f14c9 0x16ec71a85791cc2)))) (q (q (q (w 0x14e437c86d70112 0x89c44b480b8a7e 0x1dbc4058b2893df 0x66c175476f8df2) (w 0x17520cdc19b0ede 0x11b472242eb998a 0xbfc15e8a430edf 0x336c3178667042e)) (q (w 0x388c527480b9982 0xf7420b4a158642 0x30343bd85e7040a 0x28fc3908e5104e2) (w 0x14c5568d7d0756 0x31843e882058df2 0x16ec11380e701de 0x31e43f086150662))) (q (q (w 0x1b5c27d8bbb052a 0x219c10288648ef7 0x185419885bb0ef6 0x2eec14a8c790fc2) (w 0x3a12102c6d709f6 0x27b464a8505127a 0x290c2ea83d50d9a 0x12743168a871b52)) (q (w 0x8846258371040a 0xea409282950cce 0xcc436b80f90e3a 0x14fc69d420584b6) (w 0x19c42d889d11856 0x2f5c5ea87d51afa 0x39c07787e117fa 0x226c3fd8859158e))))) (q (q (q (q (w 0x13ec39187211142 0x30cc10286f90dae 0x2dd434b85968ef7 0x2c00882110902) (w 0x1b3425882930a22 0x1c2c5e5837b05a2 0x1c545c5853302a2 0x153c32786650cbe)) (q (w 0x3e409287230ef6 0x1be442c83210dae 0x27b44534697840a 0x2f2c2ec84b107aa) (w 0xa4c2a785b10422 0x1c2c1bd82d10e46 0x1c545c5853302a2 0x1dec32786650cbe))) (q (q (w 0x216437c86970c5a 0xe0410283210dae 0x13042528bca840b 0x1c541ea8b8b0a66) (w 0x13d461585d90cca 0x39c07787d50b62 0x86c6518b390a9e 0x21641ad8b370c5e)) (q (w 0x30c41c086f910ee 0x12741f842938642 0xbfc5218a870eb6 0x199c1108b7d0c5e) (w 0x3e438e83810526 0x81627d82050dae 0xa4e15782f31ccd 0x4ba1f8c49d15d9)))) (q (q (q (w 0x22e40298e510756 0xa4c390866f07e2 0x88c3fe814f1cc6 0x1be433380f903be) (w 0x89c40086d709f6 0x81466d837f10b6 0x12d42be87948d2f 0xcbc0a78e630e16)) (q (w 0xfb41f487fd1362 0x2004333862d1486 0x180c463457d844e 0xb6c13882290bce) (w 0xfdc390866f0d46 0xf5420d84170912 0x187c33386d71486 0x2b345f0477b80a6))) (q (q (w 0x17d473b87cf0a7e 0x3e42bc8bfd17ae 0x1b5c27d86f9179a 0x2c4439086710f2b) (w 0x1884463893d9afa 0x1a5c2be88b90ef6 0x1be41bf885b0ffe 0x13ec07c871d0752)) (q (w 0x1a5e36b820519b6 0x85c1bf857d10b5 0x336c34b880b1982 0x3e438e83a9040a) (w 0x4142ae42058dae 0x1f2c24980870322 0x1c8429687a30f82 0x1b5c37c8bcd1622)))))) (q (q (q (q (q (w 0xf6c02987730836 0x22d43ff80f90af2 0x2314726825b1bfe 0x13ec37c820506fe) (w 0x1be449e41058dae 0x37c72a44938dae 0xeca2bece6302d2 0x1ff403c81690b1a)) (q (w 0x1a64240814b0afa 0xc74351869f05e6 0x127411388010c4e 0xecc24988c68767) (w 0x2c442a787ff01f2 0x1b5c37c87210cde 0x1e41688e668767 0x1b44362899106f6))) (q (q (w 0x1c2c5e5857d8d9a 0x1c545c9853302a2 0xecc32786610cd2 0x1b5c07c8b110a9e) (w 0x22e411388010df2 0x336c1bf885b020a 0xece36b8720820b 0x302c24b81c907e5)) (q (w 0x1ff406f8bcb1362 0x398c63a822705fe 0xecc33787910ffa 0x89c37c82ff0dae) (w 0x89c400857c8393 0x39ec1d9c70b02a2 0x19a438a8b930a66 0x1be40e4864f0cc2)))) (q (q (q (w 0xdfc66d86d710b6 0x81436b80f91982 0x87c50f4105820a 0x172a0e4c00700f2) (w 0x14b45b587b71a66 0x109c037457d8ee6 0x128c06886a30b2a 0x56c0ae82b9119e)) (q (w 0x2c442a7825b0d32 0x1b5c37c87210cde 0x1be0a581c9029e 0x370c605862707e5) (w 0xc74037842788a6 0x52c0a781c90fd6 0x19bc11380f902a2 0x1be36b86f90e42))) (q (q (w 0x6cc0d188cf1139 0x189c3e841c982d2 0x1b040ef85ff1742 0x16361e7837b056e) (w 0xdc41298af30c11 0xf3c14482a9090e 0xaa6039822707a6 0x1a6419f839b06e1)) (q (w 0xaa42c682af0d2f 0x89c19083d30392 0xc7421380ef04b6 0x3bc11387e30fd6) (w 0x10430441c981ce 0x12d41e887e1079e 0x7245e586cd0d8a 0x2eec249806f01de))))) (q (q (q (q (w 0x2c44390854f0cde 0x13ec07c83a9024a 0xa5408282050dae 0x37c2037c6f9044e) (w 0x18640e4c3db0bc6 0xbfc2e187d10553 0x19bc07387d70fc6 0x1b5c07c80ef0e42)) (q (w 0x13ec03786f9044e 0x1e52037c105040a 0x109e2e282af98d6 0x194458887210afa) (w 0x1f8c30d8c491c9a 0x398c11382050f3e 0xb2c5ca8c2d01f2 0x13ec37c8bcd0a66))) (q (q (w 0x163608280ef0dae 0xaf22f1c0790575 0x89c3eb82ff02ce 0x3e473182950432) (w 0x1bc2c680ef0dae 0x121c1b8406f820a 0xdec385833f08a6 0xc8415982ad00e6)) (q (w 0xec42498cc88567 0xacc0b481890b1b 0x1f8c1e1861b0e42 0x49407780e70f3e) (w 0x41410286d70752 0x14cc37c825b044e 0xace32784fb0596 0x168c5b580d917b5)))) (q (q (q (w 0x3665e686bb0d72 0x180c2ff82891a95 0x3643e886271c06 0x124c5eb8df10fd6) (w 0x2c44390866f02ba 0x186c62483d30d32 0x114c1e1879f079e 0x52c0a7800d165a)) (q (w 0x14fc159814702a2 0x15e437c82cb0a72 0x81436b84fb01f2 0x19a4330864f044e) (w 0x41c74540d984b6 0x182450587eb19f6 0x2ac09082d509b6 0x114c33783cf024a))) (q (q (w 0xd141628a3e828f 0x41c1f18ca90252 0x136c50589ed15b2 0x396c1ad81470306) (w 0x1b2c360870b1862 0xab4039837b0d92 0xf3c3cf87d7179a 0x3bc1e182050fc6)) (q (w 0x1c8414a80e7044e 0xc84588854f0df2 0x51e36b84fb020a 0x2f5c16180b30f11) (w 0x5a40c483b1025e 0x1e7c5888721028e 0xa5408280ef01ce 0x1b5c37c8bcd044e))))))) (q (q (q (q (q (q (w 0x193c27d82cb0a66 0x19c6f987d0828f 0x233c24084a301a2 0x8640ae82b50512) (w 0x2cb42298bc70d32 0x5440a5814f001a 0x198433480d9028e 0x3e4113806f0c9e)) (q (w 0xa5436b8105040a 0xa434b82bc80df 0x3661908007043e 0x3620a3c7091b71) (w 0x41412d83a9024a 0x1c54328842681b3 0x12d42be8a3d0a66 0x153c06c80f101a6))) (q (q (w 0x4944348b110e42 0x39343f9886110ce 0x21c430d8c490df2 0x51c36b84fb040a) (w 0x2f6a06cc1050642 0x2b3425f86510952 0xbc23a85330e2a 0xaf434c816b028f)) (q (w 0x15e4003821f00f6 0x13ec37c8e4d020a 0xab636b80f9092e 0xfdc1cd8cfb10b9) (w 0x1a8c216886d0d32 0xf6c43286271482 0x153c337857d10e6 0x36c58887210926)))) (q (q (q (w 0x11b403b806b01be 0x312412d86f91c9a 0x3e424b84fb0c36 0x3c4069800f0dae) (w 0x21843f980d9055a 0x494433820510e2 0x172c67c85c68567 0x1c82213c77316d6)) (q (w 0x19442e28b11055e 0xf5423a85330e2a 0x3c406982b3084e 0x49406c8497055a) (w 0x1fcc430886701f2 0x186c62486f91c9a 0x1b5c27d820510e2 0x21a424b814681b3))) (q (q (w 0xa3434c816b02aa 0x87c01482bb057a 0x41407c8579000e 0x13ec37c8e4d10c2) (w 0x36410288710dae 0x51c06e80f0828f 0x366037812501b2 0x51e42b82ff0eb5)) (q (w 0x28f443285331561 0x2c441ad854f1aae 0x21a404d84b5074e 0x3c109871d00fe) (w 0x219430581c882d7 0x1c8433785c30d46 0x51c078816b092e 0x21c407c83a9024a))))) (q (q (q (q (w 0x1b5c27d86f9040a 0xadc1468289057a 0x215c17f81050426 0x2ac0aa8868828f) (w 0x1ee003807100f6 0x55c055807710d1 0x1ec078800f02a6 0xadc144828d028e)) (q (w 0x215c10982ff057a 0x1bc082812501b2 0x21cc1a78b1280f7 0x49412d849306e2) (w 0x1c8433787f30752 0x33ea06cc6d70df2 0x215c72d8633168e 0x391c432849d01b2))) (q (q (w 0x3c4436802f004a 0x1b1425a84b1067e 0x2c442a78a3d0d9a 0x3e4092837b0556) (w 0xa5408283210dae 0xb2c299820510e2 0x21a438584fb0c9e 0x1c8206cc6610cd2)) (q (w 0x9406881890b1a 0xad414480ab0946 0x1b5c07c861b0052 0x1fcc430820510e2) (w 0x87c27d864f0df2 0x55c07880070d32 0x3640aa8125020a 0x51e330866910d2)))) (q (q (q (w 0x1c841d88bd714c1 0x128c02d81891622 0xad414480ab015a 0x1a640a388570052) (w 0x5540788007043e 0x19a443480d902ae 0x1fcc37c807b0cc2 0x49414a806f10ce)) (q (w 0x1b5c08284fb01f2 0x331c56b84c080df 0xe6c35188970c4e 0x204055830f092e) (w 0x12c4288407b84b6 0x16545c58c4f147a 0x26c2518075074e 0x22b42da8d4300f6))) (q (q (w 0x1c84249854f0cde 0x1c741d481251622 0x1be45e6832101f2 0x22ac30d8c490ff6) (w 0x13ec36b8bfd040a 0x39c3ea82910022 0x59c0b18381020a 0x19bc58988ac80eb)) (q (w 0x2b5c36087210926 0x7440e98ab506f6 0x1b5c27d81df03aa 0x1fec37c81050642) (w 0x8141c088ab0c36 0x150c2a2801680f7 0x16d46a1848102d2 0x1ec03a8493115a)))))) (q (q (q (q (q (w 0x39c3ea80110522 0x41419086d701f2 0x41407783810ff6 0x1b142588ada80eb) (w 0x27404d8a3d074e 0x33ea06cc081002e 0x141421688a707ee 0x18643898df0828f)) (q (w 0x22ac56b889f0986 0x51c0228b0c82a7 0x225a0a3c505114e 0x18cc0a388810736) (w 0x11b42ca81530b86 0x153c33780d9092e 0x441488b110e42 0x39c0b181670faa))) (q (q (w 0x3e438e83a9024a 0x1be4082820509f6 0x1bc36b807510ee 0x15145c540d98702) (w 0x170c06581690a86 0x4414887210cde 0x36407381530faa 0x41410284fb01f2)) (q (w 0x1b5c03a88770df2 0x414077838100de 0x3663848e8280eb 0x1b240ee807b0431) (w 0x120425d828f05aa 0xc8407387d50022 0x3e40d98381020a 0x11cc0b480ef0dae)))) (q (q (q (w 0xb2c29980d90cda 0xc8410280750c9e 0x2f6a03ac06f020a 0xb143398345020e) (w 0x2e9467d407b8e42 0x141444b88a700f6 0x19bc4568595189e 0x124c2a78bd717aa)) (q (w 0x15e45fe8b110e42 0x22ac726889b0ff6 0x54c24e84090df2 0x3e427d82050702) (w 0xd6c72f407b8dae 0x170c6b6814682ab 0x1c842a7866f0b2a 0x18cc0aa88971946))) (q (q (w 0x1ec43b82191102 0x54c3ea849d0022 0xe0407787b502b6 0x1b5c27d80f90df2) (w 0x53c0a58105040a 0x216203ac06f00ea 0x1be03780750702 0x2f3203ac06701a1)) (q (w 0x18e4613407b8df2 0x1c8429c853f0586 0x1ec37c8b2914ca 0xebc0c583ad016e) (w 0x1be03786d709f6 0x21bc43989b510d9 0x10413e40f990ea 0x153c4314105807a))))) (q (q (q (q (w 0x14fc32b871a828f 0x54e6498d3913a2 0x14fc0abc65b0e35 0x241c41089d082c7) (w 0x72630f8e6482d7 0x1fb2102c0ef17d5 0x36da147c0ef1402 0xab611382ab81de)) (q (w 0x2fa2157c6db199d 0xd3e49982b3832a 0x24ba03ac88100e9 0x26521d3c47b199e) (w 0x5aa239c4810a8a 0x36c446d416b925e 0x103c1fd44939162 0x260a207c5f10bd6))) (q (q (w 0x11f41d344bb9926 0x20940ca87c28afb 0x170e00a8dfc8b1b 0x170a34bc4a9097d) (w 0x14cc50045c388a6 0x58c649869c8ef7 0x23aa3cac3ad0f23 0x150c23987b58cfe)) (q (w 0x30223e1c481132a 0x19fc2e187eb8a8a 0x15a410088218e5e 0xebc0c483210dda) (w 0x25bc7318168913b 0x89c07780730fda 0x208c3be8791114e 0x37a444e892f120e)))) (q (q (q (w 0xb6c1d7818b0312 0x37b4454489d875a 0xd3c48588cf8f22 0x6540c58de9113a) (w 0x1cba44ec3ad075e 0x25c2483c5690f86 0x16642cd84710a0a 0x9f2238c4970d52)) (q (w 0x18bc3ad807f017e 0x312c1108371057a 0x11c44758c210b72 0xc844da867f04b2) (w 0x288c37685690e5e 0x2ecc3c8885900ff 0x2274436886110ce 0xeb40c4818b05b6))) (q (q (w 0xea40928de9075e 0x241a05fc39f0742 0x2364376885d100a 0x16e64cb88da88e3) (w 0x2fc402877d08e2 0x233a05fc39f0742 0x242c1d783ad0316 0x22762c6834f132e)) (q (w 0x1cc444e8bb3075d 0x170a05fc4fb017e 0x8043be86410932 0x15a440c872f0b32) (w 0x2c840b58c270dda 0x1adc37d83470582 0x62c0c885330a7e 0x324c38d87170312)))))))) (q (q (q (q (q (q (w 0xc8436e83af075a 0x11c43be489d8c9e 0xe8427d889d100a 0x2c3c4e84471873e) (w 0x62c29f86b70df6 0x324c38d8717015a 0x209c3be83af075a 0xd3c36e89971216)) (q (w 0x16e627d85b90b1a 0x16e2238c64f08e2 0x2fc32784710e62 0xb045a040bf8e0e) (w 0x218c1a2847b0abe 0x13946ac810719f6 0x14442cb4471898a 0x1e4459b455f980e))) (q (q (w 0x65423888cd11a6 0xeb4649818b0322 0x1bc36d8d59075e 0x2fe05f84e5098a) (w 0x2fa2dcc63312f9 0x150c4ca40bf873a 0x18b434f489d9042 0x13d461c48cf8cca)) (q (w 0x3bc07387ec91d7 0x120444e47ed844e 0xc8439786850efa 0xe843da49078e0e) (w 0x131438382011a2e 0x6243f587b58ad2 0x1fae3988569075e 0x24f6460898711b1)))) (q (q (q (w 0x25c64638dfb11bd 0xabc2a789850b2d 0x25f627284a707f2 0x25f445c8dfb11a1) (w 0x24f41d7818912e2 0x21724b8c1250a22 0x1fac4bec85b130e 0x234452c88dc8fd7)) (q (w 0x62c0c884711162 0x269c1d783ad1926 0x100c49e8971164e 0x15e403787310fd6) (w 0x230c4c384928fd7 0x1ed42a28c228927 0x1b744c384711182 0xeb4398857900de))) (q (q (w 0x6440c581891926 0x15945d84471875e 0x225c6038c0b16b6 0x295c3c8853307aa) (w 0x233440188d3162a 0x62c16d84711162 0x13ec1d783ad0312 0x11c64be849d0e62)) (q (w 0x1faa249c9970925 0x2fe05f849308e2 0x169c38c8e8d0e2d 0x11c664986b30b42) (w 0x285a249c54f09c1 0x169e398849d0ad2 0x10b205fc39d017d 0x1ba467d47eb80ce))))) (q (q (q (q (w 0x1a442408598919b 0x108c202493d8d0a 0x1284551442389b6 0x25f61fe8b2e92e3) (w 0x16642cb849f0a21 0xab615688ae930b 0xebc0c583ad0f22 0x21d448b893f1062)) (q (w 0x1e523c8c0bf00de 0x24fc41883af0316 0x1e5603780bf122e 0x77c32789930155) (w 0xce438b82bf0736 0x64445788e10f12 0x1adc18982db0316 0xcd41d683af0f2a))) (q (q (w 0x20c412d87911192 0x1bc43a8833127e 0xb8460b42bf817e 0x1e4446483ad075e) (w 0x24fc41882bf1126 0x2fe03780bf122e 0x15942a183b31795 0x26c41cf82e8857f)) (q (w 0x1722174c14f1cc6 0x11cc3da43b399aa 0x11ce3be839f0ad2 0xe0410c8a9f0fa9) (w 0x3c003801108a6 0x15a4100890718c6 0xe043ea420184b6 0x3c00380110433)))) (q (q (q (w 0x12045b6877c8f23 0x164a3cac39f0f22 0x153c13e872f0d2a 0x814528803d0082) (w 0x39c17f8b37134e 0x89c4f282130fda 0x8041908795052a 0x3843694695817e)) (q (w 0x1e5632180d901c3 0x1a9444082ff0f21 0x19fc2b6858b0f2a 0x15142a185c318c6) (w 0x241c39685b88f2b 0x8122dcc7910efa 0x84c07382ff020a 0x144431985b9044e))) (q (q (w 0x49410087950d2a 0x229a082c321017e 0xe0459b42018702 0x1a5625286d28b73) (w 0x2612082c7310209 0x1bb41cf877d0902 0x29442a787290f2b 0x8043c886d5024a)) (q (w 0x1bbc2dc80bf0dda 0x8e405347b5817e 0x4a40958bd713da 0x41c528834519ee) (w 0x89c3f687e118c2 0x29e12d84fb052a 0x57c10c8291002d 0x15142a180ef01ce)))))) (q (q (q (q (q (w 0x1bac2dc80a70f6a 0x41436a86ed0dde 0x1cc423940a7817e 0x41605f8791073a) (w 0x74c0ea80e106f5 0x4141ce8371067e 0x49407780e717d6 0x2fc3c883210752)) (q (w 0x1ca40af879481c3 0x8642a781d306f6 0x39c19f80ef14a2 0x1bbc10083710b72) (w 0x1e4407086d50dda 0xc8405f83a9024a 0x12fc38987d881c3 0x31245fe8cc71832))) (q (q (w 0x1b7441581df0c36 0xdc42dc8c4b067e 0x13ec1d48125073a 0x2fc14a8b7d0642) (w 0x57e0838752820b 0x1bac5058bb10fc2 0x110c22786ed0dde 0x1f14082844d17d6)) (q (w 0x3bc0738b7d0786 0x29c0708295044e 0x322451d40a78642 0x41c2b040e1817e) (w 0x1f4c06884890b0a 0x1d343be815d02b6 0xd1c0ed82c106f6 0x38425286bd0da6)))) (q (q (q (w 0xb6c0598103008a 0xec455b812f1782 0x39ac36e858d069e 0x39c10c89f306b6) (w 0xc8427d806f01de 0x2fc51d81950f22 0x3840ea8694820b 0x8641ce8371067e)) (q (w 0xea409280ef01ce 0x38608280bf0642 0x8047358107156d 0x28ec07086ed0dde) (w 0x129457040e1817e 0x14ec25f828f19fe 0x641e7803f032a 0x89c27d80e717d6))) (q (q (w 0x416070832101de 0x39c00c853b051d 0x89c08286ed01de 0x2e4a053c0a701c2) (w 0x16c5b786470932 0x85403c82fd1326 0x8546e484810efa 0x200417487fd00f2)) (q (w 0x302c5c9405b844e 0x14cc29c8b010c6e 0xc6425f8be512f6 0x2ff460c8cc70636) (w 0x1ffc27d88b10dba 0x6c01788b51176 0x200417487fd073a 0x16c66082bf044e))))) (q (q (q (w 0x29c05f8cdb057e 0x4bc00f80588037 0x13ec02dc53b0986 0x6c461825b032a) (w 0x14c61e40e1814e 0x1f043ac84570922 0xb846638b73097a 0x19345ec8bed0b0e)) (q (w 0x1ffc09288b10dba 0x65429d88b51176 0x384660839d09f6 0x2fc053801b1186) (w 0x15142a184528037 0x3862b28e6e814f 0x27fa082cbd91831 0xdfc00d415b83e6))) (q (q (w 0x143ec401b817e 0x7c65441d38632 0x103c35e87a90982 0xb0c1608e07068e) (w 0x1fcc43080f90f12 0x297c081810710ce 0x13ec037812f0252 0x96c2bc86dd0702)) (q (w 0x21c2100c0bf0762 0x184c32786671be2 0xe7c43283a100fe 0x41c43680f90b4e) (w 0x1cc42bc885d024a 0xff 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(2,1338767792904755849467804898082820),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(13,9408965463816081514521),(17,1107986675685179536),(19,100067035119783),(40,1582208708279871308746537518120969),(42,9740061028098951421956),(43,9740205143287027277828),(44,29319845709392280750858244),(45,3579064713798790414361),(53,756688309946753156),(54,1182071540368334500109677942478795286432129030),(55,69824693149721),(58,515043811100873989199422914694),(61,8523792463),(63,190836492242101182294868864549940115061177898187825175),(65,4482927558662444386088048768786577),(68,125352848924696),(75,14942214005766452543494),(79,477897147441575265350059556917),(83,1053966022695166087),(84,55529364168745),(85,95668115996806),(90,584377823914875376269286883422),(95,46733606748185),(96,53199119357142800555049013),(98,106115087179830),(99,756693258285949060),(101,11879587974),(108,130307899932826),(112,1148541614736162973),(121,12080873624),(126,382823562593116179),(130,2393517471826699977445093587230724),(134,7416487432919978786868),(135,10256777031044749778962),(136,1744450650320982405170890815881220),(143,968374536876777616),(144,819742003801809042),(145,74356833941526190629372056),(147,31434100668023791245598745),(153,9371675658906017874046),(156,89070979194932),(157,1107986675685179542),(158,36875816517913547857305606),(159,1765480330611736622),(163,1004350551364132889),(169,2048733843351985950409672221655046),(170,60755274759210546018631814),(171,50582702751789),(172,9224353919441487233170),(173,30240126869509),(175,463918594066292761),(176,121501739647029),(177,46734412054573),(178,69826236555309),(181,529870376669163829950157144080),(184,572022027553333275),(190,1004400035360940166),(192,139653010940059),(194,74356907868128918665347224),(205,572003886282801176),(207,783714856385847430),(208,549494686386659373),(210,869290396399902854),(224,11658630518499384328228),(228,328789163828887577),(231,29620711947609596695445539),(233,1204381814968134982051255695031144103117111300),(235,26598397394068873771425814),(236,9224480046622017118371),(243,119988322805685195720671236),(256,5071159525013467672821303584489497),(257,1215534907998890583072978362745919069040459780),(258,619044375259119521631315312774),(275,11611168925),(283,2393579372455478598790872412848132),(285,10846928735012546469922),(286,10847144907794660253730),(287,1144003376331300990),(293,56631627194409),(297,819750800968704162),(298,1035923583082487970),(299,1035927981531660455),(300,1035927981531652258),(302,92369244815400),(307,1067481769849749549),(310,4095645584566042001416),(314,69825766793261),(329,557139515129426543858177753222),(338,53332018634788),(339,3557138473),(340,454911946580893757),(341,1144013822027341950),(342,1144013821691543596),(343,423386749323616326),(345,436897547668693017),(357,8523710556),(358,77380624464303882124443856),(359,71335146784458353721622662),(361,1144045712696983723),(373,8707908163813707972808),(376,869292046472691846),(378,869292046204256390),(380,106114751643782),(384,8707732492637753811089),(398,15772475565),(418,3691298838),(422,59380138156092),(424,9076816020391130185906),(432,486445941139087396),(442,1153052362061488304),(444,59380138180693),(456,9445602261084834889862),(467,7895737939986670592079),(473,486445941139406884),(477,9482689409513252151436),(478,4990044760014843469300282594361490),(479,105563585749045),(481,89070240825411),(484,720963),(486,887298196832829572),(487,109412279795844),(488,950348591616016516),(489,1022406185653944452),(498,11953868503918762827780),(499,11953940561512800755716),(501,69823436044571310682349701),(503,125358017413317),(504,8781713154506988527792),(505,125357748953220),(506,125358017388676),(509,179226167279687),(510,179227241021511),(511,179227241136199),(513,14362935495),(514,15436677319),(515,15436792007),(520,1416241615949024695872086655212401595296907270),(522,98530701312902803938115592),(529,74357535124988017411506326),(531,1159776239023060614091099775593485391796158468),(535,8707894626622721196185),(543,14942340130748496445506),(544,105564659490869),(545,923326993851793540),(548,7563957798874498965637),(549,1144008871808311349),(550,986377388634980484),(556,9371810780640076718238),(568,31133492693252149449556012),(571,1035933474257084469),(576,1013405584475791494),(577,77077581325616839629414534),(578,12953190534),(579,12282101894),(582,18445188629502782599727253331441336326),(585,1004359347591618633),(598,4353868500592994476102),(599,7248289845),(603,572017631654502425),(605,17613995142108063862293932303865397252),(611,572013783363805225),(615,1008901434824138848),(617,999917878962077846),(620,106114751766662),(624,463922444504834121),(628,572010484828921881),(632,454916894383218748),(634,1062977070777671843),(661,1013405584475758726),(662,499958389490360388),(663,125357748199527),(676,15034196124),(678,9445602261633785372817),(686,12913153249393756520478),(687,77379554490089514397335704),(688,12913288357382577635358),(695,1153061708313092311),(696,1008928926708973726),(697,1144037465621479582),(698,1144037465621446814),(699,1144036915530088606),(702,963835197349601359),(711,50583441154108),(712,32988905971753),(723,1148541614467653792),(724,4353900032386247475235),(725,14647192232167689969698),(729,74355727132375418508853392),(731,7099155351487940967603626408411166),(737,9224480051020600803506),(742,125351573872676),(747,8707903660212067082409),(753,8707642418995938959493),(759,67103352950386161659338793),(762,14794640053176776130566),(763,71335183677927803335671893),(764,633895425966095133300089233584),(769,1071984270166769830),(771,8781690628810659405990),(776,495452590638030889),(804,9076798002144061104275),(805,131403183644834),(817,3246897202089729138693),(821,8523620439),(827,1648386740300103782),(828,1648378493627318318),(829,1648386740300103726),(835,1148547113166889158),(836,1044961020786016365),(837,1144045712696983726),(843,50583642505301),(844,97318390186118),(845,33551602663466231138893870),(846,1825610005946804693134737693458438),(853,69826236653621),(855,9076766467046702571603),(856,974901),(867,999917878962077875),(880,1031448570488430677),(914,8523726942),(915,4706014259377751952948559950749830),(925,207996898847158477818741964804),(926,1144020417888829534),(927,14499438098204019703812),(928,4353927054535982620710),(929,14647012050793696116740),(930,1148541612990931078),(931,14794766178158820032578),(932,14610172612439680614406),(933,1071986468787331217),(934,15089787958356128956422),(937,56628540153878),(938,3350793),(939,14351918195407746891782),(940,14462598659850004201478),(941,1062946280693899397),(942,140200685731974),(943,14499618279578013556770),(944,3763523139640452431888),(946,14647102120587623063570),(948,99516675227801),(950,237708063293524588112805756934),(951,13423386765),(953,50033685340228),(954,3318049),(955,3350817),(956,74355727132375418844422291),(957,14831771733),(958,17113940102),(959,1338772745269375909803418336673796),(960,3252519),(962,3350823),(967,9445804936813304217769),(969,3219773),(974,3350845),(975,89070240825351),(976,4362444841),(977,14499618272979467206722),(978,3252549),(981,3252551),(982,3285319),(983,864790645600100416),(984,1144000627283574828),(985,269902968788186869195566759980),(987,14610298737421724516418),(988,262472305979671137239970709570),(989,3285357),(990,140200014643334),(991,15053034105989635784749),(993,2854842513141429585284877897525095129859276886),(994,89070240825423),(995,1044961021390299300),(1000,900808995714924616),(1002,774708206148550700),(1003,756693807639068712),(1004,486445941139071012),(1005,1144003375592931454),(1008,126455984734252),(1009,1026909785281298532),(1012,89070912028804),(1013,70125372288515545213771921),(1018,89070240825428),(1022,810737003167514676),(1029,8449509604644857815080),(1030,864780198695960640),(1032,126456052408487),(1035,106115154182278),(1037,824253850907336857),(1039,819744202422255670),(1040,42540468498610615991511121767144095901),(1057,729666712316706840),(1060,584378428746742609997659922589),(1073,423386199433338905),(1076,128657491853468),(1088,97318121750662),(1091,869290396399935622),(1102,42540468498610615991511099775703556241),(1105,139648245415980),(1115,8043699256026075586624),(1118,633902378359527612239668691078),(1126,396364600662482969),(1127,9445804948358646309065),(1130,9408879919619665952902),(1138,128657491853396),(1141,8707908163813573566560),(1149,986377389238960260),(1150,869295345276100742),(1151,3557179437),(1152,3691421718),(1154,1026913084486623269),(1156,1035927981732987047),(1158,11602029752402043787644045980056605914803732529156),(1160,14647012061241271173124),(1162,7416383839136856023180),(1164,120408536825988),(1166,1148524020200898694),(1174,8523301091694068703366),(1176,9408947490659057287334),(1178,819750800968704165),(1180,1148549307223376006),(1182,5192928280196925664567703113015430),(1184,1053962173263970376),(1200,1144013822497071230),(1201,1031423831544315944),(1202,423386749323370518),(1203,609136625549358428175966994597),(1204,69822255308815611099938950),(1205,7379512873936181411912),(1206,1148544913740734662),(1207,1062946280693784716),(1208,9445795925764081000593),(1209,905323042246434860),(1210,8523359633541422145688),(1211,1126020315312636061),(1212,9445602257235738886297),(1213,15089733908562725355524),(1214,807172572689278726433300611094),(1215,11878801468),(1216,1013430877136019603),(1217,2150158270771006118228631549427716),(1219,4026982453),(1220,9076798003793328914582),(1221,1582191373794258791636246970105860),(1222,3984965149814423920681),(1223,486445391383207977),(1226,9445746397716004733073),(1227,53330676514841),(1228,32644834507258870574161956),(1229,1044961022799421613),(1230,108307801612370),(1231,8523427186985137283222),(1232,5192881236359037795967819941421214),(1233,4362510386),(1234,55528894382125),(1236,50581092016169),(1237,14831943740),(1238,15906611260),(1239,1049448671051579432),(1240,981896880563921043),(1241,47832447057945),(1242,1148555359436939479),(1243,1031449119707775108),(1244,109963310071832),(1245,126457260343401),(1246,633895425966095133299619405969),(1247,12349513892),(1248,9408879927316784357544),(1249,8191327264457341984921),(1250,9445777926758532939921),(1251,35667370430758769427669033),(1252,1062975419295539364),(1253,9076870067985375895718),(1254,463901001410486308),(1255,9224480048271284650147),(1256,2150158270771006118235229424582662),(1257,8449514108801221181593),(1258,1049449226176331828),(1259,95668115996756),(1260,32988905971717),(1261,684616968053465112),(1262,8412530542063915925548),(1263,83567246286872),(1264,69218419556783805007446152),(1265,97318120980524),(1267,8707908161613006905520),(1268,1053968771273293926),(1269,47834460618777),(1270,5839167556),(1271,819744752915628076),(1272,125906430894243),(1273,101167217844387),(1274,1148541063234584630),(1275,3726571101399275610120),(1276,3984965149813551734820),(1277,125357748199465),(1278,631417127297902764157481779286),(1279,3691421732),(1280,6174728277),(1281,574469467638996418572978274436),(1282,56631627382820),(1283,9076626847213192241302),(1284,1053965472738410592),(1285,1053962173935091798),(1286,69825766850605),(1287,8523368657784919367830),(1288,31435797948646749693878342),(1289,69823915515782244624121992),(1290,125906229338152),(1292,1062977070912282820),(1293,70126146975197199200444552),(1294,7969961814379738636420),(1296,1031425481348817032),(1297,1062949029674328227),(1298,8560118009301034098824),(1299,12953501750),(1300,9445746396615218036889),(1301,55531511750701),(1302,9076820519591300816919),(1303,1967616584338141084430150597451782),(1304,67077457846357),(1305,56631627194404),(1306,53332220223556),(1307,69826236915797),(1308,7416419876731041923208),(1311,118477608307068424572575750),(1312,8523395679382683590806),(1313,1044961020786090148),(1314,8560118009301436801160),(1315,414377898519330841),(1316,105558753910837),(1317,1153049061915754607),(1318,6174507059),(1321,9445881511201578803369),(1322,8523595827),(1323,396363501016678453),(1324,3726625148993857298457),(1325,3837319124235667931153),(1326,51682885672982),(1327,4362215433),(1329,70126220906306276448059542),(1330,8523710524),(1331,963875879145414709),(1332,25692736069540179337207812),(1333,59380540940324),(1334,8523364151435908800665),(1335,3837386668332527419400),(1336,1076457628526428294),(1337,864780199434330176),(1338,13221158997),(1339,129208187396292),(1340,1148544911861424294),(1341,8302025743848535761049),(1342,74357129233564152391721113),(1343,1108014716520554694),(1344,13422501913),(1345,38387490409368233041166385),(1346,65288783422208707308732549),(1348,29140413947940),(1349,3800358072196287201288),(1350,8560329682331811127429),(1351,486445941139144740),(1352,100063477383175),(1353,56628540227625),(1354,1040457422434017446),(1355,7932928714643804045465),(1356,905319193217540233),(1357,8560320698774203957381),(1358,40134926082070),(1360,3837138964855463813125),(1361,9445795929614049476777),(1362,8707903660214080315556),(1363,14647012065089696374790),(1364,9076793500193768792262),(1365,396356902134743065),(1366,382846103252631577),(1367,108308070072405),(1368,454914145805574217),(1369,454916894853079113),(1370,3837377679278167588900),(1372,9408663734191557648528),(1373,126455985152102),(1374,486445391383535689),(1375,414379550068875332),(1376,17047142519),(1377,968375087236694163),(1378,4685909893919766388768),(1379,129757876101284),(1380,1031430429688086697),(1381,125909249663177),(1382,50583374045209),(1383,292766964148150304),(1384,531485236082286662),(1385,8781695141208057897161),(1386,130300315967573),(1387,8412616112100734443564),(1388,47832447205401),(1390,1112518865702125732),(1391,752158315597078536),(1393,414379549934395428),(1394,55529028624425),(1395,1582191373794443236556237485244420),(1396,30240126902308),(1397,67626139844693),(1399,53332220223570),(1400,8523364146487770816665),(1402,3691421734),(1403,905324691513983121),(1404,12953288830),(1405,486445391383273517),(1406,31435650374687562276347921),(1407,30240126844950),(1408,15053020595190753755202),(1409,1144019866924589109),(1410,10201342041),(1411,1148545463832297670),(1412,396347005456244744),(1413,70125113957525223174881433),(1416,8523792478),(1419,46731391868936),(1420,11073413173),(1421,89070643503128),(1422,792728653515743372),(1423,1153052362330144913),(1424,47152018080079915230937104),(1425,609131789255712062669834346549),(1426,105561572507702),(1427,140203236565190),(1428,8523579452),(1429,8634107670670995923107),(1430,1053967671761666148),(1431,4353827965997123420182),(1432,553993337607725124),(1433,414379549934518332),(1434,3837377684775725506565),(1436,129208187396260),(1437,62870636635070971071570060),(1438,131400163344502),(1439,65289927187904618030112904),(1441,1053962173263577112),(1442,32989040255012),(1444,9445804952208480247977),(1445,1026913077574344741),(1446,8707894651363544899717),(1447,8560284664479895593158),(1448,117657945448533),(1449,1153052360249286801),(1450,118781315506006525321723908),(1451,118781315506006526395465732),(1452,8523395679932774949014),(1454,9408902454662380519569),(1455,9445881510651823202480),(1456,122604070322294),(1457,56628540252201),(1458,1013416031379914912),(1459,1013416031379890336),(1460,743144521957285941),(1461,250093812170447533423001124868),(1464,1026943871617933408),(1466,8560320698774136848516),(1467,3837170490052855488520),(1468,193137990638882247014325813254),(1469,9408902454662783312048),(1470,99517076963368),(1471,3800484190580187258921),(1472,414379549934559237),(1473,1582191373794258791633498526580740),(1474,70126220825193096992448537),(1475,792728653180133516),(1476,3837386664484236722211),(1477,1053962173263740972),(1478,999917878961684551),(1479,30528623955072464741277704),(1480,1053962173263904832),(1481,1053962173263806516),(1482,50583441154067),(1483,382836206641291283),(1484,3837107435809445978117),(1485,531454995149824019),(1486,436897545118228497),(1487,2576128492272046993798200480104454),(1489,463926291654434857),(1490,3763460089245669244944),(1491,69827176439895),(1492,2576128492272047016320048250077190),(1493,463926292661215268),(1494,100617461989529),(1495,609136019315358511308014297238),(1496,1053962173263822902),(1497,1008892082800304153),(1498,262470492148165809933201719312),(1499,139648245588094),(1500,40878466961410817424006821977403351122),(1501,5905784839),(1502,35737685082148),(1503,40878588658345829868817308748528033828),(1504,53332421574741),(1505,589330793883280211041428635680),(1506,98966449619076),(1507,1053962173263708200),(1508,7971237064722546470772627455754246),(1509,999920078253867165),(1511,237708063957665923211175526406),(1512,572024230804463647),(1513,136127570000526976178834296865758493327364),(1514,52232909946965),(1516,35736879570961),(1517,21103969179243074333889424598728458270),(1518,797228950245154852),(1519,74357424237336548663902358),(1520,105784551419032553904578590),(1521,7099157834924654497212896121626654),(1522,48384216547405),(1523,490942942824538189),(1525,75566940325728392431321220),(1527,12148031555),(1528,48380659310599),(1529,70730610074174941738565696),(1530,3837251552646923583513),(1531,99516675235864),(1532,468400752277372933),(1535,106115154485412),(1536,486445941138989091),(1537,486445941139087401),(1538,100067638698036),(1543,35738154688537),(1544,140204578537635),(1545,1062975419295498403),(1546,807172572763133262769930436646),(1548,2393517471826331020040672383205380),(1549,3837170491702391414819),(1550,65965048824849939653355528919397318662),(1551,144294679174493008525923804766253923483652),(1552,1148542164492017842),(1554,564532698138107373520033136656),(1556,1062976521022021796),(1557,69219341839909105148010557),(1558,50583441154115),(1559,53332488683599),(1561,125906229436460),(1562,1031425481885761580),(1563,31435318297265438485454873),(1564,123157450342496),(1565,1044961022799577252),(1566,3579064697305511960584),(1567,5354813653491273922465216791248900),(1568,628911625031406149845175746576),(1570,14905257468874591666192),(1571,139652338999380),(1572,3837377679278167367685),(1573,125906430894253),(1574,1071984270166646947),(1575,1071983718397567139),(1577,48384216432659),(1578,396347005926105113),(1579,38387896309791599660097561),(1580,69825498619964),(1581,58337054090504974547550261),(1582,127008962355369),(1583,35737819324457),(1585,1153061708850094302),(1586,382846103252623385),(1587,89070979194964),(1589,499956736397221924),(1590,4501537032622934736915),(1591,15052993565896005427204),(1592,99516675235924),(1593,436899747295649815),(1594,14966317174),(1595,481942341511651369),(1596,127008962420909),(1597,126455985225830),(1598,67076719550524),(1599,8523404677778193956936),(1600,633902075020948267349203140680),(1601,1076430138118160478),(1602,77380034168492421826535621),(1603,572022031244517414),(1605,53332220239957),(1606,4501537039771236974642),(1607,900819442149245000),(1608,828762399142387766),(1609,6107603004),(1610,8560320692169415753772),(1611,32644834507276465109377092),(1612,887299847174111366),(1613,1076460377775333538),(1614,468429893160771625),(1615,1153027619828375712),(1616,572024230268117079),(1617,69827176415287),(1618,8523595831),(1619,3800484178484351311913),(1620,14499438109751106387972),(1622,468429892825489444),(1623,129203757678755),(1624,9076622342513851834518),(1625,468429893161033796),(1626,8560302678878136598664),(1627,819743653069250706),(1628,101167217877161),(1629,128654404575399),(1630,55528894382085),(1631,53330676514847),(1633,35667370430758769427931209),(1637,1126035161941237907),(1638,2576170576490284032236265043787782),(1640,125359158239364),(1641,4362469421),(1643,8449387998665067561094),(1644,6161744005855139651654),(1645,98967589756989),(1646,486445941139406916),(1647,3984965149811873849380),(1648,14647012065089696088068),(1649,486445941139210300),(1651,8560262138234951311496),(1652,274854729019137892834475524142),(1653,119688157624837165476757564),(1654,6510305340),(1655,609136625549358428172275081269),(1656,17614238560734473457059873700251541510),(1657,973056536625205464232729034756),(1658,35667112104275346490728470),(1659,3800421139085892444185),(1661,4353827965996116664345),(1662,1582191373794627758048966672064521),(1663,436900846605959193),(1664,3800421132487614578713),(1665,292180447668748317349927657494),(1666,14462814860124271362078),(1667,1040432681274597526),(1668,2555846082063747991168796903096350),(1669,7181140013),(1670,864786246748282944),(1671,531485236149411907),(1672,35667370430758767548620841),(1673,436900846807162889),(1674,1153061709118496927),(1675,1148555359906701527),(1676,864790644122951725),(1677,69823915659915026832359586),(1678,900805694293991495),(1679,8560158544446459527332),(1680,129208120172745),(1681,91882088771732427979923472),(1682,982954919004746136508650536964),(1683,3837377668281373466660),(1684,4353900032388126613551),(1685,7084256873562899980341),(1686,55529364168749),(1687,95118293147732),(1688,35737685041193),(1690,3984965149813753159748),(1691,57181383073837),(1692,7181475900),(1693,59379802636373),(1694,1126021967399051411),(1695,8560320675683184746629),(1696,77077212341178725563400278),(1698,9224362949179656364115),(1699,486444290798067748),(1700,59380406329385),(1702,8560118005452542083217),(1703,117659892129878),(1704,125358017388681),(1705,7969822190145161576581),(1706,69825297088565),(1707,60755311621173496046141574),(1708,963835197349601287),(1709,7896071203610115440665),(1710,1144045712898310318),(1711,100617462030500),(1712,572024230804987935),(1713,7951019038277249810684646955024390),(1714,33551602663466231138893863),(1715,117656267997263),(1716,128654404575394),(1717,4685909892270431838278),(1718,130307430326404),(1720,69825766891565),(1721,125356473598052),(1722,7084364964908001017920),(1723,9445777915215808602288),(1724,70126146975193350909526149),(1725,8449514110450958409861),(1726,69827176489007),(1727,8449545644995675234437),(1728,70124486732196270763475077),(1729,609122116668419432823647404168),(1730,7785341243557791547526),(1731,116004651466837),(1732,69826908110942),(1734,13691846853),(1735,9076626847213796245663),(1736,2150185509078721673959301611405318),(1737,119688157602319167339905084),(1738,463926292795432998),(1739,999917328065290387),(1740,237713202408993702686436294662),(1741,6789226077367088685080),(1742,1143983581094707253),(1743,7268485587786690797638),(1744,8707894651363880632489),(1745,454911946580967497),(1746,70125113998062017867710609),(1747,1040457421293019305),(1748,1112518865903722660),(1749,14698250387),(1750,75566497671433415650746522),(1751,999917878961954963),(1753,1144042962843959422),(1759,572022027553349663),(1760,6510272597),(1761,130857454854279),(1762,7895778485578060464195),(1763,127005204226211),(1764,788225053888381068),(1765,77077802695573816066187432),(1766,119988322805682997972582406),(1767,4362510372),(1768,59380138090556),(1769,55531847393340),(1770,59377654865956),(1772,123155570753588),(1773,14832099436),(1774,1040463),(1775,13540261456164526620678),(1776,3579064689608527888401),(1777,12147392536),(1778,1842007436060688428),(1779,6778429485),(1780,450567),(1781,53332018634797),(1783,8449617691592382103648),(1784,486445941139349577),(1785,59380406591561),(1786,15905841212),(1787,572024230804987995),(1788,69826908004443),(1789,47832447229977),(1791,1026919682362122292),(1792,1035923032588361830),(1795,6644228134),(1796,35666558697448435058401305),(1797,14462634679850527547410),(1798,130300651151405),(1799,125355600715860),(1800,864780199165837376),(1801,125356473524324),(1802,121508920295477),(1803,8486533697737938059366),(1804,8707908163812029923461),(1805,38387748668288316323061833),(1806,99517346291756),(1807,92919202783284),(1808,1031430429688012966),(1809,1031423832416919705),(1810,815244452360765524),(1811,125907034874025),(1813,7084364968756828586048),(1814,815240603466145924),(1815,99516675203156),(1816,99517144965204),(1817,237708063994622468350447648774),(1819,436899747295928337),(1820,55616971036922052972101768),(1821,69218419592818099584524424),(1822,105564659425316),(1823,864785690750525481),(1824,12148088985),(1825,98967657586740),(1827,55531176370249),(1828,53330676391961),(1830,67076987985997),(1831,67077390770268),(1832,328789163828871193),(1833,531481937547378695),(1835,99517413433428),(1836,12349513765),(1838,828761848245624916),(1840,21103969179240051355144997085563256838),(1842,3837251556495415623705),(1846,1153052362061512813),(1850,99517144965164),(1852,4026966035),(1853,8117553796209854898294),(1854,269902968640626434002379194434),(1855,123314455427800540882944045),(1859,531475337591578646),(1860,33551713352943919494979625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182c31781d310e1 0x130413e8713003e 0x1af418d8045097e 0xd141a4812b0452) (w 0x218427d82ff00fe 0x96c42e86dd0fe6 0xea442d88590426 0x8040c4838100de)) (q (w 0x75a00fc0bf10ba 0x2f641d882e115ce 0xeac4c5812680ff 0xc6c18c807f0316) (w 0x21c430d8c49020a 0xdc442b8c4b17b2 0x13ec05f83a9024a 0x217436e886710c2))) (q (q (w 0x2ecc02d886e80ff 0x13ec03f825b003e 0x2fc1c0885910b6 0xea400d83bf073a) (w 0x216a00dc707017e 0xab200fc85906fa 0x1bc00d80bf0702 0x16e00d806f10ea)) (q (w 0x232203fc1ff1a49 0x2fc1d4805b1606 0x251a00dc06f0036 0x82c13d405b8cb2) (w 0x3e61248a7880df 0x21aa05ec04f0179 0xe844eb80990f86 0x6c2b48d17073e)))) (q (q (q (w 0x250a082c4c50e0e 0x2272093c01b1366 0xe844b289d70a9e 0x74e4a18707073e) (w 0x2ce461d8b2b18e1 0x75e10d862f0bb2 0x171c37e845d0f71 0x18342d0871b0e2e)) (q (w 0x25240eb894700b6 0x1b0c36286eb01c2 0x2514481892b03a6 0x21ac4528d0b0642) (w 0x41c27781270312 0x22941c081051286 0x392400d894511ae 0x22fa02dc01b114a))) (q (q (w 0xe0446b805b130e 0x16e1ce801b114a 0x2512082c6650d51 0x229402d8e490e62) (w 0xb7c669405b8036 0x33840fc8dce824f 0x11fc6ef867a83a7 0xfe430985ec83af)) (q (w 0x69400042018db6 0x18b467342198372 0x86c3178282851f 0x34e468588aa8523) (w 0x7c432c8a8e855b 0xf42160c61b057f 0x21f2161c2250422 0xba6479889903e2))))) (q (q (q (q (w 0x2e921a7c2411c71 0xeae26584c90216 0x103e22284510cd9 0x24c2227c5af1ad1) (w 0x11ce31484538dd6 0x221a248caf70f79 0x136415c44998712 0x14f43db428d851a)) (q (w 0x2ba22c6cd0b0e36 0x276c42545b983da 0x1c8454183ac8c8f 0x193637c86d71622) (w 0x21aa34ac4a10d4d 0x1bec727472998e2 0x39c4f8880c8f13 0x1e5630b8e648f23))) (q (q (w 0x1e423dac0c90859 0x1c145f9479181de 0xa0a3e0c6c90e06 0x1f0e0ef81fb13c6) (w 0x1fb602781930259 0x21f447a898f11e5 0x221e1be8d2c90cf 0x200244ec22915e9)) (q (w 0x32da483c80906fe 0x135a06dc13101b6 0xfd208ac4b3022a 0x260a015c02b08da) (w 0x3862098c1e103de 0x4d426b446d8c62 0xb6424041358282 0x53c14980c107e2)))) (q (q (q (w 0x20fa1f8c66702c2 0x3040c481af155a 0x53c1f8829311ce 0x20241078223101a) (w 0x77c42f8e3d02c2 0x58c64987b68527 0xfc60f381639a16 0x238c73c8e3d03f2)) (q (w 0x110444c880711d2 0x24c62d68aa48903 0x26c445b85e31019 0x146435f45e3844e) (w 0x26166868898916f 0x1c4c1b0498b9bce 0x23b41b0c339148e 0x7d430d898b107e))) (q (q (w 0x26466868e3c9317 0x20fa4c9c4e3055d 0x39e425d4985930a 0x26440f689848977) (w 0x290c2404985907e 0x26042f142938526 0x77c1138667101a 0x1af419a83370882)) (q (w 0xfb44f584c111de 0x18b414983d507d2 0x262c47984fb1c2a 0x1162149c98511da) (w 0x34f41bd84870ace 0x1cc4d8870b01c2 0x53c06f816900fa 0x52c66b40df865e)))))) (q (q (q (q (q (w 0x203403c822302d2 0x38fc404822701be 0xa4c4738aad0312 0x23cc70a898511da) (w 0x101426b40df9316 0x2a74310851301f6 0x2b743d383e70812 0x1294477897b0bba)) (q (w 0x78c32783d508be 0x2bbc500883f03e6 0x29cc1528d3b0986 0x14ec1138b9516d2) (w 0x23cc40388e311da 0x38fc06f88f11316 0xa4c27988ec8527 0x80206fc0df11e2))) (q (q (w 0x109a149c2331c0e 0x35d21f3ce4d07b6 0x88407386e10b62 0x20340e1898288b3) (w 0x238c07380ef1782 0x9ca240c80711d2 0x64c02685870176 0x2e7c0c68cfe8177)) (q (w 0x1c82208c53b0822 0x171405d841118d6 0x39343c483e7084e 0x1164479861b1892) (w 0x1be4000883f172a 0x23a447188f70dae 0x15e406f88b3100e 0x1046476853b09e6)))) (q (q (q (w 0x16045e08a011a11 0x13cc2c3818d09e6 0x11645e08bb488b3 0x2e5421385c50176) (w 0x116629d84f30c36 0x18b407384f51ae9 0x20fc22c88f30bc7 0x23b440388e911c6)) (q (w 0x1c7406f88b30c9e 0x22cc07588e70822 0xcec102445981be 0x1f040738da909ea) (w 0x23cc3c882210c5a 0x13cc62442059012 0x1162110c61b11da 0x81432882210cae))) (q (q (w 0x104432780df1166 0x70c534420591ce 0x4ac577880d18e6 0x14c5c080ef0682) (w 0x14ec12d883f06e2 0x13cc3c880e701d6 0x88606f88b311da 0x31243878b9507cd)) (q (w 0x187c11088f309e2 0x201c47488e3040a 0x816476853b09e6 0x88614e829f1ca1) (w 0x22cc5ca8b810901 0x23b429d84f301be 0x81444c865b0caa 0xf9c2f188e687cf))))) (q (q (q (q (w 0x81444c865911e6 0x37e06f88b30c9e 0x81629d84f31a75 0x233206fc0df11da) (w 0x1fc6e743e787f2 0x1c6473f87168823 0x197c332800c88b3 0x1c2c38489e88903)) (q (w 0x2fe05f819a8bc7 0x31ea3d3c49902d1 0x214a3e0c33f0646 0x260607589490036) (w 0x26160098113175d 0x260647a898110e5 0x338a0cdc19b1291 0x260a4c5c3810cb2))) (q (q (w 0x23f41e049918f12 0x269e1c3898091fb 0x385a4d9c3e30e85 0x256c43987c101ce) (w 0x276e55d88528f83 0x279637c838d12bd 0x16fe51885bf0985 0x244c416822b1321)) (q (w 0x1b7435e83471276 0x1c843c48d649323 0x1cac2118280942f 0x1d7417a854d00ce) (w 0x285c4af83970dda 0x3ec11489911122 0xf8c1a48347124e 0x1af425483e107b6)))) (q (q (q (w 0x12fc2618951094a 0x2794489882f1402 0x21cc27d86dd172a 0x108e4d388df13b6) (w 0xe342ae8a5512bd 0x41c18c8bc90f96 0xd141a3810301fe 0x13ec36e8913105a)) (q (w 0x1d640b781288a9b 0x2b43908a55058a 0x2f241c6848512be 0x20b418c831b0686) (w 0x279449d8913105e 0x1b7429d85390a9a 0xf8c260454d89f6 0x16942d180ff1306))) (q (q (w 0x20b42a686bf0692 0x1b744f2893b1226 0x153629c853f09f6 0x34d432c8b671159) (w 0x255c0da854d0972 0x269c46f84230a76 0x108e43989db09f6 0x16fa2a6c1b516c9)) (q (w 0xc242a689570a76 0x21cc211861b1122 0x25244f289db09f6 0x1d142d344238f82) (w 0x4a40b789648a9b 0x193c165455d8206 0x1d2c2dfc5330b4b 0x19bc1db8485132a))))))) (q (q (q (q (q (q (w 0x257c58887210a9e 0x1b7441789e5071a 0x1cdc21189a711be 0x1d2e29d89488e8b) (w 0x25223e0c74512ae 0x214c28087c11a76 0x1d144ab842306ce 0x2ec5da47c18c9e)) (q (w 0x140432a8221053e 0xae416986a48177 0x2ec456807d0606 0xb341658b290c16) (w 0x24ec48984890af6 0x257c2a98455088e 0xc0c4248c7a8177 0x21cc22384450f82))) (q (q (w 0x9ac11789d08573 0x22b414e8655053e 0x2ca42c381930572 0x24ec489882d0596) (w 0x255c28083651122 0x108c1b388530e8a 0x1d2c22a89a711be 0x1d144ab860b0573)) (q (w 0x12544dd82b888ab 0x154c05d8455059a 0x255c1b288910aae 0x108c1b388530e8a) (w 0x257c43984470f82 0x269c46f86dd1622 0x108a05dc38d12be 0x77c13642b9876a)))) (q (q (q (w 0x10641ea87610bb6 0x18d4029841b0b5e 0x182c24484a1124e 0x155c33786a10d4a) (w 0x2b458887210cd6 0x27941c6848512be 0x14041b28891105e 0xd9c429874512ae)) (q (w 0x269c46f84230dba 0x1f82136c2b90f82 0x1a9425089270442 0x2f2c29982cb1652) (w 0x19ac2a789510962 0x257c24282d31622 0x27a40a8838d06f6 0xc842f182b904da))) (q (q (w 0x255c1b28891105e 0x1b741b388530e8a 0x1f044d388df0846 0xeca05dc8730176) (w 0x186c136c65903e2 0x108c1dc80ba8573 0x1bf429b87148177 0x2ee05d898085a7)) (q (w 0x1f9a211c6591a8d 0xc4c4d244558eaa 0x178e27989488af7 0xcd435e8aef1291) (w 0x178e2f180bb118e 0xea405d8477118d 0x276467047458bc6 0x231c06089488e97))))) (q (q (q (q (w 0x23d418184990176 0x1cc2424755905e 0x21cc3aa88ac8ec3 0x1d1405d88c70706) (w 0x1be120806e8e8b 0x178a3aac05d1af1 0x35744b845e38e8a 0x128404e86330d4e)) (q (w 0xf0418684848e8b 0x21ca3f0c4990f83 0x231c1c188ad1c02 0xb45c347e78176) (w 0x52c0ae80f505e2 0x2cfa079c0f301ba 0x1fc3db415d8a12 0x1a41b582829093))) (q (q (w 0x295c0108338924f 0x260637a8a7c92a3 0x10623b0c82f0ec1 0x3cc3d344198162) (w 0x1cdc41787e081e7 0x23d443985e312ae 0x264642989490036 0xaa627d82a914b1)) (q (w 0x584417876101e5 0x23d405d88c710e6 0x22423b0c8530036 0xce446f81ed06be) (w 0x2ec4638383130e 0x214c00d88f51322 0x214c3b088ac90a7 0x1a2e16c868a8ec3)))) (q (q (q (w 0x38043b0c7611291 0x11dc1d64853915a 0x2ec46382e30752 0x22b670088ac91bf) (w 0x2244439876111be 0x21cc6f388ac9123 0x22b63b080bb118e 0x22045ae89390d41)) (q (w 0x24f439748df8e62 0x3842a185650d8a 0x20bc32f866513d2 0x178c4ab87310e0e) (w 0x3841d088de81c3 0x2244456895b0c5e 0x178c4ab8873105e 0x3840cd895e81c3))) (q (q (w 0xea423b8761024a 0xfc2070c0bb118e 0x20b443988531cf2 0x25244a8893b1226) (w 0x66e05d88c709ba 0x66e0cd87e70ec1 0x20bc53d84a30909 0x178c4ab876111ea)) (q (w 0x2ec46381610336 0x266205dc94901c2 0x6c4eb40e18c36 0x15643388e7c8337) (w 0x2ca439187210d56 0x203c40c837f017e 0x15e437c88230daa 0x2c6c00d8c7087e3)))))) (q (q (q (q (q (w 0x441f8880101d6 0x44003800f0fd2 0x19ac00c43f18176 0x208c1c3880d07e2) (w 0x1c00786f30dea 0x20141ce88330022 0x2640cd8b1a87e3 0xe1c40680a30142)) (q (w 0x66e008800f000e 0x15e44838e610ff1 0x4940008cb106c6 0x206401986f90336) (w 0xe1c40686d70276 0x20cc008800f000e 0xfc401f8041073a 0x18846e1419b900a))) (q (q (w 0x15a4588883287e3 0x209c23bc4d30a9e 0x1fd427184f31046 0x44003803f001e) (w 0x13740cd86dd0086 0x1c09c87e88bc7 0x1aae1988011001e 0x3dc4c381ad120d)) (q (w 0x3c00386ab1002 0x1c8c41940f78336 0x134c09a854f0dda 0x12fc5758823094a) (w 0x1fd436e80431402 0x5142f1819b0022 0x3c01e803f01ee 0x643fa853b000e)))) (q (q (q (w 0x3de0088007001e 0x1fd209ac6c11a89 0x1c00780190a76 0x361c3fa41ad8022) (w 0x1c00780f48d57 0x31c43f4476181ee 0x44003800f159a 0x3c35581848fcf)) (q (w 0xd040218011000e 0x148409a41858336 0x20cc0c08573097e 0x6143f486ed18e2) (w 0x1d843f3882309a6 0x3c0508043007e 0x4407b8b1b000e 0x171a07bc1ad0bc6))) (q (q (w 0x143a09aca6b0042 0xd220c0c0f7098a 0x2e0a0c2c19b0dba 0x66c407881903e6) (w 0xd26184827c835b 0x143e4158a95105d 0x10401e86330691 0x144c57a81ad0ff2)) (q (w 0x66c07b89ff03be 0x640ca88090326 0x2c6c0c28007001e 0xc2451c41858022) (w 0x6b6020803d06ca 0x10430d86150a1d 0x143e549819a8693 0x2a544158c491831))))) (q (q (q (q (w 0x1fe41a4850f105e 0x203c40c87f5035a 0x208c36e85e30082 0x65440481930302) (w 0x66c003800f0032 0x61440080111636 0x29ba0c2c0f70a26 0x2a4c3fc41ad80a6)) (q (w 0x10b21a4c19b0c66 0x290405d8349155e 0xf401f84bf094a 0x153c29d85e30086) (w 0x14ec67f85870912 0x144c0c281811046 0x2c6c2f187f501ee 0x44003800f0032))) (q (q (w 0x1af42f18aee8303 0x1c00780190302 0x26405189d70022 0x2cc13741818142) (w 0x4409c40b384d6 0xd2618989a2830b 0x440078007101a 0x4e40c0450f8336)) (q (w 0x3c00887e90a1e 0x2c420a450f800e 0x17d45d483d70b0e 0x18e440a87a30f5a) (w 0x14243b18767058a 0x154c411810f0e42 0x31cc33586f90596 0x240457a88330e7a)))) (q (q (q (w 0x143c0c28b95071a 0x206401987e90a76 0x66c36e8099101e 0x49407b80190bc6) (w 0x3c00387f50302 0x13142af80f78022 0x4458d88630a9e 0x1dec0da87370336)) (q (w 0x443f48331030a 0x60607b8007001e 0x6c0c2cbf70fd1 0x3c0038181101a) (w 0xd9c0a241818022 0xf401f85070376 0x19c41f8882e807b 0xf5c1ed87a31056))) (q (q (w 0x13c09780b9082a 0x178c5ea880f1032 0x134c28288150cde 0x208c021803f0a9e) (w 0x1f343d587cb01ee 0xb140248b56809f 0x13c0ce85f5025e 0x1f2c3e787d30eee)) (q (w 0x1b74390803317c2 0x206440786f90336 0x141440a85790bc6 0x10c01f854f09a6) (w 0x2c4462b80f71046 0x2c6c2f186dd0df2 0x3dc0c08823007a 0xf640480110336)))))))) (q (q (q (q (q (q (q (w 0x136c36886cb1041 0x15a437687351a82 0x10c01f803d0fb6 0x3dc0da81811046) (w 0x1c00780110fd2 0x141c23b403d9012 0x208c01e801b0fe2 0x1b74021803f0302)) (q (w 0x2844eb80f70336 0x1a5a01ec0990146 0x1cdc07b403f8a72 0x37cc415404f9012) (w 0x180c5148621102a 0x19bc3388639105e 0x10c02086f90e42 0x20240da819b0dba))) (q (q (w 0xf4007800701ea 0x3dc31b80a7009e 0x1041c687da8083 0x3c00388090022) (w 0x10e1c688088083 0x27b408483dd183d 0x142c4118815094e 0x153c5ea85970a0e)) (q (w 0x240457a8723038a 0x3d440481b50066 0x13c4ff800f000e 0x10c41986f90082) (w 0x200407b8819101e 0x66c36e85e3007a 0x275c01e880102c2 0x1fa405180a10132)))) (q (q (q (w 0x1e0088007001e 0xf44008907130d 0x1e00383a90336 0x2ea007c65f0d3d) (w 0x177c20240118c42 0xf62ef84068067 0x2ea020c5ad0175 0x1a0405d40438bf6)) (q (w 0x2662ff80ba809f 0x2ea050c6050175 0x180c05d40a38c02 0x3d630480ba814f) (w 0x95207bc5df04b1 0x177c12b41818bbe 0x7162ef88108337 0x2ea12ac6270175))) (q (q (w 0x1bcc05d42578c46 0xf5e2ef863484b3 0x2ea1f8c62b0175 0x18a405d44058c4a) (w 0x10562ef8482880f 0x2ea23bc6f10175 0x17cc05d44838dd6 0x92612480ba8a1f)) (q (w 0x2ea2afc5b50175 0x1a0c05d45ad8cfa 0x100620080ba8b6b 0x2ea127c24f0175) (w 0x17f405d42438486 0x91e12380ba8bc7 0x2ea128c2510175 0x283c05d424d849a))))) (q (q (q (q (w 0x17d654a80ba8be7 0x2ea2fdca630175 0x2d7c05d45fd960e 0x175e2eb80ba8bff) (w 0x2ea300c5df1375 0x2efc05d46038d0e 0x182662680ba8c0b 0x2ea310cc4f0175)) (q (w 0x30a405d462396f6 0x189e63f80ba8c4b 0x2ea314cbb90175 0x345405d462b964e) (w 0x19f656380ba8c6b 0x2ea340cd210175 0x286405d46839a36 0x1a5e56980ba8d0f))) (q (q (w 0x2ea355c8bd0175 0x317405d46eb99de 0xb362ef82cc8de3 0x2ea379cc790175) (w 0x181c05d476191aa 0x1d9e53680ba8c0f 0x2ea3d6cdc70175 0x372c05d431d863a)) (q (w 0x1f4e49680ba8f97 0x2ea1dec3bd0175 0xfac05d47e796b2 0x1fc62ef890887d7) (w 0x2ea3fcc99f0175 0x2bc405d4801951a 0x20264da80ba900b 0x2ea407c9c10175)))) (q (q (q (w 0x25a405d481192da 0x20665a480ba902b 0x2ea410c9cb0175 0x341c05d482392ea) (w 0x20ae4b380ba904f 0x2f7a416ca130175 0x369c05d482f8bbe 0xb3e16780ba9067)) (q (w 0x2ea429cb850175 0x3e405d487394fe 0x114e22980ba81f3 0x219a239c4730175) (w 0x24c405d48678bbe 0x22462ef89848177 0x1a2a3a2c5df0e89 0x1be409e45df8bbe))) (q (q (w 0x1a2e1b283c0827b 0x1fae31984a10fd5 0x160a456c01b0fe9 0x232a45ec55717a2) (w 0xdc08848c7944e 0x23564f7885c8223 0x1e40a582f112dd 0x260a178c00708de)) (q (w 0x237e624803f172a 0x2b9c2d4c3fb0b51 0x1d241a58ad90f56 0x9ac13782dd19fa) (w 0x23d637386150466 0x2aa483c1f11a8d 0x1c20a40ab800e 0x12160038484882b)))))) (q (q (q (q (q (w 0x14aa243c007090d 0x1c0be452b800e 0x1c9e003872682fb 0x29c217cc00705f1) (w 0x1c34c4909800e 0x1d76003875c8d33 0x1ef23bec0070ef9 0x1c06547bd800e)) (q (w 0x205e00388168197 0x110a060c0070181 0x1c26c4443800e 0xf4600383d089b3) (w 0x1132489c0071405 0x1c1e9444d800e 0xf3600383cc87a7 0x23ea48cc0071231))) (q (q (w 0x1c1c848fb800e 0x24b60038bea8723 0x1aaa440c0071101 0x1c3b046ab800e) (w 0x24c60038d848ec3 0xbd248ec0071239 0x1c3e942f5800e 0x205600388148fa7)) (q (w 0xb3a0d2c0070349 0x1c6ab42cf800e 0x55600381549273 0x27a03ac00700e9) (w 0x1c64c409f800e 0x124600384909277 0x12620cfc007033d 0x1c1614499800e)))) (q (q (q (w 0xa36003828c8587 0x1e9a10cc0070431 0x1c2a647a7800e 0x1f0600387c08a9b) (w 0x3ca3f0c0070fc1 0x1c47e40f3800e 0x1e0038c5a91fb 0x4c145822702b1)) (q (w 0x9bc14c82708027 0xa661be83ac82b3 0x13c49ecb1f0ef9 0x255e1ce88da9293) (w 0x179c4adc407014d 0xd141fb866f0452 0x41c36e8cfb096e 0x259e00d894492bf))) (q (q (w 0x22424b4c04f0e5d 0xc9400c48918dde 0x10422940198646 0xdac585496d8022) (w 0xc4c47f88a892df 0x26162d883d292eb 0x27d24c8c383130d 0x16c478499592ea)) (q (w 0x2c424cac84f132a 0x342c32d87b70a2e 0x26544ac8b2914ca 0x24cc48588250e96) (w 0x265645483830d62 0x22a44ca82a71119 0x255e4ba8956854f 0x19640fd860d151d))))) (q (q (q (q (w 0x1a420149958706 0x20561b180f9102a 0x1ac4000838711b5 0x64ba82a712ae) (w 0x24d2153c2551055 0x10431185d50592 0xbe4355495792da 0x1c14355c3950c6a)) (q (w 0x1045658a0912eb 0x28242b784029333 0x255c32f89990cca 0x44020804f0bfa) (w 0x24740db875c8bfb 0x24763188a9a836f 0x11ca4ccc0011bb1 0x347a239c55f0486))) (q (q (w 0x267e1048243080e 0x14c137829b0f29 0x213c30a88a91246 0x27f24d3c2331332) (w 0x1f64483892315b2 0x25545b8865903e2 0x251445487330bfa 0x236c4cc884f111a)) (q (w 0x26d63ec8ad88bfb 0x2664427801110a5 0x2dc44da49bb91b6 0xfdc4dd89550cb2) (w 0x22a42538107099a 0x1b744cc884f09f6 0xa9a4ddc1df11b6 0x263449186270b3e)))) (q (q (q (w 0x25545b88659120e 0x253423b888d1152 0x213c0818752854f 0xa5c16346279332) (w 0x2f4c47a82dd0cea 0x564026804700a6 0x189c1c6895914ca 0x8445ff88db0466)) (q (w 0x242c4128c390386 0x185412589551266 0x2664427894509f6 0x189e00088c31152) (w 0x25544d3862d11d5 0x22a4313864f0496 0x602475c0011186 0x27c46f78ac3071e))) (q (q (w 0x23ac46d835917fe 0x22a4446824b12aa 0x304a0c0c0011186 0x27b461c83d50422) (w 0xe3e00088c3128a 0x193c1c781811299 0x22a412589550c4e 0x8a468f4181911a)) (q (w 0x2b240128018871f 0x6041b283090522 0x121200cc0011186 0x248c0ef86331b4a) (w 0x18342d08df10b92 0xd9400c89550cb2 0x230c4a288a90302 0x267c61c40198002))))))) (q (q (q (q (q (q (w 0x60600088c30032 0x26ec15389f11871 0xe1c00088c3128a 0x17f44ac81810032) (w 0xc8400c8387067e 0x6060c080011186 0x17d41ea89ed1299 0x1040088c3b0bb2)) (q (w 0x230c4a28019067a 0x3f2148c1810002 0x1c8c4c18bdb02de 0x31246008c77136a) (w 0x2dc432c81f11c9a 0x24cc485882512aa 0x1be436e888d1152 0xd942fe8959007e))) (q (q (w 0x6041ac88db0032 0x2664427894509f6 0x3c207ec0011186 0xbc6d5870b12ee) (w 0xa445658cbb1412 0x30ec33e865f0bb2 0xcf407e80410022 0x230c00c81810676)) (q (w 0x23c2000c9990002 0x2664427800112ce 0x6619587788003 0x3f617e82ef0155) (w 0x30520c0c367036d 0x237c3d1822d0f52 0xfc261878907b6 0x230a148c4bf0d72)))) (q (q (q (w 0x89c24c80071872 0x4478886f128a 0xa9e4a2884f0036 0xa9c43784cf0001) (w 0x2a2c2068ba28003 0x21243d942a7940a 0x2f624780bc85df 0xbf6245853d0b0d)) (q (w 0xcee23d847f0bd1 0xcea245c503186d 0x169a247c6b10c2a 0x12743988a530a56) (w 0x24ac1bf80be899f 0x279c2e889268a07 0x24fc28188e90612 0x32d4218803d099e))) (q (q (w 0x18bc2858069093a 0x140e184896e899f 0xd8c1be8b4511a5 0x278414081df1142) (w 0x2282295c06904fa 0x14ac16d82ff0532 0xa66317850311d2 0x24fa159c5010565)) (q (w 0x211c15988e9071a 0x23a214cc0010532 0x6c27d857d0a9a 0xa6426788471256) (w 0x246c03d86b1127e 0xcec2f886130452 0x221423f847b0d62 0x183419d4299891e))))) (q (q (q (q (w 0xa663588299126e 0x11f423f86b10e3d 0x23a2159c2990d66 0xcd2247c37f071a) (w 0xacc49f848f0d76 0x14ec2c042998532 0x11e449582b389e6 0x14ec495448f88fa)) (q (w 0x133e23e84790b02 0x11ec23c860f1421 0x122e30f848a8a57 0x20222a6c4f71255) (w 0x1ac403d893f0e0e 0x14ec61745a78532 0x15f42d380010ba3 0x1536358854d1256))) (q (q (w 0x2822d3c6191421 0x1f122f8c4770802 0x17f600b8015001a 0x20dac1b50001) (w 0x1cdc00046278e6a 0x16262c480008e6b 0x20d9c1b30001 0x1cc400041af835e)) (q (w 0x15162a280008e63 0x224bc4970001 0x159400045698ad2 0x159e2b380008acb) (w 0x22b6c56d0001 0x162c000456b8ad6 0x127624e80008b17 0x224fc49f0001)))) (q (q (q (w 0x142c00044a38946 0x141628280008a17 0x2283c5070001 0x150c00041bb8376) (w 0x158e2b180008a87 0x20d4c1a90001 0x68c00041a7834e 0x6f60de80008347)) (q (w 0x20dcc1b90001 0x164c000459d8b3a 0x165e2cb80008b27 0x22ccc5990001) (w 0x166c00045958b2a 0x15262bc85488003 0x15c22bac5790ae9 0x15e42b945718af2))) (q (q (w 0x151e2bc85468ae7 0x144a0dfc579037d 0x15e428645138af2 0x15e62bc87388a1b) (w 0x233a04ec09d0431 0xd7c47e4219892a 0x140e319850286bf 0x1fb203ac09b00e9)) (q (w 0x1b8c0b844ff89fe 0x166e01c877e82e3 0x1cf20d6c6170359 0xea404f46e38eba) (w 0xf9e27683e6813f 0x255a003c3a9000d 0x1ba41d544ed8022 0x1ba636f8e1a8757)))))) (q (q (q (q (q (w 0x167211bc6e7046d 0x24ba39bc50b0376 0x1cf62828739855e 0x2ac17c85b50d4d) (w 0x11f423d89928ef3 0x1fb62b489c28eff 0x202623d84790b4d 0x6c423482589ee)) (q (w 0xcfc5ff835d11d2 0x15a40b54849863e 0x21be24e86a8909f 0x13223bfc77f1255) (w 0x318a446c4a709c6 0x164a450c6ed0ad2 0x24fa066c597019a 0x128c3ae48a980f6))) (q (q (w 0x168436c833a9187 0x8443e248cf8c1a 0x23ae6ee893e91b7 0x1b5c36d884f127d) (w 0x10d404a80930116 0x122a427c43b0872 0xcea478c47b08f2 0x15a4454433b8b42)) (q (w 0x3774398893e91eb 0x241e306833a91fb 0x133c485c7311151 0x209c07687c49247) (w 0x141c1ae811b0c92 0x189c474801b108e 0x213c49f816b11a6 0x1b5c36c86db0dba)))) (q (q (q (w 0x22ec26789230daa 0x254049808b0a9a 0x24ac21d8439086a 0x211c36687668c4f) (w 0x24ac474801b1022 0x1b7446986d7127e 0x10e436d816b0802 0x22c04a8093086a)) (q (w 0x24fc39986d90876 0x189e313891b0dae 0x189e313848f1215 0x24ac31384f311f9) (w 0x10c4159849e8c4f 0x1f9c08c80ab1532 0x1004495847d08f2 0x127c21842b38a12))) (q (q (w 0x14242b580ab1532 0xb5c159848f0dab 0x10042fa80410d2e 0x264c49742b384ae) (w 0x24ac23e847b0566 0x6c40788e88567 0x1dfc0b5825b1256 0x10d421c82b3108e)) (q (w 0x10ec04580950126 0x1b7403d476791d6 0xf441f585fc8f8b 0x15a426884b10966) (w 0x14143e2893f0c06 0x1f4c12188d3091e 0x5ac23b84010bea 0x254049808b0efe))))) (q (q (q (q (w 0x95c21d8439086a 0xacc423801b11d2 0xace3b388851256 0x104202821b1875) (w 0xacc48d854d1176 0xfae11288da87a3 0x19241f580110bb1 0x104c283856907aa)) (q (w 0x24fc42384830afa 0x1b743e288f1091e 0x13dc020847b08f2 0x187c2a688bb1256) (w 0xacc48d83d1110a 0x11ec23c8d9e8afb 0x221430f892b09ee 0xf46159891b07a2))) (q (q (w 0x12d4369870511d5 0x29dc2e986650bfa 0x4461d83eb07a2 0x15f44698259063e) (w 0xacc48d854d1176 0x209449542b38082 0x141424e842887a3 0x141421444b58802)) (q (w 0x11f41d3854d8802 0x133c24e82551256 0x13cc25a816a874f 0x254049808b09c6) (w 0x24ac21d8439086a 0x1ed41ba44b584aa 0x15bc2fe87bd092a 0x234c02784010d02)))) (q (q (q (w 0x1b6c36e893f02d6 0x254049808b0dae 0x189c21d8439086a 0x5f42c9457d84aa) (w 0x209448d85050b3a 0x16d449f86f91ace 0x11ac34f86a9009e 0x24dc313892b08d2)) (q (w 0x100439c417d8566 0x24ac23e847b0862 0x5f41f78d510e7a 0xacc495847d08f6) (w 0x9541e8891a82fb 0xacc49b84cf02fa 0x954508891a82fb 0x24ac23d84790c16))) (q (q (w 0x171a1e8c2b3126e 0x13c30c83db1cda 0x1b5c2be893f1236 0x24dc313892b0d5a) (w 0xf461e8817d0566 0xacc49b88091255 0xfbc1d3891a87df 0x12720bec17d07a2)) (q (w 0x5f60be892b0ba2 0x11e40be85a71235 0xacc49b892b08f6 0x1aa42b5890882fb) (w 0x11ac2c9859d0d3e 0x12d42188d5108d2 0x246c2008255093a 0x138c27984f702d6))))))))) (q (q (q (q (q (q (q (q (w 0x24c045817d09ba 0x10ec21c8435012a 0x5f615986271256 0xa6445d88491255) (w 0x127400042b382fa 0x1414269862701b6 0x186c19d40db8566 0x24c41f58885126e)) (q (w 0x24fc37684d10966 0xa6445d86d900f6 0x241c49b407b82fa 0x1ec06d42b387d6) (w 0x1b64159407b8a0a 0x36e0be82991176 0x2122159c8cf02f9 0xa6445d892b01b6))) (q (q (w 0x36e2828daf02fa 0xcee24f81bd0001 0x11ec1d3c6151a21 0xf460be86d908fe) (w 0x189c19d875d1151 0xcee282817d0db2 0xa6445d8a150111 0x24ac00d884702fa)) (q (w 0x10742a5859287d7 0x16c461085d907d2 0xb2407b80eb0646 0x86c31889d30506) (w 0x36c03d85050c4e 0x211c442836900d2 0xa6445d892b0036 0x23a41f5893f02fa)))) (q (q (q (w 0xacc61283a70676 0x11fc23d80db11a6 0x10d404a80930116 0x5f436c843b0872) (w 0x17bc711888480f7 0x141c4e186c711a6 0xcc23f801b108e 0x246c27b852b184a)) (q (w 0x10e4049892b00f6 0x10ec0458095086a 0x36e0be82991176 0x11fc23d8cd91c41) (w 0x309430982991176 0x5f436c84f70a56 0x10d421c80931256 0x22e21d808b012a))) (q (q (w 0x211c46985071385 0x22c44288f107a2 0x246c01980db11d2 0x1b6447a817d00f6) (w 0x2234497407b82fa 0x24ac23e847b00f6 0x1ee247817d0db2 0x13cc045c53b0b1d)) (q (w 0x25610d89dc8127 0x36e41c801b1131 0x3bc07382271085 0x3ac06d80eb0036) (w 0x3bc113880c82fb 0x3ac0be80db01ce 0xace29483508533 0x3ec05b8adf06ad))))) (q (q (q (q (w 0x4be026812b025e 0x2bac3c48e4d11bd 0x1ec30d84fb0a76 0x12ac23084268647) (w 0x226c3fd84c11a6a 0x165219dc07b0c36 0x1cc24243518ace 0x17b2079c0f306af)) (q (w 0x205a1d3c6bb0686 0x92441043d1837a 0x924561840287d7 0xfa46d043ef9066) (w 0x10e62b58598886b 0x80a21dc07b15cd 0x1ec3a4420380f6 0x11ee03d87b688f3))) (q (q (w 0x25a23ec07b0ead 0x1ec3ac409780f6 0x123e03d874c88ff 0x1e8a25ac07b1601) (w 0x1ec3a344cf80f6 0x10fe03d843e8a53 0x1eca295c07b0f71 0x1ec4e8456b80f6)) (q (w 0x169e03d8c188afb 0x33aa2e8c07b179d 0x1ec6b145ef80f6 0x180e03d8d908bfb) (w 0x33f2313c07b1b25 0x1ec3b6464980f6 0x1ce603d8b788d8f 0x333239ec07b16d5)))) (q (q (q (w 0x1ec719474780f6 0x1d3603d8a2e8e93 0x33c2036c07b00d9 0x1ec34e475780f6) (w 0x1d6603d8d988d3b 0x1423b3c07b147d 0x1ec11b405180f6 0x54e03d8152846f)) (q (w 0x1efa3b6c07b1305 0x1ec213477f80f6 0x11c603d8470884f 0x2ed2098c07b0261) (w 0x1ec0b147a380f6 0x163603d858c82c7 0x4f225dc07b0975 0x1ec22c413d80f6))) (q (q (w 0xa4603d829088b3 0x22c203dc07b05dd 0x1e9423d42ef9922 0x120c4b443e587ca) (w 0x3e2d6800e8f4b 0x193c3d9c0110d0d 0x1ed6599871b07aa 0x1cd40de81a90ef1)) (q (w 0x14845658db28ef3 0x1cd424e80010b3a 0x2d3c6a847b791ee 0x1de42a6859d0862) (w 0x127412a85050802 0x1efe0da83908f73 0x2a6455481a706a1 0x10c41f4824d002e)))))) (q (q (q (q (q (w 0x10042a685f50d06 0x142c24e868108ee 0x3c3db424d84aa 0xd4624e82550082) (w 0xd42032c065102d 0x142c47b81bb0e6a 0x134c12886d486a3 0x142c08d85f50802)) (q (w 0x2392126c24d0dab 0x22923dbc7090e16 0xdfc1c088bf0de6 0x23b4481864d0f8b) (w 0x1f9e12d8e0f0c2a 0x20264a1866f0d2d 0x22fc408ce5710d5 0x1e8432688a506fe))) (q (q (w 0x22fa410c8ed1206 0x35c445248259cae 0x211e0ef867c904f 0x21264528d2f10d5) (w 0x118623086390ad5 0xfaa3efc7df0cf1 0x6f424243eb84b2 0x197c33288e4909f)) (q (w 0x223644086a6910b 0x9f2396c56d0e5a 0x18c3de48a980ce 0x21ba141c3630506) (w 0x1984472486f8c66 0x150c2cc48bb8cd2 0x27c43fa48cf836a 0x234e1b380e501da)))) (q (q (q (w 0x7bc16e82e50875 0x14c0d6879516ee 0x204445241ad8466 0x234c42581ad11b7) (w 0x22fc48f86151206 0x2a7442548df96c6 0xd2c18988bf11a6 0x247c11986d911be)) (q (w 0x23a6251800091bf 0xc6c35f80d70695 0x252c37c86710c06 0x30042e385150ade) (w 0xc0c350864f1176 0x184464e866f114a 0x8cc30a86d9103a 0x168412d83d7123e))) (q (q (w 0x10c206bc8df128e 0xea452448df893a 0xe044524825904a 0x12c473d4825904a) (w 0x235c36b84e91286 0x212c1c68bff1296 0x150c43548eb81d6 0x1e944cb856491e3)) (q (w 0x6f405548f58e0a 0x1a6435241a98352 0x252c6238b1091fb 0x241e2a785650ac6) (w 0x23f2485c6d71621 0x121439084a30cde 0x14142c9491b8716 0x11dc2008aa89247))))) (q (q (q (q (w 0x206602788189257 0x9ea497c2ff1545 0xd6c124840705fe 0x11a42a549318426) (w 0x13c12a893c8a97 0x39740738e249267 0x205c0de835e926f 0x2096412886a86bf)) (q (w 0x22241f38e311095 0xf9e4a388d716fe 0x1ba627585550dd1 0x21aa1e8c3d10721) (w 0x1ba61f386e90f7e 0x22943748d7111d9 0x252a374c9471022 0xf9c374893d873a))) (q (q (w 0x23b46b8893c87cf 0x251c40888a5070e 0x35c402d894a8dd3 0x1194000493d914a) (w 0x38c444444658b2e 0x20444528ca7127f 0x25164a386e911ae 0x22244a2893d1095)) (q (w 0x251c40888a5194e 0x8da49ec6e911ae 0x24dc4354237815a 0x35c4448365128b) (w 0x23b420483e71286 0xf9e37488d7127a 0x251c408824b1149 0x24f671888890dd3)))) (q (q (q (w 0x209e4a38811104d 0x177a3a2c30b0e89 0x21bc353894d8c82 0xf9c48f8633093a) (w 0x24dc0bd81be92ab 0x247c3a283650d16 0x5ee49e895507ce 0x25540bd8e4911d9)) (q (w 0x212c4448811114a 0x209c476417b927a 0x22244a5817b0612 0xc2402d88ec82f7) (w 0x222449e884b1022 0x16c44441bf82f6 0x24f4425881102f6 0x247c250875c8d17))) (q (q (w 0x1a2c476817b07ce 0x17ac0ef838e82f7 0x1a9c327866f14d6 0x168436c817b0d52) (w 0x222431989470c1a 0x23b40df83e7123e 0x1c6a0bdc6e90d16 0x1f8443541bf8702)) (q (w 0xf9e1608888871f 0x1c84588822f19d1 0x1a2e37c86d7068e 0x31dc38a86bb195a) (w 0x222470781f1193a 0xe3c1ac836511ae 0x1be44a386591206 0x22940bd838d1296))))))) (q (q (q (q (q (q (w 0x35c44a346e99022 0x10cc0768d6c8e8b 0x209e034849d0a16 0x2014340846b0cd9) (w 0x1e9431a85708cdb 0x209c33687170dee 0x247c4258933081e 0x182c707861900b6)) (q (w 0x252c1c089470cb2 0x229437488ed0e8a 0x22220bdc17b1022 0xe044a38e31057e) (w 0x204445286e911da 0xe0415f417b82f6 0x212c02d83e6857f 0xe043a2894b02f6))) (q (q (w 0x22944a386e911da 0x23d4472417b9022 0x1044998acb0cbe 0x72448f43e782f6) (w 0x5ec4b6822907ce 0x72640888a505c6 0x1f140e488211295 0x233a0e4c17b0752)) (q (w 0x127400788e5120e 0x5ec02080111596 0x103e19e8c3a87cf 0xe3c020801107ce) (w 0x5ec43581c911da 0x104008840e87cf 0x724476838f081f 0x2e9c404463582f6)))) (q (q (q (w 0x1be41f386350e42 0x104008894b0dae 0x1a1a1f3c88902f6 0x13c3158011190a) (w 0x197c4ba88e48c6b 0x5ec0208acb0c6a 0x13b458f88168cdb 0x19b4201856f110a)) (q (w 0x23b41f3862b009e 0x22240bd80110392 0xf9e3e28a648393 0x23b4276c365071d) (w 0x86c05d864f07ce 0x100a1f3c17b0392 0x16c2b788ed0cda 0xf9c4a5862b009e))) (q (q (w 0x86c05d88851022 0x21aa0e4c17b0392 0x89410887f501ce 0x15be2b287a487cf) (w 0x37d20e4c1c91bc5 0x23b440888a50702 0xb342318d8c8c57 0x86c31785dd1672)) (q (w 0x7240bd862b0e3a 0x1ba63d088888cdb 0x23b440888a50cda 0x118c6d588e48cdb) (w 0x2ce42ee87f5059a 0x1e84444821b08da 0x18b427a81c90e3a 0x23b440888a50cda))))) (q (q (q (q (w 0x13b4166c17b0c56 0x18ae25186a689db 0x14cc24285df11d6 0x13d432788850e2a) (w 0x1be438e886b18e2 0x5ec59c82cd0392 0x177c1da838e8bbf 0xe3e0bd83e7059a)) (q (w 0x250c4698d011095 0x13b4444823301ae 0x18b448f82cd0392 0x166206bc17b071e) (w 0xe1c46b438f8a66 0x35e16680d707cf 0xb3606b838d1295 0xd2c0938c0f0c91))) (q (q (w 0xb8c30a823304e2 0x240c1c0805b1112 0x2044276c6e7114a 0x23b406b894b0392) (w 0x24fa2efc107059a 0x212c40888a50f42 0x177e16688ed0bbe 0x1bf425a877f1ba1)) (q (w 0x342c056848f08b2 0x240c3be8127197e 0xe0406b894b103a 0xb344768811114a) (w 0x14f429b874c88b3 0x13b40d688888cdb 0x247c425861300b6 0x229448185050a0e)))) (q (q (q (w 0x221416185d489db 0xb0e36684b10966 0x221447284691341 0x42c9817911e2) (w 0x134426a8033093a 0x1bb42b48c630586 0x250c22c817b09da 0x252c16688ed0bbe)) (q (w 0x5e640881c901ae 0x22940bc862f0dd1 0xb34476817b1022 0x20443d088a482f3) (w 0x18bc44482cd11da 0x16c42541c982f6 0x86c3de830b0506 0x204445287a11112))) (q (q (w 0x23b406b894b02f6 0x5e446b81c9059a 0x174c231869e81af 0x5ee2a288e482f3) (w 0x7261ac89f118e1 0x330a141c1b30155 0x44c41642c38c26 0x25b44a542cd8ff2)) (q (w 0x116612d8e0f0fce 0x117c19988ff00f5 0x2ccc38d8a4d0df6 0x118e73c8c930e32) (w 0xcd448881630f61 0x6c42a89171062 0xea4581887512a2 0x4fe267813e89ab)))))) (q (q (q (q (q (w 0x57408d809d0b65 0x18cc24e843282bb 0xb1429681d689db 0x36542f48a5b02ea) (w 0x16841ed84e1165e 0x27cc15541d787f2 0x1cd464f452d86ca 0x6c29688f68d9b)) (q (w 0x252c43a896110aa 0x1b9e10d8b388a5b 0xaac46481611295 0x1ba611388f70f4e) (w 0x1a8a146c6610519 0x142c2ce45e38bc6 0x28a3d8c49d035e 0x7dc5cc47c58082))) (q (q (w 0x53c17887da900b 0xbc60a88db3044e 0xbc41d481670dd1 0x119c06880aa85e3) (w 0x112401282bd0512 0x53c0a587db005a 0x1126113807d02d2 0x36cc0a883570f4d)) (q (w 0xbc426c84990892 0x1f6c03c828c85e3 0xbc422384511362 0x2c6413c4079844e) (w 0xdac0318af50452 0x2cd41f0876c84f3 0x300438a86b30b8e 0xc640e7428d8f12)))) (q (q (q (w 0x73e3a1873d03ca 0x73c0e6822b068d 0xa3432b847b0eda 0x8ac39f41cd8f12) (w 0x32a45aa834701fe 0xaae4f882aa839f 0x11e421d87ab0b51 0x21d2178c1070206)) (q (w 0x217a1abc44b00f2 0x1f0221dc01b0e6a 0x217c21d8447909e 0x1cd41af443b8036) (w 0x9c40ac82ec86bf 0x106c22e869a8893 0xff43d587de8897 0x1c9435a86ff0992))) (q (q (w 0x119e2aa84e7174e 0x112a2d4c0b90b01 0x29c30584671a26 0x1604114866f07ee) (w 0x1ad426485e7091a 0x42c52a8347058a 0x371439286ff12ca 0x2e9c3808de9098a)) (q (w 0x112e2aa86dd09ce 0x14402a80030479 0x1d3c3c1845d0836 0x11f404b83ab0e8e) (w 0x123430585810896 0xb141fb85e7014e 0x19bc1a384c90452 0x42435a87010dfe))))) (q (q (q (q (w 0x2e9c3928a550216 0x1b746f48dc512ca 0x13a42aa84e7098a 0x14650a8cda8007) (w 0x160a02ac0410ba9 0x87448e41098b52 0x8f63d5847a8217 0x217a06fc0df10bd)) (q (w 0x127434f43ab9a56 0x127424b82ea8897 0x10400886670d3e 0x26449a8da888cf) (w 0x216223ec041014e 0xc18988ff08ce 0x119e001866f0e6a 0x119c42f83bf0c99))) (q (q (w 0x2b94438446790c2 0x132637f8c8c891b 0xc4c54984670919 0x123637c872088cf) (w 0x119e23384e98dba 0x216417d82790909 0x261a13cc9870706 0x119c42b8279077e)) (q (w 0x36fc05b86c684f3 0xeb41d787210cea 0x1fcc43086dd0c9a 0x1f0442f44678df2) (w 0xd9c0dd85a98e6a 0x494001846710be 0x16a2233c27910b6 0xc1b381bb0752)))) (q (q (q (w 0x2222d4c27910b6 0x2222f3c1251896 0xda442b84c70de6 0x217c1c088590bce) (w 0x216c09284670b52 0xc643b6427984f2 0x131e3bd886a88cf 0x1be432787351235)) (q (w 0x156426545a990be 0x32b435c85a30a52 0xc6c68144cb8b92 0x300426581f70e86) (w 0x13bc08386dd0c36 0x1574026819c8997 0x2b2442b812b0252 0x4a642f8321020e))) (q (q (w 0x132c42b83651971 0x1e6c3ba812910e2 0xb2c1c287970f32 0x1b7414a85a90e2e) (w 0x13bc3f988610006 0x20d442f86f90662 0x10ec435412984f2 0x10ee41a885706ca)) (q (w 0x10ec30d81f11369 0x20d442f80030cb2 0x10ee094885904f2 0x20d2265c2e50ba1) (w 0x4b22acc27915b2 0x14c16e82e50ba2 0x31ac25b455d9ca2 0x4b42658272896f)))))))) (q (q (q (q (q (q (q (w 0xc2ac84b70c92 0x13bc08387f310c2 0x9e441a88630ab6 0x4ac12f8344825b) (w 0x9ce3bc859884bf 0x182c30a8735093a 0x97c2ae812d10ca 0xc431854f0ab6)) (q (w 0x216426384ef0fe6 0x21c456488570252 0x20d408383210876 0x4a6435885f04f2) (w 0x20d4094801b10d5 0x240442d412984f2 0x9e441a81070252 0x4b60c385768253))) (q (q (w 0x1f8212fc49d0b39 0x1b8a0a0c7350282 0x165c2ce854f0946 0x50639a81b50282) (w 0x167421dc4a30909 0x1b740a087350a22 0x5062628003036a 0x12742cc854f1949)) (q (w 0xc0da87350282 0x165c24e85108283 0x11dc3e244b78b32 0x8a4305866f0bc2) (w 0x157c12185f0898f 0xb9c16f84788487 0x6e424f800085cf 0x141c066877c89df)))) (q (q (q (w 0x13cc29d8462819b 0x156e3a581628ab3 0x69e0dc81a70155 0x104e22f845b0825) (w 0x1576034850b0289 0x23122bbcc6710d5 0x20c2ce45a98c5e 0x1fd4071886a8107)) (q (w 0x192609c885a8bc3 0xd8c037839b1101 0x1b1e05f891e8d37 0x1b1a371c2450155) (w 0xe1c473825b1016 0xcac55c892901ca 0x18c02e869b0fa2 0x1b1c1ce89288657))) (q (q (w 0x239c07288b906fa 0x3a443246c7870e 0x1bfe34d87d10dd3 0x1c0617f8de7113d) (w 0x9ea392c05d1b01 0x1c943e88241040e 0xd8c3808887113e 0xe1c47386ff124a)) (q (w 0x904104827e840f 0x1bfc07687d08dff 0x22449446ff86c6 0x18c19587019572) (w 0x81c45c831f0dfe 0x81e1c388e7024a 0x239c09280630e01 0x360a37fc31f070e))))) (q (q (q (q (w 0x1f4429682410dde 0xd8c09280ed0112 0x1bfc18f838711ce 0x1bfe4b582070c5e) (w 0x1f444ca881b113d 0x26bc37f88b90dd2 0x1b1c103c25b040e 0x26bc1958a208d8f)) (q (w 0xe7449480890b76 0x239c1b1812504b6 0xcae363889f070e 0x8fa363c39d176d) (w 0x1ba643a88af1036 0xb0c10082c50b35 0x70c35d831703f2 0x245c11f83350672))) (q (q (w 0x96c374837d0db2 0x4ca100c8750682 0x254c08d86f5140e 0x4ce1b188750402) (w 0x250a100c5070fd9 0x353c4608a67017e 0x8fe1c388ef12a6 0x33e6bd80cf1afd)) (q (w 0x8fa161c4a301a1 0xdfc324423f873a 0xd8c37a811b140e 0x2241ce852c862f) (w 0x49418b831f1c46 0x141c3578aee862f 0x5740a2803309ba 0x2ac031809d11da)))) (q (q (q (w 0x4ec1cd88f70492 0x1ac4193839d0732 0x46c1c383631166 0xc5c3d783170dea) (w 0x38c42f409d870e 0x281c1c38e11070e 0x8fc1b186f50236 0x6e41a985b2862f)) (q (w 0x46c1b18d53150a 0xd4e11f85070dea 0x18c2cdc1b90289 0x61c01989c28d5f) (w 0x16cc055855d0dd3 0x2a5c12282490d5e 0xd8c2838353143a 0xd4e11f86f50236))) (q (q (w 0x91412486e90155 0x1a40318a1d152e 0x46c1b181451aa6 0x2741d74245847e) (w 0x91411f8189062e 0x2fc1ce8132848b 0x274195886b10b6 0x3a41248509062e)) (q (w 0x1b2c49680ed152e 0x1bd41b1811b140e 0x8fc12286d10966 0x12ce1ce88748267) (w 0x3a4435855d817e 0x16ce11f8317013a 0x16cc226839d0ae5 0x61c1a98363140e)))))) (q (q (q (q (q (w 0x46c37a813309b6 0x2fc4644353847e 0x355436345b3917e 0xc5c04e839d0b66) (w 0x1bd409984db0a9e 0x8fc1a980e50236 0xf3c2038800813b 0x27401982491586)) (q (w 0x1bd450382450a12 0x2761b1823f0236 0x7a08dc00b0c91 0x38ec044413381d2) (w 0x1ff403181450a1a 0x67c07188c90156 0x7c1ce83990736 0x13141b181251c86))) (q (q (w 0x16ca00fc11b013a 0xd8c50381458dde 0x1ff40a28018833f 0x7c08d8363033e) (w 0x46e1208648803f 0x33d4419401f803e 0x1b6c26284031172 0x33c371827e828b)) (q (w 0x286c01e87fd043a 0x5140348631059a 0x3ec04e84c506c6 0x75a067c1170226) (w 0x124440a82070c1e 0x44c3ff84c506c6 0x33c46286db022e 0x232400f809d09be)))) (q (q (q (w 0x1fac0188938828b 0x2241aa8144833f 0x137c00f8125019e 0x1ff200fc09d117e) (w 0xd8c440869b0eaa 0x82c6a68ab8819f 0x1ff42d483630652 0x232437785bb0032)) (q (w 0x237a08dc11b06c6 0x2fa0a2c0690a16 0x16a40a288bf1016 0xf42dd801f04b6) (w 0x46c04e84c50ff2 0x45c2d480ce8237 0x45e2dd811b0226 0x33c09983a50b65))) (q (q (w 0x16ec1b185a91442 0x2608b805d0012 0x1cc202ec4cf1a09 0x49404488c9003e) (w 0x1ef446440cf8012 0x45e00481250112 0x34404181670b39 0x62041c1b900c6)) (q (w 0x365450387fd0452 0x2741b181370052 0x1fac45c80830033 0x128c01e80d10056) (w 0x231426288151102 0x22446486ef013a 0x26c0678009024a 0x7c08b81b900c6))))) (q (q (q (q (w 0x1ff403882c28057 0xd3c07e81b90226 0x1c603183630136 0x2054251801901a1) (w 0x2314262850b1172 0x22446486ef013a 0x6e40318009024a 0x26c01580fd003e)) (q (w 0x1c43574009822e 0x7c08b802b0012 0x2a642cd400986c6 0x661aa82d50156) (w 0x7e305861508a5 0x512015c40301e9 0x253435440638c66 0x195c03d40718d4e))) (q (q (w 0x128403a40838ca2 0x137c2aa862880eb 0xf5434440cf894e 0x1fe03f847a8227) (w 0x6208bce1d01b5 0x45c44a40198a16 0xfc41214117914a 0x157c12a85f08237)) (q (w 0x1cc42ff4133849e 0x8a43a08248826f 0x2fc1ce88ae828b 0x229444c81170882) (w 0xe540d48598822f 0xca44e741678e66 0x117c22d841a840f 0x90639a886e847f)))) (q (q (q (w 0x2fd208bc387022d 0x16ac63642438c3e 0x1ac419b81e31b9a 0x9fe39088ae848b) (w 0x21da161c53f17cd 0x182c3178011138e 0x1b744ff81df0bba 0x18ec3278117112e)) (q (w 0xc5e32888ab0c72 0x59e2b488c302cd 0x1a1c04a861510ed 0xca6455860b0bba) (w 0x1eca1a7c0951391 0xca41a78877138e 0x193c36e8317112a 0x18e431d8117112e))) (q (q (w 0x2ea18bc6511156 0x77c2fb4095812a 0xc4c19a89ff0e26 0x193c2028095112a) (w 0x25608b88971156 0x22bc092838d01b5 0xa443dc8ad68653 0x1b7444d87fb0986)) (q (w 0x186c2dd8117112e 0x49406d8735114e 0x1274282859c8523 0x21640da833b15ae) (w 0x36c39a82910a66 0x186c62485bb024a 0xc642d34291914e 0x312436e8323173a))))))) (q (q (q (w 0x57c4be43238c36 0xc8c1488e47020e 0x11ec3d586dd0ad6 0x226c08b88970586) (w 0x17140e0415f8ff6 0x1e6c00d8a3518fa 0x225c19486f9087e 0xb0c44d856b022e)) (q (w 0x21640da83c08383 0x227c154889506ca 0x278c0e087350482 0x226c0af88770ad6) (w 0x49406d801b0c9e 0x125c5c5415f8586 0x21640da8bcb0b32 0x153c25285330e6a))) (q (q (w 0x1c7c26084c3146a 0x36c08b88970dba 0x14cc0b341c1824a 0x36c4f584c3114e) (w 0x7044578a35024a 0x1bec31c831707aa 0xfc0af41678c6e 0xe3444c415f82ce)) (w 0x45c44b83131346 0x2cf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9445732883617782431840),(1,69825498636343),(2,1338767792904755849467804898082820),(3,869289846576422965),(4,6752319071829623316532),(6,128657491853445),(7,9445791439210440949862),(8,15638241382),(9,1126019765556846755),(10,128657491853459),(11,128657491853475),(12,60755311661704792778154080),(13,5704785945),(15,1148542160934346793),(17,1107986675685179536),(19,100067035119783),(21,74357719574409956944035942),(25,13423403111),(30,14362927207),(31,6107627605),(32,15369789542),(33,135805726416998),(39,17114718310),(40,8449383489011884466216),(42,1062977070777532518),(43,9740205143287027277828),(44,29319845709392280750858244),(45,1148512474321395737),(46,311992929976338370547667189790),(49,905332388095271008),(50,905329640255725705),(53,756688309946753156),(54,144295842330118956928087767470562292736006),(55,70126146975197199670255779),(56,9445877007601951440999),(58,905316444572622988),(60,1144020419835306110),(61,18112881600839644942529369742768226310),(63,2150185509078647855449013489909766),(65,2211032737889233873287638094594054),(68,125352848924696),(69,53332220223548),(73,6510256188),(74,425902454651899162860091777068),(75,1823983139865886726),(76,9076870068534930620518),(78,100616656592982),(79,7121222428106892681269),(80,9076843043636752203878),(81,9076870068534930358374),(83,1071984267951915110),(84,55529364168745),(85,11678236816),(89,468396903785332753),(90,584377823914875376269286883422),(93,1062975417483559014),(94,29319144566479895058849804),(95,69824693149756),(96,6494033124647932264501),(98,106115087179830),(99,756693258285949060),(101,1450145),(102,77380661294733937037484128),(103,4990047234985534171455083749498965),(107,17181352020),(108,130307899932826),(109,864785696656367660),(111,105559626350633),(112,3984951616472533508132),(121,8117436686127942836376),(122,9076870065234516426854),(123,819750800901554279),(124,1148526768912932966),(126,97318390276254),(130,9445777926760882086064),(132,436900847076179985),(133,1031448572972048517),(134,7416487432919978786868),(135,10256777031044749778962),(136,212945636025510547506212257796),(137,1044961018638082117),(138,9076770979995400216723),(139,12282331180),(141,968384432145981542),(143,968374536876777616),(144,819742003801809042),(145,74356833941526190629372056),(147,4362461229),(148,85770430505015),(150,139652943790294),(151,4989928379747691700914454547079185),(152,2150158270166174178968100162125830),(153,968384433085505638),(154,3984965150914137309189),(155,9408776336827094974560),(156,89070979194932),(157,1107986675685179542),(158,4685909880173521903622),(159,38085258972476226149040174),(160,8117436673480471535671),(162,55314591999032214910992485),(163,1004350551364132889),(169,250089580044554085397669478406),(170,7416415375880193605790),(171,50582702751789),(172,3837197511650619736072),(173,30240126869509),(174,42207978871308549479995394234097139830),(175,6346170902099685376025),(176,121501739647029),(177,1783472186112573485),(178,69826236555309),(179,140199275700268),(181,529870376669163829950157144080),(184,69822679605275),(188,77380034168492423705805005),(189,8634071641871023341652),(190,7084364962154389446700),(192,140200686035097),(194,815240602794885144),(205,819750800968704103),(207,497711744409979333033210290309),(208,549494686386659373),(209,88521357631584),(210,106114550341785),(211,95668317397088),(212,106114550341728),(214,2109625636493197938334576721207319),(215,88521223381088),(217,88521223315552),(218,106113677893728),(219,140200686059673),(220,88520954880096),(221,106113677860960),(222,106113677795424),(223,59379802447917),(226,100067035111527),(228,8449478081104519077972),(230,1315885540961315527074406171265710829753909252),(231,973056536625205465882197803012),(233,119988322859736639935455238),(235,20937734515468317633197828346332389382),(236,9224480046622017118371),(243,119988322805685195720671236),(256,9408807860375689306208),(257,148380726074053605918843234574035759185924),(258,7248552021),(259,9224480048271284691107),(268,1153052361860161737),(272,4021719004379605180441),(275,11611168925),(283,43827361287577307082596356),(285,10846928735012546469922),(286,1472735358306844738),(287,4021858630813608386568),(289,328785315336847385),(290,540388671547573987928273676298781064503302),(291,96218610196582),(292,100616656707686),(293,56631627194409),(294,574473397164594652662899458144),(295,100616522457190),(296,100617059360870),(297,819750800968704162),(298,15638012006),(299,128108474212454),(300,16577388646),(302,92369244815400),(303,9445723876418057928800),(307,1067481769849749549),(310,468429892758118441),(313,633895426002997624247709122656),(314,69825766793261),(316,702645663032860727),(319,9371720675658488987692),(321,783714856452989024),(326,17946687563786840608220213351240843270),(327,8449581673792694001800),(328,28580450670456747170192033521647034393),(329,463918595274367017),(332,864790644794236972),(338,53332018634788),(339,3800484182882397790244),(340,454910296507981849),(341,9371977414926337810558),(342,125355869167676),(343,423386749323616326),(345,1108009768114151602),(348,55531511586857),(351,468429890946179113),(352,55529364103209),(353,59929289990221),(357,8523710556),(358,8449433037409784758374),(359,8707894635969509474406),(361,7248552027),(371,14610114067294798987270),(372,8412580083309285474341),(373,8707908163813707972808),(375,828762398336139316),(376,10779734354274032176319467837779868041422905065476),(378,106114751733918),(380,12953460894),(382,436897547534540832),(384,8707732492637753811089),(398,15772000358),(405,7379521881134630494280),(418,3691298838),(420,4362526773),(422,59380138156092),(424,628942758376426354819312910400),(427,1144020416680402997),(431,106115154387040),(432,3837377677626752401433),(442,1153052362061488304),(444,59380138180693),(455,9445732879216514170973),(456,1153027619761332384),(467,35667149065308140458106903),(469,864775245390127157),(473,486445941139406884),(477,9482689409513252151436),(478,4990039799489383772207118158020710),(479,105563585749045),(481,89070240825411),(484,720963),(486,108312768168068),(487,109412279795844),(488,1153027619761332320),(489,124805442584708),(491,1049464070926041191),(498,262470492258837264976979705860),(499,12952698934),(501,1071982617677865062),(503,69218382699329952165290086),(505,125357748953220),(506,125358017388676),(509,179226167279687),(510,179227241021511),(511,179227241136199),(512,118210990497894),(513,14362935495),(515,15637749862),(519,1031434278247243878),(520,119989614136328148010287110),(521,4021858630813608386630),(522,9408884418819636011111),(524,31435318297265438485389329),(529,454910296507916324),(531,141574247927619703263784386341938000871428),(535,8707894626622721196185),(538,8707894651364149108905),(540,77379369991116979216572512),(541,14027333728),(543,1824016129241743426),(544,105564659490869),(545,112710814679172),(547,140750441873504),(548,6166110030383342991776328167063560),(549,9445804952208547586144),(550,120407396073604),(551,1031449120781721762),(553,1148545463496261734),(554,3006729),(556,7084297379573817573417),(560,33551713334925124348428332),(561,27808540860935700136501254),(562,9445732883617581105248),(563,2150158270166174224009592718802948),(566,8707894637617837539461),(568,3800475182280951169068),(569,140199075274854),(571,16577650790),(572,1783450743219552262),(573,1783483732595408962),(574,4827797863493787298636242756108390),(575,1765436344710070278),(576,130307497607301),(577,17114783846),(578,1581200),(579,1499280),(581,360328107062009881),(582,8523792494),(583,1841997538375368710),(584,9408744802284324855974),(585,1004359347591618633),(587,14027432032),(588,12953329821),(590,14027399264),(591,114912455172192),(593,14026940512),(598,4353868500592994476102),(599,7248289845),(601,12282200190),(602,1837526928123854914),(603,77379443800614570726457440),(605,2150145890765781392725942449782788),(611,1031442519617773607),(612,4686004480508332490802),(613,1947269793086627482792637315137542),(615,1769972933713297474),(617,999917878962077846),(618,9371513491381717311541),(620,12953460909),(624,463922444504834121),(628,8523726903),(630,7969898771131109802080),(631,77379443782593024921575520),(632,454916894383218748),(634,1062977070777671843),(639,436889297707253777),(641,905329639316308121),(642,119311441666144),(643,119311441272928),(645,119310501748832),(647,135805323763814),(649,119310434631777),(660,1806001730732261442),(661,32040076413534074370097218),(662,139650124816510),(663,125357748199527),(673,121510732996704),(674,121509793472608),(675,121510666272865),(676,14832336993),(677,121510666215580),(678,70125630574459423805980768),(684,3579051192555890188294),(685,3136243763094936199174),(686,824244499420553276),(687,15235047526),(688,12913288357382577635358),(689,122610245099616),(690,140202699612256),(691,122610244640864),(692,140202699579488),(693,32947139744651717296799788),(694,140202699120736),(695,9445881521097921052768),(696,1004422578033639521),(697,1144036915529629793),(698,1144036915261194337),(699,10872889428),(700,141304291393633),(701,55529028624429),(702,262470491963644309505084358662),(708,122610379333728),(709,122610379268192),(710,119687641075466855866925101),(711,50583441154108),(712,32988905971753),(713,9445732885817342951520),(714,8191345279406278180960),(715,9445732885817342558304),(716,9445732885816805687392),(718,9445723876418527690848),(722,15905841244),(723,292173798576740436888661393412),(724,1049437680566042676),(726,16040943718),(729,1144013265761173556),(730,16040452198),(731,7099155351487940967603626408411166),(732,30240126902313),(735,15906611327),(737,9224480051020600803506),(742,125351573872676),(744,29016581061176261829853190),(747,8707894634869326946406),(751,1153021016248320055),(752,89070710587476),(753,71335183583371458252169318),(755,6789217065775693553729),(759,14610370803813130453052),(760,8560307181928007909478),(761,7969961829224621981798),(762,1031442525658071142),(764,633895425966095133300089233584),(765,70125667499472766603804774),(766,970583378695953333385852747782),(767,9445881498006969516134),(768,109962437927015),(769,262473817026188621641226010630),(770,40878588658308655252281199112474664996),(771,8781618563517892575334),(772,1071984266945257574),(776,495452590638030889),(784,1071967224515027046),(785,9408902454660233035878),(786,1062975419631042662),(787,14610370801064351383612),(788,40878466949001495932560044426695204946),(789,9445804950005765775456),(794,9445881513402011557990),(803,83571407069208),(804,98966919389236),(805,131403183644834),(806,572013232198787132),(817,3246897202089729138693),(821,8523620439),(822,29319882517325780084957190),(827,1648386740300103782),(828,1648378493627318318),(829,1648386740300103726),(830,129757741351014),(832,129207046316134),(833,69218936178212807294337126),(835,1062977070777794662),(837,2576128493783130481340192714539049),(842,9445804950007443751057),(843,8781695138458540515430),(844,11879686302),(845,8560320675132556468377),(846,222852179097204106082656698374),(853,9445881521096713838694),(856,974901),(870,869295894763405408),(874,574473397164594660909236666464),(880,1031448570488430677),(883,1058473471150301353),(885,609136625364764847611272683573),(888,125905692598374),(889,125906229502054),(914,70124486732196270763614341),(915,574464631271698236443916009613),(916,12148031572),(918,77380661339771582108999776),(920,17249067104),(922,17248559200),(923,77379369959587935748825184),(924,19344510362924130062434310),(925,207996898847158477818741964804),(926,30529029805961730265759748),(927,14499438098204019703812),(929,14647012050793696116740),(930,1026890539666513965),(932,29016618017721401101975558),(934,240187571256507475003334565894),(937,56628540153878),(938,70126146975193350909665413),(939,2150175605558333572413412910407686),(940,29017724844892069222875142),(941,1062946280693899397),(942,17114341520),(943,14499618279578013556770),(944,1148528418851520614),(946,14647102120587623063570),(947,14462540113055049785350),(948,99516675227801),(950,262470491963644302907209203716),(951,13423386765),(953,50033685340228),(954,3318049),(955,3350817),(956,8560226105037402456160),(958,2089104),(959,1837528577391214637),(960,3252519),(962,3350823),(964,7181475932),(967,9445804936813304217769),(968,8449473578054647521344),(969,3219773),(970,3800358068347996520473),(974,3350845),(975,89070240825351),(976,4362444841),(977,32039854998554296940249104),(978,1153061709118423142),(981,3252551),(982,95119098536038),(983,864790645600100416),(984,9445723868168767873120),(986,8449068203504407584828),(987,16845996116),(988,77379665139018312492826720),(989,3285357),(991,9445602261084834865248),(992,140750441873568),(993,574459795051730762488013561893),(995,1044961021390299300),(997,77077802695555673788579942),(1000,900808995714924616),(1001,905329640255856742),(1002,774708206148550700),(1003,756693807639068712),(1004,486445941139071012),(1008,140750441873565),(1009,1026909785281298532),(1011,864760954490617897),(1012,89070912028804),(1013,905332389907341457),(1016,819752450236145767),(1018,89070240825428),(1022,810737003167514676),(1026,3837377653436489867269),(1030,864780198695960640),(1031,9408807862025627959398),(1035,12953510032),(1036,9445881513398253199462),(1039,819744202422255670),(1041,7896035226495378194534),(1042,5637677117),(1045,609136625364764877852272533606),(1047,74355727132369921017823335),(1049,1031433178601300070),(1057,729666712316706840),(1059,129757740843045),(1060,10268344364),(1063,12953329760),(1065,70125003020314914723389465),(1075,68915856024422285364953133),(1076,128657491853468),(1079,9445795925764081000544),(1081,1108014716520284262),(1088,11879653534),(1094,9445804950007913455774),(1096,77075773324007489383063655),(1102,11207630901),(1104,1153061708111732832),(1105,139648245415980),(1108,70125113921492577663877265),(1110,729663412841750553),(1115,4501537032623471943730),(1117,130306759041108),(1118,38387896309796549945917471),(1121,140201759875168),(1123,12214337590),(1126,396364600662482969),(1127,77379443796107674778837088),(1130,100066497314860),(1133,12147392556),(1138,128657491853396),(1140,9445732883614561083488),(1149,120407396147332),(1150,9445804952206936744094),(1151,3557179437),(1152,3691421718),(1154,1026913084486623269),(1156,131403519107230),(1157,1040478),(1158,11602029752402043787644045980056605914803732529156),(1160,14647012061241271173124),(1161,70125667436400930001584260),(1162,7416383839136856023180),(1164,14698307716),(1169,77379443800615123703898208),(1171,70125113998057619821199513),(1173,8154447287659701805158),(1175,9445795929614049452201),(1176,824258249222332518),(1178,819750800968704165),(1180,7416419875631530279070),(1181,108312969625746),(1184,1053962173263970376),(1186,101167217844308),(1188,1153061708178980966),(1192,396363500479750149),(1197,1071965574308085862),(1199,6235571502450855043097),(1201,1031423831544315944),(1202,423386749323370518),(1206,140203101831270),(1208,9445795925764081000593),(1209,905323042246434860),(1212,9445602257235738886297),(1213,15089733908562725355524),(1214,807172572689278726433300611094),(1215,11878801468),(1216,8191327264458147291289),(1218,125909316288644),(1219,4026982453),(1220,9076798003793328914582),(1221,468429891147669549),(1223,486445391383207977),(1224,3691421741),(1225,51682885673030),(1226,56631627259949),(1227,53330676514841),(1229,1044961022799421613),(1230,108307801612370),(1231,869294245227552870),(1233,4362510386),(1234,55528894382125),(1236,50581092016169),(1237,14831943740),(1238,15906611260),(1241,982954919705794484847643869190),(1243,1031449119707775108),(1244,109963310071832),(1246,633895425966095133299619405969),(1247,12349513892),(1250,9445777926758532939921),(1251,35667370430758769427669033),(1254,463901001410486308),(1258,1049449226176331828),(1260,32988905971717),(1263,83567246286872),(1265,97318120980524),(1270,5839167556),(1272,125906430894243),(1273,101167217844387),(1275,3726571101399275610120),(1276,3984965149813551734820),(1277,125357748199465),(1279,3691421732),(1280,6174728277),(1285,1053962173935091798),(1286,69825766850605),(1290,125906229338152),(1297,1062949029674328227),(1298,8560118009301034098824),(1299,12953501750),(1301,55531511750701),(1302,9076820519591300816919),(1304,67077457846357),(1305,56631627194404),(1306,53332220223556),(1307,69826236915797),(1313,1044961020786090148),(1314,8560118009301436801160),(1315,414377898519330841),(1317,1153049061915754607),(1318,6174507059),(1326,51682885672982),(1327,4362215433),(1330,8523710524),(1332,25692736069540179337207812),(1333,59380540940324),(1338,13221158997),(1344,13422501913),(1348,29140413947940),(1351,486445941139144740),(1352,100063477383175),(1353,56628540227625),(1355,7932928714643804045465),(1356,905319193217540233),(1357,8560320698774203957381),(1358,40134926082070),(1360,3837138964855463813125),(1363,14647012065089696374790),(1365,396356902134743065),(1366,382846103252631577),(1368,454914145805574217),(1369,454916894853079113),(1370,3837377679278167588900),(1374,486445391383535689),(1375,414379550068875332),(1376,17047142519),(1378,4685909893919766388768),(1380,1031430429688086697),(1381,125909249663177),(1383,292766964148150304),(1384,531485236082286662),(1386,130300315967573),(1387,8412616112100734443564),(1388,47832447205401),(1391,752158315597078536),(1393,414379549934395428),(1394,55529028624425),(1396,30240126902308),(1397,67626139844693),(1399,53332220223570),(1403,905324691513983121),(1404,12953288830),(1405,486445391383273517),(1406,31435650374687562276347921),(1407,30240126844950),(1409,1144019866924589109),(1410,10201342041),(1412,396347005456244744),(1416,8523792478),(1419,46731391868936),(1420,11073413173),(1422,792728653515743372),(1423,1153052362330144913),(1424,47152018080079915230937104),(1425,609131789255712062669834346549),(1426,105561572507702),(1428,8523579452),(1430,1053967671761666148),(1431,4353827965997123420182),(1432,553993337607725124),(1433,414379549934518332),(1434,3837377684775725506565),(1436,129208187396260),(1437,62870636635070971071570060),(1438,131400163344502),(1441,1053962173263577112),(1445,1026913077574344741),(1446,8707894651363544899717),(1448,117657945448533),(1449,1153052360249286801),(1456,122604070322294),(1457,56628540252201),(1466,8560320698774136848516),(1470,99517076963368),(1472,414379549934559237),(1476,3837386664484236722211),(1477,1053962173263740972),(1478,999917878961684551),(1479,30528623955072464741277704),(1480,1053962173263904832),(1481,1053962173263806516),(1482,50583441154067),(1483,382836206641291283),(1485,531454995149824019),(1487,2576128492272046993798200480104454),(1489,463926291654434857),(1493,463926292661215268),(1494,100617461989529),(1496,1053962173263822902),(1501,5905784839),(1502,35737685082148),(1505,589330793883280211041428635680),(1506,98966449619076),(1507,1053962173263708200),(1512,572024230804463647),(1518,797228950245154852),(1521,7099157834924654497212896121626654),(1522,48384216547405),(1527,12148031555),(1528,48380659310599),(1532,468400752277372933),(1535,106115154485412),(1536,486445941138989091),(1537,486445941139087401),(1538,100067638698036),(1544,140204578537635),(1549,3837170491702391414819),(1550,65965048824849939653355528919397318662),(1557,69219341839909105148010557),(1558,50583441154115),(1561,125906229436460),(1562,1031425481885761580),(1565,1044961022799577252),(1566,3579064697305511960584),(1567,5354813653491273922465216791248900),(1568,628911625031406149845175746576),(1570,14905257468874591666192),(1572,3837377679278167367685),(1573,125906430894253),(1577,48384216432659),(1578,396347005926105113),(1580,69825498619964),(1583,35737819324457),(1585,1153061708850094302),(1586,382846103252623385),(1589,499956736397221924),(1590,4501537032622934736915),(1591,15052993565896005427204),(1593,436899747295649815),(1594,14966317174),(1595,481942341511651369),(1600,633902075020948267349203140680),(1601,1076430138118160478),(1603,572022031244517414),(1605,53332220239957),(1607,900819442149245000),(1609,6107603004),(1610,8560320692169415753772),(1611,32644834507276465109377092),(1613,1076460377775333538),(1614,468429893160771625),(1615,1153027619828375712),(1616,572024230268117079),(1617,69827176415287),(1618,8523595831),(1620,14499438109751106387972),(1623,129203757678755),(1625,468429893161033796),(1628,101167217877161),(1629,128654404575399),(1630,55528894382085),(1637,1126035161941237907),(1640,125359158239364),(1641,4362469421),(1645,98967589756989),(1646,486445941139406916),(1647,3984965149811873849380),(1651,8560262138234951311496),(1654,6510305340),(1657,973056536625205464232729034756),(1659,3800421139085892444185),(1663,436900846605959193),(1669,7181140013),(1671,531485236149411907),(1676,864790644122951725),(1678,900805694293991495),(1681,91882088771732427979923472),(1683,3837377668281373466660),(1684,4353900032388126613551),(1688,35737685041193),(1691,57181383073837),(1692,7181475900),(1693,59379802636373),(1695,8560320675683184746629),(1698,9224362949179656364115),(1699,486444290798067748),(1700,59380406329385),(1704,125358017388681),(1708,963835197349601287),(1709,7896071203610115440665),(1711,100617462030500),(1712,572024230804987935),(1717,4685909892270431838278),(1718,130307430326404),(1720,69825766891565),(1721,125356473598052),(1723,9445777915215808602288),(1726,69827176489007),(1732,69826908110942),(1735,9076626847213796245663),(1738,463926292795432998),(1739,999917328065290387),(1741,6789226077367088685080),(1742,1143983581094707253),(1745,454911946580967497),(1746,70125113998062017867710609),(1748,1112518865903722660),(1749,14698250387),(1750,75566497671433415650746522),(1753,1144042962843959422),(1760,6510272597),(1762,7895778485578060464195),(1764,788225053888381068),(1766,119988322805682997972582406),(1767,4362510372),(1769,55531847393340),(1770,59377654865956),(1773,14832099436),(1776,3579064689608527888401),(1777,12147392536),(1778,1842007436060688428),(1779,6778429485),(1781,53332018634797),(1784,486445941139349577),(1785,59380406591561),(1787,572024230804987995),(1788,69826908004443),(1789,47832447229977),(1791,1026919682362122292),(1795,6644228134),(1796,35666558697448435058401305),(1797,14462634679850527547410),(1798,130300651151405),(1799,125355600715860),(1801,125356473524324),(1802,121508920295477),(1806,99517346291756),(1807,92919202783284),(1809,1031423832416919705),(1811,125907034874025),(1813,7084364968756828586048),(1814,815240603466145924),(1815,99516675203156),(1819,436899747295928337),(1824,12148088985),(1830,67076987985997),(1832,328789163828871193),(1833,531481937547378695),(1836,12349513765),(1850,99517144965164),(1852,4026966035),(1859,531475337591578646),(1860,33551713352943919494979625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6418d89b30981 0x387444a41c18d7a 0x57c41c81670483 0x6ec1e04167915e) (w 0x2b5c51a83178e6a 0x226441c836b13c6 0xb0c2b585bb0112 0x59c0af803f1136)) (q (w 0x140c11483468647 0x11ec0e088390646 0x16ec04488990ff6 0xfc44d82c30ad6) (w 0x57c08b88970dba 0x12ac0e641c182ce 0x226c3fd853b15de 0x1b7430d8c49007e))) (q (q (w 0x2191c117112e 0x1b7424e850b16c2 0x368c25584268653 0x6ec194889f15ae) (w 0x186c62483230e6a 0x22444c81c110ee 0xfc161856b0b76 0x226c3fd81670df2)) (q (w 0x57c41c8117112e 0x70618d8c6c82cf 0x1c82191c3d50ba5 0x1bec08b88970dba) (w 0x271a194c1670c72 0xc3a19dc6dd0c2a 0x1a8458f82c90eba 0x1cc4027896d0022)))) (q (q (q (w 0xd3c19488ae869f 0xcec32888ab0c9e 0x59c31d863910ee 0x28d2194c117112e) (w 0x10400883290646 0x45c44b88770676 0x22ac31c863b0c9e 0x254191c1670ca2)) (q (w 0x1f5204ac1670ca2 0x18bc27a80ed01ca 0x226420a827e8653 0xca444a83131346) (w 0x1b74191862f012a 0x20e43278117112e 0x22ac31c86fb02be 0x90a04ac1670ca2))) (q (q (w 0x8a444f8b7503be 0x11dc02080a30d2e 0x1c8433786710022 0x22ac3cc80ef0a52) (w 0xcc44538291070a 0xdbc37c8a650282 0x1cd41c687e1115e 0x226c41c80db0036)) (q (w 0x14ec29f8533007e 0x21dc36e8d3b10b2 0x57e04a8117112e 0x2e2a0b3c85901d6) (w 0x16742cb84970ac6 0x22bc0a088a70a0e 0x22542208735071a 0x18dc37d871702ce))))) (q (q (q (q (w 0x21640af81af0a66 0x45c44b8d3b0a76 0x2d8c1224141812a 0x11ec3fd831315ca) (w 0x14fc44d803f0282 0x225c43b86f91a76 0x22520a0c095022e 0x21640af814101d6)) (q (w 0x261c1c684408283 0x57c0a088af0482 0x21620a0c117112e 0x34ec2998597035e) (w 0x15a41c680db0a0e 0x9020afc731012a 0x1ec456b8051130e 0x34ec29989ed10b2))) (q (q (w 0x45c44b889901b6 0x1cc40a0825b012a 0x25e20b3c15f114e 0x5040b383090e62) (w 0x14cc0a384b68483 0x225c12088391402 0x57c4538731022e 0x57c1ca81a882bf)) (q (w 0x6d442c415f82ce 0x153c21d859882cf 0xb2c29982419622 0x1cd408b88970dba) (w 0x57c457809502ce 0x2fc0288088822f 0x45c44c80db0036 0x50412d815f115e)))) (q (q (q (w 0x109a028c09506f2 0x171c59a870d0382 0x109a04ac53f0b42 0xb6c30240db9966) (w 0x1ae425580da822f 0x1bec37e847a8283 0x229427b805082bf 0x91639a889882cf)) (q (w 0x12d213fc1870ae1 0xa463c487150cae 0x1d0c3018049082d 0x2e6c1a383ff0632) (w 0x11ec16286750f56 0xc5cf85530e42 0x12627e86190dba 0x169a191c1610f61))) (q (q (w 0x20e2194c485015a 0x229402884fb01d6 0x6c044434f912a 0x5c42ab817686a7) (w 0x13bc3be41718206 0x21640be88a482ef 0x1420bec3a919b6 0x1cc4450435589e6)) (q (w 0x1cc42b4817687e3 0x105602888a4880b 0x165222dc3551149 0x229a261c59d0e56) (w 0x22945c584e307e2 0x127c26185430a8a 0x21643be845b0366 0x10540b3889f09ba)))))) (q (q (q (q (q (w 0x5f405f88a487e3 0x1a820bec3f1115e 0x1ea21f8c9e30c66 0x1b745d183fb039e) (w 0x5c60c68170839f 0x63622d817d0489 0x13ec41c8323069d 0x21640be835500a2)) (q (w 0x227a028c18d114a 0x81a028c05102ce 0xc46041678dea 0x153c2cc417d9162) (w 0x250c00188d6831b 0x916001884c840f 0xcca141c1a30505 0x1c5c0f386b703f2))) (q (q (w 0x44c51a41f98b1a 0x14ec15281df1a76 0x9fc631411389e6 0x12ac254876c84ff) (w 0xbbc43d4323897a 0xd3e29a84bc85df 0x168430c86590b8d 0x12b4162874c86ab)) (q (w 0x394c1fc8d950bd2 0x168430c86d909fa 0xb161aa83d9078a 0xe0416982ad027d) (w 0xa542dd86591ae2 0x63c0cb847e827f 0x105628b8584855b 0xd541e283d9027d)))) (q (q (q (w 0x147c28d8580827f 0x72c654823a88b7 0x147428c85808397 0x116c37d84ce8477) (w 0x29ac14b8d0a88b7 0x133c23fc6530c7e 0xf7c0e586bf0476 0x116c20689f70bd6)) (q (w 0xf6409f85e90816 0x16847298355078a 0x72e27e86d90c32 0x161a11dc5a108fd) (w 0x65c23c440d882a 0x8ec25a840d031e 0x116c0e587810f0a 0x102c1ec83c51ca6))) (q (q (w 0xd542d0813f0bd2 0x63e36c861909fa 0x63c156840d0e99 0x394c09f85e90816) (w 0x168430c86d909fa 0x4fe1aa83d9078a 0x20f417783691161 0x3546548e0a831f)) (q (w 0x63c11c8345068e 0xeb41be884b013a 0xf7c1e28e531112 0x16841d881950122) (w 0xf6c162813f05be 0x63e36c861906aa 0x63c0f8823104d5 0x4fe30c813f05be))))) (q (q (q (q (w 0xf540c7c2550a99 0x65e24e85cf14d6 0xa320c7c49d031d 0x72e29d8b9505a6) (w 0x20ea11cc30300a1 0xa3645f823b8036 0xf6c62481410979 0x2e4a0a0c61d09f2)) (q (w 0x9241de42c58a8a 0x2d3402842df87de 0xd56521805085df 0x1b5c29d8df70521) (w 0x1d3429e815686fb 0xe04676812702af 0x19546768756877b 0xf661c0834d0cb6))) (q (q (w 0xb9a1efc1a70001 0xd1c0b6831b0eca 0x16a42298229068a 0x1e8466983af10f2) (w 0x16ec1c086dd0ffe 0xe0432688c90082 0xb9e09288b51166 0x1acc2e383db117d)) (q (w 0xe0432c86190e2e 0x1e8443c43ef9166 0x2324173883b00b6 0xe0414a88b50c9a) (w 0x22e41f788c51166 0x196c28b869c85cf 0xeb459483af17a2 0x1b7437c8a651216)))) (q (q (q (w 0x14cc74343ef8702 0x1cc426980cd01f6 0x22fc00d883b0a0e 0x230401986dd0ad2) (w 0x22d417383ef1192 0x3363ff88b30702 0x1ffc0668ced02ad 0x22cc0938381116a)) (q (w 0x406586a8819b 0x1cc424e85050ad2 0x196c37e89d50e9a 0x1c64464864f0cb2) (w 0x22d43ff8b290e36 0x164a0abc1270702 0x16cc2b482e78e62 0x102e2828381093a))) (q (q (w 0xb9e2b4849d05cd 0x19b40ab85330815 0x230409380cd02ae 0x33645988b50ffe) (w 0xeba0abc50b0519 0x29742a0428d8702 0xeb2205c16f02da 0x1f24146840b0d3a)) (q (w 0x22d406683bd0a52 0x22cc1c08d0b0ffe 0xe0464988be8817 0x102c29f88be881b) (w 0x21e2205c8b3081a 0x20ec01e87a100c6 0xa3439887670c6a 0x196c37e88c5099e))))))) (q (q (q (q (q (q (w 0x1c64464864f0cb2 0x49c2058b290e36 0x22d406683bd098a 0x22cc1c08d0b0ffe) (w 0x2e605c84188817 0x2592206c3810e91 0x23220b7c16f02da 0x5bc206805b12be)) (q (w 0x13ac3d083af10f2 0x3341de840b1172 0x22d43ff88b30702 0x11342a340cd852a) (w 0x289407b440b8886 0x105610b8050881b 0x1066426801b1285 0x254c4ae85f51251))) (q (q (w 0x100402780a68887 0x182c4b68925129e 0x266c028445b8c3e 0x1be4263872088ff) (w 0x130e00d8850895b 0x5c0068015079d 0x83e1078050898f 0x1aa42cc856705f1)) (q (w 0x1cda26fc7350ef2 0x139409544ef893a 0x17c44a1412b820e 0x8a4305891f0082) (w 0x233a272c2330c3e 0x1cd424e886d18ea 0x193c32f8a311416 0xc3435145038df2)))) (q (q (q (w 0x29c242841d0a1b 0x24ec6d58a0b0b5a 0x140c6d484f50d0e 0x1b7423b89211596) (w 0x266c30d845b0886 0x187c11484e50082 0x110a20ec60b0466 0x186c28cc45b09d2)) (q (w 0x1074051866f0c3e 0x182c11980410452 0x146e337848c883b 0x187c28c451d8146) (w 0x253c20080a70cde 0x8cc20e89fb0c36 0x253a20ec2290c16 0x146630d89fb0802))) (q (q (w 0x186c13089ff1189 0x14d659e80a28a3f 0x182c37c851f0082 0x186c22d84430dba) (w 0x107411482330c3e 0x11dc4ff88c08a3f 0x8cc130841d0a3e 0x147e59e80a6883b)) (q (w 0x110c37c860b0a32 0x150630f861b08b6 0x12b43d08c5f1929 0x116c2a084430c16) (w 0x187c11486dd0c36 0x17d447744438466 0x10742a0844311ce 0x8a4119861f0dba))))) (q (q (q (q (w 0x17c67380aa883b 0x157c2da87e30232 0x17c405381150bf6 0x253c28c850908ee) (w 0x186c30589fb10a2 0x13bc290800080bf 0x45624e850b0ef2 0x29c494866f09d1)) (q (w 0x1074262861f0806 0x104114860b08a6 0xd5c23144438466 0x245c4a588c90a76) (w 0x1aa424e84e70006 0xc0e37983030cce 0x2ba44648c8b0bbd 0x116e02884e70006))) (q (q (w 0xd444a5812b10a9 0x8a4229841d04ca 0x8cc30584430082 0x19e43af87dc84cb) (w 0xd0c39086bf0992 0x28021a1c6f90dba 0xd0c52e854f071e 0x8cc115822f094e)) (q (w 0x22fa1a8c41d0c36 0x9941a885df15d2 0x14422d849d0ef2 0x107413080390606) (w 0x104114860b08a6 0x9861d484430466 0x139c0018c8b1295 0x114c20e82610e6a)))) (q (q (q (w 0x8cc02082290c16 0x266c3d0805084c3 0x98447b84d51192 0x104114860b08a6) (w 0x99620e84e30466 0xd0c59783f70a3d 0x8bc11482650df2 0x186c36e860b0456)) (q (w 0x107427184a70466 0x8cc114826108b2 0x1e9457787308457 0x129c27182af0a9e) (w 0xfdc22986c9083a 0x182c119804f014e 0x8ac12d8e0f0452 0x99639986aa84c3))) (q (q (w 0x2ef2157c3531c1d 0x96c15743038626 0x186c115826112ba 0x21440a38e0e855f) (w 0x1cd424e84ef0b32 0x280470743438006 0x23cc3bc83430a66 0x2574001849d055e)) (q (w 0x107411589fb04c2 0x8cc12d860b0c36 0x13f457e848e8457 0x126406042618aae) (w 0x85c49342af89b2 0x12741ef42178c62 0xd4636c8ad08687 0x1421c7c9c500a1)))))) (q (q (q (q (q (w 0x35f432643df8cce 0x2cc4726441d8df2 0x95c54d43e187c2 0x13dc4254443844a) (w 0x116612a869688a7 0x116e39885690f49 0x5e224ccb5300a1 0xfe41a841798cca)) (q (w 0x10cc282803c86a3 0x127412a8778895b 0x1356323883e8993 0x1a5c114866f190d) (w 0x136620084770142 0x9aa229c4531089 0x2a4a273c29f053a 0x14219dc33b0d76))) (q (q (w 0xb6c3ca42af855e 0x25e04b8c4489d3 0x22fa27ec5b70b09 0x1ec4473451f81ae) (w 0x1aa22a0c16110be 0x1422a6c49d0c5a 0x3ac2a545558d9a 0x13bc00084290a42)) (q (w 0x6ec39a849d0c5a 0xf1c1e585ec8a97 0x2c405b82708aaf 0xd5c58140b18e72) (w 0xad615a805086af 0x142144c28900a1 0x7402c409f813e 0x76152853b162e)))) (q (q (q (w 0x121202cc3830ab5 0x288c0284237846e 0x196c0f3815e854b 0x23341fb88528acf) (w 0x4ac023873e8ae3 0xc6418d83fd0f52 0x4ae0838ad9165e 0x9c40ac829b0e2d)) (q (w 0x1d4a0acc0530486 0x41c1fd41ad835a 0x1ea470383450bda 0x2e6c0f781e10e7e) (w 0xbc43a941e18466 0x9bc0598c6b008e 0x185419d81ad03c2 0x2520d6c6dd0466))) (q (q (w 0xbb20f0c14107b6 0x17ac059826b18d6 0x133c3b6878b045a 0xb020f7c6d90c2a) (w 0x2e341d342438702 0xa6e549875301f6 0x142109c21300a1 0x88c02842c185fe)) (q (w 0x87e10f80508447 0x142106c20d00a1 0x19a40284215842a 0xe9e330805085ff) (w 0x14215ec2bd00a1 0x1dc02842b7856e 0x1f603e805080ef 0xc3a15dc2bb00a1))))) (q (q (q (q (w 0xa54040430f852a 0xbee17d80508103 0x142145c28b00a1 0xc1402842f385e6) (w 0xac61588050860b 0x142039c07300a1 0xa5432543fb8d32 0x163658e80508b0b)) (q (w 0x142060c0c100a1 0xc0402843bb8776 0x166e65c80508603 0x36aa2d3c2951975) (w 0xa546d645a9852a 0x16ce3ad80508b57 0x142113c22700a1 0xa5422045b78de2))) (q (q (w 0x177e14a8cda8883 0x1422f4cc4b00a1 0xa5417445ed9b92 0x113e14a844e85d3) (w 0x1422f8cc9f00a1 0x1c02845f78de6 0xc7618e8050800f 0x1422fdc7ad00a1)) (q (w 0x3f402845d78bae 0x4e009805081fb 0x16a079c0f300a1 0x2064028405b852a) (w 0x180e4988050852b 0x1422f3c5e700a1 0x22ec0284605925e 0x187647e80508c1f)))) (q (q (q (w 0x14203cc07900a1 0x85c02846358e4a 0x85e14c885e80a3 0x210a14cc4c311e5) (w 0x5400684c3915a 0x18ee1f18ab48c6f 0x20f214cc299128d 0x232c325c8d70036)) (q (w 0x198656a85da8c9b 0x186c1ed84f7084d 0x19a630686028ccf 0x1df2336c02f19a1) (w 0xe9c35286798946 0x1a261bf867f12fe 0x348a31bc0170c6d 0xeb41d78d29016e))) (q (q (w 0x1ac472989110f1a 0x2de0ff85a10c1a 0x25c43f5819f1ad9 0x114413f409b8136) (w 0x9fe2508a4a833f 0x247a140c40d0501 0x74a206c8450036 0x374c0af41d38702)) (q (w 0x4044be415f8c4e 0xea418988c68203 0x7b418084848c4f 0xc060f683df03be) (w 0x57e73c841102bd 0x2382208c4fb1295 0x23dc1afc98706be 0x1aae03c88748d33)))))))) (q (q (q (q (q (q (q (w 0x1a62082c4970209 0x1e234cc94b0036 0xce443a86af83da 0x23dc34c88930d8f) (w 0xce234cc94b0036 0x159c2f746af8d5e 0x79e0fc8d0b03ce 0x265c34c41f980f2)) (q (w 0x245c41881f88acf 0x159c47b866319da 0x104434c88751cf2 0x6b403c41f986ae) (w 0x6c47b89171062 0x150c3408db28823 0x4ac64089530a8a 0x13ec48b88311252))) (q (q (w 0x23dc39a81b50822 0x238455581b58036 0x1cd443a87bf1582 0x252c00d84fb11ee) (w 0x7e4464852d1126 0x17be1c08ace8acf 0x20c40e5c1cb1295 0x224c30d8501122e)) (q (w 0x7e446485670a5a 0x119c1a546638cb2 0x30f402382631736 0x245c4188c410206) (w 0x33b414e82d28207 0x1bec518894a88cf 0x12f44a546998caa 0x161c38a84570d6a)))) (q (q (q (w 0x40a22bc53d0cb6 0x140417282dd08ce 0x20c462a848e8207 0x245c25a88e10a02) (w 0x41c18c834a891f 0x1e8c02384fd0eda 0x2e6c0988e5104d2 0x20c42478091045e)) (q (w 0x2b04280852d1126 0x245c29487cf11c2 0x33fc27282688123 0x3fc2b08131183a) (w 0x21c0268de1020e 0x11ec29487cf0122 0x40c28089171062 0xd6456088e10d32))) (q (q (w 0x224c2f788f70556 0x273434140878a5a 0x1544316895309ea 0x160c327829f1252) (w 0x33b429b82d30442 0x1a6422b8103010e 0xaac1ac8ac111c2 0x25742f788f710ea)) (q (w 0x232429688930cc6 0x21e2b3850103f2 0x186c0e782331009 0x6c35588f68123) (w 0x2382043c0871296 0x1cd43df8ac1036a 0x103a081c52d1126 0x224c15588e10822))))) (q (q (q (q (w 0x23dc39a852d0f7e 0x158c28841078036 0x2382098c59d0b32 0x23241ab8987070e) (w 0x6c47b8409020e 0x1c43e9410790ea 0x1abc44940718612 0xd5c4c388e100e2)) (q (w 0x40c24e862d1192 0x1cd443a81071252 0x1c64a5801b11ee 0x14b4464835706bd) (w 0x41e00d894a8207 0x109a081c10311ee 0x14fc5408c491612 0x10241ed814100a6))) (q (q (w 0x2b04470894b036a 0x186c48b88310f7e 0x41c47b873512ba 0x21d403881031126) (w 0x337c32c86aa836b 0x6d4464835703ea 0x224c30d810711ee 0x1c6038895d0206)) (q (w 0x23da081c3570d8d 0x19640e5410780f2 0x140448b8831020e 0x21c0ca88750c36) (w 0x379c03c410780e2 0x41c449852d1192 0x1c443a819511ee 0xd5c6ce4107810e)))) (q (q (q (w 0x6d6038852d1192 0x24a4095868312a5 0x2b04327822109ea 0x245c44988e1035a) (w 0x443da8d3b1062 0x20c44a5853b035a 0xd644708501122e 0x21d4083895d0556)) (q (w 0x6d444981031192 0x21c038819511ee 0x65447b887500f2 0x188a038c08700e2) (w 0x33cc3c540798022 0xd402382ed05e2 0x31ac13780b304d6 0x185411986dd0aae))) (q (q (w 0x3400a8912810f 0x1c14608841f0842 0x17fc3e58375033e 0x1ccc12a880f04ca) (w 0x692059c483009e 0x1c43541038712 0x2432083c3830206 0x1ac4391807b148e)) (q (w 0x1ac46fc847b1222 0x12c41c5857280f7 0x21720cfc4d709a6 0x69642b838716c6) (w 0x21d20dac10718b1 0x6ec1b581b5036e 0x740d441b5834a 0x6240da88350712)))))) (q (q (q (q (q (w 0x1640d2825b013e 0x1da204fc8610fe6 0xa943f441a593e2 0x1964076823901ca) (w 0x27c42d81a510e2 0xc9419f41a58c9e 0x216c15e802901e2 0x34c0f741b58472)) (q (w 0x87c31d885701e2 0xfc0da81df0426 0x216c1d488610fe6 0x13ec30685a1013e) (w 0x19643288657106a 0x1fa20dac1a50c9e 0x30cc19282bd0052 0xa64f88239186a))) (q (q (w 0xbc19f86cf0bb5 0xe1c42e402d805a 0x2b2442b81ad005f 0x1fcc01680f1064a) (w 0x27c42d883510c2 0x6940da88710052 0xa6327809f10b6 0xe2c0ef893910c9)) (q (w 0x21c45358abd0712 0x6b442b83211592 0x27c42d88610fe6 0xa441a838710ba) (w 0x1418c86be805b 0x70409a80910972 0x16845358abd0b8e 0x21c2002c6d90c1a)))) (q (q (q (w 0xb2c01680050bd2 0x20d41c3885d0252 0x27c42d88610fe6 0x160148af90df2) (w 0x28c40dd87350f81 0x140148af90df2 0xa639a84ee800b 0xe14016c79d0969)) (q (w 0xb2c38b853f0a72 0xb0c29440f18df2 0xf6c048413590c2 0x4d421b87730cba) (w 0x4a41c287990f76 0xcec33880f109f6 0xd9442b87f3035a 0xd6442e8367106a))) (q (q (w 0x27c57c800510b6 0x24209ac8610752 0x1c64649846103c2 0x13ec33880f1026a) (w 0x185419d8129035a 0xd9c42b885d106a 0x1be4002836506b2 0xea404f885b15f2)) (q (w 0x1636c88610fe6 0x1f7404a8e890cf5 0x14fc29c8639099e 0x1b6430a833b08c2) (w 0xa92048c539017e 0x3b407287e90582 0x215c4c3885b012b 0x20d443087f30122))))) (q (q (q (q (w 0x193c002885f0036 0x27e2ae885e8123 0x24442e80f1800a 0x84444887e88123) (w 0x4d60768bad0436 0x19ec19d842f10ad 0x216c09a885d024e 0x21c426787dd0ab6)) (q (w 0x14e404886590caa 0x20d443087f30a7e 0x2fc43a864f0036 0x2462c7800510be) (w 0x25209ac97310ad 0xfc0e640958c9e 0x1b642d08b350382 0x69630a87130e1e))) (q (q (w 0x3b407289b71855 0xe7442e41b59866 0x21c41a981a510ea 0x215c43087f3036a) (w 0xe041bf885b012a 0x217c00d88350122 0x101443a4091800a 0x6c41a85bb06a6)) (q (w 0xa943f881dc834b 0x3943f485b10516 0x30cc2f480ed06ba 0xc8404a81a510e2) (w 0x20d41bf838110b6 0x193c002885f0036 0x138c43684f309ba 0x25604884f710ca)))) (q (q (q (w 0x13dc432873102ed 0x21d426e84f30ad2 0x138c4368095017e 0x217c00d88350122) (w 0x6454b4091800a 0x6618f835d0736 0x1c6c43a853305cd 0x6c41a8507017e)) (q (w 0x256002885f0122 0x18540bbc6d90535 0x15a46528874834b 0x69409a41b58a9e) (w 0x217404a8381036a 0x20d4283885b0032 0x66002885f0036 0x141c0da81a51429))) (q (q (w 0x2af4438801b106a 0x1442f809110ca 0x366c05f8874812b 0x25442e835d0402) (w 0x6c41a80190066 0x6642d800510be 0x5d429f86fb00b9 0x2cbc38d87171926)) (q (w 0x21844328d1d09c2 0x2fc27180910db2 0x12ca02ec00510be 0x3c41c080958bce) (w 0x217c00d883506ba 0x66a078c85b000a 0x29aa09ac1dd073e 0x216c2f488711cb2))))))) (q (q (q (q (q (q (w 0x1442f83810122 0x16740a1842a8337 0x1c542998731093a 0x6c41a850b0122) (w 0x2baa0a1c00510be 0x21941ea81430e22 0x2442d08abd0b8e 0xa2c09a41438c2a)) (q (w 0x3b407287e90b62 0x215c0a188711866 0xf41c0819b06d2 0x21d4271885b0642) (w 0x21b4078885d04f2 0x217c00d88350032 0x18c42b40e5800a 0x17438b86b71526))) (q (q (w 0xf4078885d01ca 0x6c41a801910da 0x66048800510be 0x17642d835d0129) (w 0x12bc04882050031 0x16002885f0122 0x660f183150665 0x43a048c2c110dd)) (q (w 0x297c0b680570526 0xc6c3a9801b0762 0x2a4c65487630ea2 0x8cc30a8bf904e2) (w 0x21d4094886c80af 0x2b8a04ac48308ee 0x13ec19c8c030e26 0x3b608383be81cb)))) (q (q (q (w 0x241407288350672 0x27a078c25b10e2 0xc4c42e80ed070e 0xf541ef8686813f) (w 0x13ec19c84c10706 0x4435e809f106a 0x43e19b809f800a 0x21d462c81bb0181)) (q (w 0x141d4823900f2 0x252203cc0ed07be 0x2fc2ac88750e62 0x1fcc076807910be) (w 0xf7c002801110c2 0x7b41ef85d480f3 0x104008810f03be 0xba078c00501e2))) (q (q (w 0x1674282886d0256 0x44c39a84c9093a 0x6c27d885f02c2 0x1ac400288610fe6) (w 0x27c544410f90ca 0x43c41a807903da 0x182c30d861f10e2 0x1e842fb407981e2)) (q (w 0x1264434409f800a 0x1cc43d2877d0aca 0x3c6383831d009e 0xb1c13581c70509) (w 0x2e3a087c2e1045e 0x31cc3d1834504c6 0xab459083b10b0e 0x19dc50083ff021e))))) (q (q (q (q (w 0x1eac3c387e51c6e 0x145423d843f099e 0x17442e88610fe6 0x13cc1f0801b106a) (w 0xafc078853b0f12 0x141a988750c36 0x216c42f809f10e2 0xc41f9405d80f2)) (q (w 0x1a8c23a82bd04aa 0xbfc182849b00ee 0x152402e88690efa 0x13c15f831d01e2) (w 0x21c41a9861b10ea 0x216c002885f013e 0x504432403180f2 0x1fcc0c080b3106a))) (q (q (w 0x14ec12d800510c2 0x37941be405d8472 0x17443a86f91652 0xc429d83a910c2) (w 0x14ec136807910b6 0x1d84432405d8c36 0x337437c83db10ea 0x2be203bc0050e2a)) (q (w 0x230c352409f8df2 0x2ce11c8735009e 0x1c84337843b0d49 0x21d436b809f0e6a) (w 0x8e403b864f0166 0xc402e861b04da 0x7c42114077800a 0x2ce0c68b10813f)))) (q (q (q (w 0xe3424288750946 0x1cd41c8885d0dba 0x20d4556886481e3 0x3c40c481bb0992) (w 0x1402e80770a66 0x176018807910b6 0xb5449a84011875 0x4a4051809910da)) (q (w 0x140208341012a 0x1be436b87210cde 0x441c68875005e 0xc402e8871000a) (w 0x10ec353402f84b6 0x1b5c28d40318e6a 0xc2400284070062 0x302018c02f10ae))) (q (q (w 0x4f400ec01d0312 0x21c432c859a80bb 0xbc42b83651c4e 0xc4518805d10b6) (w 0xc241d488610fe6 0xc637c802f10ae 0x215c62c81071c3d 0xc5c0188835005e)) (q (w 0xc24018883506d6 0xc657c802f10ae 0xf6416086351c59 0x101c43087f308e6) (w 0x6c41a8369000a 0xbc42b803110be 0x1de50a835280bb 0x1e943be84a30e59)))))) (q (q (q (q (q (w 0x21d402e87310e0e 0xbc42b840700ee 0x217c00d8835000a 0x19e4353405d8062) (w 0x21d439882c1009e 0x3b405f85590ab6 0x6c41a805d10b6 0x215c203803110be)) (q (w 0x1443087f3005e 0xbe17d8050800b 0x19f2002c00510d5 0x74c23c403187be) (w 0x242c28b846080a3 0x17653286f90e42 0x11741f283811a15 0x39e44ec81e680ef))) (q (q (w 0x25639a844680f3 0x1834251804f0d4d 0x1c442a40ed8c16 0x3c600280eb00e3) (w 0x252a083c059000d 0x232448b883100b2 0x1c603888a301e2 0x1212078c1af0009)) (q (w 0x1940ae410f815a 0x44e001888a80cb 0x4da094c56f00e1 0x35c40384135893a) (w 0x183466982db026a 0x1c209bc6191106 0x3ac002413d873a 0xe4c37a806481d7)))) (q (q (q (w 0x6c4444065863e 0x1f5a0a1c8370283 0xe3443e415d8b62 0x1b8444441438286) (w 0x39c0ae416d867a 0x576002816d01de 0x2224518865916f9 0x1c40ae888f0df2)) (q (w 0xdfc47941438286 0x5b606f887c82bb 0x22c20c0c6b11809 0x240c1de40cd819a) (w 0x85415a418d903a 0x16e4444419b81fa 0x150c16241a591ae 0x6d670a88b2835f))) (q (q (w 0x23b20dbc2390181 0x22cc471880700b2 0x1fbc420855a838f 0x106447741cb8882) (w 0x73e20688e6839b 0x16640e9c2830009 0x2f1c1e7806283c3 0x5c00680150c6e)) (q (w 0x5060a0887c83c7 0x79e2d186530b91 0x7b63068615111d 0x23cc0f7c353128d) (w 0x68e0d1800483f3 0x12100c64f1be5 0x74c25b41b38366 0x8562b18922840b))))) (q (q (q (q (w 0x87e4628df11171 0x98e251830d0d49 0x4e2132c3ed05dd 0x89e0028139844e) (w 0x1f9c05f83810bed 0x3282136c6150752 0xdfc11342718df2 0x6c05f85df0c8e)) (q (w 0x1c41d487e704da 0x89c0f78070844f 0x16415741ef8c36 0x23cc12d80051c1e) (w 0x186c487882903de 0x67c07d8344844f 0x1424032822911ba 0x253c28c805f08ee))) (q (q (w 0x249436b86150cd6 0x37fc42883670c3e 0x186c479825b044e 0x35ca02fc07103de) (w 0xd6409284c51046 0x253c0998d7280cb 0x187c492861500ca 0x19612d8dff0c36)) (q (w 0x13641a28a2d0e45 0xc4a784770df2 0xc28c86d711ba 0x19446e822b033f) (w 0x1854305822700be 0x7bc479861f124a 0x31202fc0710c36 0x19600287bf0256)))) (q (q (q (w 0x1c436b8e1310a2 0x138c39a890f1052 0x1ee40838dff129e 0x17c39a84c91c1e) (w 0x24944798829121e 0x185430f81ef04b6 0x131c2a5405f8c36 0x104565850b022a)) (q (w 0x41e39a849d001e 0x1e7c0958387103d 0x5c00a8b430786 0x4ae27180710dae) (w 0x196271873500c9 0x210c1088a750bb1 0x233406242278b52 0x19400283c70f7e))) (q (q (w 0x110c23f86d7044e 0x1cd406b84e30082 0x41c0958d59020e 0x1c436b84c509c6) (w 0x104565844301ae 0x31639a849d001e 0x1674035892b1379 0x1004282824d0862)) (q (w 0x41e24e84c90e6a 0x137a095c5430009 0x314505812b0a06 0x2b2c06b80710dae) (w 0x41c39a849d001e 0x182c12d80410886 0x31602f86150c3e 0x204c36b80651371))))))))) (q (q (q (q (q (q (q (q (w 0x41e39a80d711f2 0x89e175865f1281 0xbe43bc84690871 0x199408284970d0e) (w 0x4ac2cc426d8e6a 0x158c39a843b04f3 0x24841368227109e 0x187c03880c5020e)) (q (w 0x17c30586150082 0x10456a82ea818b 0x12083c6f9123e 0x89e49d80e781ce) (w 0x199434384f500aa 0x143202ac071020e 0x16b424281078942 0x13d434383cd002a))) (q (q (w 0x9b60208acb0886 0x197c4728a3700e1 0x104565826d0c9e 0x235c0e4800484db) (w 0x1a3c22c89430006 0x1041988a370a3e 0x16a422641c98c9e 0x185402f80410886)) (q (w 0xc3418942850b 0x13d414242938682 0x31402a826d0392 0x187c038860b08fe) (w 0x15630a805f0082 0x1c412d829307cd 0x19bc1388942818b 0x1baa099c6090266)))) (q (q (q (w 0xc4a184770802 0x247c062813311ae 0x3160388041117e 0x1be4518864f0c49) (w 0x22c4001810c8267 0x9b615780048393 0x9c629d81ef1352 0x230423b882b0265)) (q (w 0x96c45881c90006 0x1be406741338082 0x153c6cb82ce819f 0x2304518864f1b12) (w 0x1b5c04c866f019e 0x33e12c86f90082 0x33c1fb8d6b0219 0x9c445c84f30266))) (q (q (w 0x185430f80710c16 0x187c30580c500be 0x31602a805f0c2a 0x96419986bd0c51) (w 0xc04079836f0706 0x14142a789430fc2 0x1674277859909ba 0x1274264804104b6)) (q (w 0x22fc00286f90e6a 0x33c2a1817a819f 0x127439a800f000a 0x5941ef40cf923e) (w 0x141409684df0c9e 0x132424e859d0b32 0x6a2079c73500e2 0xf7c00386a10b6a))))) (q (q (q (q (w 0x204c47c80590472 0x7bc39a816101e6 0x17c02a80c5019e 0x182c038861f0c2a) (w 0x2e4c09580b2800f 0x3c26486d70cca 0x33e0388735093a 0x127426481870b31)) (q (w 0x140d782f90e6a 0x1cd400780cf0a9a 0x31400388b9093a 0x185430f860b00aa) (w 0x96429a400780be 0x5441bd83710b4e 0x1b5c19087910e16 0x1407586f90082))) (q (q (w 0x2e4423f807104b6 0x203202ac0411596 0x197c27a80c581ce 0x156020844300aa) (w 0x302067c1c70639 0xe641cd828307f6 0x232a079c3131196 0x1a8c3458305090e)) (q (w 0x1b5c390866f0c7a 0x3cc35f86f911c6 0x1be424e86d70a7e 0x129c25f800507be) (w 0x23b447781c709c6 0x158c2ca40f39166 0xfa41f680c71722 0x1414126818f0862)))) (q (q (q (w 0x6d406780f30802 0x5b4067c25b093a 0x96c00388e700aa 0x185430f81ef0c16) (w 0xf42003c05f00e2 0x1cd43dc40558e6a 0xed413f872080bf 0xb5405340f3890a)) (q (w 0x30c3be410d8b6a 0x4b614582a50576 0x19bc165864f04c5 0x2d842cc87210a66) (w 0x1b5c39a84a3037a 0x196c38a41338df2 0x4cc24241658a7e 0x5760ae89868267))) (q (q (w 0x1c20bdc3a904d9 0x23fc0bd418f871a 0x1c20aec31302ba 0x22dc29541af8ad2) (w 0x1c6438b86570b7a 0x13340b541bd9a72 0x2340478e5308b6 0x80c01b803b010a)) (q (w 0x7d435886570b82 0x121c468403b83d6 0x1cc409a80ed0692 0x171c30c860d12fe) (w 0xec38d852b08ba 0x1ad437c86fd00e2 0x32f40de86f70d66 0x379c73c801b0666)))))) (q (q (q (q (q (w 0xee1bf86b11a72 0x25fc3528497178d 0x2dc02782950d12 0x7d43278de70e62) (w 0x2361bf86b70e2e 0x145c046890b00e1 0x7fc5dd82030a2a 0x34e46f38e7903ea)) (q (w 0x1adc38b8a4d062a 0xf2401d8dcf06fe 0x19bc24680708077 0x18cc04886a30e62) (w 0x2a0424e81fb0582 0x504358864f0076 0x57a01dc1f50752 0xdfc0ca850117e2))) (q (q (w 0x12bc01d8dce811b 0x320c038403b811a 0x23624e81350d46 0xee00d89030075) (w 0x22fa05bc73100e1 0x3bc00240ed91b6 0x38e071800481df 0x18bc03787550bc1)) (q (w 0xb6c171888906c6 0x1be32383ad1092 0x235c4c383ef01d9 0x1be481881d00de) (w 0x1c5c32784f50e51 0x22fc41286f90c5e 0x22243d080ec826b 0x62c0284135826a)))) (q (q (q (w 0x1bc0c883ae80a3 0x1441d7415f904a 0x240c412806f026a 0x17438c4051903a) (w 0x57c02886f90dae 0x14648188250b76 0x14448188250839 0xec076874500a3)) (q (w 0x14602889470112 0xee4a3803b01d9 0xee01d88491095 0x1c439889950a3d) (w 0x17601d894700a2 0x28ac676802100ed 0xe0432c898b151e 0x240c306805d027e))) (q (q (w 0x212a010c9470076 0x12441b1805d80b6 0x8412480f90806 0xec0288071098a) (w 0x8404e805c8043 0x8601d805100e2 0x235c01d857b128d 0x63439840218042)) (q (w 0x14403880210a3e 0x90c44440218076 0x8601d89470042 0x1c201dc70700e1) (w 0x1cc428f404f809e 0x4f202ec05100e2 0x20944c3406f80a2 0x174037c06f11ae))))) (q (q (q (q (w 0x14402d807080bb 0x1be03788be80b7 0x388c425805b11b5 0x16e03783210042) (w 0x30cc0968e2f1095 0x22243d0899707be 0x2094028807100b6 0x8602e806f0042)) (q (w 0x4e441d40518126 0x1441c0837f000a 0x200a028c0210036 0xde01b803915fe) (w 0x8202dc4971aed 0x1594038405d8036 0x20cc262840280df 0x844764077813a))) (q (q (w 0x27605f80208113 0x11b205fc3530041 0x18b43e340f9843a 0x4d627c8b80825b) (w 0x3a09cc62f0dcd 0x7c003400f8022 0x7e317869a800f 0x4a09fc0410885)) (q (w 0x1c2c6654013865a 0x5ae0ed844e82bf 0xd3a0c5c2570da9 0x142c1a1418d8952) (w 0x4de30d81368323 0xf820cac07705bd 0x1cd408a41bd8a7e 0x72639a8272822b)))) (q (q (q (w 0x75a0edc3cb08e1 0xc2c04d41d78dca 0x7be61683228137 0x1c2046c2550119) (w 0x1bb403841ff8dde 0x93638180708407 0x1c212bc70500e1 0x1ccc03842638906)) (q (w 0x9c633f807084db 0x1c2139c68500e1 0xe94038427f8726 0xa161d180708507) (w 0x1c2149c39500e1 0xe840384295872e 0xaae1cf80708537 0x1c2156c56d00e1))) (q (q (w 0x1c742ba40718e5e 0xad638e8578855f 0x120a7c14f0009 0x534002414b8296) (w 0x5460a88004829b 0x1203ec07d0009 0x6c400241ab8356 0x3a607480048363)) (q (w 0x12039c0730009 0x5a400242bf8a8a 0x8e57b8022800b 0x127405b804f0d3d) (w 0x187c4738615019e 0xb1613980aa82d3 0xb1e3378351009d 0x1e3a167c3a70c39))))))) (q (q (q (q (q (q (w 0x124c47742d39102 0x16c3f542d5835e 0x12b216fc8810c66 0x220416f806700b6) (w 0x16e319849d0156 0x2e42033c1b304f1 0x68c0554279857e 0x3a4071880c85bf)) (q (w 0x100470488ee85c3 0xb8e2008d5b07ee 0x22a2173c0ef0189 0x71414d80ab01fa) (w 0xb4601d837b05a2 0x3420eec6c903b9 0xeac19c42ed80e6 0x1b60368ae285df))) (q (q (w 0xa2c009815106f5 0xaac09e82528027 0x165c0d788ee85e3 0x337a17cc4dd09c6) (w 0x4a2180c61b03ea 0x197c5c880df14ca 0x193c18088f30cca 0xc5653282568617)) (q (w 0x19945a580e111e5 0x96c18a8b9105fe 0x38618586450c9e 0x38607088470671) (w 0x195c6298c490ccd 0x150418084f707b6 0x384479861b0112 0x386471880701be)))) (q (q (q (w 0x118c64984610919 0x16453288e709ee 0x16ec0088089019e 0x1ac419888e3100e) (w 0x23ca070c0e1016e 0x37c07080a98152 0x20fc27d808881c3 0x13045f28c6e8617)) (q (w 0xcd40f986bd12f6 0xf7a0f9ce790672 0x193c18088f30b22 0x5a630581688603) (w 0x319412c812f0339 0xc444658771155a 0xcd44c38aa703e6 0x201c04481690032))) (q (q (w 0xcc41b9883f11c6 0xc2c2dd830101be 0x2a6054825b01c2 0xfea070c2550895) (w 0x5a635485990346 0x65c3d4810111dd 0x14e447384cf0e7a 0xb2c12581bd1a8e)) (q (w 0x31240f38c9d0cb2 0x238c403861b03e2 0x12080c4fb0dae 0x13c4ad419780e6) (w 0xa2c0ee8012833b 0x79e12a869483bb 0x10c20ecc55f03b1 0x2620f9c4291aa2))))) (q (q (q (q (w 0x95c1268301898e 0x18aa185c2630d92 0x143c0218485061a 0x95421940438e6a) (w 0x26044774311893a 0x1c218ac4dd09c6 0x934596431783fe 0x18dc5c8432384ae)) (q (w 0xc5e05b83168667 0xc2c09482630601 0x61c4464301816e 0x101c13180710b16) (w 0x1a433684ec830f 0xa4c05543438a16 0x213c1e04293852a 0x86c1338212852b))) (q (q (w 0x6a60d485548693 0x9ca1a4c34904f5 0x1844027434b8596 0x19bc00d80bf106e) (w 0xd46165804e869f 0xa641a7887d0676 0xd2c0d480d70c9a 0x1a3c337864f0a66)) (q (w 0xcca1a5c0eb07be 0xb5c0d4834f8256 0x11bc075834b0692 0x6a634986410d1a) (w 0xd26320846f069d 0x148c06b83151a75 0x193c2998b910a42 0xd24320868f08de)))) (q (q (q (w 0x17e44a043158352 0x137427b80010a42 0xd2c2998d3a8697 0x35c05f8273034e) (w 0x1a3c346846f0c9e 0xd2434886930c82 0x6a402a831507be 0x4ac0df8b908353)) (q (w 0x19040d4864f0a66 0x1a4c347829508de 0xc5627d8d3a8353 0xd2e327853306a1) (w 0x4ac5d8833b178d 0x1904337846f0696 0xd241b4835d0697 0xd641a543498352))) (q (q (w 0x6a60d4834906ca 0x1cd41b283090529 0x2a0427b8844852b 0x541e980f48693) (w 0x3d600684c7002e 0xc421a5c5bf031d 0xc3c00580c907ea 0x28c164858905e2)) (q (w 0x95413186a700e2 0x80c038400b893a 0x4ac3074071835e 0x147c178c1fb0593) (w 0x193c2998c970b9e 0x1aec4d282c88623 0xb2417885c88593 0x193c18883db0a3e)))))) (q (q (q (q (q (w 0x128c14942c9816e 0x2240dd81af0002 0x13ac27b884b1286 0x2dc16484dd1502) (w 0x95c12689408377 0x190409589408593 0x247a178c1bb08de 0x1c449085331402)) (q (w 0x6ec05b82c905e2 0x61c44141bb88de 0x18644fd804f0616 0x11bc0dd860b0a5e) (w 0x28044a74187816e 0x251c05b853300e2 0x6ee23781870646 0x6ec320812b1659))) (q (q (w 0x2e420c3c46f030e 0xf7c4d68381031e 0x61c32f846f0256 0xccc13f8120830f) (w 0x134426d85070306 0x5426381af0406 0x32414983328243 0xf34214842d0a16)) (q (w 0x131c00b80150d4e 0x11bc32f862d0902 0x3260c3849d016e 0x10a411c850b0665) (w 0xf34263849d0d4e 0x3600b8015001a 0x7d45c98a0111b5 0x11bc327853314d6)))) (q (q (q (w 0x3412a8633178e 0x2dc2378267165a 0x219a006c0c9030e 0x18cc1a58015837e) (w 0x61c327853304aa 0x60e00683a70192 0xb4a0ddc1bf10f9 0x127405b81bb0536)) (q (w 0x6ee0c3864f0a66 0x61c05b846f0015 0x96c32183a70c8a 0x193c29980148017) (w 0xe9c0dd800b04b6 0x5618682928017 0x340c186a70016 0x3240c3849d016e))) (q (q (w 0xd2c0df88ee8017 0x14cc0058a0b074e 0x2e095846f0c9e 0x1b2c12b824d0241) (w 0x2dc237800b00e2 0x239431b81608017 0x11bc2fc8b930a16 0x1a340c3849d016e)) (q (w 0x2c0d486930c82 0x174323400b8256 0x3262df800a801b 0x2ac2090c0a910f9) (w 0x1c4201418389ee 0xcb43fe41a98132 0x15fc05a41bb865e 0x154c11e40b58912))))) (q (q (q (q (w 0x6fe245858107fe 0x2e4a101c6d70481 0xa6211ec3a705fe 0x23ca120c3a901d6) (w 0x1f0214cc241031e 0x90447984850362 0xbc639a88f28593 0x1db2164c2c90482)) (q (w 0x117c14e86551542 0xfc5ca8d3b0b1e 0x251c01fc53b146a 0x8240e8888f000e) (w 0x70c4df81d5041a 0x20a416485011ae6 0xcec0274007921e 0x119c2be41c38cde))) (q (q (w 0x3fc6f041d185ca 0x2a8460d857d0eda 0x30720e8c50103a2 0x74416e822f1736) (w 0x6fa0e8c6dd08f6 0x24941eb8053047e 0x6fe280888f121e 0x6fc212817704a9)) (q (w 0x18e435286a10912 0x251c29d8a310c9e 0xed41dc8365111e 0x12343378003129e) (w 0x1b7437c87230a9e 0x23cc003835911ba 0x1a920bbc2990482 0x6fe21d85990192)))) (q (q (q (w 0x5dc1db83b50772 0x1c8c2a7848d0cde 0x237436e82990df2 0x904479800706b2) (w 0x253c032894682ef 0x1b74487882900be 0x2374447861f13f6 0xd940bb81ed06b2)) (q (w 0x17e12088f3000e 0x8ac4fd860b033d 0xd940bb81ed111e 0x1c1ac88dd00be) (w 0x1e14c824111e6 0x1e00380eb10a1 0x302009c32d0025 0x17c400388c5076a))) (q (q (w 0x23cc427894711e6 0x1962518b3a80bf 0x231409e815d11b9 0xea40fc8021000e) (w 0x84178805f0043 0x1c0bd88c48043 0x8202fc8f3128e 0x86003805f00a2)) (q (w 0x84487882900b1 0x1e4a38007118a 0x164a010c2ad0321 0xab42cc405f8192) (w 0x9b40f3829282bb 0x64614d80aa82ef 0xeac054419f85b2 0x239c04481f51756)))))))) (q (q (q (q (q (q (w 0x222054c00710fa 0x2dc05484090a82 0x12ac59a80da8153 0x3ac45940db8d72) (w 0x642054c0a903ab 0xec00941918556 0xc0c6a388b883cf 0x7b40fa821e83db)) (q (w 0x23420f6c0070c36 0x22c20fcc13d1be6 0x7b40fc4209827a 0x94c01541ed800e) (w 0x4c155859f00e2 0xa9c2e582630076 0x2dc18188b907b6 0xae30d81c30682))) (q (q (w 0x13dc0e0870d03dd 0x22d43ff88b90cce 0x17142de81f703ca 0x194436e802b03ea) (w 0x373c104402b8cae 0x13dc06d8da28387 0x171445a87ff1172 0x7b401581c303ea)) (q (w 0x3d2015c0070c36 0x64412981290932 0xec009813d063a 0x13c13180b70556) (w 0x128c18286a881eb 0x2dc07a819107ae 0xae075802a81eb 0x9cc54c82ed0155)))) (q (q (q (w 0x32415683fb0c3a 0x142c24e859d0002 0x2a407880b70056 0x37cc32780f48057) (w 0x3d601580071106 0x3240f182710c39 0x1674156806f057e 0x4a605b849d0002)) (q (w 0x3c401580f50a16 0x262a015c0890152 0x1e8412e40f587b6 0x2a401581371a6e) (w 0x4c173402b800e 0x22209bc03b0153 0x1c30d81f506c2 0x2aa0e1c02b107e))) (q (q (w 0x78e0d181b30556 0x4de0e181371165 0x19320e1c0ef0985 0xab416d831700ae) (w 0x127407082cf0d4a 0x2d4455f83db081a 0x93413880710832 0x4ac15f80c90c6e)) (q (w 0x2dc3f788410a66 0x9426140578036 0x128c0cb80d101ba 0xa6c0c883fb00e6) (w 0x15c0f1803b0026 0xac00381370112 0x95408b86a6804b 0x13c04f88e7093a))))) (q (q (q (q (w 0x7c4044898f04c6 0x9405b86590c36 0x1c0128243000e 0x15e0a08836804b) (w 0x97a012c02b004a 0x294010402b8a16 0x29617f84748043 0x37ca068c2550145)) (q (w 0x314c3b98d270106 0xeac17c861907b6 0x238c40380f10a82 0x19c16f85988107) (w 0xbfc1398b9100de 0x24435380dd874e 0xaa44738633093a 0x22cc0da8083107e))) (q (q (w 0x642041c9e30112 0x193c08bc2bd00e6 0x4de04482131be6 0x24435380c901b9) (w 0x4dc4738633093a 0x9400389e30106 0x9240ce4083816e 0x351c0fd81d48123)) (q (w 0x22ca06ec0070cb2 0x20c06e80eb0a82 0x9244ad40dd8112 0x100c30c81d7058e) (w 0x1314003880711ce 0x2dc06e413789c6 0xec0cf807081bb 0x78e01082d2833f)))) (q (q (q (w 0x37ca0f2c49d009e 0x22042fc41ed8cb2 0x42c981a30256 0x6bc2828633093a) (w 0x2e44138869e83df 0x7de09582bf0192 0x68c0d982c505a5 0x12740a381f7096e)) (q (w 0x239c0f788ef0c66 0x20fc465808903da 0x1c012808301ba 0x7a437e876c828f) (w 0xecc3c4871507c6 0x6f432c8b95192e 0x2dc0a341ef89f6 0x68c15684b6828f))) (q (q (w 0x13c02d826683f3 0xb4c437827104e6 0x12740fb81f91102 0x9447781370c66) (w 0x2240a380dd0106 0x3760f6808880b7 0x127428281f70b25 0x6bc06e88e70c66)) (q (w 0x20c012800700b6 0x127c59d405b816e 0xaac07e80ab00e6 0x192041c0f10536) (w 0x64416080f100e6 0x34e4649807e80cb 0x1fe1bf83031cf2 0x1d415e82010819)))))) (q (q (q (q (q (w 0xb040c881b300e6 0x6f403f883b0426 0x6c42087ef107a 0x106404484e300eb) (w 0xce40f5876c80ff 0x14fc73c89511a72 0x20ec1bf84630a72 0x37600d87ef1082)) (q (w 0x363c353866f0289 0x10340aa8633093a 0xd6c334860303ae 0xb0406e8213063e) (w 0x1fc0ff86db09c6 0x6c03287ef0832 0x21ba032c0b70112 0x23a202fc49d00be))) (q (q (w 0x6bc283819f0372 0x16c032807f816e 0xd2209bc007004a 0x1d40d984dd0252) (w 0x22405b819f04b6 0x137402f834880eb 0x60c29981e080bf 0x24e4055840d0946)) (q (w 0x84c1ad8283050a 0xb0405b805f01ba 0x1940d7813700ea 0x16c0448025000e) (w 0x204c47c805880bf 0x19424e81e280cb 0x7ec57d8d47009e 0x19605b8659019a)))) (q (q (q (w 0x19203ac61901e9 0xcac048406581d6 0xd0c01540918806 0xa140d380b70122) (w 0x94003806500ea 0x2dc0f2406580b6 0x22403f80648123 0x7a4143406580be)) (q (w 0xff40578a330546 0x1e1c4c9869d02a6 0x10fc3d5875902de 0x58c69c8c93051a) (w 0x210441e81bd024e 0x1d41c086590fde 0x363c169407f8036 0x2be0ff8249009e))) (q (q (w 0x26c29981f90155 0x1274057803d1a76 0xc7c1ad8285016e 0x20ec20c8b5100fe) (w 0x72c03a840d0cb2 0x22402f801b004a 0x9602d8065000e 0x2dc24e89ab0b25)) (q (w 0x6bc28283810cb2 0x19403a840d004a 0x16c044800700be 0x2f140cb4025831e) (w 0x17e028816c80b7 0x3bc0c24065804a 0x1d601d801301ce 0x1fe43f87f707b2))))) (q (q (q (w 0x1d204dc16d0049 0x9403f80070486 0x196032809b0112 0x14203fc0731229) (w 0x6ac0c8407580ea 0x37600d8088815f 0x70a032c0650136 0x2bc060409b81ce)) (q (w 0x239a057c9e31166 0x2bc07ac9730306 0x2be41f80890a76 0x278c00e82171165) (w 0x94032825b0112 0x1940128007015e 0x2245828378815f 0x2bc03a80248253))) (q (w 0x26a03ac0af01ba 0x2406640af83ce 0x238c40385588013 0x110404488b3004a) (w 0x37607580751166 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9445732883617782431840),(1,69825498636343),(2,120957017735308),(3,1867876),(4,58035080930561189852119085),(5,130306959982688),(6,10201587777),(7,1153050712592744550),(8,15638241382),(9,16778551340),(10,12953460862),(11,128657491853475),(12,32988905938979),(13,5704785945),(14,435784213415814263568765091865),(15,1031424931324518553),(16,9445638276685834993760),(17,9076703408957552926886),(18,15301853280),(19,100067035119783),(20,990902431893364832),(21,9445723868168969199712),(22,1427699362033139778),(23,8449514115398290841644),(24,125905088069676),(25,13423403111),(27,12214247431),(29,2056318),(30,14362927207),(31,17281931556838599582847256174390353926),(32,15369789542),(33,1112495222040608864),(36,11602029736067659326807038243826720089420366741510),(39,16040050790),(40,12080390209),(42,106115154485344),(43,105564391800872),(44,382842255767347206),(45,66497561627330653042278444),(46,532505),(47,105565197238369),(49,905332388095271008),(50,125357211844734),(51,9445732885267049750624),(53,756688309946753156),(54,144295842330126387288775567319994015621126),(55,122610244370528),(56,9445858996502446194784),(57,9731940396),(58,125357211500588),(59,8449509606301105332326),(60,29319771836858589518340102),(61,778599035955807758868416209728753886447921250100836352004),(62,13758472236),(63,7416383839136856023084),(64,918813498284212269),(65,7416352310089361391660),(67,2251602503416454389421705592602649),(68,1572948),(69,53332220223548),(70,584368453558938542846748917854),(72,7416352310089361440864),(73,6510256188),(74,12953518176),(75,19344621101943064459608070),(76,9076870068534930620518),(77,99516675194945),(78,8523358268),(79,454910296507916329),(80,9076843043636752203878),(81,9076870068534930358374),(82,8117504253867792105516),(83,1071984267951915110),(84,1126005472106119212),(85,11678236816),(87,815235103894020140),(88,2109529069008961982502910709399558),(89,77379369959565391330984032),(90,4787223123837444722041542645784609),(91,17248010336),(92,3837319124235667644433),(93,1062975417483559014),(94,29319144566479895058849804),(95,15301861441),(96,6493974536619681030188),(98,864790645130166336),(99,756693258285949060),(100,15906611296),(101,1450145),(102,864791196093284397),(103,38552257047271727420201741148158951465),(104,9076870065234717753446),(107,17181352020),(108,130307899932826),(109,2109620689267213722756573120765958),(110,1026926278425428032),(111,105559626350633),(112,9445804952206466400352),(113,1253523),(114,31435797935118356008173593),(115,1482899),(116,1253509),(117,1482905),(118,5637570604),(119,1482885),(120,10805780576),(121,633895425228112763313156210806),(122,3894670829278103066376169088090156),(123,819750800901554279),(124,1062975419631083653),(126,97318121750572),(128,3894537111200018310960391238524953),(129,12953329817),(130,9445777926760680521824),(131,8781713156154645291153),(132,436900847076179985),(133,1031448572972048517),(134,127556637810790),(135,1581073),(136,212945636025510547506212257796),(137,7895963138110584709160),(138,70125778116882415158607968),(139,1062946280089567276),(141,968384432145981542),(143,968374536876777616),(144,7084306385121254539317),(145,74356833941526190629372056),(147,4362461229),(148,105563317698657),(149,14832853088),(150,125907840344228),(151,4989928379747691700914454547079185),(152,633891799114804268322138554464),(153,12953051232),(154,414377899861417989),(156,129207985676457),(157,1107986675685179542),(158,1499262),(159,1031434827734229094),(160,105564390883353),(161,6826110551174266232872),(165,1302683),(166,14698143899),(167,1269907),(168,1794203),(171,8006792250477536354356),(172,36876074749801035976720409),(173,30240126869509),(174,77379369959565393478533216),(175,135255098613907),(176,121501739647029),(178,67075914178605),(179,9224403479381037998243),(180,633896635297761134148405952556),(181,125909316493357),(182,105564391350336),(184,572010482681241625),(187,8781555508725532311654),(188,9445804950009323208909),(189,106108576768044),(190,7896026217644439642164),(192,12215287927),(195,1067474621144481888),(197,69218936178213356043026528),(198,436899197540278340),(199,1581182),(200,1179774),(202,74357387415906546045231206),(203,990879889287684140),(205,6272654180269088088108),(206,891805646093008998),(207,1153039711771541600),(208,549494686386659373),(209,10805829728),(210,819747496795742253),(212,42540367076656659825509152104693678176),(214,31132275073017152178167814),(215,122609975935072),(216,12953329809),(218,121508921245760),(219,7121163835125805785132),(221,98968060067892),(223,77380034105420584888565856),(224,4501537032622934777875),(226,100067035111527),(227,105565196386349),(228,70125888882923499357519968),(229,7084234318180629454872),(230,117660630319190),(231,109964048924744),(232,1182081069105477190845462718329846433241571334),(233,11678261344),(234,105563384447028),(236,9224480037823038382182),(237,463925193149481004),(238,801732004144242732),(243,10939777068),(246,55531042054189),(247,257522056942888118383466979334),(249,70126110225837986101665990),(255,16577388670),(257,9445723863770922475616),(258,77379443800614571665981536),(259,963870384339034196),(262,99516876611628),(263,125905155678252),(266,77379370009135229238321248),(267,864790639962226732),(268,1153052361860161737),(272,4021719004379605180441),(273,125905155432492),(275,108314043392162),(277,57728051781671),(283,58334471122952857179070468),(284,12953460780),(285,810731501515186228),(286,1067472970534256684),(290,7895891080516546781208),(291,96218610196582),(292,100616656707686),(293,56631627194409),(294,16846250110),(295,100616522457190),(296,100617059360870),(298,15638012006),(299,16846119038),(300,16577388646),(304,67959357408044335892045904457857572870),(305,16576921702),(306,8707894651363880116268),(312,16040943742),(313,16040452222),(314,69825766793261),(316,8634071641873372151872),(319,12953510014),(320,574459795531526292528778248295),(322,12282355838),(324,11745452076),(325,11476951084),(327,8449581673792694001800),(328,15053092658833045274690),(330,106115020169312),(338,1062949029674246188),(340,454910296507981849),(342,122606217838688),(343,1004420375252033633),(344,130304007315500),(345,1108009768114151602),(346,141300130111585),(347,1062946280492531756),(348,55531511586857),(349,1062942981554798636),(350,1062946280089681964),(351,14832738400),(352,11879653420),(353,59929289990221),(357,8523710556),(358,8449433037409784758374),(360,38551689092756872034555061130763231276),(362,552179290609664534924084453440),(368,105563989155904),(369,4077257088502414569080298731397145),(371,105565264298048),(372,8412580081103282741285),(373,8707908163813707972808),(375,864775245390061604),(377,11879702572),(378,106114751733918),(381,106114751733804),(382,436897547534540832),(383,15906480172),(384,589330189420595642534363709536),(386,11879456812),(389,9261337509270549151846),(391,7084346957107299483693),(394,59379802611737),(395,9224444015624162623584),(398,15771418668),(404,477880520911053360871424335876),(409,1053962173263904920),(413,60480052191273),(418,3691298838),(422,59380138156092),(423,8634071634176791216224),(426,1044961020786016300),(455,9445777926757928804396),(467,15906725932),(469,864775245390127157),(477,9482689409512044068908),(484,720963),(486,108312768168068),(489,124805442584708),(492,3579051192556225667078),(495,15906676780),(499,12952698934),(501,1071982617677865062),(504,77380034168475377247715372),(509,11879563308),(511,179227241136199),(512,118210990497894),(513,14362935495),(515,15637749862),(517,995384587889705057),(521,4021858630813608386630),(522,125905424130092),(538,8707894651364149108905),(544,105557210341421),(548,6166110030383342991776328167063560),(550,120407396073604),(553,109961364054040),(554,3006729),(560,33551713334925124348428332),(561,27808540860935700136501254),(562,9445732883617581105248),(571,16577650790),(573,1783483732595408962),(574,4827797863493787298636242756108390),(575,1044961022799421484),(578,1581200),(582,8523792494),(587,14027432032),(590,14027399264),(593,14026940512),(602,1837526928123854914),(603,77379443800614570726457440),(605,2150145890765781392725942449782788),(613,1947269793086627482792637315137542),(615,1769972933713297474),(618,105563317854232),(627,4021858615968053665830),(628,6530611312989726621721),(632,454916894383218748),(634,1062977070777671843),(639,436889297707253777),(642,119311441666144),(643,119311441272928),(645,119310501748832),(649,119310434631777),(653,16040058998),(654,74357498213454679251009638),(655,17180557364),(660,1806001730732261442),(675,121510666272865),(678,9445795941158921568352),(693,32947139744651717296799788),(696,70122383470058760701403161),(699,10872889428),(702,262470491963644309505084358662),(706,131403116462125),(710,792726454089646124),(711,50583441154108),(712,32988905971753),(713,9445732885817342951520),(714,8191345279406278180960),(715,9445732885817342558304),(716,9445732885816805687392),(722,15905841244),(723,128654337433645),(724,14698045485),(725,75566497671433415180894253),(729,1062946280425168940),(730,16040452198),(731,125905423613996),(732,30240126902313),(737,9224480051020600803506),(742,125351573872676),(744,29016581061176261829853190),(747,8707894634869057962028),(751,98960409075757),(752,89070710587476),(753,71335183583371458252169318),(758,788222854529384492),(760,1153027619828269100),(761,7969961829224621981798),(762,1031442525658071142),(763,125906228920364),(765,92919672127532),(766,970583378695953333385852747782),(768,109962437927015),(770,9445795929614049419308),(771,8781618563517892575334),(784,1071967224515027046),(786,1062975419631042662),(787,106115086327859),(788,40878466949001495932560044426695204946),(803,83571407069208),(804,98966919389236),(805,100065759207478),(806,105565331324982),(816,69219341984054532075429973),(829,1648386740300103726),(830,129757741351014),(832,129207046316134),(833,69218936178212807294337126),(843,8781695138458540515430),(880,1031448570488430677),(915,574464631271698236443916009613),(916,12148031572),(922,17248559200),(925,207996898847158477818741964804),(926,30529029805961730265759748),(950,262470491963644302907209203716),(951,13423386765),(954,3318049),(955,3350817),(959,1837528577391214637),(964,7181475932),(969,3219773),(970,3800358068347996520473),(974,3350845),(975,89070240825351),(976,4362444841),(981,3252551),(983,864790645600100416),(987,16845996116),(993,574459795051730762488013561893),(1000,900808995714924616),(1004,486445941139071012),(1013,905332389907341457),(1018,89070240825428),(1022,810737003167514676),(1030,864780198695960640),(1035,12953510032),(1039,819744202422255670),(1045,609136625364764877852272533606),(1047,74355727132369921017823335),(1057,729666712316706840),(1063,12953329760),(1065,70125003020314914723389465),(1081,1108014716520284262),(1088,11879653534),(1102,11207630901),(1108,70125113921492577663877265),(1118,38387896309796549945917471),(1123,12214337590),(1130,100066497314860),(1138,128657491853396),(1149,120407396147332),(1151,3557179437),(1152,3691421718),(1156,131403519107230),(1164,14698307716),(1181,108312969625746),(1186,101167217844308),(1192,396363500479750149),(1201,1031423831544315944),(1218,125909316288644),(1219,4026982453),(1220,9076798003793328914582),(1224,3691421741),(1230,108307801612370),(1231,869294245227552870),(1244,109963310071832),(1260,32988905971717),(1263,83567246286872),(1265,97318120980524),(1270,5839167556),(1272,125906430894243),(1273,101167217844387),(1276,3984965149813551734820),(1279,3691421732),(1286,69825766850605),(1290,125906229338152),(1299,12953501750),(1304,67077457846357),(1314,8560118009301436801160),(1330,8523710524),(1332,25692736069540179337207812),(1333,59380540940324),(1344,13422501913),(1352,100063477383175),(1356,905319193217540233),(1358,40134926082070),(1360,3837138964855463813125),(1366,382846103252631577),(1369,454916894853079113),(1378,4685909893919766388768),(1380,1031430429688086697),(1381,125909249663177),(1386,130300315967573),(1391,752158315597078536),(1394,55529028624425),(1406,31435650374687562276347921),(1410,10201342041),(1412,396347005456244744),(1416,8523792478),(1419,46731391868936),(1420,11073413173),(1425,609131789255712062669834346549),(1426,105561572507702),(1428,8523579452),(1432,553993337607725124),(1433,414379549934518332),(1436,129208187396260),(1441,1053962173263577112),(1448,117657945448533),(1456,122604070322294),(1457,56628540252201),(1466,8560320698774136848516),(1476,3837386664484236722211),(1480,1053962173263904832),(1481,1053962173263806516),(1483,382836206641291283),(1505,589330793883280211041428635680),(1518,797228950245154852),(1521,7099157834924654497212896121626654),(1527,12148031555),(1535,106115154485412),(1536,486445941138989091),(1557,69219341839909105148010557),(1558,50583441154115),(1561,125906229436460),(1562,1031425481885761580),(1565,1044961022799577252),(1567,5354813653491273922465216791248900),(1572,3837377679278167367685),(1580,69825498619964),(1586,382846103252623385),(1594,14966317174),(1595,481942341511651369),(1607,900819442149245000),(1613,1076460377775333538),(1617,69827176415287),(1620,14499438109751106387972),(1623,129203757678755),(1630,55528894382085),(1654,6510305340),(1659,3800421139085892444185),(1671,531485236149411907),(1676,864790644122951725),(1688,35737685041193),(1693,59379802636373),(1695,8560320675683184746629),(1698,9224362949179656364115),(1700,59380406329385),(1708,963835197349601287),(1711,100617462030500),(1712,572024230804987935),(1720,69825766891565),(1746,70125113998062017867710609),(1760,6510272597),(1762,7895778485578060464195),(1766,119988322805682997972582406),(1770,59377654865956),(1773,14832099436),(1777,12147392536),(1778,1842007436060688428),(1779,6778429485),(1781,53332018634797),(1788,69826908004443),(1789,47832447229977),(1797,14462634679850527547410),(1798,130300651151405),(1799,125355600715860),(1813,7084364968756828586048),(1824,12148088985),(1850,99517144965164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480437 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x196422081fb1ba9 0x2ac0bf837a826f 0x21cc3f582470b4e 0xf5413182e3033a) (w 0x7bc31984bd0c1a 0x28c40f686b511ce 0x196447188070dba 0xc8401d853b0a02)) (q (w 0x20fc09b88b3164a 0x9400380dd0112 0x2201dc06500ea 0x1d401d8e411bce) (w 0x4a2004c065000e 0x9400380090cb2 0x2914140400980ea 0x260c78008804b))) (q (q (w 0x1cf201dc53d03a1 0x1f642e486ad1522 0x1d608181b680cb 0x1a06ec3650285) (w 0x22fa094c00904ea 0x1c32c81379462 0x50e09480090df2 0x13fa0a2c6710c7d)) (q (w 0x1c8c3b6804901fe 0x12600486d7000e 0x4da05ec1930179 0x14cc10141478df2) (w 0x35c4459884f0e6a 0x1c32c81290596 0x1352094c1430012 0x50e004812901d6)))) (q (q (q (w 0x2e5a0a9c0eb0251 0x14a43b6876b0292 0x77c6af82e88293 0x1be40d0800682ab) (w 0x5be04481638012 0x5fe09481631bc5 0x5bc1b281631289 0xe1c46341838252)) (q (w 0x14f46b08c7703a2 0x207444482cb0a6e 0x196436b8e0f1206 0xea400486f9000e) (w 0x58c0b7817f0306 0x50c14a812882c7 0x92c41b416f82c6 0x5fe003816f02a6))) (q (q (w 0xae42998b610391 0x20dc00486d70df2 0x1274003816f02a6 0x58c0a1817f04aa) (w 0x21144fc8de28287 0x20dc0f8861b0286 0x1c32c816f02a6 0x55446541438252)) (q (w 0x14fc0a2876d0382 0xa5c0f481fd0a72 0x16845068a6b0596 0x1b5c37c86590252) (w 0x1c00d880711c6 0x8a0a2c1430012 0x8e1ad82590492 0x16d42a781d30b29))))) (q (q (q (q (w 0x11ac13b86a3011a 0xb8c0f984290862 0xd6c165864d0a66 0x2424e86d7024a) (w 0x1652046c6330036 0x2424e86d718ea 0x3464506415382c6 0xbdc123827b1c56)) (q (w 0x514046863303a6 0x50c00d81010282 0x1c32c80090df2 0x376c0a9812902c6) (w 0x23600480070cb2 0x49432682e310a5 0x5040a286330dae 0x23bc00480070202))) (q (q (w 0x6c0b1808d0a0a 0x50409480230286 0x1c0b1801b0202 0x2240a281430012) (w 0x6c0f688e68047 0x2240118143000e 0xb2c29980b28047 0x1cd40038659109e)) (q (w 0x1b5c0b1849d0046 0x7b4441408d8012 0x2e5c0b981488167 0x31dc03288130e46) (w 0x27c6008c490b9a 0x14fc05981f10c36 0x231c36b86f90a72 0x196416583a900aa)))) (q (q (q (w 0x4a40118295000e 0x234540800902c6 0x4a4198851f0286 0x8e0b180230e6a) (w 0x196337889d0c0d 0x15da046c4fb0ae1 0x27e24280730b1a 0x161c32784890c09)) (q (w 0x13cc00480230596 0x62400482b50a76 0x2cc55988e68167 0x14ec01180070182) (w 0x2cc07a88b28167 0x2ce29d8023000e 0xb2c327851b07e1 0x14ec00486d70046))) (q (q (w 0x2405f82b511ce 0x4066f2829081eb 0x3d41ed84f1031a 0x278c05984d5003a) (w 0x2fc011887d11c6 0x13cc00486f9000e 0x8c0bd40b38a76 0x4066fc810081eb)) (q (w 0x316437c86d70046 0x1c29d8c2d0012 0x2fc05980f509e6 0x8e404f40b38012) (w 0x2cc44480890046 0x4a646a881e813f 0x2c44337854f037d 0x213c11c8735091a)))))) (q (q (q (q (q (w 0x50e01180090dae 0x2a20a2c2a505cd 0xbfc1d383330e16 0x21f473a89e3028a) (w 0x50c0118009017e 0xdb43e189fe8153 0x1141cc88b30c9a 0xaa44738633162e)) (q (w 0x62407881d309aa 0x8c00389e30182 0x2fc0a188b310fa 0x342022c0090152) (w 0x2a612c82510b6a 0x186c27d80db0981 0xa945ee81dc81a3 0x22cc1738321041a))) (q (q (w 0x8c32785c501ca 0x201c26a861b01a2 0x11405f814311c6 0x29206dc0070012) (w 0x1c2c384833300fa 0x352445982e70026 0x127406d82cb0a66 0x3441ea83db11ce)) (q (w 0x1c022802309aa 0x2fc0a1880711c6 0x2fc0ea40a58012 0x3460a18009014a) (w 0x50c06881f505dd 0x1c02280a5017e 0x50c04440458012 0xddc0cd4045808a)))) (q (q (q (w 0x296039819700b6 0x154c56281090331 0x1e643cd85290eea 0x11429d8009017e) (w 0x194405f8023070a 0x30b438c82cb0cae 0x13cc37c853b117a 0x11400486d7000e)) (q (w 0x2ce059804481a3 0x402068c0f501a1 0x1c6405f802300da 0xb2c32b86510df2) (w 0x13cc00486d7185a 0x2cc022853b000e 0x1e2c0c684ce80db 0x23c13784490b8a))) (q (q (w 0x1b401a8039010a 0x1be438c80bf01a2 0x186c16586570ca2 0x13cc00480b3185a) (w 0x5b4022853b000e 0x96c00480bf008a 0x2b9400340358166 0x1b66f188be8073)) (q (w 0x1b2042c09f0089 0x212c46b808515ca 0x1b61c38035000e 0x3b2042c1b10909) (w 0xe601c80350046 0x1ec2d980d30fe9 0xb2c3c4864f0cae 0x207402280070046))))) (q (q (q (q (w 0x1ee00486f9006a 0x23e242838b0149 0x1c39e873b0b8d 0x3fc480409f806a) (w 0x1294591409f813e 0x12428985a30d7e 0x1c092809f0812 0x250c23b881d0dae)) (q (w 0xc4c00480450006 0x1232024c03511ae 0x247c00486d700ca 0x14f438980490c32) (w 0xcdc0f5807b0a6e 0xc4a186f9066a 0x242fd8313197a 0x2224003804511ae))) (q (q (w 0x222417d8023006a 0x1b446b80390046 0x267c3944003806a 0xe44448003117e) (w 0x8da001c03511ae 0xc0038313197a 0xe01a806d11ae 0xc45f80dd1289)) (q (w 0xd446b80391112 0xe0368045024a 0xa003c6730919 0x22401a8903070e) (w 0x12c20b4003806a 0x8e2dd80028013 0xa01ac5f70005 0x18c400140398b6e)))) (q (q (q (w 0x1261f48002808b 0xa032c21b0005 0x18bc001406d871e 0x27e1ef800280f7) (w 0xa052c47f0005 0x16c400140b38b5e 0x3462ee8002817f 0xa069c5db0005)) (q (w 0x174c00140db8baa 0x3b6332800281cb 0xa07ac3ed0005 0x84400140ff8c5a) (w 0x42611280028203 0xa0a1c21d0005 0x176400141458416 0x55632f800282a7))) (q (q (w 0xa0b1cac90005 0x8c2b5416f86aa 0x5fe565800282e7 0xa0c1cc2b0005) (w 0x27c400141859a7e 0x64e3708002831b 0xa0cdcb750005 0x258c001419d89ea)) (q (w 0x69e61d80028343 0xa0d5cb390005 0xbac00141b1942a 0x6e610c80028367) (w 0xa0b5c16b0005 0xa3c00140f981f2 0x6fe33e8002837b 0xa008c0110005))))))) (q (q (q (q (q (q (w 0x1a0c00141c18bea 0x72631280028387 0xa020c0410005 0x10d400140bb8176) (w 0x42e085800283ab 0xa0ebc2cd0005 0x3c00141398272 0x78623e8002801f)) (q (w 0xa011c02308c1 0xfac001418b8316 0x5e60bc800283c7 0xa00fc01f0005) (w 0x654001413f827e 0x79661a8002832b 0xa0f4c20f0005 0x175c00141eb8a9a))) (q (q (w 0x7be619800283db 0xa017c02f0005 0x88c00141f1882a 0x416082800283e7) (w 0xa0fac6610005 0x1dc00140318062 0x7de132800280ef 0xa0b3c1670005)) (q (w 0x4b400140cf819e 0xe4c28002825b 0x65612c835b0329 0x1e205ac0b50b01) (w 0x20f203cc38319da 0x13c0f141f9848a 0x28464d809883f7 0x44c43d41fd8082)))) (q (q (q (w 0x2840ec81fc8227 0x7c405d40a18082 0x100441581c883b3 0x7f623b804104aa) (w 0x7f4100c0110365 0x76422280410407 0x7a40af893a8413 0x10412a81c901ca)) (q (w 0x82e020820082bf 0x23ec298838b055d 0x7240af81e90d8a 0x104104820b03ee) (w 0xee46d241c9888a 0x1dbc0f8848500da 0x7c417d81ed057a 0x8e415b406d880e))) (q (q (w 0x10040e0882b004e 0xaf2013c04104aa 0x5be0b781f78ede 0x724360815f0415) (w 0x50c48c415f888a 0x10425886d30176 0x1114020820308ee 0xdc03c41c98e16)) (q (w 0x1b5c0be8dc50407 0xdc1e480788413 0x724104420d960a 0x27c0afcb0502be) (w 0x72410681468393 0x8020afc15f0c9e 0x10423b806d004e 0x56c1944027888a))))) (q (q (q (q (w 0x76408988c70c4e 0x9c0fc817d1b8a 0x1b636b8b050752 0x3e607c811b0815) (w 0x2820adc0410365 0x440ad840101f2 0x16a4582820908ee 0x57c2928523088a)) (q (w 0x57c29985a500da 0x286222820a80db 0x46454c81bd0155 0x10040e085f305ae) (w 0x10428482550d2e 0x17f400384b481f3 0x1eac1ff8afd0826 0xe143cb87930f3a))) (q (q (w 0x316437c861f028e 0x1ffc45c887909e6 0x1b5c45f88b1116a 0x5f40bd8206800f) (w 0x235a013c0270233 0x56e1c18c59130e 0x28625880f90141 0x81c07cc38318b1)) (q (w 0x9c050815f82fa 0x1b604f802780da 0x1b437c815b026d 0x7f2013c0270c9e) (w 0x7dc0f6406d83b2 0x2392050c1f105f6 0xbfc1d382cb0a76 0x37e400341378c9e)))) (q (q (q (w 0x1e05083a90dae 0x4411c8b1902dd 0x1b4003817b11ae 0x9c09b8119098a) (w 0x207403c88be800f 0x5fc5c9406d9206 0xd1a050c0410d02 0x15f40a48319046a)) (q (w 0x154c05a8ac48233 0x21e418480b58232 0x22e411080bd026a 0x22c43ff80110142) (w 0xa7432a82a11076 0x28c461688bd0706 0x1b429d816518b2 0x9c36b8b050df2))) (q (q (w 0x6645e14137800e 0x121424680ad0cde 0x22f409283a90612 0x982056c6d70df2) (w 0x21e430f826b045e 0x1ddc3d583ff015a 0x1dfc391847b1172 0xa7c6fc80110142)) (q (w 0x28c414e86550cb6 0x1ffc279853b18b2 0x1b5c45f88b1116a 0x9c0ad86f9098a) (w 0x2b2013c137000e 0x28c46fc877f0eee 0x14ec27986f90dae 0x193c70681468143)))))) (q (q (q (q (q (w 0x1c0af8007004e 0x1040f78192800f 0x67411380e4804f 0x1c0208011037e) (w 0x2ee03280ba815b 0x12c438583210da5 0x28c4076815511ca 0x11dc00380410df2)) (q (w 0x462056c0ad0c9e 0x8ac134804d008e 0x195446c8df903a2 0x37040b2829f053a) (w 0x371462c81f9004e 0x1b5c37c88bd1ab2 0xb2c32780bb0226 0x3ac10384f30a76))) (q (q (w 0x762003c007015a 0x1be402c8a310c9e 0x238c40388b302da 0xd4013c08900a2) (w 0x11c1c0816c808f 0x3164518864f0176 0x11e01380890df2 0x5340024007800e)) (q (w 0x63a026c0810156 0x30b402c4007800e 0x540bb40818a76 0x1240684015809e) (w 0xc940c283cc8157 0x2b61b28163031a 0x13cc29d8b311461 0x54c06d83d50c9e)))) (q (q (q (w 0x39600880e48227 0x23fc20381f10225 0xc4c044804102da 0x1c02888cb1166) (w 0x22402081128233 0x464003840700ca 0x52601a8118826f 0x6c42087ef07b1)) (q (w 0x44051414d8112 0x56e1318041009e 0x5b408c80eb0299 0x1e0a48137000e) (w 0xc60e181e90061 0x56a08cc1e90335 0x1cd40794137913a 0x60420386f9012a))) (q (q (w 0x178c13e4149800e 0x1a424e80630582 0x6c32381f1013e 0x22420388b3019a) (w 0xc4c47f8038829b 0xdfc04e415b8c9a 0x71c2fd82e082bf 0x5240a6815f02b6)) (q (w 0x53600a8149800e 0x33400d80831075 0x1932041c0891166 0x5340488083026e) (w 0x4ca041c0070292 0xac40f64091800e 0x3f40a580050ede 0x264446540058182))))) (q (q (q (q (w 0x24401c80cd02be 0x24611d88b28073 0x10402780b70351 0x5e418540fd84c6) (w 0x3f4020804f016e 0x101c041803901fb 0x27c3544039800e 0x1c39a849d0472)) (q (w 0xdbc04a408384aa 0x2e4a09bc039000e 0x4540078149857e 0x95439a8029093a) (w 0xa208ac007026e 0x4dc1d481a502c2 0xe40038083022a 0x20e09581488053))) (q (q (w 0xc74651854f0b2a 0x24437c80f1093a 0x22cc06688b102ae 0xeac26a41158112) (w 0xe0c01888ef011a 0x4540af88cb0242 0x1c12a80290112 0xf7400440298072)) (q (w 0xc602081188013 0x165c23280c90365 0x213c020850716c2 0x45639a80110df2) (w 0x10404c8043014d 0x454201851b0022 0xa40c08007026e 0x78417986a28087)))) (q (q (q (w 0x2420d83f70912 0x27c00883dd0096 0x32a40ba8e0a8013 0x8a41a383450636) (w 0x10446084770146 0x782025c7ff116a 0x12c2628403021a 0x328c390866f0012)) (q (w 0x187c27b8011013e 0x22e443c801b0df2 0x60445980cd1162 0x2ab426a40098112) (w 0x2f8a025c18901e2 0x31945848dcd0f9a 0x13540298dfb066e 0xc4c37c84f70756))) (q (q (w 0x201c09088e710fa 0x240af88cb11c6 0x1c01480430112 0x3f2004c0390302) (w 0x560038011002a 0x13c05b809f01c1 0x10e00880fc8053 0x192204cc0e30ff9)) (q (w 0x54066809103ce 0x52051c009117e 0xeac09040158012 0xa60148042814f) (w 0x2dc015800b01c1 0x48400d81cb009e 0x3c402180890882 0x1104090801b0396)))))))) (q (q (q (q (q (q (q (w 0x28c00a80890052 0x2600380390012 0xc02005c09f02dd 0x3f424e81b9001e) (w 0x1040278011016e 0x23408d88ee801f 0xe043d784d505ce 0x2ec327840714ca)) (q (w 0x101c02081a70112 0x193200ac03500ca 0x54c05680151c82 0x240328041080e) (w 0x25407981a6802b 0x10439a86f90dae 0xa419e80948053 0x6c432340298022))) (q (q (w 0xb9a015c87d0282 0x3ac0068371031a 0x1c00480150052 0x561c0809c8013) (w 0x60c2c74029818a 0xe604d82e6806b 0x1e0038009001d 0x121403983bb032d)) (q (w 0xe1c00340098be2 0x342027c0270087 0x78a039c0f503e6 0x23600386d70a36) (w 0x95404680cf10f9 0x1c9c2f6408d801a 0x7c40d181d31212 0x9240f18407000a)))) (q (q (q (w 0xb6c56f813a800b 0x12c54e80c101f6 0x21f41b9861f00a6 0x16404688e7000a) (w 0x6d426a88e3100e 0x96402180891166 0x16027800d000e 0x5b2027c00704fe)) (q (w 0x14003805103f6 0x16002800f009e 0x129c271854f0c51 0x62c24e88c10b2a) (w 0x4412c804102ae 0x13c0188098809f 0x4418e808301d2 0x1be4013801501e2))) (q (q (w 0x75a00ac0891166 0x29a013c07700d2 0x9c021801502be 0x3a00ac007000a) (w 0x14013804300be 0x11a002c015000e 0x48a00ac007070e 0x9240ca835b0382)) (q (w 0x19a013c31f04b2 0x324347804d0566 0x18840ce8caf002e 0x74c0148101049e) (w 0x29424e80a902fe 0xe1c18f82590082 0x1472014c13f04aa 0x4405281590452))))) (q (q (q (q (w 0x1be436b82590082 0xac01481cf0c3e 0xe1c26a8015004e 0x140758005000e) (w 0x2ccc1ea80e48023 0x6c4ef834d0c9e 0x104582816d0a76 0x9c008827f0112)) (q (w 0x440078007000a 0x132a002c00501d6 0x2cc2e1400785ba 0x12007c6c90d9e) (w 0x214047401196c6 0x11417f80aa802b 0xb2c168401b83e2 0x42c06d89190c9e))) (q (q (w 0x9e00281f1008a 0xdec24281c51151 0x149c01386cf0053 0x1edc00a85330a8e) (w 0x11417d81f10036 0x22fc03c80111112 0x1446b881d1206 0xee40c64015870e)) (q (w 0x5600a872901ae 0x1b3c00781510051 0x11408986c30d92 0xbec0f8801b000a) (w 0xb0c31c802c801f 0x14540498d3b070a 0x6e29d84f30752 0x8f4004812d0a8d)))) (q (q (q (w 0x14ec2798c2d0036 0x240ef80868013 0x20ec43c833b010a 0xdbc20483a91162) (w 0x5ec0028015001e 0xdea004c387002a 0x121418388a90b4e 0x1c2c2288045065a)) (q (w 0xe2407b400f82a2 0x113417a806104fa 0x16a4022800f0716 0x50c226400f800a) (w 0x3e2d4800f028a 0x1145c980b30225 0x30b4101800f025a 0x41a00dc4f30a76))) (q (q (w 0x364242837b0b0a 0x2b540ea40278e12 0x2e4c2d586c90dee 0x1ff40dd814f004e) (w 0x13cc29d8c2d0406 0x50c0a2800f008a 0x6b443c400f8036 0x22c445a87ff1076)) (q (w 0x540078deb000a 0x64a004c3870012 0x39c0f780ef0006 0x34403983cc801f) (w 0x7bc04f80ff033a 0x2fc07783d28037 0x39c00d402781ce 0x58c36781128037)))))) (q (q (q (q (q (w 0x44a014c04500ca 0x1e7c0d6402b804e 0x1408481010342 0x3fc463802b01ce) (w 0x13cc616801b0752 0xa74165402d8a76 0x77c135818f18b2 0x185429d80ff0056)) (q (w 0x20f441b8233000a 0x1400d8029005a 0xa745c4803e8053 0x1e7c30a8093062a) (w 0x4245f781a11086 0x2ffc073818d03be 0x14ec00d802906b2 0x54004800509e6))) (q (q (w 0x1edc00985e08013 0xcec33786a3092a 0x3fc46380731112 0xbc1d4809f0472) (w 0x9200ac387000a 0x3fc1b580690612 0x96444801b800a 0x96012834107cd)) (q (w 0xea446385b9117d 0x5600a8387004a 0x961d481b710f1 0xb2c6fc82c302e5) (w 0x231c19d818f0ce2 0x13cc01286d90752 0x13cc61680050a76 0x40c00a802f0a76)))) (q (q (q (w 0x8e403f8816804b 0x2401280090206 0x21e43fb8080804b 0xb2a00dc4f30036) (w 0x1430a8b2909ce 0x289c119818f0053 0xe1c002853b0036 0x3ac0048015004a)) (q (w 0x21fc02c40098012 0x12423a40158fee 0x63c37c80f28037 0x3fc39a86d9012a) (w 0x39c0d04025800a 0x24012402d97fe 0xadc0e2827a8013 0x96002809f03e2))) (q (q (w 0x2e0f8807b0015 0x1b4017c00905f6 0x1e5408780968063 0x8cc0b8867502b2) (w 0x22e441d86f90676 0xea43ff88791162 0xfe00280090c02 0x22fc46b80111111)) (q (w 0x36a008c3870062 0x2d2018c0bf03d2 0xa7432a82a1017a 0x1ec184800b02ca) (w 0x5c409a864f007e 0x51c37c853b18b2 0x1ffc45888b91076 0x442798009116a))))) (q (q (q (q (w 0x5ea01fc0050dbe 0xfc1e4803700b2 0xfe1c3801109e6 0x37e405882fd02e5) (w 0x1b7c37c853b117a 0x8cc33a8671000a 0x1ffc45a88b10676 0x14ec30984f30596)) (q (w 0xbc1c3800510f2 0x2445c81250752 0x10603d80a0805f 0x10443c82330051) (w 0x193c0178387144e 0x1445a853b0596 0xbc1d48074805f 0xba020c011007e))) (q (q (w 0xfc008804101f2 0x114a008c133031e 0x440c7402f9502 0xfe0fb80d28023) (w 0xd944f980e7191d 0x247a020c0110012 0x3e0048011001e 0x3c01485370075)) (q (w 0x180419d867102e2 0x220c119881311f2 0x26e400280090082 0x2446880110012) (w 0x1ca41e681f4801f 0x68419f80ef0d9e 0xee00880e7031a 0x10637c801101ba)))) (q (q (q (w 0x4402083670075 0x8e401f403b8df2 0x9c0f78009013e 0x564425403f8022) (w 0x185c37c80290a76 0x231c01f8233001e 0x3e002803b0752 0x3bc00180351a75)) (q (w 0x3ac007400381ce 0x42007c1330022 0x3c0c7402981d6 0x24c1108a30801f) (w 0x42439488430fa2 0xb40738bff031a 0xc7c1ac81e50012 0xa437c8011001e))) (q (q (w 0x3a004c00f04fe 0x26004801100aa 0x92007c2c10039 0x15a008c07b0582) (w 0xdb402c801116c6 0x1934006880711c6 0x2400280890122 0x201c03c88b28023)) (q (w 0x5b2012c00911c6 0x37c00740298012 0x3e00480250052 0x30415b828903a5) (w 0xa604f81f10582 0xc4406811d105d 0x1bd404f80ff00e6 0x13a2016c009000a))))))) (q (q (q (q (q (q (w 0x12c2e880c10462 0x238c02c8aad18ca 0xc60048005100e 0x4bc018802d039d) (w 0xdcc00883270dea 0x13ec01480570c2a 0x3c40388e300b2 0x224006809109aa)) (q (w 0x16a008c0050012 0x1cc216806b018e 0xb604f849d01fe 0x2ab41fc80b90061) (w 0x27b41ea802d039e 0x185400881cd007a 0x6d402c802900ae 0x2444718807001e))) (q (q (w 0x1354044800d09f6 0xa007c009000a 0x1354032853b09f6 0x5b40048089001e) (w 0x292001c009001a 0x35144ce4011804e 0x5441bd816b02a6 0x13ec03283210e16)) (q (w 0x67401c40278256 0x9c19980ed005b 0x4e4001808909aa 0x24007807b0022) (w 0x2410b8088804f 0x73438581668063 0x5c26089ed094a 0x54c0bf81ab07aa)))) (q (q (q (w 0x3fc01c80bf0202 0xc40d6864d09f6 0x15c40384d5001e 0x344718089004e) (w 0x44201ac0050012 0xfe42f286bf01aa 0x174455080b914d2 0x2ab46328a9d000e)) (q (w 0x73c0ac8231045a 0x1be427d86df006a 0xc01881ad0c2a 0x15c40384d5001e) (w 0x344718089004e 0xa2001c009000a 0xb0400888b3003a 0x20fc044825b00f6))) (q (q (w 0xab41fd40078012 0x3fc24e81eb02d2 0x67a006c0b7013e 0x62406084b7060a) (w 0x340e78aad05aa 0xc405b88b3036a 0x224003887d02da 0x240028003107e)) (q (w 0x22040e9815c800f 0x194015400f85ee 0x240b6807b004a 0x460048089000e) (w 0x812007c0b7001d 0xccc139806f042a 0x1aa408286a702aa 0xc05b849d001e))))) (q (q (q (q (w 0x261c592400f8012 0x2400188b30882 0x3c096834e803b 0x24016400f8012) (w 0x1a440e98130804b 0xc0c380b704e6 0x232c67b81cc804f 0x95c013831700e2)) (q (w 0xb5401280ed0666 0x4e4032800f039e 0x1c41f807b003a 0xc00880b70112) (w 0x19a00ec009000a 0xafc00d402580de 0xc3c06180251722 0x7ac34f827104e6))) (q (q (w 0x2424e80ff016e 0x166413981d28037 0xccc12b806f062e 0x6c06480ed02aa) (w 0x2400180b7093a 0x9c412683168037 0x240958278804b 0x47c4c48332804f)) (q (w 0x166425b84a3092e 0xa140e98025004e 0x6c0e7803305aa 0x21f40d688cb03fe) (w 0x1c40388e3003a 0x4405b8089107e 0x1e00280090006 0x2d0a008c13d0c95)))) (q (q (q (w 0x1a7c09582bf04e2 0x27c24e800d01fe 0x2a006c003016e 0xcec008400b8582) (w 0x12ec37d87170046 0x254400588370032 0xbc23185390a7e 0x1fbc4208003001a)) (q (w 0x22404881cb13be 0x14003805100ba 0x22c044400b8012 0x24003805d13be) (w 0x2c00180ae801b 0x4e40074011800e 0x3e022800b00ca 0x3c0d380bf0135))) (q (q (w 0x194006800700f6 0x1e84008400b8016 0x1c02e800b106e 0x32406581ea800f) (w 0x2dc24e80010b26 0x2c145a8802f035e 0xc044800709ba 0xe09280018012)) (q (w 0xe00189d9187d 0x772003c0090111 0x76c01185eb0452 0x1b645948a650a72) (w 0x1400481e911c6 0x3a4000400b800e 0x45c1828190801b 0x1f400b400f813e)))))) (q (q (q (q (w 0x4c38587090576 0xf2008c1e90516 0x142c0318593035e 0x400280b7093a) (w 0x5e02c80068027 0x49c00184550cf5 0x23e430984f71a1e 0x5c1e383c5087a)) (q (w 0xdc12d815f0db2 0x7aa001c007000a 0x8400988810192 0x11040018001016e) (w 0x52001c00902be 0xb82003c0071a62 0xeac4c34013803e 0x2400088cb1166))) (q (q (w 0x240008013002b 0x2400582e08027 0xce40ef800f0002 0xeac000400b864e) (w 0x185400540178012 0x21f400b8591000a 0x2445980150026 0x3400887fc800b)) (q (w 0x3a4094400b813e 0x2c000837f130e 0xc003400d800a 0x14028800d019a) (w 0x77c00740038012 0x2c1bf815f0672 0x27409e4007800a 0x1400180070bbe)))) (q (w 0xc07180008007 0xc07580008007 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h28 h56 h58 h60 h62 h64 h74 h93 h94 h95 h106 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3904,(R u1 Z5 1),(R u1 Z5 1)⟩,Z885,Z1799,Z2642⟩,⟨⟨(R Z296 u69 69),Z3986,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1021,(R u101 (R u71 Z1988 71) 101),(R u120 Z2837 120)⟩,⟨⟨Z497,Z4084,Z497,Z497⟩,Z1222,(R u60 Z2242 60),(R u57 Z3117 57)⟩,⟨(R u71 Z746 71),(R u62 Z1515 62),(R (R Z2456 u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3923,(R u1 Z45 1),(R u1 Z45 1)⟩,Z908,Z1851,(R u120 Z2674 120)⟩,⟨⟨(R u71 Z327 71),Z4006,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1096,(R u120 Z2056 120),(R u120 Z2907 120)⟩,⟨⟨Z540,Z4106,Z540,Z540⟩,(R u121 (R u93 Z1268 93) 121),(R u101 Z2304 101),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z787,(R u95 (R u93 Z1595 93) 95),(R u57 Z2490 57),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3946,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z945,(R u101 Z1889 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z362 71),Z4026,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1135 7),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨(R u74 Z588 74),Z4131,(R u74 Z588 74),(R u74 Z588 74)⟩,Z1341,(R Z2351 u14 14),Z3321⟩,⟨Z809,(R Z1658 u94 94),Z2554,Z3690⟩⟩,⟨⟨⟨Z183,(R Z3966 u14 14),Z183,Z183⟩,Z974,(R u37 Z1913 37),(R u120 Z2783 120)⟩,⟨⟨(R u65 Z431 65),Z4049,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1187,Z2225,(R u57 Z3011 57)⟩,⟨Z687,Z1426,Z2408,Z3390⟩,⟨Z865,Z1729,Z2601,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3910,(R u65 Z21 65),(R u65 Z21 65)⟩,Z892,Z1818,Z2646⟩,⟨⟨(R u7 Z305 7),(R Z3990 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u93 Z1051 93),Z2011,Z2845⟩,⟨⟨Z509,Z4088,Z509,Z509⟩,(R u120 Z1226 120),Z2258,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z758,(R u95 (R u93 Z1581 93) 95),Z2462,Z3545⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3927,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z917,Z1865,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z332 71),Z4010,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1108,(R u57 Z2070 57),(R u120 Z2911 120)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z4113,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,(R u121 Z1276 121),(R u101 Z2313 101),(R u95 Z3244 95)⟩,⟨Z794,Z1606,(R u57 Z2503 57),Z3644⟩⟩,⟨⟨⟨Z156,Z3950,Z156,Z156⟩,Z952,(R u101 Z1895 101),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z366 71),Z4033,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1161 71),(R Z2191 u171 171),(R u121 Z2939 121)⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R Z4135 u106 106),(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z623 u5 5) u14 14) u29 29)⟩,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R Z2378 u106 106) u126 126),Z3325⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1677 1) 37),(R (R Z2563 u58 58) u178 178),Z3746⟩⟩,⟨⟨⟨Z187,(R Z3970 u14 14),Z187,Z187⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1936 101),(R u120 Z2795 120)⟩,⟨⟨(R u74 Z477 74),Z4068,(R u74 Z477 74),(R u74 Z477 74)⟩,Z1199,Z2230,(R u57 Z3015 57)⟩,⟨(R Z702 u94 94),Z1434,Z2414,Z3430⟩,⟨Z871,Z1750,(R Z2615 u179 179),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,Z899,Z1831,Z2651⟩,⟨⟨(R u7 Z314 7),Z3994,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u93 Z1067 93),(R Z2034 u56 56),(R u120 Z2888 120)⟩,⟨⟨Z519,Z4092,Z519,Z519⟩,Z1235,(R (R Z2273 u106 106) u124 124),(R u62 Z3168 62)⟩,⟨Z775,(R u95 Z1585 95),Z2480,Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3937,(R u65 Z71 65),(R u65 Z71 65)⟩,Z924,Z1869,Z2689⟩,⟨⟨(R u7 Z339 7),Z4017,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1118,(R u121 Z2102 121),(R u57 Z2922 57)⟩,⟨⟨(R u74 Z573 74),Z4117,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1288,Z2325,(R u120 Z3298 120)⟩,⟨Z798,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u121 Z2523 121),Z3651⟩⟩,⟨⟨⟨Z160,Z3954,Z160,Z160⟩,Z961,(R u101 Z1901 101),(R u62 Z2758 62)⟩,⟨⟨Z386,Z4038,Z386,Z386⟩,(R u95 (R u71 Z1169 71) 95),Z2217,(R u121 Z2944 121)⟩,⟨⟨(R u93 Z635 93),Z4142,(R u93 Z635 93),(R u93 Z635 93)⟩,(R u95 Z1373 95),Z2383,Z3352⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1703 65) 101),Z2586,Z3756⟩⟩,⟨⟨⟨Z285,(R Z3974 u14 14),Z285,Z285⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1940 101),Z2817⟩,⟨⟨(R (R u74 Z488 74) u106 106),Z4072,(R (R u74 Z488 74) u106 106),(R (R u74 Z488 74) u106 106)⟩,Z1210,Z2234,(R u121 Z3039 121)⟩,⟨(R u7 Z716 7),(R Z1445 u124 124),Z2430,Z3471⟩,⟨Z877,(R Z1760 u106 106),(R Z2620 u179 179),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3919,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z904,(R Z1843 u164 164),(R u60 Z2661 60)⟩,⟨⟨(R u71 Z319 71),Z4002,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1087,Z2052,(R u120 Z2900 120)⟩,⟨⟨Z526,Z4102,Z526,Z526⟩,(R u57 Z1250 57),(R u37 Z2281 37),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z779 u14 14),(R u95 (R u93 Z1590 93) 95),Z2485,Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3941,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z935,(R u37 Z1879 37),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z343 7),Z4022,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1126 u94 94),Z2122,(R u57 Z2926 57)⟩,⟨⟨Z581,Z4121,Z581,Z581⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u62 Z2335 62),(R (R Z3313 u124 124) u126 126)⟩,⟨Z802,(R u95 Z1639 95),Z2537,Z3666⟩⟩,⟨⟨⟨Z164,(R Z3961 u14 14),Z164,Z164⟩,Z969,(R u37 Z1907 37),(R u62 Z2771 62)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4042,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u95 (R u71 Z1175 71) 95),Z2221,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z647 u69 69),Z4152,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1421,Z2394,Z3384⟩,⟨(R u65 Z851 65),Z1724,(R Z2591 u122 122),Z3810⟩⟩,⟨⟨⟨Z290,Z3981,Z290,Z290⟩,Z1017,(R u37 (R u7 Z1962 7) 37),(R Z2829 u56 56)⟩,⟨⟨(R (R u74 Z492 74) u106 106),Z4079,(R (R u74 Z492 74) u106 106),(R (R u74 Z492 74) u106 106)⟩,(R u120 Z1217 120),Z2238,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u71 Z736 71),(R u95 (R u93 Z1488 93) 95),Z2435,Z3488⟩,⟨Z881,Z1773,Z2637,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3905,(R u1 Z6 1),(R u1 Z6 1)⟩,Z887,Z1813,Z2643⟩,⟨⟨(R Z298 u69 69),Z3987,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1022,(R u101 (R u71 Z1997 71) 101),(R u120 Z2839 120)⟩,⟨⟨Z499,(R Z4085 u106 106),Z499,Z499⟩,(R u120 Z1223 120),(R u60 Z2243 60),(R u121 Z3142 121)⟩,⟨(R u95 (R u71 Z748 71) 95),(R u62 Z1518 62),(R (R Z2458 u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3924,(R u65 Z62 65),(R u65 Z62 65)⟩,Z909,Z1852,Z2676⟩,⟨⟨(R u71 Z328 71),Z4007,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1100 u150 150),(R u120 Z2057 120),(R u120 Z2908 120)⟩,⟨⟨Z541,Z4107,Z541,Z541⟩,(R u121 Z1270 121),(R u101 Z2307 101),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z788,(R u95 Z1597 95),(R u57 Z2493 57),Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3947,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z947,(R u101 Z1890 101),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z363 71),Z4027,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1139 7),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨Z589,(R Z4132 u106 106),Z589,Z589⟩,Z1355,Z2359,Z3322⟩,⟨Z811,Z1659,Z2557,Z3696⟩⟩,⟨⟨⟨Z184,(R Z3967 u14 14),Z184,Z184⟩,Z976,(R u101 Z1932 101),Z2786⟩,⟨⟨(R u74 Z467 74),Z4065,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1193,(R u60 Z2226 60),(R u57 Z3012 57)⟩,⟨(R u74 Z689 74),Z1428,Z2409,Z3424⟩,⟨Z866,Z1732,Z2607,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3911,(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,Z1819,Z2647⟩,⟨⟨(R u7 Z306 7),Z3991,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1054 93),Z2022,Z2858⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,(R u120 Z1227 120),Z2267,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z764,(R u95 (R u93 Z1582 93) 95),Z2463,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3928,(R u65 Z68 65),(R u65 Z68 65)⟩,Z919,Z1866,Z2683⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4011,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1109,(R u57 Z2074 57),(R u57 Z2919 57)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R Z4114 u106 106),(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,(R u121 Z1277 121),(R u101 Z2316 101),(R u95 Z3247 95)⟩,⟨Z795,Z1620,Z2511,Z3645⟩⟩,⟨⟨⟨Z157,(R Z3951 u106 106),Z157,Z157⟩,Z954,(R u101 Z1896 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z368 71),Z4035,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u95 (R u71 Z1163 71) 95),(R Z2193 u171 171),(R u121 Z2940 121)⟩,⟨⟨(R u93 Z628 93),(R Z4139 u106 106),(R u93 Z628 93),(R u93 Z628 93)⟩,(R (R Z1365 u28 28) u155 155),(R (R Z2380 u106 106) u126 126),Z3327⟩,⟨(R u1 Z825 1),(R u37 (R u1 Z1678 1) 37),(R (R Z2565 u58 58) u178 178),Z3752⟩⟩,⟨⟨⟨Z188,(R (R Z3971 u14 14) u106 106),Z188,Z188⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1937 101),Z2798⟩,⟨⟨(R u74 Z478 74),Z4069,(R u74 Z478 74),(R u74 Z478 74)⟩,(R Z1205 u56 56),(R u60 Z2231 60),(R u121 Z3036 121)⟩,⟨Z705,Z1437,Z2415,Z3446⟩,⟨Z873,Z1751,(R Z2616 u179 179),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,Z901,(R Z1839 u164 164),(R u60 Z2655 60)⟩,⟨⟨(R u7 Z315 7),Z3998,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1072 u69 69),(R Z2035 u56 56),(R u120 Z2889 120)⟩,⟨⟨Z522,Z4093,Z522,Z522⟩,(R u57 Z1239 57),(R (R Z2275 u106 106) u124 124),(R u62 Z3178 62)⟩,⟨Z776,(R u95 Z1586 95),Z2482,Z3559⟩⟩,⟨⟨⟨Z88,Z3938,Z88,Z88⟩,Z926,Z1870,(R u120 Z2692 120)⟩,⟨⟨(R u7 Z340 7),Z4019,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1121,(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨⟨(R u74 Z574 74),Z4118,(R u74 Z574 74),(R u74 Z574 74)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2329,(R u120 Z3299 120)⟩,⟨Z799,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2525 121),Z3661⟩⟩,⟨⟨⟨Z161,Z3955,Z161,Z161⟩,Z964,(R u101 (R Z1904 u69 69) 101),Z2760⟩,⟨⟨Z387,Z4039,Z387,Z387⟩,(R u71 Z1171 71),Z2218,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u93 Z637 93),Z4146,(R u93 Z637 93),(R u93 Z637 93)⟩,(R u95 Z1378 95),Z2385,Z3353⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1704 65) 101),(R Z2588 u122 122),Z3757⟩⟩,⟨⟨⟨Z287,(R Z3975 u14 14),Z287,Z287⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1941 101),Z2821⟩,⟨⟨(R (R u74 Z489 74) u106 106),Z4073,(R (R u74 Z489 74) u106 106),(R (R u74 Z489 74) u106 106)⟩,(R u120 Z1212 120),(R u60 Z2235 60),(R u121 Z3040 121)⟩,⟨(R u7 Z720 7),(R Z1446 u124 124),Z2432,Z3472⟩,⟨Z878,(R Z1762 u106 106),Z2629,(R Z3897 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3920,Z35,Z35⟩,Z905,(R Z1844 u164 164),(R u60 Z2662 60)⟩,⟨⟨(R u71 Z320 71),Z4003,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1089,(R u120 Z2053 120),(R u120 Z2902 120)⟩,⟨⟨Z529,Z4103,Z529,Z529⟩,(R u57 Z1251 57),(R u37 Z2284 37),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z780 u14 14),(R u95 (R u93 Z1591 93) 95),Z2486,Z3603⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3942,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z938,(R u37 Z1880 37),(R u37 Z2706 37)⟩,⟨⟨(R u7 Z344 7),Z4023,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1127 u94 94),Z2128,(R u57 Z2927 57)⟩,⟨⟨(R u74 Z583 74),Z4122,(R u74 Z583 74),(R u74 Z583 74)⟩,(R u74 Z1317 74),(R u62 Z2341 62),Z3317⟩,⟨Z803,(R u95 Z1641 95),Z2541,Z3668⟩⟩,⟨⟨⟨Z179,(R Z3962 u14 14),Z179,Z179⟩,Z970,(R u37 Z1908 37),(R u62 Z2773 62)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4043,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1182,Z2222,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u74 Z679 74),Z4153,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1422,Z2401,Z3385⟩,⟨(R u65 Z856 65),Z1726,(R Z2592 u122 122),Z3814⟩⟩,⟨⟨⟨Z292,Z3982,Z292,Z292⟩,Z1018,(R u37 (R u7 Z1971 7) 37),(R Z2830 u56 56)⟩,⟨⟨Z493,Z4080,Z493,Z493⟩,Z1219,(R u60 Z2239 60),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u95 (R u71 Z739 71) 95),(R (R u93 Z1498 93) u94 94),Z2437,Z3489⟩,⟨Z882,Z1787,Z2638,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z889,Z1814,Z2644⟩,⟨⟨(R u7 Z303 7),Z3988,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R Z1048 u5 5) u29 29),(R u101 (R u71 Z1999 71) 101),(R u120 Z2841 120)⟩,⟨⟨Z500,(R Z4086 u106 106),Z500,Z500⟩,(R u120 Z1224 120),Z2254,(R u121 Z3143 121)⟩,⟨(R u71 Z749 71),(R (R Z1521 u14 14) u29 29),(R (R Z2460 u64 64) u176 176),Z3506⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3925,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z910,Z1861,Z2677⟩,⟨⟨(R u71 Z330 71),(R Z4008 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1105,Z2064,(R u120 Z2909 120)⟩,⟨⟨Z546,Z4108,Z546,Z546⟩,(R u121 Z1271 121),(R u101 Z2310 101),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z790,(R u95 Z1598 95),(R u57 Z2497 57),Z3635⟩⟩,⟨⟨⟨Z141,Z3948,Z141,Z141⟩,Z948,(R u101 Z1891 101),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z364 71),Z4028,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1148 7),Z2170,(R u121 Z2937 121)⟩,⟨⟨Z597,(R Z4133 u106 106),Z597,Z597⟩,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2370,Z3323⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),Z2560,Z3701⟩⟩,⟨⟨⟨Z185,(R Z3968 u14 14),Z185,Z185⟩,Z980,(R u101 Z1933 101),(R u120 Z2791 120)⟩,⟨⟨(R u74 Z469 74),Z4066,(R u74 Z469 74),(R u74 Z469 74)⟩,Z1194,Z2227,(R u57 Z3013 57)⟩,⟨(R u74 Z691 74),Z1431,Z2411,Z3425⟩,⟨Z868,Z1734,Z2610,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3912,(R u65 Z23 65),(R u65 Z23 65)⟩,Z895,Z1822,(R u60 Z2649 60)⟩,⟨⟨(R u7 Z311 7),Z3992,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u93 Z1058 93),Z2026,(R u120 Z2886 120)⟩,⟨⟨Z514,Z4090,Z514,Z514⟩,(R u120 Z1228 120),(R (R Z2270 u106 106) u124 124),(R u62 Z3166 62)⟩,⟨Z765,(R u95 (R u93 Z1583 93) 95),Z2473,Z3547⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3929,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z921,Z1867,(R u120 Z2685 120)⟩,⟨⟨Z334,Z4012,Z334,Z334⟩,Z1112,(R u57 Z2076 57),(R u57 Z2920 57)⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R Z4115 u106 106),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u121 (R u93 Z1279 93) 121),(R u101 Z2317 101),(R u95 Z3257 95)⟩,⟨Z796,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u121 Z2516 121),Z3647⟩⟩,⟨⟨⟨Z158,Z3952,Z158,Z158⟩,Z956,(R u101 Z1898 101),Z2748⟩,⟨⟨(R u71 Z369 71),Z4036,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1165 71),(R Z2194 u171 171),(R u121 Z2942 121)⟩,⟨⟨Z629,Z4140,Z629,Z629⟩,(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R Z2381 u106 106) u126 126),Z3328⟩,⟨(R u1 Z828 1),(R u101 (R u65 Z1692 65) 101),(R (R Z2566 u58 58) u178 178),Z3753⟩⟩,⟨⟨⟨Z189,(R Z3972 u14 14),Z189,Z189⟩,(R Z993 u148 148),(R u101 Z1938 101),(R Z2804 u126 126)⟩,⟨⟨(R u74 Z480 74),(R Z4070 u106 106),(R u74 Z480 74),(R u74 Z480 74)⟩,(R Z1206 u56 56),Z2232,(R u121 Z3037 121)⟩,⟨(R u7 Z710 7),(R Z1443 u124 124),Z2418,Z3469⟩,⟨Z875,Z1754,(R Z2618 u179 179),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,Z902,(R Z1840 u164 164),(R u60 Z2656 60)⟩,⟨⟨(R u7 Z316 7),Z3999,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1076,(R u120 Z2049 120),(R u120 Z2891 120)⟩,⟨⟨Z523,Z4094,Z523,Z523⟩,(R u57 Z1244 57),Z2276,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z777,(R u95 Z1588 95),Z2483,Z3599⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3939 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z928,(R u37 Z1873 37),(R Z2697 u124 124)⟩,⟨⟨(R u7 Z341 7),Z4020,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1123 u94 94),(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨⟨(R u74 Z575 74),Z4119,(R u74 Z575 74),(R u74 Z575 74)⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2330,Z3300⟩,⟨Z800,(R u95 Z1637 95),(R u121 Z2529 121),Z3663⟩⟩,⟨⟨⟨Z162,Z3959,Z162,Z162⟩,Z966,Z1905,(R u62 Z2762 62)⟩,⟨⟨(R u1 Z401 1),Z4040,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u95 (R u71 Z1172 71) 95),Z2219,Z2999⟩,⟨⟨(R u93 Z641 93),Z4147,(R u93 Z641 93),(R u93 Z641 93)⟩,(R u95 Z1384 95),Z2388,Z3359⟩,⟨(R u65 Z847 65),Z1712,(R Z2589 u122 122),Z3767⟩⟩,⟨⟨⟨Z288,(R Z3979 u14 14),Z288,Z288⟩,Z1004,Z1957,Z2824⟩,⟨⟨(R (R u74 Z490 74) u106 106),Z4074,(R (R u74 Z490 74) u106 106),(R (R u74 Z490 74) u106 106)⟩,Z1213,Z2236,(R u121 Z3041 121)⟩,⟨(R u7 Z723 7),(R u95 (R u93 Z1485 93) 95),Z2433,Z3473⟩,⟨Z879,(R Z1763 u106 106),Z2632,(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3921 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,Z906,Z1845,Z2663⟩,⟨⟨(R u71 Z321 71),Z4004,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1091,(R u120 Z2054 120),(R u120 Z2903 120)⟩,⟨⟨Z535,Z4104,Z535,Z535⟩,(R Z1256 u29 29),(R u37 Z2287 37),Z3211⟩,⟨(R Z782 u14 14),(R u95 (R u93 Z1592 93) 95),Z2487,Z3604⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3943,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z940,(R u37 Z1883 37),(R u37 Z2712 37)⟩,⟨⟨(R Z360 u136 136),Z4024,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1128 u94 94),(R (R Z2138 u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨(R u74 Z586 74),Z4123,(R u74 Z586 74),(R u74 Z586 74)⟩,(R u74 Z1328 74),(R u62 Z2343 62),Z3318⟩,⟨Z804,Z1650,Z2548,Z3670⟩⟩,⟨⟨⟨Z181,(R Z3963 u14 14),Z181,Z181⟩,Z971,(R u37 Z1910 37),(R Z2776 u56 56)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4044,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1183,Z2223,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u74 Z683 74),Z4157,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1423,Z2404,Z3386⟩,⟨Z859,Z1727,(R Z2593 u122 122),Z3820⟩⟩,⟨⟨⟨Z293,Z3984,Z293,Z293⟩,Z1019,(R u37 (R u7 Z1973 7) 37),(R u120 Z2833 120)⟩,⟨⟨Z494,Z4082,Z494,Z494⟩,Z1220,(R u60 Z2240 60),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z740 71),Z1511,Z2439,Z3495⟩,⟨Z883,Z1788,Z2639,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3909,(R u65 Z19 65),(R u65 Z19 65)⟩,Z891,Z1817,Z2645⟩,⟨⟨(R u7 Z304 7),Z3989,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1049 u5 5) u29 29),(R u101 (R u71 Z2000 71) 101),Z2843⟩,⟨⟨Z503,Z4087,Z503,Z503⟩,Z1225,Z2256,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u95 (R u71 Z751 71) 95),(R u95 (R u93 Z1580 93) 95),(R (R Z2461 u64 64) u176 176),Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3926,(R u65 Z65 65),(R u65 Z65 65)⟩,Z914,Z1864,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z331 71),Z4009,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1106,(R u57 Z2067 57),(R u120 Z2910 120)⟩,⟨⟨Z551,Z4109,Z551,Z551⟩,(R u121 (R u93 Z1274 93) 121),(R u101 Z2311 101),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z791,(R u95 Z1604 95),(R u57 Z2499 57),Z3641⟩⟩,⟨⟨⟨Z155,Z3949,Z155,Z155⟩,Z950,(R u101 Z1892 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z365 71),Z4029,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1151 u31 31) u151 151),Z2188,(R u121 Z2938 121)⟩,⟨⟨Z599,(R Z4134 u106 106),Z599,Z599⟩,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R Z2376 u106 106) u126 126),Z3324⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u58 58) u178 178),Z3703⟩⟩,⟨⟨⟨Z186,(R Z3969 u14 14),Z186,Z186⟩,Z982,(R u101 Z1934 101),(R u120 Z2792 120)⟩,⟨⟨(R u74 Z472 74),Z4067,(R u74 Z472 74),(R u74 Z472 74)⟩,Z1196,(R u60 Z2229 60),(R u57 Z3014 57)⟩,⟨(R u74 Z696 74),Z1432,Z2412,Z3427⟩,⟨Z869,Z1735,Z2613,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,Z897,Z1828,Z2650⟩,⟨⟨(R u7 Z312 7),Z3993,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u93 Z1060 93),Z2029,(R u120 Z2887 120)⟩,⟨⟨Z515,Z4091,Z515,Z515⟩,Z1229,(R (R Z2272 u106 106) u124 124),(R u62 Z3167 62)⟩,⟨Z768,(R u95 Z1584 95),Z2475,Z3548⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3930,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z922,Z1868,(R u120 Z2686 120)⟩,⟨⟨(R u7 Z336 7),Z4016,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1114,Z2086,(R u57 Z2921 57)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z4116,(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,(R u121 (R u93 Z1280 93) 121),(R u101 Z2320 101),Z3258⟩,⟨Z797,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u121 Z2519 121),Z3649⟩⟩,⟨⟨⟨Z159,Z3953,Z159,Z159⟩,Z958,(R u101 Z1899 101),Z2753⟩,⟨⟨(R u71 Z370 71),Z4037,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1167 71),Z2198,(R u121 Z2943 121)⟩,⟨⟨(R u93 Z631 93),Z4141,(R u93 Z631 93),(R u93 Z631 93)⟩,(R u95 Z1372 95),Z2382,Z3351⟩,⟨(R Z833 u145 145),(R u101 (R u65 Z1698 65) 101),(R (R Z2567 u58 58) u178 178),Z3754⟩⟩,⟨⟨⟨Z191,(R Z3973 u14 14),Z191,Z191⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1939 101),Z2806⟩,⟨⟨(R u74 Z483 74),Z4071,(R u74 Z483 74),(R u74 Z483 74)⟩,Z1209,(R u60 Z2233 60),(R u121 Z3038 121)⟩,⟨(R u7 Z714 7),(R Z1444 u124 124),Z2420,Z3470⟩,⟨Z876,(R Z1759 u106 106),(R Z2619 u179 179),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3918,(R u65 Z33 65),(R u65 Z33 65)⟩,Z903,(R Z1842 u164 164),Z2657⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4000,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1081,(R u120 Z2051 120),(R u120 Z2896 120)⟩,⟨⟨Z525,Z4101,Z525,Z525⟩,(R u57 Z1245 57),(R u37 Z2278 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z778,(R u95 Z1589 95),Z2484,Z3601⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3940,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z932,(R u37 Z1875 37),Z2700⟩,⟨⟨(R u7 Z342 7),Z4021,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1124 u94 94),(R Z2112 u106 106),(R u57 Z2925 57)⟩,⟨⟨(R u74 Z576 74),Z4120,(R u74 Z576 74),(R u74 Z576 74)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u62 Z2332 62),(R u120 Z3310 120)⟩,⟨Z801,(R u95 Z1638 95),(R u121 Z2532 121),Z3665⟩⟩,⟨⟨⟨Z163,(R Z3960 u14 14),Z163,Z163⟩,Z968,(R u37 Z1906 37),(R u62 Z2770 62)⟩,⟨⟨(R u1 Z402 1),(R Z4041 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1174 71),Z2220,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u93 Z644 93),Z4148,(R u93 Z644 93),(R u93 Z644 93)⟩,Z1391,Z2392,Z3382⟩,⟨(R u65 Z849 65),Z1723,Z2590,Z3769⟩⟩,⟨⟨⟨Z289,Z3980,Z289,Z289⟩,Z1013,Z1958,(R Z2827 u56 56)⟩,⟨⟨(R (R u74 Z491 74) u106 106),Z4078,(R (R u74 Z491 74) u106 106),(R (R u74 Z491 74) u106 106)⟩,(R u120 Z1215 120),(R u60 Z2237 60),Z3105⟩,⟨(R (R Z728 u31 31) u143 143),(R u95 (R u93 Z1487 93) 95),Z2434,Z3475⟩,⟨Z880,Z1765,Z2633,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3922 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,Z907,Z1849,(R u60 Z2667 60)⟩,⟨⟨(R u71 Z322 71),Z4005,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1094,Z2055,(R u120 Z2906 120)⟩,⟨⟨Z538,(R Z4105 u106 106),Z538,Z538⟩,(R u121 Z1265 121),(R u37 Z2290 37),(R (R Z3232 u64 64) u191 191)⟩,⟨Z785,(R u95 (R u93 Z1594 93) 95),Z2488,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3945,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z943,(R u37 (R Z1888 u5 5) 37),(R Z2722 u181 181)⟩,⟨⟨(R u71 Z361 71),(R Z4025 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1129,(R (R (R Z2140 u10 10) u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u74 Z587 74),Z4130,(R u74 Z587 74),(R u74 Z587 74)⟩,(R (R Z1336 u94 94) u122 122),(R u62 Z2346 62),Z3319⟩,⟨Z806,Z1652,Z2553,Z3689⟩⟩,⟨⟨⟨Z182,(R Z3965 u14 14),Z182,Z182⟩,Z973,(R u37 Z1911 37),(R u120 Z2780 120)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4045,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1184,Z2224,(R u57 Z3010 57)⟩,⟨⟨(R u74 Z685 74),Z4161,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1425,Z2406,Z3388⟩,⟨Z864,Z1728,Z2594,Z3821⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3985,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1020,(R u37 (R u7 Z1974 7) 37),(R u120 Z2834 120)⟩,⟨⟨Z496,Z4083,Z496,Z496⟩,(R u120 Z1221 120),Z2241,(R u57 Z3116 57)⟩,⟨(R u95 (R u71 Z745 71) 95),(R u62 Z1513 62),Z2444,Z3500⟩,⟨Z884,Z1791,Z2641,Z3903⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
