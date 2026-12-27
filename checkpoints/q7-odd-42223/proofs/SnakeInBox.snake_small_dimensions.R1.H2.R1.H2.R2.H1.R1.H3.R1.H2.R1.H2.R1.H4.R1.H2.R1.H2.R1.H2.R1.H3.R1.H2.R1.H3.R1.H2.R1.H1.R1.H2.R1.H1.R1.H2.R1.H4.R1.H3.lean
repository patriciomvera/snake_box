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
private def s2470910 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125356540198966) (lf 155653) (lf 155653)) (lf 56628540203047) (lf 876623) (lf 17248919785)) (node (lf 139271) (lf 7449468967) (lf 1761367) (lf 9445881521099734106334)) (node (lf 47832447049751) (lf 279253416822489110) (lf 12913153249393756454942) (lf 3178833)) (node (lf 123708011454623) (lf 35738356260913) (lf 9076843046387410583718) (lf 126454038577176))) (node (node (node (lf 2483134469) (lf 1695939) (lf 2483134469) (lf 2483134469)) (lf 468396903785332744) (lf 7315497029) (lf 811091)) (node (lf 1187857) (lf 35737416605737) (lf 9076798001593970114710) (lf 3260675)) (node (lf 48380659310600) (lf 106115288719529) (lf 436900846807679008) (lf 3187075)) (node (lf 11476983971) (lf 1597507) (lf 128108608659625) (lf 2080924))) (node (node (node (lf 1237127) (lf 126457259802696) (lf 1237127) (lf 1237127)) (lf 8560118009301034123400) (lf 778319) (lf 974951)) (node (lf 14027202705) (lf 12953460909) (lf 123709622509721) (lf 3211543)) (node (lf 14832378013) (lf 137451705614506) (lf 15504023779) (lf 548871)) (node (lf 55528894341157) (lf 15369576645) (lf 9224444023324234498218) (lf 100067101294636))) (node (node (node (lf 110511187370117) (lf 125359358771296) (lf 110511187370117) (lf 110511187370117)) (lf 3984766962290204688396) (lf 123709085524113) (lf 17114816731)) (node (lf 12147990681) (lf 12148170899) (lf 16846151899) (lf 3277119)) (node (lf 14966579355) (lf 12953575583) (lf 1062977070778040484) (lf 2080775)) (node (lf 125906229469349) (lf 3837319128084159971396) (lf 1067481769849749676) (lf 109963242962996)))) (node (node (node (node (lf 1204357) (lf 13087801408) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 1679555) (lf 1153052362330144976)) (node (lf 385031) (lf 12819243183) (lf 4353827965996922093590) (lf 9445881518900173848766)) (node (lf 118208171548823) (lf 531458844581478422) (lf 123710025195679) (lf 3244381)) (node (lf 123705863938193) (lf 35738289143856) (lf 7047274597) (lf 12080873524))) (node (node (node (lf 11074084997) (lf 15033983072) (lf 11074084997) (lf 11074084997)) (lf 101716705222823) (lf 14832771277) (lf 2056439)) (node (lf 5435957257) (lf 11215841098488869093392) (lf 53332287348761) (lf 3350935)) (node (lf 7969822190145161576584) (lf 106115288703129) (lf 9445746397716005191888) (lf 1277959)) (node (lf 1351717) (lf 811075) (lf 15638241481) (lf 105564391079976))) (node (node (node (lf 22541666164741) (lf 15033172047) (lf 22541666164741) (lf 22541666164741)) (lf 11611234467) (lf 1827023) (lf 7986798647)) (node (lf 1237139) (lf 11879653521) (lf 14564270233) (lf 3178789)) (node (lf 2214846487) (lf 1126004372394033306) (lf 15504007331) (lf 13422878792)) (node (lf 88255274378863047984037892) (lf 8412634141899923931268) (lf 7315742765) (lf 109962706092076))) (node (node (node (lf 110512261243017) (lf 17047519332) (lf 110512261243017) (lf 110512261243017)) (lf 130303739125925) (lf 1728595) (lf 8255283293)) (node (lf 1482905) (lf 1466531) (lf 6510321755) (lf 3227973)) (node (lf 35736342749209) (lf 140200686117047) (lf 1892455) (lf 94568200896536)) (node (lf 125905692565637) (lf 114912455614661) (lf 17114718443) (lf 123157382692916)))) (node (node (node (node (lf 1335431) (lf 117660629778496) (lf 1335431) (lf 1335431)) (lf 127005875298467) (lf 1925327) (lf 1153052362061512880)) (node (lf 9961593105864873607174) (lf 16040452267) (lf 119311441649815) (lf 141304358772929)) (node (lf 7895918115861830975622) (lf 9076653869361651925158) (lf 140202699612375) (lf 3318163)) (node (lf 123708011454617) (lf 106115288670369) (lf 7047274537) (lf 1597596))) (node (node (node (lf 1613957) (lf 15436636262) (lf 1613957) (lf 1613957)) (lf 101716705222821) (lf 13758931085) (lf 2056419)) (node (lf 9731940489) (lf 11879702701) (lf 6510288969) (lf 3178765)) (node (lf 10671579283) (lf 833265998702641304) (lf 9445746397715736690848) (lf 11543085063)) (node (lf 55528357404707) (lf 1859779) (lf 1049465172316979368) (lf 11274936360))) (node (node (node (lf 40133852274697) (lf 15435874383) (lf 40133852274697) (lf 40133852274697)) (lf 15771984035) (lf 53331750363153) (lf 17114783927)) (node (lf 12013723795) (lf 3691421747) (lf 6376104027) (lf 3211559)) (node (lf 6375596055) (lf 4094074925) (lf 59930162520101) (lf 14362001415)) (node (lf 125905424130211) (lf 127008023060679) (lf 13429720636300764741676) (lf 123156845821996))) (node (node (lf 95117487743109) (lf 1062946280693907620) (lf 1761491) (lf 8188035132)) (node (lf 1482885) (lf 4026966066) (lf 123709890977949) (lf 3260743)) (node (lf 53328528744465) (lf 12819292319) (lf 4353927054535982366758) (lf 10201096216)) (node (lf 8412526037914533249156) (lf 7969930299079227113608) (lf 140203773485287) (lf 105565330604086)))) (node (node (node (node (lf 873787397950718084) (lf 13422362691) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 1053962173398220994) (lf 974899)) (node (lf 1302663) (lf 1450033) (lf 8191327264458147414166) (lf 3195139)) (node (lf 17593863946248) (lf 9076653868811560468630) (lf 1843297) (lf 3285391)) (node (lf 2617548835) (lf 1153027620231119008) (lf 57731139051561) (lf 14362574934))) (node (node (node (lf 188423) (lf 13893173320) (lf 188423) (lf 188423)) (lf 6789194545579406164104) (lf 8707854109071898083468) (lf 1859763)) (node (lf 11879456905) (lf 106114751766697) (lf 15101272279) (lf 3244303)) (node (lf 10805813403) (lf 16845889691) (lf 7181475939) (lf 12214255623)) (node (lf 55528357437477) (lf 11953832472922519257092) (lf 4501501009324950700074) (lf 125355600674856))) (node (node (node (lf 79791760533807327459983364) (lf 123159664394326) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 33538124898341) (lf 114912724066449) (lf 2056315)) (node (lf 12147990675) (lf 3691405331) (lf 8255168603) (lf 3178801)) (node (lf 12819112095) (lf 1432179870104141854) (lf 486445941139456036) (lf 15301640199)) (node (lf 99517413531813) (lf 1646665) (lf 15906676941) (lf 100067638165556))) (node (node (lf 112711552835717) (lf 4228259887) (lf 14698569875) (lf 140204578693311)) (node (lf 30238650343447) (lf 101167217918116) (lf 14832738461) (lf 3244363)) (node (lf 106113677910173) (lf 140200551833775) (lf 131407143297191) (lf 13892780056)) (node (lf 30239724216359) (lf 647245) (lf 16040960177) (lf 12214460470))))) (node (node (node (node (node (lf 548899) (lf 126456051843126) (lf 548899) (lf 548899)) (lf 88858040197222780681601030) (lf 876611) (lf 15906709713)) (node (lf 385041) (lf 7449600047) (lf 52232641372183) (lf 9445881521099734106302)) (node (lf 84023517438318590189256710) (lf 531458844581576742) (lf 12913148743045081579550) (lf 3244369)) (node (lf 88521223381137) (lf 35738356260897) (lf 9076870068535266164902) (lf 17046896664))) (node (node (node (lf 4630814725) (lf 14362001475) (lf 4630814725) (lf 4630814725)) (lf 468400752277372936) (lf 7315628109) (lf 811059)) (node (lf 2214731789) (lf 26941055115281) (lf 1777753) (lf 3285391)) (node (lf 10805780631) (lf 106115288719513) (lf 436899747296051232) (lf 3219847)) (node (lf 12013854883) (lf 565315) (lf 15638257865) (lf 94569274638376))) (node (node (node (lf 1368199) (lf 17047289928) (lf 1368199) (lf 1368199)) (lf 8560118009301034107016) (lf 909391) (lf 974935)) (node (lf 7674638256168252833928) (lf 11879686289) (lf 119311441666201) (lf 3227927)) (node (lf 14832345229) (lf 137451705614490) (lf 15772459235) (lf 1105987)) (node (lf 55528357404677) (lf 13490495621) (lf 1941613) (lf 105564659515436))) (node (node (node (lf 110512261111941) (lf 126458870415456) (lf 110512261111941) (lf 110512261111941)) (lf 97318390292645) (lf 14027399313) (lf 2089211)) (node (lf 1286297) (lf 1499315) (lf 14967070875) (lf 3326271)) (node (lf 12819095703) (lf 17114341567) (lf 1044961022799544484) (lf 2080903)) (node (lf 125905424130181) (lf 3837319124235667931144) (lf 1957999) (lf 12080242740)))) (node (node (node (node (lf 1335429) (lf 109964048269376) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 1794253) (lf 1153052362330144944)) (node (lf 385055) (lf 16040468655) (lf 4353854988144777674774) (lf 9408965512754617893054)) (node (lf 118209782161559) (lf 101717107957927) (lf 140202833862871) (lf 3277149)) (node (lf 123708011454621) (lf 35738289143840) (lf 57731273498697) (lf 12215091254))) (node (node (node (lf 1155205) (lf 15301640259) (lf 1155205) (lf 1155205)) (lf 97318121824393) (lf 15906513101) (lf 2023651)) (node (lf 3288604689) (lf 11215908654132681342992) (lf 5973401673) (lf 3178761)) (node (lf 10671595675) (lf 101716973658265) (lf 8302034753247350751392) (lf 1278087)) (node (lf 24741763391523) (lf 1614019) (lf 15638241449) (lf 11274838056))) (node (node (node (lf 40133852209157) (lf 15034081376) (lf 40133852209157) (lf 40133852209157)) (lf 129204227498147) (lf 1958095) (lf 7986667575)) (node (lf 1269907) (lf 12953460881) (lf 123709622395033) (lf 3195173)) (node (lf 4228128799) (lf 35738221977645) (lf 15772442787) (lf 1695751)) (node (lf 88255274414894044026257412) (lf 1630279) (lf 7315693645) (lf 11543371820))) (node (node (node (lf 6198790635083801870468) (lf 17047535718) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 130303739125901) (lf 6107619411) (lf 7315628093)) (node (lf 12147990661) (lf 1466515) (lf 6510321741) (lf 3342661)) (node (lf 53328528793625) (lf 140200686117039) (lf 4353927054535982596166) (lf 98966247473176)) (node (lf 125906229436549) (lf 110514274869385) (lf 17114718439) (lf 125356405981236)))) (node (node (node (node (lf 1335443) (lf 125357211287616) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 1794243) (lf 1153051262549885104)) (node (lf 1302673) (lf 12819226791) (lf 122609976631495) (lf 17248821441)) (node (lf 1253401) (lf 9076653869361651925142) (lf 140202699579551) (lf 3178861)) (node (lf 123708011454609) (lf 141300197630113) (lf 57731273269289) (lf 13423050824))) (node (node (node (lf 13221798021) (lf 2080835) (lf 13221798021) (lf 13221798021)) (lf 128105521160357) (lf 15906611405) (lf 2056403)) (node (lf 10805715085) (lf 106114751783081) (lf 53332287234073) (lf 3326221)) (node (lf 14698143899) (lf 864792845495894168) (lf 9445746396616225063072) (lf 11543830572)) (node (lf 55528894275619) (lf 1613893) (lf 7449976939) (lf 13892911144))) (node (node (node (lf 40134926016521) (lf 15436734566) (lf 40134926016521) (lf 40134926016521)) (lf 1053937981860438178) (lf 12396576851988690042896) (lf 16577781975)) (node (lf 10537345171) (lf 3557187619) (lf 6241869907) (lf 3227943)) (node (lf 6375858207) (lf 1564735) (lf 59930430971941) (lf 14362402902)) (node (lf 99517413499043) (lf 7896134315035445444742) (lf 15906726117) (lf 125355869110316))) (node (node (lf 95118293082253) (lf 1062946280693907596) (lf 1794259) (lf 7248511036)) (node (lf 810733705035399300) (lf 3557179428) (lf 14832853149) (lf 3342663)) (node (lf 53330676293657) (lf 17114325175) (lf 4353927053985891008550) (lf 13087473688)) (node (lf 8412526040113757855876) (lf 8560262138234951729288) (lf 140203773452463) (lf 12214362166)))) (node (node (node (node (lf 1089541) (lf 13423370312) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 1679437) (lf 1007715)) (node (lf 1695903) (lf 26941189365801) (lf 9076798002144061571222) (lf 3219847)) (node (lf 48380659310614) (lf 106115288719541) (lf 436900847076180048) (lf 3309935)) (node (lf 3422871587) (lf 1153027620231053472) (lf 7047028777) (lf 15033663584))) (node (node (node (lf 319495) (lf 117661166649416) (lf 319495) (lf 319495)) (lf 8560118009301034123428) (lf 1695823) (lf 1728691)) (node (lf 14026940553) (lf 97318390276241) (lf 14564384969) (lf 3260687)) (node (lf 121506840682651) (lf 12013887643) (lf 6778806307) (lf 12214919222)) (node (lf 29139809902597) (lf 11953940561512599404548) (lf 16040960235) (lf 126455112319016))) (node (node (node (lf 79791760605864921497911300) (lf 125358687682646) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 33538393350181) (lf 15101206733) (lf 1007723)) (node (lf 1286291) (lf 12282405043) (lf 14967087323) (lf 3244337)) (node (lf 14966595743) (lf 1432179319744348190) (lf 468429893160960036) (lf 15301927012)) (node (lf 95119098552453) (lf 44535120453701) (lf 15906676909) (lf 105565196386356))) (node (node (lf 112711552966797) (lf 7449485359) (lf 1728709) (lf 140204310388927)) (node (lf 47830836387863) (lf 1499191) (lf 1826911) (lf 3260747)) (node (lf 123705863954589) (lf 140200551833759) (lf 9076870068535266394310) (lf 117657945423896)) (node (lf 56628003282983) (lf 630851) (lf 16040927441) (lf 13893025846))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17047142454) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196643) (lf 12175328519692063703106) (lf 17248919729)) (node (lf 647185) (lf 11879702699) (lf 4353854988144777773126) (lf 9445881521099733975230)) (node (lf 100615582834835) (lf 531458844581576726) (lf 123710025195735) (lf 3293521)) (node (lf 106113677893785) (lf 35738356162593) (lf 9076870067985174806694) (lf 11275567144))) (node (node (node (lf 9463472261) (lf 14362894422) (lf 9463472261) (lf 9463472261)) (lf 468400752277356552) (lf 6241755149) (lf 679987)) (node (lf 2214731785) (lf 35737416605713) (lf 53332287348809) (lf 3293443)) (node (lf 14564139161) (lf 101717107875993) (lf 123710025212113) (lf 10200743943)) (node (lf 15235113123) (lf 581699) (lf 15638257833) (lf 98967321215016))) (node (node (node (lf 1630343) (lf 14362001487) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 1712335) (lf 974903)) (node (lf 1204243) (lf 106114751733905) (lf 15101272265) (lf 3277079)) (node (lf 990879889489084556) (lf 137451705548954) (lf 15369789603) (lf 1597575)) (node (lf 55528894275589) (lf 15369609413) (lf 7315742821) (lf 11543273516))) (node (node (node (lf 92919001391241) (lf 17047486560) (lf 92919001391241) (lf 92919001391241)) (lf 97318390292621) (lf 15101206673) (lf 2056427)) (node (lf 12147957893) (lf 12282388643) (lf 9224371956933029675162) (lf 3350935)) (node (lf 14966841503) (lf 106115691372719) (lf 1062975421309026468) (lf 10470227992)) (node (lf 99517413499013) (lf 3837319128084159971336) (lf 1648378493627121710) (lf 13893009460)))) (node (node (node (node (lf 1597573) (lf 12885549120) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 1925325) (lf 1071986469257216176)) (node (lf 647199) (lf 11745452199) (lf 122610110881991) (lf 17249067233)) (node (lf 118209782145171) (lf 105015642841255) (lf 123710025162911) (lf 3211615)) (node (lf 106113677861009) (lf 35738289045536) (lf 57731273498665) (lf 12886179904))) (node (node (node (lf 13221601413) (lf 15302418532) (lf 13221601413) (lf 13221601413)) (lf 128105521160359) (lf 14832738501) (lf 2023635)) (node (lf 5436088337) (lf 97318524526761) (lf 48934106505241) (lf 3211529)) (node (lf 10537361555) (lf 106115288604825) (lf 9445746397716005191840) (lf 11274616839)) (node (lf 29139809902627) (lf 1630403) (lf 128108474212521) (lf 13087604776))) (node (node (node (lf 40134925950981) (lf 15301640271) (lf 40134925950981) (lf 40134925950981)) (lf 15772000427) (lf 1712209) (lf 17114783975)) (node (lf 1466515) (lf 7084346957107568115856) (lf 1008925627905540248) (lf 3309861)) (node (lf 6375612447) (lf 4362575925) (lf 8634112179769926238370) (lf 1105999)) (node (lf 95119098552483) (lf 56630687899719) (lf 7315693613) (lf 13892943916))) (node (node (lf 7379382255801213173892) (lf 130303739076749) (lf 5839151123) (lf 8188166236)) (node (lf 1286277) (lf 1482805) (lf 1567305453124927564) (lf 3211591)) (node (lf 53330676293663) (lf 140200686117023) (lf 4353927054535982596134) (lf 100065759117336)) (node (lf 6641602578041397330052) (lf 114912455614601) (lf 16040911023) (lf 126455917625396)))) (node (node (node (node (lf 1597587) (lf 126456722931776) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 1925315) (lf 1007735)) (node (lf 1433745) (lf 16040452263) (lf 122609976533143) (lf 141304291655872)) (node (lf 18143619768329) (lf 9076626847213796245654) (lf 8265145767599913156766) (lf 3211631)) (node (lf 7084274890716363292816) (lf 869299194036617376) (lf 7047258185) (lf 1278031))) (node (node (node (lf 1105927) (lf 2080963) (lf 1105927) (lf 1105927)) (lf 128105521225897) (lf 14832738445) (lf 2056371)) (node (lf 14026940557) (lf 11879702697) (lf 6510288921) (lf 3162383)) (node (lf 14698111123) (lf 864792845361676440) (lf 1859683) (lf 12080021511)) (node (lf 29140078370853) (lf 55530505183301) (lf 7315742819) (lf 117659019165736))) (node (node (node (lf 40134926082057) (lf 2080847) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 12396644407632502292496) (lf 16577781943)) (node (lf 12147957907) (lf 3557187603) (lf 8255152219) (lf 3309863)) (node (lf 10805829787) (lf 35738356211759) (lf 59930162274341) (lf 15033171975)) (node (lf 125905692565667) (lf 8486430125394151096454) (lf 15906726061) (lf 126455380754476))) (node (node (lf 112711552868493) (lf 1062946280693858444) (lf 1728659) (lf 141304358756543)) (node (lf 1237015) (lf 4026966052) (lf 15101305037) (lf 3162443)) (node (lf 53330676293649) (lf 17114325167) (lf 131407143526599) (lf 109961363914776)) (node (lf 1368103) (lf 8560262142083443769480) (lf 9372022478413690945710) (lf 13087719478)))) (node (node (node (node (lf 2483101701) (lf 1695811) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 6241787981) (lf 1007699)) (node (lf 1695919) (lf 35737416622125) (lf 9076770979996205891734) (lf 3227907)) (node (lf 48380189523976) (lf 101717107974313) (lf 436900847076180000) (lf 3342703)) (node (lf 11208532131) (lf 9445602264933327044768) (lf 15638257893) (lf 15302099044))) (node (node (node (lf 581639) (lf 123158724870216) (lf 581639) (lf 581639)) (lf 8560081976655523119240) (lf 663631) (lf 1126035161941164210)) (node (lf 11879587985) (lf 11879686313) (lf 14564384921) (lf 3293455)) (node (lf 10537361549) (lf 16845725851) (lf 7181492323) (lf 12885426183)) (node (lf 55528894308389) (lf 13758963909) (lf 16040943787) (lf 17047027752))) (node (node (node (lf 92918464454789) (lf 126458199326806) (lf 92918464454789) (lf 92918464454789)) (lf 59926672416805) (lf 14027432081) (lf 1007707)) (node (lf 1482899) (lf 1482931) (lf 14832853147) (lf 3309873)) (node (lf 10671579287) (lf 12953575607) (lf 486445941139210276) (lf 15435874311)) (node (lf 125905692598437) (lf 40136939708425) (lf 15906480301) (lf 12080144436))) (node (node (lf 918820095555379332) (lf 4228243499) (lf 1777861) (lf 140204310257855)) (node (lf 47832447000599) (lf 34638307680279) (lf 53332690034775) (lf 3293515)) (node (lf 106113677910169) (lf 9371810785588483047582) (lf 9076870068535266394278) (lf 123155503644696)) (node (lf 56628540153895) (lf 745549) (lf 16040927409) (lf 117659958689846))))) (node (node (node (node (node (lf 1106053) (lf 12885450816) (lf 1106053) (lf 1106053)) (lf 100616656707747) (lf 1695949) (lf 15638077617)) (node (lf 253959) (lf 11879702695) (lf 4353854988144777773078) (lf 9445881521099197104318)) (node (lf 100615985504407) (lf 531454995955236886) (lf 140202833862875) (lf 3277139)) (node (lf 106113677893777) (lf 35738221944865) (lf 1908841) (lf 11544002604))) (node (node (node (lf 1122437) (lf 15033172035) (lf 1122437) (lf 1122437)) (lf 128104447402149) (lf 14027432133) (lf 549504032302579762)) (node (lf 3288473609) (lf 35737416572945) (lf 6510288983) (lf 3326211)) (node (lf 101715631349897) (lf 106115288703145) (lf 123710025179345) (lf 10201653272)) (node (lf 8338730055520019054755) (lf 680003) (lf 128108608430249) (lf 100066832859176))) (node (node (node (lf 1122313) (lf 14362992726) (lf 1122313) (lf 1122313)) (lf 11745468587) (lf 1695943) (lf 7986798679)) (node (lf 3422740499) (lf 12953460905) (lf 15101272217) (lf 3178785)) (node (lf 1302559) (lf 137450900242586) (lf 15772475619) (lf 13422362631)) (node (lf 88253503491431971867082756) (lf 15369543813) (lf 59930565189677) (lf 13087637548))) (node (node (node (lf 110512261177481) (lf 126459138850916) (lf 110512261177481) (lf 110512261177481)) (lf 130304007577771) (lf 8265082710607389065360) (lf 2056411)) (node (lf 1253509) (lf 12282388627) (lf 1810525) (lf 3178821)) (node (lf 1318945) (lf 106115691372703) (lf 1062977070777794724) (lf 92369177608216)) (node (lf 125906229502117) (lf 3837319128084159954952) (lf 16040943847) (lf 117659824472116)))) (node (node (node (node (lf 1204359) (lf 13893107776) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 1794255) (lf 1153052362329948336)) (node (lf 647215) (lf 12819226795) (lf 122610110881943) (lf 17249067201)) (node (lf 6715326495144419672198) (lf 7010591510958326464662) (lf 140202833862815) (lf 3277151)) (node (lf 123705863905425) (lf 35738154827808) (lf 7047274569) (lf 1278019))) (node (node (node (lf 1351813) (lf 15435874371) (lf 1351813) (lf 1351813)) (lf 128104447402121) (lf 15906480325) (lf 2023603)) (node (lf 5436219409) (lf 106114751783085) (lf 5973401625) (lf 3227913)) (node (lf 14698127515) (lf 864792845495992472) (lf 9445746397716005126304) (lf 11275395112)) (node (lf 29140078338083) (lf 1728707) (lf 15638012073) (lf 109962437656616))) (node (node (node (lf 22541666230281) (lf 15302516836) (lf 22541666230281) (lf 22541666230281)) (lf 11745452195) (lf 53331750395977) (lf 17114783959)) (node (lf 10403111059) (lf 1466419) (lf 1794139) (lf 3326245)) (node (lf 4228112407) (lf 4362575917) (lf 1876069) (lf 1695879)) (node (lf 99517145063587) (lf 98530627489893313900199942) (lf 7315497005) (lf 117659287601196))) (node (node (lf 1207006482650996740) (lf 792728653582860428) (lf 12470404365078690807826) (lf 8188166204)) (node (lf 1482909) (lf 32988906012708) (lf 15101305051) (lf 3227975)) (node (lf 35736342700049) (lf 12819292335) (lf 4353900032388126785574) (lf 105563317338136)) (node (lf 8412526040113757855906) (lf 8560262142083443769540) (lf 17114718383) (lf 17047126068)))) (node (node (node (node (lf 1597603) (lf 17047224384) (lf 1597603) (lf 1597603)) (lf 8486285992611741450374) (lf 1925339) (lf 974947)) (node (lf 1695889) (lf 16040583343) (lf 9076798002144061571270) (lf 3162371)) (node (lf 48930482233367) (lf 9076653869361651826838) (lf 9371950412022486253726) (lf 3244399)) (node (lf 1335331) (lf 1153027620231119024) (lf 7047258153) (lf 1695900))) (node (node (node (lf 73735) (lf 13422420040) (lf 73735) (lf 73735)) (lf 128105521160329) (lf 15906480269) (lf 1859795)) (node (lf 10805715081) (lf 12953460911) (lf 5973286937) (lf 3211535)) (node (lf 981871590655615122) (lf 12819194011) (lf 6913040483) (lf 12080701492)) (node (lf 24741763391493) (lf 55530236715013) (lf 8255299691) (lf 123156577386536))) (node (node (node (lf 79790579942186610048679940) (lf 2080975) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26941055131685) (lf 14027432137) (lf 16577650871)) (node (lf 1253523) (lf 3691405347) (lf 6376087635) (lf 3326247)) (node (lf 10805829783) (lf 35738356211743) (lf 486445941139456068) (lf 15033491552)) (node (lf 125906229436579) (lf 8486466157489704943750) (lf 130307900350637) (lf 17047060524))) (node (node (lf 95118293049477) (lf 3288719399) (lf 14430134419) (lf 140204578824415)) (node (lf 30238247673875) (lf 12416622771) (lf 15101304989) (lf 3195211)) (node (lf 10625756950164884619280) (lf 17114325151) (lf 135805726941383) (lf 10201194520)) (node (lf 30239321546787) (lf 8560262142083443753096) (lf 16040960233) (lf 109963377180726)))) (node (node (node (node (lf 4630585349) (lf 1597519) (lf 4630585349) (lf 4630585349)) (lf 468400752277372964) (lf 6241755205) (lf 1007667)) (node (lf 927837191354318982) (lf 35737416622121) (lf 9076798002144061472918) (lf 3252619)) (node (lf 396334361072549896) (lf 101717107974297) (lf 436900847076114464) (lf 3252619)) (node (lf 11476967587) (lf 1153027619828400288) (lf 128108608659657) (lf 15436316774))) (node (node (node (lf 1122439) (lf 125357748158536) (lf 1122439) (lf 1122439)) (lf 8560118005452542083208) (lf 647239) (lf 2023543)) (node (lf 14027071633) (lf 106114751766673) (lf 123709622509769) (lf 3326223)) (node (lf 14832345243) (lf 104465551409306) (lf 6913024035) (lf 12886007872)) (node (lf 29140078338053) (lf 125907840344261) (lf 15772442795) (lf 98967589650476))) (node (node (node (lf 92919001325701) (lf 17047404630) (lf 92919001325701) (lf 92919001325701)) (lf 3984766962290204688420) (lf 15101206729) (lf 17114816747)) (node (lf 10537345157) (lf 12148170915) (lf 14967070931) (lf 3326257)) (node (lf 12819095707) (lf 12953575599) (lf 1062977070778040516) (lf 15436144742)) (node (lf 99517145063557) (lf 44535120453641) (lf 130307497500845) (lf 13087703092))) (node (node (lf 918828892453707908) (lf 4228243495) (lf 120960776290500) (lf 140203773386943)) (node (lf 47832446984211) (lf 34638307581975) (lf 53332690001951) (lf 3342667)) (node (lf 123705863954585) (lf 1581121) (lf 8781695141208057757862) (lf 125354526933016)) (node (lf 56628540137507) (lf 745551) (lf 16040730801) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ec436c3c108fd 0x21be25184a70962 0x12ac23f83c11079 0x21be251886f10b2) (w 0x21c625384b50ef5 0x21ce24386250609 0x21d608084ff06ae 0x192c07e84a90911)) (q (w 0x15b431183028953 0x105400c487783fa 0x16941078240882b 0x1a3c160839690f3) (w 0x27a43dc34d1016 0x9ca43ec18902f6 0x79c2d8487f866e 0x2d413a888183b2))) (q (q (w 0x27c161860f0c16 0x20e416887e106ee 0x38c3c948838e92 0xd4c18280fd0eea) (w 0x1b62442c7f71076 0x24415486b50e42 0x7f410080ab110f 0x222618183890716)) (q (w 0x2212445c377013d 0x1a1c327863f1106 0x1a0432686510fee 0x222408083049107) (w 0x1a1c1ba88828203 0x19bc30f81009107 0x1e4c09783468203 0x8f40fe87ae910b)))) (q (q (q (w 0x2ec11e8332911b 0xbe404f821901c2 0x1e4c3f083770492 0xd8c4058101069a) (w 0x1d1c301888504d2 0x9541a98749106e 0x206c2ea85dd0832 0x170c42083751072)) (q (w 0x50406146038fee 0xbe404f84e5046e 0x1e4c3f08377025e 0x404442834d04d6) (w 0x1d2441c88370e8e 0x4062e1825506a6 0x4040a0c3631015 0x20ec31685590352))) (q (q (w 0x16241ba85370c9e 0x1fdc2e1864d1082 0x16c431f862f0ca2 0x193c41d86030c22) (w 0x206c2ea85dd0832 0x176c41f864d1072 0x18fc31786511106 0x2212080c6870d02)) (q (w 0x177420c810104ce 0x20e440d88830baa 0x1a9a080c6810c5e 0x1bfc301c0050d52) (w 0x107c182840501fe 0x6c430f865b0cba 0x155c33786730386 0x173429b85890ab2))))) (q (q (q (q (w 0x4bc3c946a7869e 0x19cc20c84e709ca 0x182c2e185d90ba6 0xa6415087af0b56) (w 0x18b441c881b0712 0x1f24353883f069e 0x1fdc32688410202 0xd4c327883b0ca2)) (q (w 0x20dc340863f0d0e 0x1842080c7471032 0x862441c4650592 0x22161208243033a) (w 0x502447c5c30cdd 0x1be2080c6870202 0x14202869d0e3e 0x224e16882f09123))) (q (q (w 0x1a7244ac1c1107d 0x1fda34ec0050d3e 0x1c8c35b469f86e6 0x225e00280910d32) (w 0xb2412180bb0c25 0x6e42ac48998b56 0x18f244ec5371137 0xc9c1cb447988f2)) (q (w 0x22860398274913f 0x20f4451c4650a5d 0x22961c5816702e6 0x1062453c1730715) (w 0x1562454c4ef09ea 0x6f417748ab8b9a 0x19441b98684915b 0xb240328240915f)))) (q (q (q (w 0x22ce2ed85609163 0x158243bc64910ed 0x221245ac5db03ce 0xdb4163809f00ca) (w 0x7f41814885865a 0x6040c9809e916f 0x1fdc44987e09173 0x1f242b088949177)) (q (w 0x6a431582bd0bf2 0x22f6160839a912b 0xd441a687c91016 0x27a45dc7e11176) (w 0xd0c3c98155030e 0x18bc45fc7491072 0x15b40fa888c9183 0x184c2e1866f0c36))) (q (q (w 0x223632480bf016e 0x6d441f88b30f91 0x862459c1a9037a 0x49c19748c38342) (w 0x1ebc461823d0476 0x27c0aa83491166 0xe3c0d48299111a 0x2304405834d05de)) (q (w 0x18bc33d88bb02ce 0x178c3a488390c56 0x4042f588410bde 0x1f8445787f705a2) (w 0x22361a682f0824f 0x22ce16883631016 0x1fdc45981270d09 0x9d2093c7e1115e)))))) (q (q (q (q (q (w 0x9413a40b18162 0x6245dc74900da 0x23061a481a70262 0x92400c81310685) (w 0x27c45d805f1182 0x1d2441c881b0162 0x7043e4862f0c56 0x21ec3e440b185de)) (q (w 0x8dc11780b106a2 0xbba058c5ab107e 0x27a117c3510382 0x9d41cd81550166) (w 0x1e400c40b38686 0x4c409982490832 0x206c1a1834104ea 0x1f2431787491072))) (q (q (w 0x30a03cc2d1045e 0x27c3c9818300e6 0x1f243a4883900f2 0x2cc19782d1045e) (w 0x7d411c822f0f92 0x20fc29b856d0162 0x19243a488390b56 0x18bc3fb87e105a2)) (q (w 0x1a5c390871280f3 0x6d421180050ba2 0x19bc17786710376 0x6d417740b1869a) (w 0x2cc3e483510307 0x14f429f80b11016 0xc1c2b680ff0c36 0x1ebc2d881fd0a9e)))) (q (q (q (w 0x20e440c874700f2 0xb4442086490e92 0x20ec31787f70fc2 0x22fc1cd40798c9e) (w 0x6a4177834d1016 0x1fdc3f082d100f2 0x63404f40798c5e 0x178c03c86848163)) (q (w 0x22bc2f585e90bde 0x49c2fb85fd0bf6 0x22cc3fb40798202 0x1e645787e100f2) (w 0xc141c581491111 0x1cc04f40b38c92 0x76413a879306ee 0x49e3a488390f92))) (q (q (w 0x8de04886a90d7d 0xf3c0a480ab0de6 0xd3c353838b0712 0x20643a38305024e) (w 0x49e1a98649106e 0x22942fdc0e90ee9 0x2282353c67109ce 0xd3c3e4879303b2)) (q (w 0x187c1bb809f0d4e 0x15ac2b68201024e 0x17dc2d5883f0a6e 0x1ebc3a488390bfa) (w 0xd4c2f7864910ee 0x49e2f185eb1082 0x170c0a284e70cd9 0x9bc13a80b7066e))))) (q (q (q (q (w 0x1e4c0ec8073047a 0xb24353834f0f92 0x15b40fa8377013e 0x1d2441c861f0c46) (w 0x19ca19bc3530c92 0x184c45285c309ce 0x8f419580bb0eea 0x14dc45545f78476)) (q (w 0x1a9e0d481e1107e 0x1b407b801b0009 0x8f42fb832b0eea 0x1a6c34c86a70476) (w 0xa6405580910d6e 0xe2c1c480b30292 0x1d2441b88190e8e 0x7fc10081f5060a))) (q (q (w 0x6200dc6490606 0x174137824901b2 0xaf404f823d00e6 0x1f243c9837703b2) (w 0xc0c0fa801b069e 0x21dc3d78127066e 0x178c3a488391036 0x17ac420864906a6)) (q (w 0x1a9c3e4401b8bde 0x210412082391102 0x6e00d814080bb 0x14dc12185ab107d) (w 0x7d410c856d039e 0x1fdc324874900ba 0x188c183405d9082 0x46a059c6490ada)))) (q (q (q (w 0xcac3ba80fd095e 0x1fdc0b380b700ba 0x22a445141278592 0x12bc08d8173107a) (w 0x20ec41c881b01fa 0x194195805c8283 0x5043ba405d8592 0x227c405812700ba)) (q (w 0x1763fb883b0592 0x49e3c9812b0685 0x506163817d0739 0x20e402e8127013d) (w 0x158202ec62f0e92 0x17f42fc821f0352 0x3f42fd41278532 0x1743d781fd0166))) (q (q (w 0x6c342864f1076 0x1fdc2f485ef0bc6 0x4042f58841115e 0xda4442401b80f2) (w 0x504058839c80bb 0x1e6163832d00ba 0x20e403c85910f5d 0x1e62c388410e92)) (q (w 0x17ac00d85911081 0x224c3fb40b18202 0xcac3f0834d064a 0x1e440580b10f5e) (w 0x4042f785eb0036 0x27c0998348866f 0x10bc03288c30832 0x158c2b082430476))))))) (q (q (q (q (q (q (w 0xd3417781a9112a 0x18ac3a488391036 0x3a43f082d10c5e 0x17bc328867b0fee) (w 0x90a2fbc5eb0bd2 0x1a7a2fdc2ef0352 0xbe233dc34d1126 0x1f840f0869b85ba)) (q (w 0x161c2fb86850cf6 0x202c19b80b10f5e 0x162441f85ef00f2 0x6c08085eb1082) (w 0x1e623884968037 0x184a058c4af1075 0x176c1618275016a 0xcde0fe856c8203))) (q (q (w 0x43a2fbc4710935 0x15f2087c15d019e 0x127233dc5410b42 0x1c8c37b469f88e2) (w 0x1a9e04884050d6e 0x1faa354c161026d 0x64443046bf8b52 0x35c00c487b9026)) (q (w 0x221631b847e9103 0x8f2444c3c10abe 0x1f0a44ac1dd0b5a 0x126a44fc2bd058e) (w 0x151444048a58c9e 0x22a616f82f89103 0x27a455c1cf05f1 0x82c12048af8566)))) (q (q (q (w 0x56404f48b38566 0xc5a144c2891177 0xd8404f48bf8c5e 0x9c421b807c86c3) (w 0xb44179443784de 0xeac1d683f29183 0x194434148c58032 0x16242ad48c786d2)) (q (w 0xb9418a48c98a6e 0xf042b148cb840e 0xae40ec8242919b 0x23463148342919f) (w 0x234e1e886530939 0x1bc246ac6630691 0x83c11f46f18e32 0x23662e1860c91af))) (q (q (w 0x157a46dc1d305f1 0x193c24e48dd8a82 0x74411f48df88e2 0x238e147809e91c3) (w 0x239615e81dd0485 0x27a473c24904e1 0xd7418948e98416 0x9040ce824291d7)) (q (w 0xdac1b6809e91db 0xd3c2e6867291df 0x82c1b7830e91e3 0x23d61b9831291e7) (w 0x238a47bc2ad013d 0x5541a1834702b2 0xd861af836082b3 0x1a12471c249068d))))) (q (q (q (q (w 0x222a47cc50b0c9e 0xdbc1a0488b86ea 0x1bde37b840491f7 0x1d9247ec5450ac1) (w 0x176c2b348ff81de 0x240e1e0890183ba 0x233a482c3c10abd 0x91c47d48cf864e)) (q (w 0x4ac1b8834291f7 0x19c2483c8fb013e 0xad430849098c3e 0x2a41f0490b8bde) (w 0x664101490d87c6 0x169c1e9490f843a 0x14dc2ac491187ae 0x2f4145809e9227))) (q (q (w 0xb2c15b809e8517 0x15ec3188682922b 0x1841e183f2922f 0x174c2a1855e80c3) (w 0x246e15a809e9233 0x15ea48ec34f0cdd 0x1a0a48fc5e70a8e 0x42424d492186c6)) (q (w 0x78c1e385628213 0xf042cf85629247 0xf1423f49258a82 0x1aec38c86e0924f) (w 0xd6e048835b0dc3 0xe72494c3290d35 0x24ae0c682c5065a 0x24b606584dd026d)))) (q (q (q (w 0x7ca497c35105dd 0xd0a0f7c1ef0016 0x4da0f9c2e306ba 0x186c337493182ba) (w 0xec18349338ab2 0x192445b49358072 0xf442cf8580916f 0xc5249bc5410ca6)) (q (w 0x3d408d49398216 0x15425b811c9277 0x24fe03d8274927b 0x1c2c20286a30df5) (w 0x1bee1e285648d47 0x184a385c2070621 0x16842b049418b5e 0x42c19283129287))) (q (q (w 0x251e320886a928b 0x87a4a4c0550241 0x42c24e494b83ea 0x1be637c8404929b) (w 0xc524a7c6451009 0x16742b04951821a 0x78419382f892a7 0xefc2d4855e92ab)) (q (w 0x14cc213847e92af 0x3bc3d044278c66 0x256e150838e92b3 0x2424aec5370ad5) (w 0xabc04f46b78d6e 0xf342b7495f857e 0x3f4325830492c3 0x3e407b889692c7)))))) (q (q (q (q (q (w 0x259e168892e92cb 0x7ca4b4c62f05f1 0xa4c45d496b8cca 0xf9245dc3150626) (w 0xb44183496d88a2 0x1bfe37f840492df 0x18f24b8c34d102d 0x15ea4b9c64d0a92)) (q (w 0x1aba4bac64d0bd6 0x1a412046af8e3e 0x25e61a9830292ef 0x1212374c71f0dd1) (w 0x1a5c002497b8c42 0x13f424246978e42 0x2424178497d88d6 0x26060d488c092ff))) (q (q (w 0x9ba4c1c249034d 0x94a4c2c1cd0492 0x150c2fa45bd8b7a 0x15044ba49878a82) (w 0x262e30c82f09313 0x26361a889090305 0x18424c7c3630735 0x25fa4c8c44b088a)) (q (w 0x2656273899386a2 0x174c4cbc5430ac1 0x1a1a4cdc5ab1333 0x30a343c6890c52) (w 0xdec04f468980ca 0xac03f499d86f2 0x22be16288ae933f 0x1d224d0c2d105dd)))) (q (q (q (w 0xfba4d1c72f0b36 0x183a4d2c3ab075a 0x1a44292850f122a 0x26a61b18686934f) (w 0x26ae0e081b50f71 0xd961b38365013d 0xc5e1a980f5062d 0x10b6216842907dd)) (q (w 0x184c21985bb0831 0x41c47445bb8c22 0xfd2474c3130622 0x59c1cd49ad808e) (w 0x168c2f58610935f 0x16ee4d285ba9363 0xc0a4d2c693073d 0x19143fe49b385a2))) (q (q (w 0xb4445b49b58c86 0xd1431a833e936f 0xd162f58916867f 0x1aea48bc2ff0911) (w 0x1b8404846bb8e32 0x1c8c36546e186b2 0x1264316849e8d97 0x112422285308933)) (q (w 0x1ad439086c6893f 0x1a3c1cd46c78122 0xba42de86829373 0x4ac19f83430c5e) (w 0xd8c15b868f122a 0x26ee4c782b78cc6 0x26f63b381bd0efd 0xd024dfc5e90d05))))) (q (q (q (q (w 0x27061718665049a 0xb8c0208043061d 0x271608584989387 0x10c3b186510631) (w 0xc8c1cc49c78082 0x1a2421a899e9393 0x92e12581a6886b 0xd02344c6650681)) (q (w 0xac404f499f8492 0x17fc34342b18586 0x14a22ffc50f0a5e 0x272e285845f097e) (w 0x27362ac862305e5 0x1bd439087130ba1 0x188c2ac45d1880a 0x1c4e318857c8deb))) (q (q (w 0x882144c0bd0511 0x1a4c1cd49cf83fa 0x1a6634c800493a3 0x1a724e9c0fd060d) (w 0x275616a82d30376 0x19444ebc6630d15 0x276e347898e93b3 0x15ea35dc6bb0121)) (q (w 0x14b24eec65307a2 0x278634889df8a16 0x27a4f1c5370ad9 0x10408749e588c2) (w 0x24b609f892c821f 0xf522dec2910b79 0x112c2fa43d5875a 0xf4e1d683d28beb)))) (q (q (q (w 0x14521ebc3ad07ad 0x112428b45158892 0x15361d8854c8a2f 0x8621e4c3ab0791) (w 0x10c10a42198086 0x85e0218216842b 0x442461c28d1185 0x111423341118082)) (q (w 0x1b601f806c88cf 0x236a035c03f00d5 0x112c14548db85be 0x27661b989d88517) (w 0x40a4c3c44b130d 0x10f422a41038072 0xf3e01e83ce88ab 0x16202bc03700ad))) (q (q (w 0xdc02d4059806e 0xee61d183b880b7 0x14021ddc3a30775 0x110428145018882) (w 0x114e21e84528a07 0x11ba2f2c4430bc9 0xec101446f874e 0x22ce19088b28407)) (q (w 0x23ca472c5ab11c9 0xb8c47d48f385c6 0x24461d6891091f7 0x243a489c5891225) (w 0x1324030490f806e 0x276e16089da80c3 0x109a0a0c32d0281 0x163444e442789ea)))))))) (q (q (q (q (q (q (q (w 0x22061d88880913b 0xada0acc09b02b1 0x192c43a42b78582 0x241e171890690eb) (w 0x16ea4b2c03912c9 0xc9447445bb9322 0x26ee4ed89ba91d3 0x124d3c449134d)) (q (w 0x1a9400246a18d42 0x1a9635c8090800b 0x24235ac6b50121 0x1bf420240918d7a) (w 0x11be383846e880b 0x1a6235ac7210d69 0x1c8c37b46998e46 0x1af638f86ee8d73))) (q (q (w 0x1b4a361c71f0d85 0x1c6435046d38e3e 0x1bbe38887048d43 0x242002c7110009) (w 0x1c4420240918e22 0x1ace37286b2880b 0x1b5a367c6e50d9d 0x1b9436f46d78dca)) (q (w 0x1b8e37286e28dbf 0x621d8c3b10031 0x102400c43ab8756 0xebe1d780188813) (w 0x621d0c3a10031 0x104c00c43ad875a 0x1b9640f80188827 0x6237bc8210031)))) (q (q (q (w 0x1f1c00c46fd9036 0x1c1e3d680188e0b 0x62388c8350031 0x1e4400c4719905a) (w 0x1c8641880188e3f 0x62391c8250031 0x202400c47918fbe 0x1f1e3fa80188f5b)) (q (w 0x623b9c7730031 0x5420c40199052 0x360068418802b 0x106200bc0170831) (w 0xe941e744198e8a 0x1d3c37b43cf887e 0xf5622383d48def 0xf5a1e9c44707a5))) (q (q (w 0x10c46143d7888e 0xe863a183a08e8b 0x1b921d6c0450759 0x1d3c20c46e58e9a) (w 0x1d3e22389108833 0x1c1237ec7490df9 0x1cbc38347058e66 0x1c463b187108e0f)) (q (w 0x1c7a38cc75b0e31 0x1d7c390471f8e56 0x1c8e3a987228e43 0x1eb2395c7370f21) (w 0x1cec3e347338e7e 0x1c9e39387728f23 0x56200cc7570031 0x1a3c4dd40998132))))) (q (q (q (q (w 0x1761b5805c82b3 0x176c00b800d03e1 0x1dce139826f0baa 0x1b2437c85cb0391) (w 0x1f2364c6970d3a 0x4d4209402d805a 0x15fc315858280fb 0x1f417583468aff)) (q (w 0xc122c1c6670826 0x6f43ce47ad85a2 0xba41a347c78f0a 0x137433385830fbf) (w 0x27c095833e89bb 0x18bc468458386c2 0xabc15f85828feb 0x206e33183409013))) (q (q (w 0xd0a40fc2e306e6 0xc62410c66700fa 0xb5434e48258c56 0x199c0f9482985a6) (w 0xba4209482d825e 0xdcc46a483185d6 0x150c31e483585c6 0x126c32983d49187)) (q (w 0x12c43ba48d18932 0x12dc41e48d5896a 0x1dea488c8d50efa 0x1dd24ddc4ab096e) (w 0x210a058c9bb0162 0x1db24ddc783096e 0x13924edc7f7096e 0x12bc3be49e78cce)))) (q (q (q (w 0x21923bec87110b2 0x1c8a4f4c783096a 0x212a4f5c727095e 0x27424f6c8390962) (w 0x1a2400b49d18582 0x1a3430946898492 0x1cc13749ef88ca 0x19342f8857a93e3)) (q (w 0x27d60dc822493e7 0x27de0fb81ab0441 0x1a124fcc1f712c9 0x7e44fc49fb89f6) (w 0x5c00a871e93f3 0x54006873293fb 0x3439549ff802e 0x482500c017002a))) (q (q (w 0xbe2501c04f02e2 0x5cc3cd4a0585b6 0x28063f28a00940f 0x282629b858d0ab1) (w 0x282e01c80370239 0x27fa4fec00d13f9 0x3d418c49ff901e 0x14d40fa857c941b)) (q (w 0x157a507c559043e 0x1b521dfc3bf0b3e 0x5438346ef8dde 0x28463d9800d002e) (w 0x284e21e84410a41 0x28561d783b10c79 0x285e01c8037023d 0x1c9a50cc0550441)))))) (q (q (q (q (q (w 0x88a50dc0d901d6 0x46a50ec21f003a 0xc6c17c4a1f829e 0x20a437c4a2185b6) (w 0x28960b9838e9447 0xc42513c3b30ac9 0x28a616d831b06d2 0x6641114a2b8ca2)) (q (w 0x5a41c54199844a 0x28be2a28564945b 0x87a518c16f0d49 0x24520d5c1ab03ee) (w 0x1ce22ffc39b0bfe 0x3643c34a33926a 0x7ac0f381d70e0a 0x28de02a83e4946b))) (q (q (w 0xf8a351c6a309d9 0x3e408f4a3980aa 0x1a344344a3b82d6 0x5bc1c74a3d90c2) (w 0x2ac0904a3f854e 0x290e36e82aa9483 0x1a6436e82ab0331 0xbe20ccc6b70122)) (q (w 0x8442be41e783ce 0x2892522c6550a92 0x1e3c3534a478542 0x14ec34e4a498e52) (w 0x197c340453b8df2 0x18842b74a4b8bd2 0x293e0e58220949b 0x2742528c3531179)))) (q (q (q (w 0xb6431349d186a6 0x295615f88a094a7 0x216245ac5411169 0x1a1a52bc83d07a2) (w 0xfa43044a5986a6 0x43423b88d287d3 0x1e2c075879088ef 0xa5614a821494b7)) (q (w 0x88a44dc5cd1135 0x19444df4a5d83fa 0x297e332868d06e6 0xc22530c50b00f1) (w 0xb6434c4a6381fa 0x143c4f242d785ae 0x8524f2c52d0a66 0xc41e441a38346))) (q (q (w 0x23aa532c47f0793 0x76434d48eb85c6 0x246e164891a94cf 0xd0a534c1a104a5) (w 0x267a535c2eb025a 0x714179499f85d2 0x29a61468a6894db 0xf3a22bc4570871)) (q (w 0x40a537c6990dda 0xc0c350814f0d8a 0x5b41c54a71860e 0x15042c04a7386ae) (w 0x7540f4841494eb 0x29de0178562882b 0x15aa53cc1730719 0x6f45044a7b879a))))) (q (q (q (q (w 0x29f62a3863c9413 0x126253fc6210ad5 0x11c423f449981ea 0x2a0e1db88289503) (w 0x1ac635a86b100dd 0xc62542c4fb0a41 0x2a1e17286550422 0x19b2544c34f0711)) (q (w 0x13ec03c4a8b8c36 0x9c017823e951b 0xe2c18b811e951f 0xbd44ea82f0862f) (w 0x2a461e0856693ab 0x155a549c1a905e9 0x1bd41774a959516 0x2a6641482f0952f))) (q (q (w 0x186c2ab4a9b8d4a 0x13fc27e86a6953b 0xa9c0ba838e89fb 0xd540ba86a6953f) (w 0x2a861c4838f14e6 0x108c551c4e90df1 0x19c2552c6710cde 0x2aa62748aa78cba)) (q (w 0x1222553caa71541 0x18941834aab8c4a 0x3f425683cd0912 0x87408e4aad8c92) (w 0x7e40fb8896843b 0x7e6386850083ef 0x1a9a386c3cd0915 0x173c154489789d6)))) (q (q (q (w 0x19cc32d865d0d4e 0x2abe35a86d90ce2 0x2ac632d85c90cdd 0x13a427586ff0552) (w 0x8dc35a86d9155e 0x182a36cc35506ae 0xf342424aaf857a 0x2ad630f89629567)) (q (w 0x148255bca4d0909 0x1a0a55cc0a9014a 0x17ac326868102ca 0x13a42758aa09577) (w 0x196c2e78aa6957b 0x2ac455e86710ce6 0x142c3468680954f 0x2a7654e866e957b))) (q (q (w 0xeea4c4c59d1311 0x7742b04abf803e 0x27a560c5410bb6 0xaf449f4ac382f2) (w 0x179c2a3857c958b 0x179c2a389dc958f 0x2b0e0c38ac293bb 0xaa245ac59d1169)) (q (w 0x6cc34e4ac98382 0x2b260de8ac89597 0x2b3617786230ab5 0x15b2567c6231159) (w 0x1a92568c27b04ee 0x148c28e80af02a6 0x54c2904ad384f2 0x235e19288d695ab))))))) (q (q (q (q (q (q (w 0x2b5e2f9836b0d05 0x1a5e34b86e70771 0x19ba373c5e9118d 0x17344978ad98c3e) (w 0x193456b4adb8382 0x195c25e869e95af 0x14e429d4add8216 0x70437a892e8a73)) (q (w 0x1714337453b8b9a 0xb541794adf8cb6 0x8741834ae1837a 0x5400680f2843b) (w 0x22a60eb88a895c7 0x2b961478293034d 0x12ce02a84b30241 0x27f2187c8bf061d))) (q (q (w 0xb741a147978f2e 0x7441d68580917f 0x25424fec54103c6 0x2e411f495185ce) (w 0xb941d640b98476 0x2ba6013812895cf 0x2bae17282110629 0x2bb628386610d09)) (q (w 0x442025c04b0241 0x5cc259411182ba 0x112c224868095df 0x2bce2f7868295e3) (w 0xa3c1294af586d6 0x11fc06e83aa851f 0x2be6561839495ef 0x22aa57dc70108a5)))) (q (q (q (w 0x78c12148ab85be 0x5744b5825295fb 0xae4162809f0b06 0xc44105820715f2) (w 0x576171835d0626 0x1222088c0cf0221 0xb943854583949a 0x82c1bc83108e17)) (q (w 0x25ae088883486f3 0x293602080430629 0x2be633183730d05 0x1dac57fc34d0edd) (w 0xc540b183109603 0x2c0e22883e682c7 0x2582582cadf1549 0x15f24b0c58b0a6e))) (q (q (w 0xec2583c5490412 0x2c2623f80310192 0xb8c105836f0621 0x2e4036823e86df) (w 0x25403688b29617 0xf4e02283d2961b 0xacc58680290475 0x29d2159c8b30416)) (q (w 0x36c39548b38b42 0x195c0884a7581da 0xd741718310961b 0x83c32a88b2961f) (w 0x2c4e31585609623 0xd1a53fca7f0911 0x2420b8821051e 0x4d609a82eb0026))))) (q (q (q (q (w 0xa3e24a848f07e1 0x30c21c813b026d 0xa413182690686 0xa603880090066) (w 0x4ee29b858b0ab1 0x1c42247c34d12fd 0x5642b8017002a 0x162e1db81c50ab5)) (q (w 0x208627784f5002d 0x1aa58ac61d0cdd 0x9341a34b178176 0x2c6e0d082169633) (w 0x5642b800d0029 0xf5a1eac04507a9 0x1143a743d7808a 0xb6218802c8e9f))) (q (q (w 0x286a218c54713e5 0x168c4ee49f381c2 0x254632b895093bb 0x255a04cc0930131) (w 0x15041df49578bb2 0x254e2a08952877f 0x2af24a6c6571299 0x19441bc4a1b8c9e)) (q (w 0x2af63478af486f3 0xd1209ac6670269 0x177456243458c9a 0xace19082b2958b) (w 0x22ea4fec5a113f9 0xba434448bb949a 0x29263ca8a488d13 0x2b0234bc3a30d2d)))) (q (q (q (w 0xc840ae4ac18b3a 0x2bd631b8b0882bb 0x279253fc64714fd 0x192c531449f893e) (w 0x7de01d81f693cb 0x13f2439c64b10e5 0x1a4c2ff44fd8882 0x298e5098ad28bff)) (q (w 0x15fa36cc3810db1 0x15fa569c4470896 0x4d2584c043008a 0x4bc4f34135801e) (w 0x17542f385c093cf 0x16644fa4b1d849a 0x15240e689828b33 0x1b1c0bb498385d2))) (q (q (w 0x1b1e191831282ef 0x19ca4fac34d05e9 0x2c862e58b1f89d6 0x27d2591c61f05dd) (w 0x163444d4b25837a 0x2ca60978342964f 0x26fa3efc6650fbd 0x18c434249bf8cbe)) (q (w 0xe6416588ee9657 0x24438d4b2d873e 0x5c4027811e965f 0x2cc603b8274809f) (w 0x2cce39d87fb02b1 0x2cd634785e90d0d 0x1f7a59bc35115b5 0x6fc4144b3984a2)))))) (q (q (q (q (q (w 0xbc417a8ab1154a 0x2cce59988049677 0x2cca59dc3511675 0x10ac3054b3d8272) (w 0x198c55e4b3f8c22 0x2cf43fa88051683 0x2ccc3fd873b1586 0x2d0e31a8abc967b)) (q (w 0x2ccc0c383611679 0x296a599c73b0ff6 0xcfa52dc2f905be 0xd8c40d435f86be) (w 0x2cf605381209037 0x4bc333883111c5 0x25b6029896c91c7 0x5a5a2c6150cdd))) (q (q (w 0x17743b94b478bbe 0x57c04f477384e6 0x5c2a587df15ca 0x7344c289f100f6) (w 0x4400588e305d2 0x9b42e049f18492 0x241c1be8ae5052e 0x152c3ef866502be)) (q (w 0x1cc00b83611116 0x2c47182e900f6 0x258a136c2490022 0x175c5a3429785a2) (w 0x1f7c27c801695cb 0x4400588e3028a 0x177c37d47df8492 0x27c43b946fb83aa)))) (q (q (q (w 0x2c47182b113e3 0xd1c0af826d0022 0x2d1e17482490682 0x9b4077828913e1) (w 0x4400588e30492 0x1f7c19c8b4693e3 0x9b6077826d13e2 0x444c282bb11ed)) (q (w 0xce407787728673 0x1ec124833f0256 0x2c471826d0d12 0xcfc09582b10022) (w 0x9b6124801104da 0xc0a19cc2091305 0xc02344c6230c2e 0x1fb2180c3090c32))) (q (q (w 0x27a184c867037a 0x1e5a3b9c16306de 0x238e3f287df81de 0x193457848f7869a) (w 0x18044c1c8570cc6 0x27410d821515a6 0x153c2f0824910a6 0x23da4c2c411080e)) (q (w 0x23de2078411080e 0x187c18149f18cde 0x1a2c407835313e2 0x112c331868f0c9a) (w 0x2b4c0fa86450892 0x112c222861110ae 0x99c4c287b30b4a 0x1044203854f0bc2))))) (q (q (q (q (w 0x26163fd88530b86 0x176c2ce8a6915a5 0x276442b4a698822 0x11242258985168f) (w 0x26164298a69109e 0x29a6224844b168d 0x2d2616c80f7060d 0x215c224844b1351)) (q (w 0xaa25a5c6011353 0xe2c1c482770156 0x1a1c36f83530606 0x187c32e88570dfe) (w 0xed447b866f15be 0x86c2d788390aae 0x207421d84490896 0x19242c3853704aa))) (q (q (w 0x37407886f68dbf 0x3f44f98796969b 0xd4c3278301108e 0x215c331868715e2) (w 0x1ecc0fe8a090fca 0x1fec5a5880f0dbe 0x101c225860114d2 0x170c20784110892)) (q (w 0x176c4278249130a 0x1ae013806a8dbf 0xd344c2cad905e1 0x2d3e30f82f095e3) (w 0x23dc5a689850fc9 0x23de12485c3101e 0x23dc5a6c68f10ad 0x99e13386df1322)))) (q (q (q (w 0x1b7e2d582c71321 0x1ac247bcb4d1351 0x52c1aa81b7084a 0x98433987fb0146) (w 0x27641c7838904be 0x112422582a110ae 0x28e1a7874b0876 0x1a1c3468aa71095)) (q (w 0x1d2c21d84490896 0xe22212c34f103a 0x215c21286b186a6 0x29cc44b4425869e) (w 0x215c32e868d1096 0x1844339866f1562 0x109414c829d054a 0x1d2c21d84450896))) (q (q (w 0x1ecc2d5834f103a 0x2d1c3fd40a38146 0x178447b880f0146 0x101c22582670f9a) (w 0x9142e184110892 0x99e2d28ad2848b 0x244a212c91310a5 0x1a1c42b48978352)) (q (w 0x112c1c48b4786a6 0x2d4e1a78b518892 0x1b7c4c8880f0532 0xa9435b4b558b56) (w 0x2d5e55386b9053a 0x211c3fd887509d6 0x193c328884b10de 0x139c42b865d0d1a))))))))) (q (q (q (q (q (q (q (q (w 0x10ec339866f1562 0x18b42e1881d0e96 0x203a437c34f16aa 0x21be5aa886f169a) (w 0x1de243acb4d0dbd 0x28a5aac84b114e 0x27641c487fb04ae 0x196434582ef06a6)) (q (w 0x112c33788570c3e 0xd3c43785c30892 0x101c2f08875101e 0x275a051c7cd0822) (w 0x215c3468b5506a6 0x112c302823b0656 0xa645a842578892 0x1f9412b86059322))) (q (q (w 0xd3c43785ab0146 0x101c2f08875101e 0x19ba051c7cd0822 0x6a42e182579646) (w 0xd3c05181e10fca 0x101c2f08875101e 0x2642051c7cd0822 0x1782114c22d0452)) (q (w 0x8b620884070a9e 0x213c1a785ab0c09 0x1782116c7cd045a 0x101c116880f0dbe) (w 0x83c3fd422d8822 0xc9c34d460590a6 0x1a9a437c1e10dbf 0x2a841aa8875854a)))) (q (q (q (w 0x13ac3fd830314e6 0x1974346884b13b2 0x2ac433988570c3e 0x112c1a78b450cde) (w 0x20743a5843b0892 0x7d440787cd0b86 0x28e051822d169a 0x190442b898910a5)) (q (w 0x28c3d9422d888e 0x1a3c578880e8147 0x299a4ebc5c310ae 0xcfc331837d063a) (w 0xb7404e809b068e 0x76436f813d06fb 0x4dc467837c8dbf 0x1b7c21b8009004a))) (q (q (w 0x103c04d809704de 0x9630082bd03b2 0x26e32086450c09 0x9144eb80250fc9) (w 0x862012c7b30146 0x8a404e8a051156 0x111430885a5044e 0x26ca0ecc2bd0896)) (q (w 0x7d422487fb168e 0x1f94534844b0136 0x28c3d9802503b2 0x26e09686f6804b) (w 0xba40d38631068d 0x1dc06d813d0dee 0x244c0d4826f0f2e 0xaf42e18411080e))))) (q (q (q (q (w 0x176c427826710a6 0x1ecc051840f004a 0x2a9c3fd4025848a 0x10ec346884b14d2) (w 0xd3c150881d0e96 0x203c166899110ae 0x25c2ed87cd11ee 0x25e012821b013a)) (q (w 0x1f7a051c94b15a5 0x25e209ec411080e 0x29a43fd834103fa 0x19044f8861f0cb2) (w 0x244c0de87e505ba 0x276410a41d9901e 0x214c4ba8ad30a92 0x1124225885703b2))) (q (q (w 0x9142e18447013a 0x9404b884f0436 0x213c2cb80a2813b 0xb043e681b9084a) (w 0x111422586110532 0x2745a6884f0b86 0x4f204bc025012e 0x2d2c04b409d881e)) (q (w 0x4f612a85e08147 0x170c4c181d910a5 0x213c04b8601048a 0x2d4a051c0250146) (w 0x26a440741d98542 0x28c2ed87cd03b2 0x9601280970c02 0x2ac427484eb1445)))) (q (q (q (w 0x10ec1a8898d0306 0xbd204bc81d0e96 0x7660da80a386a2 0x203a113c5cd1225) (w 0x36c3cb422991ee 0x10ec54c8b04848b 0x2cc2133c81d0e96 0x26c19f42cd83b6)) (q (w 0x26e13181d303ca 0x8da0f2c1fd0601 0xa64358437d82ea 0x112c346860f0d0e) (w 0x109601284450892 0x167441c8a7b10a5 0x16cc2e2884f0b52 0x215a21bc5870b6a))) (q (q (w 0x2c943d945e18d1a 0x8b4429884f0b4a 0x20a4177422d8c82 0x2c140de8acf0b16) (w 0x16742d1884f1072 0x212c40e874b0876 0x15418b46018b0e 0x195c3bc833502e6)) (q (w 0x7d40fe87fb15ba 0x16cc21b856d108e 0x16c42a785d10b6a 0x111c21d883913da) (w 0xd341bf8587103a 0x86c3f2884b045a 0x6f417a422d90a6 0x8b42d4884f062f)))))) (q (q (q (q (q (w 0x19bc27584e90c02 0x1f941a6884b091e 0x99a116c229013a 0x214c41c85370b16) (w 0x16ac2d285af109e 0x212c1a6822d0f66 0x8a42c3809d0fca 0x1f9412a834d169e)) (q (w 0x215a116c229013a 0xbd2133c34d084a 0x8b2212c121003a 0x8a404e87e504ce) (w 0x25c0268224845b 0x1ecc41c81b50542 0x2b6c42785ab0b52 0x99c425834d0b0e))) (q (q (w 0x2743f2822d0f9a 0x6d417a40978452 0x101c0718796813b 0xc52114c40f0822) (w 0x1784304422d820a 0x112c2228025012e 0x5cc1a7838e84cf 0x238a21bc7cd0532)) (q (w 0x203c16387b303b2 0x104420387cd086e 0x10de4258779081e 0x26c345833312d1) (w 0x1f94331879713b2 0x29e45128353069a 0xb0415e880f0d2a 0x104422484070896)))) (q (q (q (w 0x212c3bc8299081e 0x18243068267086e 0x112c2228025012e 0x134433840258452) (w 0x26e0d08214812f 0x8a619181850729 0x99e1888b0d061d 0x1572203c0ff0d31)) (q (w 0x1b411c440f8766 0x1436681c68823 0x71e35e83ce800b 0x10de32b82e31289) (w 0x10ee28e841d0a41 0x11160de861905e5 0xf9e2af83b307cd 0x2c72223c4bb10d9))) (q (q (w 0x27fc224c5470cca 0x1e343e184f309f2 0x138431e444b86a2 0x47c0b581988abb) (w 0xba43c84199809e 0x30412045e1819a 0xc423f40c18176 0x18061a6878c8063)) (q (w 0x18161a683510f85 0x9be03d802f04dd 0x25ca358c3510fad 0x205236fc66305d2) (w 0x176c48246f7869a 0x9443e474b8a82 0x27e012809e8ef3 0xd8202ec02500b9))))) (q (q (q (q (w 0x944834361804a 0x1f3601288b88f67 0x22ea3efc0251229 0x9415847e5804a) (w 0x1fee01288e88563 0xada0acc02502b1 0x9447742b7804a 0x2076012888a901f)) (q (w 0xa2241cc0251339 0x941b24289804a 0x5e012801686cb 0x257a404c0251011) (w 0x940064847804a 0x17fe01285fe801b 0x2b0a425c0251235 0x940ae484f804a))) (q (q (w 0x214e0128ae282bb 0x2082136c02504d9 0x945964821804a 0x21f60128ae490af) (w 0x1dca445c025115d 0x11c42234025804a 0x2a6a457c4f70ee7 0x170c2b048b9837e)) (q (w 0x148c26885029177 0x1e64323879e8a07 0x238e2f5857c919f 0x22ea10ac19d0429) (w 0x9e454d48bb8352 0x23be0a7811e91d3 0x27a24fc779093d 0x1a0c28987798bde)))) (q (q (q (w 0x127247bc8390d0a 0x21a224ec041008a 0x25c41784907888a 0x111440949158c32) (w 0x150444789049237 0x18f24a2c6150b3e 0x5c37e494b85c6 0x257e1a6898a8dfb)) (q (w 0xfcc1f780ed162d 0xf042cf84bb07a2 0x25ce331894a92d3 0x25e60d485c312a5) (w 0x1fc42a0847112e5 0x18fc4af88151022 0x19143218641122a 0x262e07a811e9307))) (q (q (w 0x246e4c1895f1235 0x186448d888d0f51 0x17ac2d186089237 0xf4c4c4885c9307) (w 0x22b6456885a9323 0x286a47ac2e311e9 0x9a440f499d8bd6 0xb2c23185ba84d3)) (q (w 0xf142ef85669353 0x15f446381a293af 0x15042f5859d0c7a 0x18f20d1cabd0d1e) (w 0x25a448349ed8a8a 0x190c42f8113128e 0x15044a549f18f42 0xd741718a0c9297))))))) (q (q (q (q (q (q (w 0x8840fa82770332 0x14ec2c58ae1044a 0x1544a58869037a 0x18fc4f888430b36) (w 0x1d8448d837f0c2e 0x251c4a788551066 0x11c408989e910ca 0x1c420ccc64310be)) (q (w 0x27040f483c5048a 0x157c136835d105a 0x219635885db0ac2 0x219417789790cdd) (w 0x246c30a86190b3a 0x241c3d08947129e 0x68a0ccc1990c62 0x3439041a388e2))) (q (q (w 0x231a432c245002e 0x1f3a4a5c68f0bd6 0x26d41a8890504d2 0x25a44a289250b3e) (w 0x2642134c5410c86 0x44c31f82690346 0x68e32186411236 0x16a424e89a911ed)) (q (w 0x144423884bb088e 0x9a61b4868f0d0a 0x6d40b388bd0fa9 0x111e30c82f30966) (w 0x12ce12280170755 0x23de1e383c50832 0x1a3c13484471081 0x68c401885d06d2)))) (q (q (q (w 0x190c320891b0c7e 0x1ffa0d1c1990c8a 0x246c0d188631296 0x68e0cc86450c82) (w 0x19043cf894b0f15 0x66448d81a30c8a 0x9a64a589b48347 0x2ccc223c94b1235)) (q (w 0x25160cc86451236 0xb8c45e89c7109d 0x14ec3ea868f157a 0x200c43383690b2e) (w 0x190448d863f128a 0x68e0d181990c8a 0x66432284470f15 0x19040d1879f0346))) (q (q (w 0x111e00681ec8347 0x68a4a2c7c705dd 0x620ccc1990cc6 0x68e122800d002e) (w 0x3412280170e45 0xda44638aed0be2 0x190431f89b510ba 0x23e24b4c6910c86)) (q (w 0x9a442e497986c6 0x109e25c842690bb 0x167438883c714ed 0x11c431e82e705ca) (w 0x251c2a0894f0c7e 0x27a4d4c64310be 0x24de49b84610426 0x1542ce85d307cd))))) (q (q (q (q (w 0x5449b88430b36 0x14b4226850d0a0a 0x15044a787630a66 0x26ec321885f128e) (w 0x62c45784f7084e 0x217c25c86930226 0x246c4d487a10c86 0x1a444bc43e78332)) (q (w 0x1a4447c885c884f 0x6641f386430c82 0x228c04f485d9236 0x26d439d850b0f9a) (w 0x21741b4836d06d6 0x246c0cc83e70d22 0x13d44b4485d8c8a 0x6641f3885d084e))) (q (q (w 0xf9e1f386631236 0x111442d4427920e 0x198c47c44458c86 0xf9c2138691088a) (w 0x203a42ec91b0332 0x1cec28587cd1146 0xda41b58645136a 0x664213869110ba)) (q (w 0xeb403c47cd9236 0x12e4410800d048a 0x23e432f882189ea 0x18fc57684450a16) (w 0x17c434044458d22 0x142c27788210cbe 0x11141b489b51006 0x1a443e686410c8a)))) (q (q (q (w 0x18fc0cc83e7084e 0x198c4a541999236 0x19143d386410f76 0x6660cc87bd1236) (w 0x23da1f3c2e715cd 0xc8458744278cce 0x6644a3820f0c7e 0x158a222c94f122a)) (q (w 0xb8c18c47cd91ee 0x107c1f0485d86e6 0x245624a89d891f3 0x16942f5857f10ba) (w 0x21742488af49237 0x15fc2be82f10896 0x16942f58b09148a 0x205440887f1041e))) (q (q (w 0x1904321864512be 0x11140cc86190c7e 0x124631a894a8897 0x83c1b483210622) (w 0x19ba49bc1990c7e 0x185430c82ef1176 0x251e599878a9177 0x19142258445126e)) (q (w 0x5740218b0e926f 0xb1c1cb415d8642 0x200c1b483210d1e 0x112c49b86410c8a) (w 0x20420ccc4450332 0x286a222c643069a 0x17ac2bf444b8e26 0x13bc41047138b4a)))))) (q (q (q (q (q (w 0x16143a7857c9043 0x17ac2d2844a8e9f 0x62c27b89e08897 0x144434249378972) (w 0x25e607187a092d3 0x2ba4144802f0471 0x83c54749a980be 0x13ec34349c7864a)) (q (w 0x23da4ecc3530bc6 0x81c47048c39186 0x293441c87fa91c3 0x18e42f9874e8ff7) (w 0x83c19287fb013e 0x21e642588788e9f 0x27a4f0c2450e4d 0x144434049e9841a))) (q (q (w 0x169455749f18cc2 0x283606b83ac940b 0x286e1e381e90ac9 0x288e33085110d15) (w 0x27a24ac4950d15 0x19844b44a678a26 0x29a623189b092d3 0x29de192820f061d)) (q (w 0x22ce45983e70629 0x254418a82e50e21 0x22ee4b888ba862b 0x22ea4a8c34b0305) (w 0x22ca45dc59d0a82 0x22ce192820f138e 0xc5245dc8bb120d 0xc9410785a5138e)))) (q (q (q (w 0x22ec3de43158216 0x1e0c4a7863f062a 0xc56321885f0332 0x18fc18a832311d5) (w 0x190c42f894f0216 0x23d218ac1990f06 0x18fc2f58989122a 0x1db4321877b062a)) (q (w 0xbb419a81990c8a 0x2bfc17748bb8436 0x22ec4de81990c32 0x283245dc21b0332) (w 0xf9c31e8679150e 0x15040858add0936 0x1e2a33cc47101ce 0x19e43f848eb81c6))) (q (q (w 0x190c31f895f1022 0x241e45d83150c8a 0x251248ac34d05dd 0x251610d861901c6) (w 0x25144a7c0e30c01 0x267245dc9071176 0x5a483c8a50c66 0x26424a2c65f0cc2)) (q (w 0x6643bd86410992 0x22b418a88bb0c86 0x11163218619088a 0x1fc4085812511e9) (w 0x66431f895f0ede 0x111445d83150c8a 0x3400b89e0824b 0x19144a5876c888b))))) (q (q (q (q (w 0x22b60cc8315024a 0x22b645686630629 0xc5233cc4bd0cf1 0xc54331812504d2) (w 0x124624886c684d3 0x18fc1b482690216 0x9a64568125062a 0x9a40928645128d)) (q (w 0x1c1c06f8784824b 0x29dc09284c308ee 0xeb2134c10b150e 0x299c342447781ce) (w 0x1d3c03288788987 0x18fc53b89c3020e 0x4943da8325062a 0xdcc0cc86430ef6))) (q (q (w 0x18fc33c46c7862a 0x49418a81990ece 0xf8c48680568cf3 0x19bc58285550d5e) (w 0x2b741e582ef0b16 0x12c433c87b90b2a 0x185430c82690f5e 0x1ec40cc87670c2e)) (q (w 0xdcc1a681250f56 0xda42484057862a 0x1edc08580570f52 0xc540cc863f0ece) (w 0x246a02bc6c7024a 0x83c36383150c7e 0x23ac3b6405780ae 0x15e32280570332)))) (q (q (q (w 0x42c28584c1120d 0x190c0cc87670f6a 0x9a602b8125062a 0x9a4363820f0895) (w 0x9a631f831500ae 0x18cc1498109013d 0x267422588830d0e 0x142c2f585a50d1a)) (q (w 0x1db43d3873b0982 0x49402b8269136a 0x19140cc863f062a 0x426071879e80af) (w 0x15c0cc81258f02 0x3c450a40578c82 0x11cc4f3419981ba 0xd341a787be84d3))) (q (q (w 0xc5632a8aea8527 0x1caa248c34b0139 0xa3410b40df81be 0x9d210bc3190682) (w 0x6841a046158562 0xa941c741a18632 0x18661e687928c2f 0x68410b46798f3e)) (q (w 0x85e05281768343 0x2c6a357c2830ae1 0xd0418886c7851a 0x176c30a474f85c6) (w 0x1ebe070878c8c2b 0x19e63cc86790915 0x1c8e06a80e50e45 0x22b634c86d10405)))))))) (q (q (q (q (q (q (q (w 0xe24055829d02ed 0xaec04f41778716 0x22ee0e68239055a 0x23ae2d7884b11d9) (w 0x253238ac7150bc9 0x6821f3c63b07ce 0x181417a41a185c6 0x23b63e181b50c77)) (q (w 0x1e12057c0af0a41 0x38c3c4490781c6 0x108621086969237 0x1a5e1e085a907dd) (w 0x156a4a5c537164d 0x53c243494d959e 0x16bc23183f492bf 0xf042d683f29323))) (q (q (w 0x27f446b49bd80d2 0x235e10786550b42 0x11de46580d708ed 0x270e13684910fad) (w 0xa52057c0ab015d 0xa562c0857b033a 0xc024e3c2a11511 0xdf24f0c0390076)) (q (w 0x1b04081437d82da 0x239e0e988e68d83 0x12624f3c1fd13c5 0x16442b880b30796) (w 0x2c64122449983fa 0x11e2506c2eb025a 0x57c09b447985d6 0x299e07487d882bf)))) (q (q (q (w 0x57e1a0815f068d 0x9b423a80ed075d 0x29e6175873294ef 0x12942c983cd156d) (w 0x1b0e3618102894b 0x296e3c580d914b5 0x3640e781df0f21 0x2c4a52dc78b14b6)) (q (w 0x77c34d4a8783ba 0x35445580e10e3e 0x16244ae4aa78656 0x2abe0e08a9692bb) (w 0x2a0255bc1c11341 0x253c44943c98792 0x2ade1a58ab6929f 0x2542440c0e71101))) (q (q (w 0x21d4550495185a2 0x2d5a561ca731562 0x11c11e4a7394e6 0xb0c4504acf83ea) (w 0x2ac443a48a18f66 0x2b4e13f856c90eb 0x16622fac2910be9 0x9b44f945998542)) (q (w 0x27ce3b2834f0ed2 0x892570c5c50cd9 0x2362571c0550b36 0x7a430a48d98bc6) (w 0x23f60eb88fc95cb 0x1c7a573c16f0d6d 0x15aa0efc78503be 0x244a575c3a50752))))) (q (q (q (q (w 0x34c06f4aed8b86 0x37e5478b0a81a7 0x283650686650489 0x155a547c0550445) (w 0x28c257ac3a30752 0x3437e4a3182d2 0x5a457346fd848a 0x24e632b893895cf)) (q (w 0xbc201bc037042d 0xa3404d421785aa 0x178617185e08137 0x217247ac65111e9) (w 0x193c4f8485d8ca2 0x288e3278a2293e3 0x26ca069c0e101a5 0x15c3d649b380ae))) (q (q (w 0x1bee2a286fa8f5b 0x25ca3a5c59d0e95 0x191c4b049738ca2 0x2646033899092c3) (w 0x25ba42bc68f10ad 0x193c225496f80ae 0x1fee19287fa8897 0x279a45dc0111175)) (q (w 0x1c572458d8b1a 0x96526802493cf 0x26a2459c5a11165 0xea429c49a9800e) (w 0x129632384a48a73 0x2b0a014c0930051 0xd3c43a4a4d869e 0x79e16e81e690eb)))) (q (q (q (w 0x16323fdc6510ff5 0xb8c012458d8c92 0x22ce32a88b2804b 0xa224cc6490931) (w 0xa7443a40298816 0x77e45581de90eb 0x285600680171429 0x16fe2df81a50a99)) (q (w 0x2b0e32a820f0631 0x15ba38ec6d70e39 0x20fa572c03d0076 0x1c9a57fc58f0b12) (w 0x11fa584c0db01da 0x2c36332866711ee 0x39c1d786fb002d 0xcc1d54b1388e6))) (q (q (w 0x220644088cc8067 0x11ac2424b198b5a 0x36c1d54b1b89a2 0x1c7a58ec47f0062) (w 0xc457b4b2381e2 0x2aae555896295ef 0x2aaa593c5dd0c25 0xd344ea4aab81fa)) (q (w 0x2cb6333863c93ab 0x1bfa598c5d90abd 0x13a4599c5cf0b92 0x159c26788f6968b) (w 0x2d2e2ec8566968f 0x2bda5a6c2eb0759 0x1aa5a8c6370a92 0xf041f983ef0176)))))) (q (q (q (q (q (w 0x10ec57d852080d7 0x18c42a2819895f7 0x16b40f085630c56 0x7fc4b24b538782) (w 0x2d5618183050402 0x2c024a6c1bd1299 0x1c39349f393e6 0x16bc3084727801e)) (q (w 0x1fb41e887e69603 0x20a40d7892e96af 0x6fc17a41af8d3a 0x27ce1bf89f296b3) (w 0x7c2128c2510681 0x8140d34b5b805e 0x2d762e78672840b 0x98412f802100dd))) (q (q (w 0x208c3a886a68043 0x97e27186a880df 0x1a2a130c1731425 0x143c3bc46a98bd6) (w 0x1de634686850d06 0x287a037c84500dd 0xb0c5934a1f8296 0x287c1ad42c388ba)) (q (w 0x8613e8020964f 0x9f60b084e30a29 0x285620c82451429 0x1ffa5afc3350625) (w 0x8d41994b618d1a 0x2d8e1b98310846b 0x221a5b2c70f0a01 0x272a5b3c6a513aa)))) (q (q (q (w 0x192c55549cb8d1a 0x228e0c488a29557 0x1de632888390ef1 0x2bca4a0c4631281) (w 0xe22579c09f103a 0x2a2c2ac427784ee 0x1616c80049517 0x23025b4cb39002d)) (q (w 0x21f42b24b6b8376 0x2dbe1a5878896db 0x127a565c1c51595 0x22e44b3449f9216) (w 0x298625c8a609173 0x4ee2e681c10275 0x2dc637c865d1549 0x26764c4899d07a5))) (q (q (w 0x1c4a5b9c1d10475 0x23dc5984713841e 0x159c1e3806c9663 0x176c2d588e51132) (w 0x16bc481489983ba 0x131427b849e9207 0x277a24fc5af08be 0x18d434549df8972)) (q (w 0x265e2eb899696eb 0xe3c15286d9114d 0x20d25bbc34f02e6 0x23d40888a5f04a6) (w 0xa7459388a6906b 0x5cc1a7838f054a 0x27a42254b27896a 0x14a40ab83d508ca))))) (q (q (q (q (w 0x292c41089df1396 0x2294327849d14c2 0x112e25c850b08e2 0x12bc35d8b65090d) (w 0x20863cc879501fa 0x187432e89b51466 0x121a4e5c66f0c3e 0x12bc32e846b012e)) (q (w 0x25e3cc8a4901fa 0x26d428c89cb0b9e 0xe2c1aa83571562 0x1e2a4e5c0ef0c2e) (w 0x272e4e589df81de 0xff42e78b151041 0x25e3948ab1012e 0xff61aa829d1511))) (q (q (w 0x14042434097812e 0x121a280c61d0cba 0x19bc599846b09a2 0x8dc38785010ce2) (w 0x3bc04b446b8d76 0x5a40b789df0a32 0x221a04bc9b51396 0xe2c053835506ae)) (q (w 0x1e1a280c11f071e 0x25e04b882181de 0x25c4e5c34f1041 0xd5c45c40978896) (w 0xe3c152829d0716 0x211441187e713bf 0xe9c24449e98ea2 0x11042454a33874a)))) (q (q (q (w 0x28cc235c46b087e 0xa741c58a1706ae 0x3f4257838f054a 0x27a64da851913d2) (w 0x208c3f383fd1171 0x24d23a8c751108a 0xff4235873505a2 0x1d4407e84af1466)) (q (w 0x14644f4816902de 0x18942fd4751936a 0x54c08f8487008e 0xa9414e835b029e) (w 0x12bc1c7838b0532 0x2a640df89f48bf7 0x2a2413f86ae926b 0xf3449a8a31053a))) (q (q (w 0x1fdc4ce88030b1e 0x16ac2fd878b093e 0x1ff459b86631002 0x1fcc39c87f90fb2) (w 0xcbc4da87510e76 0x1efa2fdc37f0226 0xa4c2fd87c11126 0x2d2a04bc44b012e)) (q (w 0x97c1a445fb9186 0x17ea0d2c013034a 0x3bc0d2854d03c2 0x17ac238863d0b0e) (w 0x17a43428511142a 0x198c16e864f0d06 0x20bc4288b76834b 0x6942b6434990c6))))))) (q (q (q (q (q (q (w 0xd4c34185e305fe 0x11c416e863d0a6a 0xd2408d864f0cc6 0xd4c33186830bd6) (w 0xd3c3278a170716 0x3bc50341a58c8a 0x27ea0d2c1a50a9b 0xd4c36c80af0cc6)) (q (w 0x1f1439888a7144a 0x69441045fb8f96 0x218c2738b50834b 0x21842e685890ce6) (w 0x198c16e863d16a6 0x1abe238864f093a 0x12d43a8c0ef0f35 0x277a0d2c097034a))) (q (q (w 0x285c3f488271092 0x1c042c784529007 0x148436c86b515d6 0xa944018a130876) (w 0xff450b838f0692 0x22e221dc3570c8a 0x1fa441388490eaa 0x10ec0b7870182e6)) (q (w 0x1a142f185eb09f6 0xff41a983570d06 0x212449a8a308877 0x27841c587e9104e) (w 0x10ea45cc3fd114e 0x1f4221dc8b90cc6 0xfda21dc43b0bf6 0x68c033845d077a)))) (q (q (q (w 0x17bc2888513013e 0x198c34186850bd2 0x11c4327849d06a6 0x45c3d641a38b5e) (w 0x1fa40d181178716 0x10ec25184b51222 0x694149864f0226 0x5bc30b41a3812e)) (q (w 0x216407e846a834b 0x208a21dc8270eaa 0xe941d3846b8952 0x5cc5098a1716ee) (w 0x185e1ab8a2c8bf7 0xff40d285fb0875 0x1914089877d0c2e 0x3f40b985008877))) (q (q (w 0x1cc43e587cf0fa2 0x10ee089877d0876 0x10ec149c9cb0525 0x1ffa0d1c0970346) (w 0x1ce43fc87c1164e 0x66204bc0970346 0x198c16e81998dbe 0x68e3278471093a)) (q (w 0x1624509882b16ed 0x12745a98a170d5e 0x17ee16e84710c9e 0x1abe2218b2f0bc9) (w 0xd241ea85fb0ad5 0x14d434f81a30796 0x198c23882dd0c7a 0x2ac450b86af0c9e))))) (q (q (q (q (w 0x69432283fd0c2e 0x21345bb41a39276 0xd242a088611056 0x2dda2fdc58f0b2a) (w 0x1df641e8819106e 0x1eb62b682ff0235 0x1d5c3d681990691 0xb7431e85350c8a)) (q (w 0x193c50b866308e2 0x1d5e077878e8333 0x6643ab8a1316ed 0x1aa41ea4199942e) (w 0x662354c64f091a 0x68c25d877d0bf6 0x198c16e863d0d5e 0x1a34238864f142e))) (q (q (w 0x2ac430b83fd034a 0x1d420ccc68d0a9a 0x6663468199114e 0x2d44511842d1429) (w 0x12042f58a570862 0x193c238863d093a 0x16c4b281188347 0xd2448981c30362)) (q (w 0x1aac43085cd0346 0x198c16e86b516a6 0xe2c1c78353054a 0x209c238864f093a) (w 0xff42d787551092 0x244425b854d0c2e 0x44c0cc84a3096a 0x224c3ee405b8d1a)))) (q (q (q (w 0x200c50b8a1316ee 0x22e41aa83570e02 0x224c3f44119834a 0x1a3402d8119096a) (w 0x12ec354405b812e 0x198c27d88a50942 0xd4c36c80f5015e 0x12d41c788a70a02)) (q (w 0x1f2c34687d102e6 0x25c02d87310f8a 0x16e14984710c9e 0x16c149868d0875) (w 0x2c9c5b0405b812e 0x16c3e087f90e72 0x52c477405b812e 0xb6c18d8310815f))) (q (q (w 0xf342c7856e8233 0x16ac12141998c86 0x69633084e48347 0xeb2149c65f14f9) (w 0xd2649281d703d6 0x10b656f8ab10fa5 0x165c0dc85cd1265 0x10ee10388ba8863)) (q (w 0x127607680db0e65 0x1e32280c27f0dc1 0x754399454d81de 0xbc300860501b6) (w 0x18022fdc54d0fb6 0xbc0e6873301b6 0x9120e6c54d0fb6 0xbd230bc5df0bae)))))) (q (q (q (q (q (w 0x15343ed81a90bf6 0x1aa632688e28bf7 0x6a431d46ab8b4a 0xbd231dc54d0fb6) (w 0x1f6c0d4863b039a 0x9b43c641cd8a9a 0xbc0e681ef03e2 0x12720e6c54d0bf6)) (q (w 0x228c3bc41ef84da 0x7c633084f10a0e 0xd7e427824706bd 0x9ce126880904e5) (w 0x127633984eb0df1 0x6d44b344f19562 0x17ee3288b628a9b 0x2c2231dc595152d))) (q (q (w 0x1daa36cc76904da 0xb7c57b470191fe 0x1d5e32984710c7a 0x18423becb090ec9) (w 0x196c570446388c6 0x109e33284268f5b 0x122a3ffc0cb0685 0x3f45558a7f13b2)) (q (w 0x20f62c98a8e9007 0x90a42cc5a91521 0x228e0d481c1113e 0x1c32246c48d07a5) (w 0x17ac57c48b989f6 0x238e1a58ada9177 0x23be1e08a930ac9 0x244639f834d0e6d)))) (q (q (q (w 0xf0e1e183bd0965 0xc1c181814f0205 0xe5c0c683608207 0x1341f2418d873e) (w 0x1a9c35b844f0d32 0x11dc56e404d92da 0x113e19286570216 0x189a23bc5411285)) (q (w 0x199c4ff44b389a6 0x7be0f788ec9277 0x7be0f780ef0fb5 0x132149c64d0525) (w 0x1a24183828301fe 0x13fc311853f0a7a 0x12940cc897d0ae2 0x166c32181fd079a))) (q (q (w 0x23b62d48904809b 0x19042c783cd1005 0x8c0028b549007 0x14dc32289130aae) (w 0x2b2c4fa40058b12 0x214e2778852920b 0x8940a5827f006d 0x19ba0a5c389043e)) (q (w 0xeba112c671168a 0x250e31b847516da 0xbd243ec87d145d 0x24fa4b6c2ed0612) (w 0x199c332886516b6 0x25b437b82c104da 0x170c2e687d50f3e 0x25b63dd886705da))))) (q (q (q (q (w 0xc244b685971399 0xc2610d82ed10ce 0x18c40d484270ac9 0xc2432c866f0b86) (w 0x36c390496d85ea 0x15944dac1e9133b 0x176c1368631084e 0x25b41a887d50f3e)) (q (w 0x199443243098612 0x6a4497496d8cce 0x198432f88649397 0x16ac3188b3093b3) (w 0x1eec333866512da 0xd7c0a243098612 0x9b4076899c93bf 0x27863ea879f133b))) (q (q (w 0x3bc3cf49e986a2 0x11cc23d894293f7 0xd3c2e68a9c9287 0xe641b3888a940f) (w 0xa141294367873e 0x193c341425384c6 0xa160c5879e84c7 0x2692516c36310d5)) (q (w 0x18ac59549a58316 0x287c0a688729467 0x1a5a524c0f90236 0x206a52bc45f098a) (w 0x26bc2904a6185ba 0x1a1c27d844d0c0e 0x213c2f7860b0c1e 0x13a433646078736)))) (q (q (q (w 0xb4411749af8cba 0x12d40718780845f 0x744744a7d8f3e 0xe2c1c7814f014e) (w 0xbd40b9811b0242 0x20bc3ae8125003b 0x29f44fd87ed10a2 0x27ec37b87ec824b)) (q (w 0x181a092c12506fe 0x181a37bc68f0582 0x170c34782b7856e 0x1d7c339886b145a) (w 0xada303c125102a 0xd8c09288150ebe 0xade3cf8125102a 0x21aa474cb591531))) (q (q (w 0xade3c084b5056e 0x205415b868f10d5 0x23a427842b7824a 0xadc2e185db0faa) (w 0x1d7425a860709d2 0x27ec3f68851105e 0x38c3c088670f3e 0x26d413a42b78f3e)) (q (w 0x20542ed82c104da 0x1c844b68a6a8c0f 0x1cc03b807b06c2 0x1e7c3ea826d0c0e) (w 0x27ec3f6875f06a2 0x2dca092c125102a 0x17c57e4607840e 0x219c09282b680bf)))))))))) (q (q (q (q (w 0x2c1456582f4824b 0x26743ea42b7842e 0x193c40784c28e43 0x17342cb89328987) (w 0xd823aec1bd06a2 0x20be1cc839f0596 0x494428cb3713c1 0xd7a092c9fb0fda)) (q (w 0x2b2c37c435f8272 0x25b601182f491d3 0xd024cec4c91379 0xf924dac35d05c6) (w 0x26943cf49bd814a 0x26960928863058e 0x21464fd88510fd9 0x19441bc870b1069))) (q (q (w 0x226402d82e306e6 0x1a3422583d714ae 0x1e04428886710d6 0x218c4d288150436) (w 0x6d43904781824a 0x1e7c17a89fb0fda 0x1eec4fd87ed13d2 0x1d7c2ff47818f02)) (q (w 0x2aba2ffc12510c6 0x184443387d50b0e 0x222c2e185d30baa 0x149428789a70662) (w 0x21942f48b35118e 0x13d427789e913b2 0x1e044fd87ed0ebe 0x1eee09288630d26)))) (q (q (w 0x218c3dd82850bfd 0xa164358363024a 0x21022ffc2c70735 0x24cc346849f0b2a) (w 0x1d7c0e085cd10d6 0x1e0419a812510c6 0x1fb41428815069a 0x219224fc72113f6)) (q (w 0xb244f78a5f0bb2 0x21ac346877903e2 0x127c43383090b56 0xcd409288630ebe) (w 0x1fb41428781065e 0x92c79f13f6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,80824604080933737044191304989248878136249008674439174),(6,128657491853445),(10,139653681987788),(11,128657491853475),(12,1008895386771816544),(13,77380661420835825108852808),(14,1967611632577615003521228873080838),(16,5435953191799048448430852354187280),(18,9076626847213192265872),(20,41542594117089027226949866251921531013),(22,108312365498509),(24,120960776290437),(25,887299847174111366),(27,29017097570010325697363977),(37,396356901530705925),(38,17115778057366090004492059910343041030),(39,3579064689608527888401),(43,974901),(44,9740205143287027277828),(45,77075736389987489166983193),(46,631419546219453162339865665670),(47,70126146975193350909665413),(48,1044945627757355141),(53,70126147119322284827148440),(54,900803498022609028),(55,529870376669163829950157144080),(60,1108007568621101254),(62,986377389238960260),(72,14942214005766452543494),(75,633902375850504688237518585881),(76,137450900168863),(77,100067035119783),(78,32988905971753),(79,95668115996806),(81,3557138468),(87,396351403905458184),(88,117661167190105),(89,4058752127205888016406),(92,8560118005452542083217),(96,8560230603689764896913),(105,89070979194932),(111,70125077064033227263738008),(128,9445777926758532939921),(129,688330328327437770552456183826),(132,15436292198),(135,100065961246871),(136,117658147291287),(139,26900997842411247316148249),(140,9076667383459068944550),(146,15436284006),(147,72241767348670681707782182),(154,14698250387),(157,463926291855745069),(158,1067481769849749549),(160,9445602264932320272537),(165,17281911249664150295023735497784827928),(172,1148524018590261382),(174,1107991623487529117),(175,9224353919441487233170),(177,9076626847213796245663),(187,1947304460244021115265403127529478),(193,270245118056177705),(198,9445602261634255102086),(204,463924643527991334),(208,75566940559930968700682390),(209,8449437544858776797320),(210,9408839397670125191322),(213,3837170491702391414819),(215,119988322805685195720671236),(227,218258830065735),(230,12886253632),(236,3557138473),(239,55617266184826682099253288),(242,463904850170945558),(243,125906430894253),(247,105563652882473),(249,137451906982042),(251,1582191373794258791636246970105860),(252,1765463836863447070),(257,10846928735012546469922),(258,68310876637340193592213667),(266,819750800968704165),(267,4026966035),(268,1035927981531652258),(270,292180447668748317349927657494),(274,123314935043138210188722221),(275,56631627194404),(276,7121298996998213705881),(278,74355727132375418844422291),(279,55529028624429),(282,8597047531194147020952),(283,15089787958356128956422),(290,128657491853459),(293,71032730632416633300484259),(296,1126029112211030179),(297,1053939631060721826),(299,59377654865956),(303,122606016749714),(304,436897547668693017),(305,9445881521099197046974),(307,57430765657770610398552216),(308,122060556427421),(310,11611168925),(311,7563957798874498965637),(313,71335294196267611172470918),(315,292768064666460199),(318,123160269340827),(324,105015240040582),(325,1076457628526428294),(327,67405547480326508163293320),(329,1148547113099608242),(330,609136625549358428175966994597),(331,391847256133115929),(344,97318390186118),(345,70125077104573321095487640),(347,302087898541597723820546236422),(353,1153049061714403473),(358,8707655931444424056965),(363,14499438109751106387972),(384,34088551759894),(391,855785096552431766),(394,1040432681274597526),(395,55529364168745),(411,35667370430758769427669033),(412,127005204226211),(415,12752076954),(418,9445881511203122495678),(420,8523427196882755428498),(429,23576378015458226969116678),(431,869289846644121734),(432,106115691053190),(434,869299743725060230),(435,77378373727311667160940678),(439,1107986675685253289),(444,9408668240540568248489),(446,123616244075262640916799494),(464,89070240825411),(469,887298196832829572),(470,109412279795844),(471,950348591616016516),(472,1022406185653944452),(476,1459208065542299652),(477,1459221259950268420),(479,1062976521022054601),(481,1053962173062619270),(484,8412706208291262922952),(487,179226167279687),(489,14362935495),(490,15436677319),(491,15436792007),(499,7969961814379738636420),(500,77380034168492421826535621),(510,35737819275309),(514,14942340130748496445506),(515,973047167450103448657668915204),(516,923326993851793540),(519,887268507200036900),(520,4056937535863762914958918949142660),(521,986377388634980484),(522,8671001134076987064454),(524,128657491853447),(528,32945885226412326380421124),(530,3246897202089729138693),(531,16846201029),(534,125355869167676),(536,55529364103209),(538,4482927558662444386088048768786577),(539,968378385771602073),(541,55617339989819574940057736),(546,1053962173263577112),(547,579421832369809290518511001762),(548,15772475565),(549,1153061707440644265),(551,118209782292633),(553,1513254010118275088),(554,1513262256791060496),(555,8707854107422362206348),(561,9445804950007443751057),(563,1008921229187940496),(565,64681110387066617347891225),(567,1801489334743490578),(571,1062976521021759652),(572,1126035161941237907),(582,122610110759111),(583,6174548021),(584,35737685041193),(586,631424986976139913709242269847),(588,67103352950386161659338793),(590,980481156022297414981361614908),(594,31133418946813199529615398),(596,3579060208551909056537),(601,4501537032623471943730),(609,633902378359455550247449788550),(622,995415925581725828),(632,980481155690224489859322970157),(638,2150175607069896720337866078683142),(640,23576414949474922743857158),(641,866587347456169585243265957918),(650,1008928926708973726),(651,1144036915530088606),(668,250093812170447533423001124868),(669,57181383073837),(678,30240126902313),(686,9076816020391130185906),(703,1071984270166769830),(705,292185285143085369019565654038),(709,3837377684774920298501),(710,495452590638030889),(716,3726571101399275610120),(733,633895425966095133300089233584),(734,131403183644834),(735,126459139874987),(744,269902968788186869195566759980),(752,12013568054),(754,201218077835310),(762,1144045712696983723),(763,1108007568621101206),(765,1148519072331612326),(767,1153027620230996128),(768,105563585749045),(769,15089733908562725355524),(770,105564659490869),(771,70126146975197199670255779),(778,8449387998665067561094),(779,1067479020399337619),(780,900805694293991495),(797,3984951623619828949028),(828,569517102982024565017629360150),(829,9076870067985375895718),(835,1153061708313116862),(836,54429986775078),(843,1031443075883933894),(844,14499438098204019703812),(845,12349513892),(846,14647012050793696116740),(847,1108004270018969750),(848,14794586003383372529668),(849,32040076413534073967444034),(850,14610172612439680614406),(851,2150158270771006118235229424582662),(852,1148545463832297638),(853,1148544913740472486),(855,4095654591214802567174),(856,139649519951925),(857,3350797),(858,14351918195407746891782),(859,14462598659850004201478),(860,14499618272979467206722),(861,14794640053176776130566),(862,3252551),(863,1049449226176331828),(864,14462634679850527547410),(865,14647102120587623063570),(867,126455314186407),(868,1215534907998890583072978362745919069040459780),(869,3219749),(871,3350821),(873,3252519),(875,3350823),(876,86321863688216),(879,140203236409507),(880,23576414949478771034554374),(881,3350847),(882,89070240825423),(883,9445881521098995540151),(884,3252549),(887,2760999),(888,3285319),(890,486445941139071012),(891,5172598814967399995959224965013592),(892,14610298737421724516418),(893,125907840114851),(894,1053962173263970376),(895,15053020595190753755202),(896,10200973336),(898,774708206148550700),(899,756693807639068712),(901,9076653869361651851427),(902,35667112131297494144983062),(904,139648849559684),(905,1148544911861538985),(906,215511728996398),(908,1026909785281298532),(910,3006759),(911,89070912028804),(913,963869836932489302),(915,89070643503128),(917,810737003167514676),(921,864780198695960640),(930,126456052408487),(933,127008962584749),(935,75566940559930968767914152),(936,15033868384),(939,619039843447692114280825921670),(942,55528894341161),(953,125908847091913),(958,10872881176),(968,819744202422255670),(971,128657491853468),(982,7181475932),(983,105565264224320),(985,9224196290704877682822),(995,1026913084486623269),(998,8634121187518869880996),(1007,106114751643782),(1010,74355727132375418508853392),(1018,16577446042),(1021,9408663734191557648528),(1023,137451705614483),(1025,633902372935540777143270563865),(1028,7121240444705097097350),(1031,1148524020670529670),(1037,140200686010538),(1038,140200551514246),(1039,17114259626),(1040,12148113452),(1042,8375677594010597507222),(1044,14647012061241271173124),(1046,120409476751517),(1047,1153027619828269190),(1048,120408536825988),(1052,1148522920622030982),(1054,3800358068347996520473),(1059,869292046472691846),(1061,97318121750662),(1063,869290396399935622),(1065,70730462477696655934324888),(1067,1148524020200898694),(1068,129757741654180),(1070,140200014823574),(1078,1031445275444134089),(1079,125907034874025),(1080,117657945514073),(1081,3468384250457521315862),(1082,1825610005946804693134737693458438),(1083,4058752127206357917737),(1084,69822255308815611099938950),(1085,8412440461270913384512),(1086,8449590678241492107427),(1087,8707723487088370475148),(1088,8560320685027825492102),(1089,9445804950009054306449),(1090,124809335472324),(1091,193133457167108237248782532614),(1092,8707908163813305417929),(1093,869292046204256390),(1094,4362510386),(1095,15905800252),(1096,2150158270771006118228631549427716),(1097,4026982453),(1098,69218419556783805007446152),(1099,90716957892709),(1101,468429893160771625),(1102,486445391383207977),(1103,97318120980524),(1104,75566571413370964899242118),(1105,574459795051730762488013561893),(1106,9408839395470833500310),(1107,436884902144081945),(1108,125906430894243),(1109,101167217844387),(1110,1338772745269375909803418336673796),(1111,1031448024156020893),(1112,8560118005452541993105),(1113,8523427186985137283222),(1114,127008962420909),(1115,463904850171019305),(1116,67401968339036117913903126),(1117,1153061708850061495),(1118,1153027620231028896),(1119,137451705639066),(1120,3691421732),(1121,75566940555442764048277682),(1122,574469467638996418572978274436),(1124,56631627382820),(1125,9076626847213192241302),(1126,1044961022799585444),(1127,126458199769207),(1128,67103352950441143751065734),(1129,8523368657784919367830),(1130,109961364119641),(1131,69823915515782244624121992),(1132,1044949474571313261),(1133,101167217877155),(1134,1062977070912282820),(1135,1148536666665304214),(1136,70126146975197199200444552),(1137,55529699713069),(1138,1031425481348817032),(1139,1062949029674328227),(1140,17614319690372888063741562890643193862),(1141,60755311598652198971572358),(1142,129757741859017),(1143,8707894651363879518261),(1144,55531511750701),(1145,828762948495548566),(1146,140200082071702),(1147,128658230165701),(1148,31435502800738821360656454),(1149,137451235827885),(1150,1062977070777671843),(1151,12147949592),(1152,1044961020786090153),(1153,125907571679401),(1154,119989614136328148010287110),(1155,11275542568),(1156,6174507059),(1157,9445881511201578803369),(1158,3837319124235667931153),(1159,10846928735012479344649),(1160,105565196967997),(1161,59380540940324),(1162,35737685082148),(1163,292180448849484069200078495783),(1164,129208187396292),(1165,12080848948),(1166,67077457584173),(1167,1108014716520554694),(1168,9445881521099734106305),(1169,1044961022799323269),(1170,127008962584740),(1171,1031445275444134093),(1172,106115020128409),(1173,9445602264932320223377),(1174,14832353435),(1175,29140413947940),(1176,981870491076845714),(1177,486445941139144740),(1178,119988322859736639935455238),(1179,1148541614467588253),(1180,7932928714643804045465),(1181,1130532163022225472),(1182,40134926082070),(1183,8707786537483153735837),(1184,9445795925764081000593),(1185,8449559140399112568964),(1186,140204578537635),(1187,12953501750),(1188,396356902134743065),(1189,56631627194409),(1190,3837377668281373466665),(1191,105563384373301),(1192,292764215905984553),(1193,129757876101284),(1194,1031430429688086697),(1195,125909249663177),(1196,2080949),(1197,292766964148150304),(1198,531485236082286662),(1199,35666780062882019517390879),(1200,463926292795432998),(1201,391847256133091353),(1202,1582191373794443236556237485244420),(1203,30240126902308),(1204,9445881518898898723006),(1205,9408803348528852304023),(1206,37937178124293),(1207,30240126844950),(1208,139650862129205),(1209,140202900865207),(1210,1148545463832297670),(1211,70125113957525223174881433),(1212,2080921),(1213,4353877509441516658758),(1214,4353868500592994476102),(1215,6174507061),(1216,11073413173),(1217,9445881513402145833161),(1218,7248248885),(1219,1144045712361414830),(1220,140203236565190),(1221,680091924392255496),(1222,50581092016169),(1223,1153061705292841120),(1224,972888033719558289),(1225,6174449709),(1226,14831493165),(1227,1058473471150235812),(1228,129208187396260),(1229,129207985578148),(1230,1031434828875374745),(1231,137451705573539),(1232,32989040255012),(1233,109962438172777),(1236,534847829968333896031388483717),(1237,1026913077574344741),(1238,8560262142083443769353),(1239,7248552027),(1240,9445881510651823202480),(1241,34088551882790),(1242,137451906982058),(1243,463904850171043881),(1244,1148524020603682976),(1245,139651399745625),(1246,31435318297265438485389329),(1247,1153061708850094270),(1248,129205368447149),(1249,9371680162499738902569),(1250,8191327264457341984921),(1251,35738289020969),(1252,9445602264933259804825),(1253,90713266470957),(1254,486445941139087396),(1255,3837386668332527419400),(1256,1013416030641586239),(1257,4353823444802960932889),(1258,14647012067838475444230),(1259,1044961021390069924),(1261,900819991233503286),(1262,129208120172745),(1263,66498041301226114029551750),(1265,4353927054535982620710),(1266,391847256132993049),(1267,1031419433027993733),(1269,7895936130260004798553),(1270,9224480048271284650147),(1272,1153061708313092311),(1273,83567246286872),(1274,4362510372),(1275,3837170490052855488520),(1276,1582191373794258791633498526580740),(1278,74357461333478982599090322),(1279,1053962173263904832),(1280,1053962173263806516),(1281,436897545118228497),(1282,9445804952208480247977),(1283,468429891147669549),(1284,486445391383273513),(1285,5905784839),(1286,981896880563921043),(1287,40878588658345829868817308748528033828),(1288,1053962173263708200),(1289,53332220174368),(1290,9224480051020600803506),(1291,48380659310599),(1292,3837251552646923583513),(1293,1062975421308838021),(1294,468400752277372933),(1295,48382739734553),(1296,106115154485412),(1297,1148548761561784510),(1298,436884902009765913),(1299,1062975421308764229),(1300,9408947469215358951590),(1301,1148524020133961894),(1303,1062975419295498403),(1304,119686534126683053747281926),(1305,1153061707574919358),(1306,125906229436460),(1307,31435318297265438485454873),(1308,31435318265738591692202009),(1309,3579064697305511960584),(1310,141302545809504),(1311,292766963879583761),(1312,396343706921345032),(1313,14905257468874591666192),(1314,1071984270166646947),(1315,3578961117263801163801),(1316,396364599655653401),(1317,1153061708850094302),(1318,16118715058898051763651798642194751494),(1319,48518931464351934650942240337627774980),(1320,1153027619090071615),(1321,4501537032622733451283),(1322,8707732492637753811089),(1323,125909182521542),(1324,1153061708313116735),(1325,828762399142387766),(1326,3837386668332997222408),(1328,140200686035114),(1329,980477830959744093445263982598),(1330,8412706208290927378632),(1331,100065826226228),(1332,9445881510651353235601),(1334,55528894382085),(1335,212947450041573385342862540804),(1336,160627567726412864958653021312499385942020),(1337,144295842289536806560234485352461299458054),(1338,98966919422004),(1339,116010087850118),(1340,864789545618538560),(1341,35667370430758769427931209),(1343,33249297426088779860983830),(1344,120960776331460),(1345,982954919263072627079889969158),(1346,1004356049123803168),(1347,9113754549483296104617),(1348,35738289045549),(1349,486445941139406884),(1350,1108004270018969695),(1353,11073454133),(1354,486445941139406916),(1355,3984965149811873849380),(1357,1582191375305858819537499725021188),(1359,436884902009708561),(1360,144295842289536806560234485352461299482630),(1361,119687567288492211101597762),(1362,119688157624837165476757564),(1363,12148088985),(1364,6510305340),(1365,3247018808627530489881),(1366,3800421132487614578713),(1368,7181140013),(1369,35667112131297494145056841),(1370,553990587083579417),(1371,454899300183744557),(1372,436900846807162889),(1373,1153061709118496927),(1374,1148555360443310255),(1375,1459221259950268425),(1376,127008962355369),(1377,8523251546600273944726),(1378,923333042709495965),(1379,1108014716520554662),(1380,91882088771732427979923472),(1381,119989614136321549866778630),(1382,3837377668281373466660),(1383,8560081976655387877385),(1384,4353900032388126613551),(1385,35667370430758769427734575),(1386,3579064711051554848799),(1387,9445881521098727104687),(1388,7248248883),(1390,118210789040281),(1391,7181475900),(1393,328789163828871193),(1394,531481937547378695),(1395,118477608307068424572575750),(1396,7969822190145161576581),(1397,531485236149411907),(1398,130299040931876),(1399,436889300391763993),(1400,7248289845),(1401,77380661420849016429740166),(1402,59380608049219),(1403,8117540285412583686278),(1404,1153061708850118839),(1405,117269383594356077916061712),(1407,125357748199527),(1408,9445804936813304217769),(1409,31435650374687562141933576),(1410,119688157602319167339905084),(1411,9076870068535265927331),(1413,574464631308560197744541761668),(1414,1130529415317094610),(1415,1107991623554752678),(1416,1040457421293019305),(1417,70730610006596205094781062),(1419,941344691298836612),(1420,8449514102203815764102),(1421,4353850486194484994118),(1422,8117540285411308576902),(1423,59380138090556),(1424,55531847393340),(1425,99516675227794),(1426,55529699713065),(1428,1126020316118007965),(1430,1108009767845642418),(1432,8634121187518869881037),(1433,15053034105989635784749),(1435,6778429485),(1436,15771918490),(1437,36875816517913547857305606),(1438,396343707391172625),(1439,1153052362061488304),(1440,140204242903215),(1441,1148553157863170223),(1443,8707917172662431154267),(1444,531454995149824019),(1446,109413420777604),(1447,8254881845),(1448,8523418200130002002054),(1450,19608202219155280939571775580621897732),(1451,7416487432919978786868),(1452,32988905971717),(1454,50582702751789),(1455,4989948188904125261088249311592598),(1459,12961311758884995953257537927433551878),(1460,119860458971290),(1461,30240126869509),(1463,810733699196231725),(1464,119687567288483964630089788),(1466,9408947493956987895987),(1467,1967586870150014898539452464046086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470910,get4 s2470910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c174825f0685 0xcfc175825e83e3 0x1a140f885bd0682 0x4920f8c6630d06) (w 0x24dc3b141098212 0x1c7a092c9630ea6 0x3c38f428581c6 0xc260778011000e)) (q (w 0x1d8a24fc0ef0e6d 0x1cec021804110ba 0x1c00782848e43 0x193c3b142858022) (w 0x3c14289eb0d3e 0x11400880070082 0x1a3c342473b8946 0x114020869e8ef3))) (q (q (w 0x5cc37047818c9e 0x47408d827f014a 0x3f45248297060e 0xb443b187810ea6) (w 0x643a680350e6e 0xa143938007001e 0x1c84322873b0022 0x1e04077871e8f03)) (q (w 0x1e060088007001e 0x1e7e48980230aad 0xb4414b8501060d 0x5c40b980ef0e6e) (w 0x3f4524811b0e3e 0x3c00c874d006a 0x1cec0088727000e 0x1b82280c7210c8a)))) (q (q (q (w 0x9fc3ddc74d006a 0x1c843228305060e 0x1c9c0b9816b02e2 0x1c00780110032) (w 0x1f5615c89b8860b 0x1f5439789a30445 0x9e438883510e0a 0x3c1a982ff0f76)) (q (w 0x44449873f000e 0x14043a984bb0e42 0x6ec4fc42ff8f02 0x1eee39087430e9a) (w 0x29b45aa85a50ebd 0x1d0c3a685ab0eb6 0xb1c11e475f8e42 0x26cc3dd872f0ebe))) (q (q (w 0x59c021803f05fe 0x5cc39f816b02e2 0x454003800f0032 0x1c9c18288c10352) (w 0x127c39086450022 0x44003800f0e3e 0x10e02a89ce807f 0x1c8418489810e6d)) (q (w 0x934160827082d7 0x13cc27c84190baa 0x9c4126841885ff 0x1d8a182c2c1127e) (w 0xc1424fc2690a22 0xc16280875305fe 0x17542ee849f0831 0xd4438282ff060a))))) (q (q (q (q (w 0x1c7c28087531222 0x1c00780110e6e 0xc162e1898485ff 0x11bc2b681ff0d41) (w 0x16cc08486270b1e 0x1d6c2e889530b6a 0x13ac2748669056e 0x85c3a1874d006a)) (q (w 0x12820ffc7210c8a 0x147427d87110c9e 0x440038041001e 0x7fa020c73b008a) (w 0x261402086691676 0x1d3401a82ff060a 0x1c00780190e86 0xc2439b804b08e2))) (q (q (w 0x1e0425d87490e76 0x4439385010ea6 0x1cda01ac16b007e 0x1c8401a82d10612) (w 0xfe4498736806b 0x88201ac2850069 0x2232020c21f014e 0xc2401f404585a2)) (q (w 0xae4198403f8e42 0x4920b5c39b0732 0x1c14071872713a2 0x1c007818b06a2) (w 0x1cdc16880350022 0xfc39f87210612 0x44003800f0e3e 0x1cdc4888892800f)))) (q (q (q (w 0x1c1bf87210612 0xb1c2d58612800f 0xd8c3318262801f 0xd62ce81088023) (w 0xf5a01fc56907a9 0x150408441258ad2 0x98e2a3810883ff 0x422142c5770211)) (q (w 0x15ec08442b78bd6 0xc262c0810885ff 0x4221eac57d0211 0x161408443d78afe) (w 0x8662b482188833 0x422237c5690e89 0x167c084449f8b46 0x140632a81088943))) (q (q (w 0x42228ec5690b61 0x168408445418b4e 0x15de2d281088a8f 0x42202ec56900b9) (w 0x1934084457b8ca6 0x83e10781088afb 0x4222a4c5490211 0x179c08445758aea)) (q (w 0x16062f881088aff 0x4222c2c5f30211 0xf44084459d8bda 0x846108810887a3) (w 0x422104c2090211 0x83408445798af2 0x84e1098108841b 0x4222cfc8d30211)))))) (q (q (q (q (q (w 0x25d408445a1924a 0x16964d881088b47 0x4222d3ca0f0211 0xefc08445b1948a) (w 0x179e4c48108877f 0x4222f5cabb0211 0x2b1c08445ed92a6 0x17ce4ee81088be3)) (q (w 0x422326c8dd0211 0x2b040844345868a 0x195645a81088ca7 0x422350cad70211) (w 0xce4084472193fa 0x112622481088673 0x422393c74b0211 0x15a436346df8dbe))) (q (q (w 0x1cbe45981088d8f 0x233a39bc9830211 0x21e4084473b8ad2 0x1d0e50281088e7f) (w 0x4223a2ca690211 0xc54084467b8cf6 0xa5614a8108862b 0x4220d0c5690341)) (q (w 0x15a43a7474991ae 0x1d3658881088e97 0x4223a7cb070211 0x247c08447539586) (w 0x1d7e5a881088eb7 0x42233cc5690cf1 0x1aa408447138e26 0x1aae35581088d53)))) (q (q (q (w 0x4221a4c3490211 0x1d5c08442938526 0x11de23b81088eaf 0x16fa084c8bb0211) (w 0x15a42fa45bf8ad2 0x17bc1b586868ad3 0x17d6193839e86d7 0x223416889730f21)) (q (w 0x3bc39583af0762 0x1d8e388871f000e 0x1fc23c0c4bb092d 0xa404f47bb928e) (w 0x21fc123833d0676 0x4ac423826f04ea 0x1c214843300ee 0x27e003809e8053))) (q (q (w 0xd8202ec00700b9 0x1c3d9433b800e 0xd8600387de867b 0xac2145c0070515) (w 0x1c0ac42b1800e 0x10a6003880e82b3 0x20e23d9c0071039 0x1c14447d5800e)) (q (w 0xd9600383648513 0x10223efc00711a1 0x1c4044409800e 0x137600384dc8fdb) (w 0x23121d7c007075d 0x1c2094809800e 0xec600383b08827 0x211a1d5c0070755))))) (q (q (q (q (w 0x1c418480f800e 0x1f6003807c902b 0x105240ec0071095 0x1c4274415800e) (w 0x20d600388569063 0x1cfa41cc0071115 0x1c30a473f800e 0x21060038a768c2b)) (q (w 0x2bda423c0071141 0x1c475484b800e 0x21460038b12909f 0x1d7a42bc0071631) (w 0x1c58e475f800e 0x21960038af290c7 0xca0c6c0070319 0x1c1e14033800e))) (q (q (w 0x1d5e00387568787 0x277a139c00704e5 0x1c4a14867800e 0x21e6003888090d7) (w 0x130a37bc0070ded 0x1c41744c3800e 0xd7e003835e905f 0x18f2003c00706cd)) (q (w 0x57a1b3c4710af6 0x57e009824904da 0x886110825b0445 0x816174824f0409) (w 0xa1c0ab80bd013d 0x6d40a540bd8732 0x20e20a5c34b071e 0x55e1ca83430256)))) (q (q (q (w 0x25ca12dc33b0685 0x2be22dfc81f0b7e 0x1d443f4487f8ca2 0x1fa62bb83d68ea3) (w 0xd82440c2b70d01 0x3741a4417d82fa 0x99409588669117 0x1a0a132c7ed101e)) (q (w 0x25da3f6c57d056e 0x35c4044899865a 0x1a442b81d103c6 0x215e1a888929013) (w 0x259a450c2830bc9 0x2d1c59948b38352 0x19bc30189990b86 0x187c16981a9037e))) (q (q (w 0xd4410b82f105ea 0x1f4442488270eaa 0x2cdc43046038b56 0x562301c7d10c06) (w 0x7643db47559062 0x60a0ecc7d10c06 0x1624499418395b2 0x180e1a885cd0382)) (q (w 0x1c4c39f806907a5 0xa1c10a47b7864a 0x1a1c01f82b6850f 0x84451447d1892e) (w 0x82435548278afa 0x16a446646ab8a92 0x7660ec87509093 0x1a3c5a0875503e1))))))) (q (q (q (q (q (q (w 0x1d562808b0e8ea3 0x23b2430c31d0621 0x36c00c48b583fe 0x1e6c07681d904da) (w 0x766173822c8033 0x16ac13882910c15 0x130a116c1dd0bb6 0x2bb43a24291957a)) (q (w 0xab404f44c39282 0xf2c18442ad8576 0x4c00580f28577 0x1b6c51882aa8613) (w 0x1ecc34547458156 0x36c07684088f37 0x231647485d09177 0x284c50b834d0039))) (q (q (w 0x9b44208862918f 0x127656f849c9083 0x231e0b984b5118d 0x28342ea82cd0741) (w 0x105c20687c504da 0x13ac55142cd8f1e 0x15aa467ca1314c6 0x2aca468c43f0886)) (q (w 0x12dc51b48d38956 0x15c2c888d091af 0x1dcc457885291bb 0xf0452b8919024a) (w 0x13d4540812490a7 0x214c1e08a57098a 0x16ac265880890a7 0x22661638898915f)))) (q (q (q (w 0xc941a589a10ff1 0x225412081a90f96 0x21e244ac069047a 0x2a4c11f42318462) (w 0xaf43e5834b0462 0x1a444c880d112a 0x12d413042318b56 0x59c0ac879484c3)) (q (w 0x64220843d0a42 0x12d4130880d10aa 0x8c600c82310eee 0xbb411888af10a5) (w 0x163c0fa88370b56 0x10fc02b88d10ae6 0x8c646e87b10886 0x8c4426858911a1))) (q (q (w 0x62c0ac423180ae 0x15ce3ca834d101a 0x21542b9862305e1 0x24bc3e545738462) (w 0x23b442485db0352 0x14dc42686230a6a 0xd440e448538462 0x1ddc17882f300aa)) (q (w 0x2a0437584bd0d9e 0x10f428d84e70776 0xecc25883f90882 0x21141f083e5003e) (w 0x20dc2c788d30962 0x14fc2b9801910a6 0x8c431186210a6e 0x110421f843d00ae))))) (q (q (q (q (w 0x72631088d0803f 0x166c46b4231890a 0x1ddc071879485e7 0x10f421f82f30777) (w 0x188633582ee8ae7 0x56440682610775 0x284c0b388550f2a 0x1a3422546cf8962)) (q (w 0x8342f5809e8897 0xf4c2d183d70c62 0xadc34688830896 0xf6400f857710aa) (w 0x1b3c00c85730f62 0x11de0ee84768897 0x5c122800d0dc9 0x17bc008827c8ae7))) (q (q (w 0x2af4317818704b6 0x1a3c418836b0cc6 0x62008c1590316 0x62c00c4159898a) (w 0x9f634880188317 0x62262c4c70031 0x62400c44c78d26 0x13de27b80188313)) (q (w 0x622d1c68d0031 0x116c00c44f589ea 0x142e285801888b7 0x62283c5070031) (w 0x143c00c45098a12 0x143628680188a1f 0x62292c5250031 0x118400c445f88be)))) (q (q (q (w 0x1196232801888c3 0x62293c5270031 0x12fc00c44cb8996 0x13062608018897f) (w 0x6225cc4b90031 0x13bc00c41918322 0x1416282801889df 0x620c0c1810031)) (q (w 0x5ec00c417f82fe 0x64e0c9801882f7 0x620c7c18f0031 0x14a400c45338a66) (w 0x14b629680188a53 0x62297c52f0031 0x14c400c452b8a56 0x145628c85148033))) (q (q (w 0x1332233c51908cd 0x146434a44cd8a32 0x14c62d589008a33 0xdaa134c4f304d1) (w 0xc84003436b8d1e 0x17ae2d78898800f 0x2aca346c34f148d 0x132440446918c8e)) (q (w 0x1a561b187508d27 0x22b2367c40b1661 0x164c02146eb8076 0x1d4632388d28087) (w 0x16a33cc73b0cf1 0x12b4401405b8436 0x19263248b548e77 0x200e26581910a65)))))) (q (q (q (q (q (w 0x27c1b0859d0c21 0x214e28586809013 0x1a4243cc50b00dd 0x72632384410392) (w 0x220e2c788450956 0x8c244ac45f0c25 0x8c63238441087e 0x14a20e4c58f0391)) (q (w 0x1e0205fc52d017e 0xb7c149489987a2 0x13d427786e50ae6 0xa4e23f80f101ba) (w 0x7840f580e9162d 0xf042d083f307de 0x222e25081591116 0x2152149c3b30525))) (q (q (w 0x8c20e4c1c90bce 0x1c4c3d848ad8b2a 0x3f442a80550ff2 0x1654456848b07ca) (w 0xf4c32181c9109a 0x5644228777106e 0x10f425184b9098a 0x21520e4c441087e)) (q (w 0x12141f084690526 0x1f8c220843f087a 0x1654149c4ab0896 0x13d429444698392) (w 0x292c42a48af88b6 0x15ec1e484ef0ae6 0x234042846900de 0x10041ff83f9011e)))) (q (q (q (w 0x20dc42681c9115e 0xadc4f8857288d3 0x190c42a806f1496 0x23404284690c7e) (w 0x10041ff83f9011e 0x2152234c1c9115e 0x16ec2bf82890d0e 0x14a400c84ef0ae6)) (q (w 0x22bc234849f08be 0x190446844698392 0x11a431fc5890a6e 0x13bc2b94469909a) (w 0xf042d485291232 0x11a40e488af08be 0x27c127881a88d3 0x3a40778155032a))) (q (q (w 0x212c05f84e505be 0x198423984ef0a5a 0x15f43278882832b 0x21540ca85731496) (w 0x11a441b81c9115e 0x11a441b844b0fc6 0x19042c78570832b 0x37c37281f50412)) (q (w 0x10fc07880e901ba 0x1f8c0f083d90886 0x23dc29840df8896 0x1ddc42a8507012e) (w 0xc74193832b101a 0x7844cc821b032a 0x37c2d5844b0fc6 0x21e442a40978b56))))) (q (q (q (q (w 0x23c04680850c86 0x21620083ff07f2 0x23621f843d05e5 0xf4c25582310bcd) (w 0xf6442a850b108a 0x65404b87b10b36 0x136c26f847e811f 0x13d44428956812f)) (q (w 0x16a448c80970ae6 0x20da06fc1590782 0x23e0ca80df011e 0x169a06fc53711a1) (w 0x170c3d887cb0372 0xadc14c881d0562 0x127c2d287370afa 0x117c42a850f01be))) (q (q (w 0x654042808f109a 0x20dc31f829281bf 0x214047884d01be 0x1fe206fc845032a) (w 0x122c07e88550e26 0x20dc456808d0f62 0x13140ac848d0eee 0x10fc42280df0946)) (q (w 0x214047884d0882 0x142c42a4085832a 0xfba042c195010a 0x14141e885f30786) (w 0xf5a046c45f02b2 0x15ca06fc6110456 0x16742bf809f0a12 0xfbc1fa83bd01be)))) (q (q (q (w 0x117c0ac81951322 0x15cc27a853281bf 0xfac04f809702b6 0x25e0ac819500ce) (w 0x18f442582f7109d 0x138426d84df0a12 0x15d404b83f70786 0x5640ca82850b3a)) (q (w 0xfda0e4c0df08be 0xad428480970786 0x6540e48611103a 0x25e06f845f02b2) (w 0x37e40e850f10a9 0x117c04b857f0c22 0x16542c487b1106e 0x213404285870b2e))) (q (q (w 0x24ca042c195011e 0xd8415885c30c0a 0x215428785a50e6e 0x117c00f8597037a) (w 0x215204bc44b106e 0x25c3d880df0b4a 0x112c00f883708be 0x21340ca80850fc6)) (q (w 0x168c42a401f811e 0x443ca401f803e 0x215400f8261101a 0xd42b1401f8776) (w 0x23e22f8018810b 0x25e23081930031 0x27a06fc5ef013d 0x7d451541958302)))))))) (q (q (q (q (q (q (q (w 0x8ae26f855c8393 0x1e22118c017088d 0x374204426194ea 0x83c33d428583ae) (w 0x2400981ec8527 0xbde22d85328013 0x25921adc01f06b5 0x7c36443bb803e)) (q (w 0xfae00f86a487af 0x1ad21f7c01f0df1 0x7c04843f7803e 0xfe600f86b68123) (w 0x8da1ffc01f0d75 0x7c37f4237803e 0x10f600f86b88803 0x1a8a202c01f0809))) (q (q (w 0x7c2e8443f803e 0x110e00f86a68883 0x2a82223c01f0dc1 0x7c54d444b803e) (w 0x7de00f81f688d3 0x2c12246c01f1549 0x7c1be44df803e 0x138600f853886fb)) (q (w 0x29320bbc01f02ed 0x7c5394505803e 0x157600f88868a73 0xda2b9c01f10e9) (w 0x7c5184037803e 0x169e00f8ae68aeb 0x22422e8c01f0c91 0x7c59945f3803e)))) (q (q (q (w 0x192600f8b768c7f 0x132278c01f09e1 0x7c00e404d803e 0x1600f8004803b) (w 0x89233dc01f16cd 0x7c0a54225803e 0x1a8e00f87448297 0x2dc2352c01f1189)) (q (w 0x7c24e46a7803e 0x12760fd84fc803f 0x296227ec75f0ead 0xa6415883890a1e) (w 0x296c3ec46b58b46 0xee437483ee8d6f 0x15ec23888988773 0x1aee2be88808d73))) (q (q (w 0x232364c6f10e1d 0x15ec1e88781093e 0x13dc3d0408d88e2 0x13d427780148dc3) (w 0x1b961e087731232 0x1bc623984ef10d9 0x202237cc9990f99 0x1bfe26381930302)) (q (w 0x1124004819f0065 0x24642e986650b82 0x67e0ff857f1332 0x2b2a149c5010525) (w 0x19c11e4737842e 0x1d5e331833c8e8b 0x1d7e327850b0d09 0x119a3bbc5af1129))))) (q (q (q (q (w 0xa8c1dd4781812a 0x20f44fb81b70536 0xa6e0fe80550086 0x27a3cac45f07e9) (w 0x183a3d8c1810326 0xadc3a147cb8562 0x1f3628584968e87 0x1a123f1c44d1509)) (q (w 0x1a1bdc37b0a1e 0x94a1b2c3650326 0x199419f869b1156 0xe6441c809902aa) (w 0x26619382dd072e 0x5560e183b70ab5 0x94e1a980a10ba1 0x156e2d782c70b75))) (q (q (w 0x622e8c5af1215 0x142c04b836b032a 0xfa4326409788be 0x65615b85e7006a) (w 0xd021f4c5070d75 0x28cc09347f98676 0x12fc04b41278d0e 0xfe420380b2812f)) (q (w 0x2ac41ab80a50d5e 0xff41118a1d0356 0x16440fe838f138e 0x2c7a052c34f0542) (w 0x13a428241ab8c7e 0x62404f440789d6 0x20362c78a7a9013 0x1cbe39781050e91)))) (q (q (q (w 0xb9e17282e70e21 0x1aba38ac43d0e29 0x83c2f846af8502 0x16cc40647498aee) (w 0x16d632d866f0b6a 0x233239fc0650e7d 0x8a4133481b8b5a 0x52114c35d03e6)) (q (w 0x205c43384f309f2 0x9ce2ea827284cf 0x9b409680290e21 0x99a014c12f002a) (w 0xa6014837f0286 0x91c21580c3013d 0xbc137802704ea 0x514096812b0e22))) (q (q (w 0x96a013c26d00f6 0x219c0398077102a 0x9c00a8667025e 0x9e014826506be) (w 0x2834388807704e5 0x9b4013840d082e 0x96c098809e804f 0x9c3d0402985d6)) (q (w 0x83c3aa407b8d62 0x173431d41318642 0x2a0c35341438382 0x24cc2e282ef159a) (w 0x99e06e8b2284cb 0xe5a137c4c706c9 0xc84163826f098e 0x9ce1538a5c84df)))))) (q (q (q (q (q (w 0xaaa1afc8db04cd 0x121a155c2230442 0x1ffa17ec62505fa 0x2643c240cd819a) (w 0xd9607787848133 0x77e06e81df0d35 0x1d920f7c1ef0f19 0x117c30444178db2)) (q (w 0x132c22f86968857 0x18ee2d4806a8c13 0x14ca2ffc4c70bfd 0xfaa34dc15908be) (w 0x27a353c2a5053a 0x11d41d746b188c2 0x2674092872e875f 0x27a36cc069089e))) (q (q (w 0x1f320bfc18f02fe 0x1cbe25c84710c9e 0x171413287370919 0x19c42ca84eb0cde) (w 0x1a4265812884cb 0x1d562d587ea8e6f 0x1abe2c186af14fd 0x14ca3e6c2810bc9)) (q (w 0x34c3c447ff886a 0x41c1b8830e81a7 0xc941038607103a 0x81c0e7823e8c0f) (w 0xdc61b8809e839f 0x1e6240ac2810dd5 0x494107483781c6 0x10de21b88369073)))) (q (q (q (w 0x26a40c7830d0fc9 0x195c085832515d2 0xc3641b84c1086e 0x4a6032818f0251) (w 0x1cdc0b2803f1389 0x83c09487e5013e 0xc341f389390416 0x195c08583250982)) (q (w 0x20da094c437106e 0x2c069418f889e 0xc3632887ee8417 0x1caa21bc3251196) (w 0x82e105843701ae 0x19443ea8b750ff5 0x8e42d98896886f 0x10dc05080650d5e))) (q (q (w 0x122c2f184fb09fe 0x25841e681f514fe 0xc943f087b7103a 0x41c07a87350902) (w 0x190c2c387eb0416 0x8e62d7818f094e 0xfd439582070181 0x19419284c900c2)) (q (w 0x7d41648240886f 0x49421b87e112c2 0x82c0828481064a 0x1edc03287eb031e) (w 0x63c10581070902 0x39c39542398472 0x194411c87d50e16 0x1fbc1058105064a))))) (q (q (q (q (w 0x181c02f872a8473 0x8e42d58325103a 0x17e1058105020e 0x8e603484cb0f29) (w 0x1fba21bc43d03f1 0xb9403285b38ff6 0x1cde07380d70e56 0x35c39582e50b65)) (q (w 0x6a420745b381ce 0x102c33a8516881f 0x10d43ff807f0a56 0x119426282c90186) (w 0x1fc186870a80ff 0x41c091843b0b66 0x38c39587370416 0x120419280e701ae))) (q (q (w 0x106202fc05f031e 0x1aa415b849f07a6 0x30e2d7823880ff 0x13f2091c2630b81) (w 0x12e434f420b8972 0xe72086c10d0473 0x23d2131c4c70f62 0x3ec0fc42c992d6)) (q (w 0x2c6c2448691087a 0x1fb207dc4ad079a 0x49434b41f98b46 0xc3622f81591116) (w 0x1efa205c5a30ebd 0x206a21ac78701de 0xdcc0d0443b8a8a 0xa9c057835a89fb)))) (q (q (q (w 0x2522057c27900aa 0xbc421a45b3870a 0x258440a880c8d23 0x940b1873e8e17) (w 0x162c3858501041e 0x1a4431182d305aa 0xc9417182fb0f8a 0x15c3d1818f0b2a)) (q (w 0x58e21a8605086a 0x1822c5c6050869 0x49410387050b5e 0x18606b818f0902) (w 0xfcc0d483b31599 0x25b4210423f847e 0x2b3454b82d305aa 0x16bc11f43f385de))) (q (q (w 0x162409284c900c2 0x63c2408325086a 0x1e8c0b187c900d2 0x22c401240618b16) (w 0x184280820f0a82 0x1e8c19281630f92 0x9439080b880c3 0x14042a3820f03b2)) (q (w 0x78c3824069864a 0x9403280b911c2 0x22c2012c32503b2 0xc3a032c7a3064a) (w 0x81205cc8f306e2 0x41404f870503a2 0x248c03280b9020e 0x1e8c19280250c56))))))) (q (q (q (q (q (q (w 0x1f4c2d580610fa6 0x1f4a012c7a300c2 0x1963d180610b56 0x14d406b89230e09) (w 0x1f4c034818f0332 0x9410381f500c2 0x1f22012c0650f46 0x1f4c3d180250db2)) (q (w 0x1f14463402580c2 0x1f0c21a80250ed2 0x2be42de834080c3 0x198c17180610b46) (w 0x1863eb865106e6 0x7444b984730df1 0x1e8c2d580610a8a 0x151443140618fae))) (q (q (w 0x11c432b84b90c7a 0x1a6140820280cb 0x1f3c23884a308fd 0x1a42b740b9895e) (w 0x1b441e780698ad6 0x6cc10b86990dda 0x15c1a688c9038a 0x14dc2c484b7095e)) (q (w 0x23405c83b3020b 0x12d43e187c50e62 0x12dc3e484af0f9e 0x1843e9843505f6) (w 0x1e1a05cc0250ed2 0x1da405c84b509ee 0x9fc13b40b9804a 0x9ec1c441078406)))) (q (q (q (w 0x7662f281638506 0x1a6436881070ada 0x14dc1f981c50366 0x1c5c56f83d90b12) (w 0x15c1a68217120a 0x29c4c58318820f 0xe3c1c582a906a6 0xb8c3e187310aea)) (q (w 0x1b6c05c80250ed2 0x2e62d185a4814f 0x9e4453845f0fae 0x198c0fc41e38532) (w 0x28941a987d7040b 0x83c05381e30712 0x85c48281070a02 0xbec3e28731069a))) (q (q (w 0x1da43d187c3086a 0x9603087d3004a 0x83a083c4b91501 0xe220f1c1f513c6) (w 0x14dc2b68ad104fe 0xadc24a83d2840f 0x217405382070e26 0x16543d181d903c6)) (q (w 0x85c482871715be 0x19443e2873100ae 0x18143eb866306e6 0x1843e980250f92) (w 0x1a8a012c7c3086a 0xe2c1c489d5053e 0x25ca030c7c50e62 0x15b4164853508e2))))) (q (q (q (q (w 0x21fc36385910bc6 0x7d4328821b0212 0x2b52053c2e30bf6 0x2bc33d84eb08a6) (w 0x5cc5128a63053e 0x1f5c05385a3096a 0x18451f89d50e06 0x15c17d87c50e62)) (q (w 0x86c1768113066a 0x1f0c21a8605004a 0x1da40718786804b 0x443c34025804a) (w 0x197c3734025804a 0xd841cd40618d1e 0x143c1b0860e814f 0x27b2057c68f0cee))) (q (q (w 0x13dc34d41e385ca 0x1f5a103c4c70316 0xa341144025804a 0x26d417183931062) (w 0x8fe0c083608453 0xe5a05ec0bd072d 0x8fe2638399047e 0xcda13bc59b1431)) (q (w 0x182a13dc6450b22 0xb1c495814101be 0x181202ec68f00ba 0x19741f740118022) (w 0x7fc04240df8cb6 0x4600887be810b 0xf4a0a0c64f0471 0x15dc34383450a16)))) (q (q (q (w 0x1e1a11cc5a3056e 0x1a2a008c2ed0022 0x224c3e0428d856e 0x443eb4025804a) (w 0xa7e07e870c8023 0xb262a282e90c79 0xb9631384d30ce1 0x62187c5810d15)) (q (w 0xe1c44943258512 0xdc60ac86f0868b 0xe1e29986750a55 0x14b4299850f0d61) (w 0x58428a43938f62 0x9421a416189c6 0x1dcc2d485ba804b 0xc1a210c45f06e2))) (q (q (w 0x25a17ec9e505fa 0x443df443584fa 0x942008c821004a 0x78a012c66505d2) (w 0xb8c0ab42518cae 0x55e190822906ba 0x2022114c1d10875 0x6fc177443b82f6)) (q (w 0x19bc0d7861f037f 0x9fc101445389e2 0x138e1418ad2892b 0x1d9a278c6b70f4d) (w 0x17342ab4515920e 0x234a2a0c5370b2a 0x11b4048848902a2 0x2b9403486eb0daa)))))) (q (q (q (q (q (w 0x19041e6856b0502 0x6c436980688b17 0x14141a78913003e 0x25f4140894b0b9a) (w 0x2b941e689610ad6 0x14dc2ca86410962 0x7e2a083b50746 0xd3c4d7842d0e29)) (q (w 0x10b612a854f0b9a 0xfe60b6817507f1 0x10b22d2c4d10a41 0x10b62a083a3076a) (w 0x136626c84d50a35 0x66e0cd82d70405 0x135e26b84d30a35 0x136626c865b0879))) (q (q (w 0x16e448982591561 0x135c21e82598b8e 0x15b41db819b0c4e 0xf6c26c83dd0b32) (w 0xe8c1da842d0ad6 0x165429b8ae50a82 0x9620cdc4b10c82 0x169429142598a6e)) (q (w 0x5b40ba83ea89af 0x1b5c12c840109ae 0x2b9426c819b0da6 0x15ac1ed83b50746) (w 0x12c42a08537085a 0x80a0b6c6410b2a 0xd3c49985050362 0x1b441fc84d70b9a)))) (q (q (q (w 0xf6c1ee859902da 0x2b94216856b0ada 0x14dc2ca86410962 0x5b62a083b50746) (w 0x1db4278832b0fb1 0x31c16b86c082eb 0x5d410083010606 0xe241a58701031e)) (q (w 0xedc1d18ae50a2a 0x138c1c681730116 0x7c0b6829d0a6e 0x7e32085950a82) (w 0x7c0dc81fb043d 0x7e2ca816d053a 0x1dea045c59502a9 0x2b743b340c78972))) (q (q (w 0x142c3c141558f6a 0x1dec063865700f2 0x1f420aac1550252 0x1e0c327850b0b46) (w 0xd4c3bd80c708e2 0x5b64ac87ee818f 0x102a0bac805156e 0x193c28584970c66)) (q (w 0x3a43f3418f8982 0x5d40c787fd156e 0xfc0aa80c706a6 0x25640a187ee818f) (w 0x55625c80788287 0xf6401f872f0285 0xb6c4304143803e 0x95409d805b0fce))))) (q (q (q (q (w 0x1a0c2f1856d03ea 0x16a09dc5a30a6e 0x954331813b0ca2 0xd4c00f86410b2a) (w 0x31c0a187b510be 0x7c1ec895b0716 0x97457a858a818f 0xe3c15282270362)) (q (w 0x256c4b084ab0b2a 0x22e29b80c70116 0x1441f280ad023d 0x4ee06d8710818f) (w 0xfaa0a1c21b03bd 0xb0c0084175838e 0x66e1608010831f 0x24820e3c53d0939))) (q (q (w 0x118429541df8cc6 0x198c3cd41fb8312 0x14dc2b585e303f6 0x13dc3b987eb0b12) (w 0x193c28580790796 0x1e45ab87890c82 0x12d4251864f0a16 0x12bc3f384b70fc2)) (q (w 0x13ac5ae40798fde 0x2aa41fe81fb8a0a 0x13141c34259869e 0x258c23281670ed6) (w 0xb0e1a987b30716 0xb5e3f585950fc1 0x1a9a195c17f0031 0xc0c0a482d90d86)))) (q (q (q (w 0x1d5435481f50602 0x271c544838b0f4a 0x153c1a786450e6a 0x1b7c06942d983fe) (w 0xd4c2f3828d0926 0x198c3f3857b05b2 0xb6608987db0fde 0xecc1da8539020d)) (q (w 0x186c32e84e70aae 0x17342ca866f0ce6 0x2ac43f387dd0e6a 0xa32180c7db069e) (w 0x271c34683530a16 0xb643b5805b0f4a 0x9542bd87ef0cc6 0x1fac3f387db05f6))) (q (q (w 0x1cba16cc7e10602 0x1fbc3f38301807e 0x2aa40fd42d985b2 0xd3c3ee873505b2) (w 0x184a0fdc7db07fa 0x142c34280190512 0x14142d1845f097e 0x196432e864f0d7e)) (q (w 0x1fbc2e185cd0b9e 0x1f7439a86730ce2 0x14a2144c3fd069e 0x1fbc285845f0b46) (w 0x101c14484e7097e 0x1f9c1fe81fb0512 0x7ee3ed87dd0e6a 0xe2c1c783570ae5))))))))) (q (q (q (q (q (q (q (q (w 0x96421f4289869e 0xd3c55887350fba 0x1afc44442d98fb6 0x19bc2e185cd0fd6) (w 0xe1e273834f09aa 0x10ec05285d10f49 0x168c16185330fda 0x9640ac834f08be)) (q (w 0x1f6c39a87dd03f6 0x19bc30f86590fde 0xe1c16c85cf0f12 0x9640ac834f09ce) (w 0xb0e3ed87350fba 0x49405280c30f49 0x168c2d381950ed6 0x19743f5843d0512))) (q (q (w 0x1fbc2e185cd0b9e 0xff416186730ce2 0x1f740fd82590902 0x1f6c1a78ab10e6a) (w 0x187448b81988187 0xf3425586450c36 0xa2405689bc832b 0x19bc58d85cf0886)) (q (w 0x163c1e681950ce2 0x1fbc33185a30fda 0x2ac41fe835306ae 0x1f84255834f0c8a) (w 0x1f6c0fd82590186 0x5da056c7350fba 0x5244394177869e 0x16c3f74195829a)))) (q (q (q (w 0xe2c3d2819502ee 0x1f8425580ad138e 0xd3c0fd82590186 0x9543ee87350fb6) (w 0x13fc4af40ad85f6 0x20c13c80208187 0x1acc37180c306b2 0x19cc30e84eb0802)) (q (w 0x864d78ab10cde 0xcb40c8827d0739 0x5de0ee80108107 0x89432e81ab0895) (w 0x6ae2a483b0832b 0x6561a78ab10329 0x5c00682450759 0x7560ea801083bb))) (q (q (w 0x184c297850906c1 0x200a0fdc4c70dfe 0x1c9c008422588be 0xb0e16889148513) (w 0xb661f28abf07c1 0xcb607680db0e31 0xcaa1c3c5ab150d 0x19044ae432b88be)) (q (w 0x4060808010871b 0x15aa1cec5db0021 0x1d920e3c571038e 0x21b21dbc44509e6) (w 0x142c35d43db82b2 0x2f418943dd8b46 0xf961e6838c817b 0x1f404f807113cd))))) (q (q (q (q (w 0x1f633183430266 0x142c3af84bf0649 0x130c0d487448267 0x25c18043258b5e) (w 0x1dac1a88416812f 0xc0647f876b1126 0x29ba200c54d0021 0x21a2203c83d143a)) (q (w 0x14f422084e90e5e 0xa8c0ba440b8846 0x101c13c840b0536 0xf2c338866f10b6) (w 0x14fc3ac80fd01f2 0x21dc05985710c36 0x2d24575827b0b1a 0x5d60fe85910c8a))) (q (q (w 0x131c1cd818b0f39 0x15c4203829906a6 0x14fc3ac80b301fa 0x7f45a4882b04f6) (w 0x204c322859110ee 0x1af44a483ce8547 0xaaa205c4b5119e 0x5c408a80910dba)) (q (w 0xe0413c82a30816 0x14f407e80f9080e 0x21dc05985710a7e 0x20ac3ac8b4904f6) (w 0x7f42c886450b1a 0x290a0bac30102ea 0x2ac4a442a38122 0xaac2d982a28557)))) (q (q (q (w 0x3e401c85910536 0x124520440b84f2 0x1bb43798699046e 0x9e407c840b079e) (w 0x16440fe8039080e 0x2c40a089ba8093 0xf2c02484a30c76 0x15c443b80f50a7e)) (q (w 0x2d240598aeb04f6 0x7f42c8821b0c8a 0x2ca07cc30102ea 0x5060fe859101fa) (w 0x9ec29f804910ed 0x3e425a85711692 0xc043228aeb0282 0x1260fe85910166))) (q (q (w 0x110a07cca271605 0x2aa43388a9f0846 0x38c3ce41418cde 0x246a0bac58d0092) (w 0xeac2b2430181d2 0x224c1808048880f 0xd4c37b807a8603 0x5d42ed859110ee)) (q (w 0x10b606b871e8817 0x9c420582491436 0x14d402481ef0582 0x5d42ed830104f6) (w 0x39446d84068583 0x1e24072c32901aa 0x14d40ba80110bb6 0x1fba203c04904f6)))))) (q (q (q (q (q (w 0x12407284070dee 0x21dc1a9827b0a6a 0x5d400885db0b22 0x39600882c103de) (w 0x87c02082790545 0xa8c0d480e48547 0x7f4059814f0072 0x122072c59110ee)) (q (w 0x3940da82a39236 0x22a419487ae8583 0x101c4948732880f 0x6a40ba80490582) (w 0x39c0244175818a 0x1240898a7102ea 0x2cc01c864515d6 0x14fc31181fd0b22))) (q (q (w 0x5d607281b704f6 0x1a643568ab900b1 0x5d402680ff0906 0x2bac0248113036e) (w 0x2cc01c86450ae2 0x394110827b0a7e 0x1662c881fd0602 0x2cc0a78039088d)) (q (w 0x16410f82790082 0x1062c8887703fa 0xf3a02cc5030a41 0x2a402980590d92) (w 0xf7c527405384e6 0x16408183cf0002 0x1c3c36286cd0de6 0x14c1ff8091046e)))) (q (q (q (w 0x1b2c0e5400183fa 0xe141fc821f143a 0x61aa81fd0002 0x88a048c38305e1) (w 0xf3c1ef88930702 0x8dc38786f300b2 0x1644048805307fe 0xd540a7803903fa)) (q (w 0x41a7814080a7 0x2bac024811300a6 0xe432285710b1a 0x188c0fe80b3029e) (w 0x9ec29e853f0c36 0x164443b804106aa 0x1a7455c83ea8003 0x2bea029ca1d0446))) (q (q (w 0x14c153838507ee 0x402680ff0906 0x53c29f804106aa 0x9ec2b888770072) (w 0x164432280b315d6 0x13ac21e400183fa 0xf3c37683a509d2 0x216c424883a8083)) (q (w 0x10428f84fb0932 0x9ec2c685350a7a 0x164410f81a90946 0x425884a703fa) (w 0x9cc05482a706fa 0xf41aa82370b22 0x129c1e786f306ae 0x19142b880010962))))) (q (q (q (q (w 0x164443b81fd0b22 0x14e2c888768083 0x1f9c46081a91091 0x163442d883b01d2) (w 0x9ec02484b10a6a 0x4202cc001094e 0x1ec178409190fa 0xf2c34f864f0fde)) (q (w 0x2cc311857101ea 0x128c02c81fd0b22 0x2a613d86450002 0x2a2072c8df102d) (w 0x164072804901d2 0x15c41e580b301ea 0x104322859103fa 0x15c2000c0010946))) (q (q (w 0x1f9c3f08041879a 0x204c43d88bc80b3 0x204c26380010092 0x26dc2c68353008a) (w 0x124265845f0d2e 0x168c42140a98002 0x39452889b681cb 0x104022880b0322)) (q (w 0x4322859103fa 0x2a620080a90092 0x20440c884c71179 0x26dc1a98893069a) (w 0x153400880010092 0x8fa054c1250152 0x443b83530652 0x256a072c5910092)))) (q (q (q (w 0xac4008834f006e 0xa6409382230a1e 0xdc11140ff8b22 0x16441a782a112b6) (w 0x176c4738722806f 0x217c07f80370022 0x44c072881106aa 0x21dc1a980b3029e)) (q (w 0x16440fe80490002 0xdc2d1885e806f 0x163442d40378002 0xde05487e7006e) (w 0x20d428b8165047d 0x136c263845f0032 0x132c22f82250032 0x104194858d107e))) (q (q (w 0x19142c881fd006e 0x426380490322 0x642c687ea8033 0x182402c40198152) (w 0x191400c80e500b3 0x402481fd0b22 0x16200cc0a9024a 0x1240fe85910c8a)) (q (w 0x16605481250002 0x2ce02c80010619 0x22fc07080d504bd 0x210c2d186630036) (w 0x4024805306a6 0x19142c881fd0082 0x6e01b80590166 0xcac299850f1259))))))) (q (q (q (q (q (q (w 0x22fc1a0824702fe 0x29416e86630022 0x132c22f88690b46 0x20fc41587591026) (w 0x14c2c683530fd6 0xdc02080190036 0x7f42c886450152 0x210200cc0010092)) (q (w 0x131c053401b89ee 0x224c1a688170322 0xd4c24c850b0a1a 0x400c84c100a6) (w 0x122000c2a30092 0x1e62000c00101d2 0x15ba00cc76501fa 0x1daa01bc3a50752))) (q (q (w 0x6c008404180f2 0x12603d89708037 0x42029c5ad0d25 0xd8c1cb4059848e) (w 0x1ee0fa80c080f3 0x2960ab862902b9 0x92a054c4b91149 0x239c00840b38a96)) (q (w 0x173c0d780de8183 0x396327885281ab 0x4207fc34f0861 0xaf40084103857e) (w 0x5060f48010824f 0x420a7c1d30021 0x1774008415783b6 0x5962ea801082bb)))) (q (q (q (w 0x420bac2750021 0x177c008417f84e2 0x1d603a8010836f 0x420e5c25503d9) (w 0x92400841d38572 0x1de03b801083b7 0x420f4c5d70021 0xabc00841ed849a)) (q (w 0x89613580108443 0x42038c0710021 0xcf4008407380e6 0x91e4728010846f) (w 0x42124c8fb0021 0x9542de424b9382 0x97e4078010849b 0x42135ca550021))) (q (q (w 0x10540084271917a 0x9d6562801084e7 0x4209ac2550269 0x267c008427b8df6) (w 0x9b613680108547 0x42153c6530021 0x95430242af93ae 0xae630a80108563)) (q (w 0x420f3c1e70021 0x214400842bd908e 0xb064818010857f 0x42180c5310021) (w 0x95402d4329932e 0x2ce059801080b7 0x7c2195c6170021 0x5ac00841f184aa))))) (q (q (q (q (w 0xcf632a801082d7 0x421aac4490021 0x21ac00843398672 0xe0e23b80108703) (w 0x8c2004c2550011 0x8b4008423184aa 0xab61568010845b 0x1a520afc15f0021)) (q (w 0x1d5c008425584aa 0xf7e3a18010870b 0x421f5c6b50021 0xd7c00843f79436) (w 0xfe63e5801086bf 0x42013c0270021 0x1f40084387870e 0x10bc219847e8023))) (q (q (w 0x914006876280fb 0x3c40af83ae801b 0xe0443642458c66 0x197c3d9868287ff) (w 0xfac0b2860f08ca 0x32200c34d0bd2 0x12542b6400d802e 0x2ac56444079142)) (q (w 0x101c1c4838b15a2 0x1a6436d87170da2 0x15c57282d51052 0x6cc0e285370b12) (w 0x44427e40ab837a 0x29ea16ac2e30686 0x5f40c644078b26 0xb2c19d417d8732)))) (q (q (q (w 0x6520bec17d031a 0xd3c49a418d86fa 0xdf64c3860c832b 0x102e26f8b2101bd) (w 0x105619d8193105d 0x102e10b89050815 0x41430f85550cdd 0x21a44fa889305e2)) (q (w 0x1d843de85af0dca 0x12bc42f808d1066 0x131c40b81131376 0xf6c434442f896a) (w 0x25fc17a84e7037a 0x44c4dd84b5085e 0xf6e257885f08e2 0x10be17a8adf0155))) (q (q (w 0xbc43d08207102e 0x23443488331126 0x26ec25a84af10be 0x16a437244318226) (w 0x12bc4dd885f0862 0xefa218c113096a 0x246400a81250bb2 0xf0434b83710dca)) (q (w 0x560ac845f0b52 0x49c1fa88390479 0x6f40e080470f7a 0x201417a81210352) (w 0x56422f84311126 0x1ef21dfc01510d2 0xcba1fac5af062e 0xbec308823b098e)))))) (q (q (q (q (q (w 0x15bc03485e303ea 0x1bb436883cf0ad6 0x7043de8699024e 0x6a40de81b3038a) (w 0x162429b821707e6 0xfd41df8481011a 0xf6422f801510d2 0xbb441987610226)) (q (w 0x2cf415443bf80ae 0x6f41c7838b04f2 0x85c56586db0382 0x2012154c8330ec2) (w 0x1ef440b889304de 0x10c417a81bd0552 0x287c028855c84df 0x14613c89490242))) (q (q (w 0x3ca154c0270f41 0x1441c5402b8056 0xaa440b838f079f 0xefc42184310ec2) (w 0x20cc3b084688553 0xa741c5804b143e 0x210c218838f054a 0x68a025c2a9077e)) (q (w 0x4843de80470642 0xbd440281a91292 0x98a0d1c4311126 0xb1c2d583210566) (w 0x1ef416381a28567 0x21a41df8843013a 0x12c40b82a904de 0x68e0da80268097)))) (q (q (q (w 0xbd2137c2f50f42 0x35424641a38346 0x6be2298ab1035e 0x1d8400e42a9804e) (w 0xefe218804b1066 0x5fc23385690c19 0xa9c1e2899b04d6 0xb1c1808177073a)) (q (w 0x1d84154426b8b56 0x205c2128aa91066 0x12c3d08217077e 0x256a025c0490862) (w 0x3bc3f742a9869e 0xaca025c7a10096 0x68c40287bd06ba 0x68e3f780491126))) (q (q (w 0x25643f780491125 0xf8c08a86ae8567 0x1d342c783cd0b6a 0x210c3b0885f07a6) (w 0x15c024816902de 0x44c4dd89590fde 0x4543338064822b 0x1963d083b311ee)) (q (w 0x158c2a280db0761 0x54370899b00ca 0x12c3d080ed05ce 0x2a4c15988050b56) (w 0x1964ac87ef0092 0x36c3f789c30e21 0x24208ac0ed01de 0x4543de409183aa))))) (q (q (q (q (w 0x68a032c7a100ca 0x44c032881701de 0x4ea00ac7a1002a 0x1e8459b826d01da) (w 0x5443489590fde 0x126024826e802b 0x25643f78b37004d 0x543d08173102e)) (q (w 0xb0413540278096 0x2014052800680cb 0x25643f7806510ae 0x1e840b9881702ce) (w 0x9c434804b002a 0x1ef4024816c800f 0x12c0b98817000e 0x1e043064007802a))) (q (q (w 0x9e073842c802b 0xd4c1ae89b70f15 0x12e060871e8093 0xdea032c151086d) (w 0x49c3bb40a58ca2 0x4ee2be87a0822b 0x7c20a8c50f04bd 0x263a0b6c36304fa)) (q (w 0x9f43d8868502a2 0x7e20a8c3630cc6 0xff43d08663031a 0xaa4150878f0e52) (w 0x1e820c6c9c706a6 0x6743c9849f0d52 0x6a43b181ab15c6 0x37417c876501e2)))) (q (q (q (w 0x67615082dd01d2 0x68e06e80f10ec5 0x50c3c2819d0f19 0xce40d1414386be) (w 0x6ae0d1878c833b 0xccc10881db034d 0x1e340a7819d01d2 0x6ac16f85490286)) (q (w 0x1a3410287a0829f 0xd4c3c5831f0eca 0x50c3c689c7031a 0x1aac3d04143829e) (w 0x6ac0a18785029f 0x6361ce85ec8287 0x8443c589a10f8e 0x15240ed8601034e))) (q (q (w 0x50c3c4814f05d2 0x1e240a787850922 0xbd20a7c78d0286 0x1e240a781a90c02) (w 0xdcc102414f8286 0x1e3c394840b0f42 0x1e240c6879d0c02 0x6760d4878d0286)) (q (w 0x1e2c0a188930f11 0x50c3c48601033a 0x50c3c4878d13ea 0x1e245b782f4833b) (w 0x6a409a86f8834f 0x1e142a389230e3e 0x7043ce81ff036a 0x6743c6814f034e)))))))) (q (q (q (q (q (q (q (w 0x1a9a09ac1430f12 0x12ac33c4143832a 0x4a422780530f26 0x5a40a4814d0eca) (w 0x1ca41a2878b0286 0xa843c281350f1e 0x19440f841298f1a 0x5263c587a10b46)) (q (w 0x1e2a0a6c35306ae 0x35c38f8607129e 0x5340a1414f81ce 0x1e3c394838b071e) (w 0x53a0a1c78d0696 0x52c0a6c7850b56 0x50c094878d0eca 0x15d41fe81488297))) (q (q (w 0xe241a9814b032a 0x1e3c39481430252 0x1dca094c78d0696 0x2464092879709ea) (w 0xdc40ac845f0d2e 0x161c2c787930782 0x72092c1350252 0x5343b24129896a)) (q (w 0x1e3c3c68125118e 0x1e4a092c78d0922 0x1e64186814391a6 0x7ac14241498c82) (w 0x23dc3cb85c30aca 0x1964330865f0cde 0x107447c414b8c62 0x12220a6cb1b087e)))) (q (q (q (w 0x173c0a4806580ca 0x19c4339861d0cba 0x18642c784ab029a 0x1e3c3cc830d0f26) (w 0x10820a4cab10c82 0x12e401f845f0266 0x52c2d181490e5e 0x4943c481350f42)) (q (w 0x1e4a099c78d069e 0x75c2a28aef1092 0x3a43b2878d0346 0x52609981250f12) (w 0x1e1418e85ab039d 0x12d409080470292 0x3a40d1876502e6 0x1e3409287890266))) (q (q (w 0x52432487648243 0x4cc3c7872901d2 0x1e2c3c681250f12 0x33c49841218242) (w 0xa8c1a184fd0022 0xb8c33186510492 0x33e0b4867a8023 0xe0413d89450c79)) (q (w 0x194451a81a305b6 0x11d415f80f2824b 0x25cc23a838104e6 0x332092c3f7024a) (w 0x139c24740cd86e6 0x108c2da80fa8267 0x56433787990f26 0x7430f86250972))))) (q (q (q (q (w 0x180425182f112fe 0x39c3b281330062 0x68c3c480cd0e3e 0x49431886370a8a) (w 0x4d4320878f0e52 0xc63d081210f1a 0x1e3401880450f15 0x30411a88fc819b)) (q (w 0x1e2407481a303ce 0x4843c68031019a 0xbc2018c121073a 0x1e3c1a68893085e) (w 0x1e34018879d026a 0x3ee20f843e819b 0x3a4066c0cd0f11 0x86c05080048243))) (q (q (w 0x1e2c19983530f66 0x1e84331881f0546 0x1d940d1819703b6 0x4d43c787290242) (w 0x1e3417680310f3a 0x68a002c0cd06be 0xbec19981270182 0x170c066835f0f1a)) (q (w 0x11cc1224005800a 0x143c582db0b7e 0xc406681350226 0x1609087650f42) (w 0x1401885cd0f39 0x143c6891d0183 0xd3c55840cd89aa 0x70c090c41f0772)))) (q (q (q (w 0x1e3c00f85590aae 0x4d429b85890f1a 0x7e00280310f3a 0x1a42db846d14a5) (w 0x186440686d30d3a 0x13b41ec87990e12 0x107c0908107087e 0x155c3cf81b10766)) (q (w 0x1e3c394889d0ab2 0x14dc2c486410f1a 0x14018879d026a 0x334060801f09ce) (w 0xc43ce878d11e2 0x22a41334005800a 0x6ba00fc0050636 0x1e24018c21716b2))) (q (q (w 0x2aa43c78729003e 0x54c13f8358803f 0x258c18384870dc6 0x19cc484861d0c7e) (w 0x228400040698ce2 0x3062e188b503ca 0x30433780211569 0x1c6c16e89550f0a)) (q (w 0x6403484eb080a 0x1e2407487650902 0xdfc00f878b10ae 0x1e3c5548ab1000a) (w 0x1e142d5805c803f 0x179c39d804d0eca 0x1e3c39487a10d1e 0x25ec2034021800a)))))) (q (q (q (q (q (w 0x13ec252404d838e 0x178c2f286870502 0x11440078785009a 0x163c30c82d9089a) (w 0x1e841b4868f0bce 0x153c002878f0e52 0x1e2c24083d30f26 0x1014374871b0042)) (q (w 0x1e3c2e185cf07de 0xf4c3c98ab11552 0x2032007c481003e 0x1c6c2f381990f9a) (w 0x1e8430d84eb080a 0xf4c007866f0ce6 0x1e3c240801f0f26 0x952007cab11552))) (q (q (w 0x1e6400287a10c9e 0x954002400f801e 0x861338788803f 0xd41b386670df1) (w 0x166c49e80190536 0x212451087930f16 0x1e3c133854503ae 0x3a43b2886f0f0a)) (q (w 0x1e24026c00505ba 0x3e007805d86a2 0x3a43b989950f11 0x129c3c987650f32) (w 0x3e00784b1096a 0x2440ed84dd07fd 0x39c06b871f03aa 0x99a034c4c90782)))) (q (q (q (w 0xc62060ca35145e 0x3243fa833f0d8e 0x1e2c2f080490196 0x50446087850e3e) (w 0xc2442c81a902ee 0xe7445a80c10f12 0x3c00283c100d2 0x7d43fa831880d3)) (q (w 0x1d943c5827706ba 0x35c06580c91182 0x1c7c3c482eb000a 0x50451a81d50f0a) (w 0x1e4c00781a902ee 0x10c2f640c180d2 0x7dc0ff80f88193 0xaac1dd40cd83fa))) (q (q (w 0x88c4d9896f04f2 0x28ec06481ad019a 0x166c258878f16d6 0x443d040c980aa) (w 0x141ae821b031a 0x1e4c06280c90f16 0x1d9400780c100d2 0xfdc07a88248023)) (q (w 0xd743b280f3127a 0x5d2066c2e3000a 0x7d411182990056 0x1d9402a859b019a) (w 0x32407b893c8057 0x1d94008802b0f16 0x3040348793001e 0x40c0bf401185da))))) (q (q (q (q (w 0x76c17484270ff2 0x44013802b945e 0x46060800f000a 0x82013c00f0739) (w 0x14013802b0022 0xdf2008c0c1001e 0x4042b080b50d1e 0x5d418085ab005a)) (q (w 0x5fc02c802183a6 0x443c281d30182 0x3c1ce800f000a 0x1e2c4138266801f) (w 0x190432287890f42 0x542008c00500ae 0x9f40b686630d42 0x4ec008800f000a))) (q (q (w 0x105411f40278f42 0xd8c3d0402b898e 0x23b40a1402d800a 0x198c3af862b0f32) (w 0x1e8400284c704aa 0x10fc26884d3005a 0x173c2e485c3004e 0xb63c78011001e)) (q (w 0x19c448481bf01a9 0x1343c48217005a 0xb63c7872900ba 0x1343378b4f0f11) (w 0x4da016c02d00ba 0x92419f86670196 0x1ec40c0833100b2 0x1e2402482710322)))) (q (q (q (w 0x140158785098e 0x3c406e804a8093 0xe74002819b0092 0x9c0168011001e) (w 0x5dc1168020804f 0x131c0cd839d004e 0x14008800f005a 0x1a1c4a582b6801f)) (q (w 0xb1c1b087850a1e 0x1a3c007879d0336 0x1de2008c00506d2 0x141b480218cc6) (w 0x1ec41cd40278ca2 0x441b4868f005b 0x84c03f4049800a 0x2bc2e1815d113a))) (q (q (w 0x1e740248abd0c62 0x116c2858651001e 0x18401385070f2e 0x2d0c1bc4027800a) (w 0x19441b4832104c6 0x12401387848093 0x2982008c0050022 0x6443d8833100b2)) (q (w 0x81411f839b1296 0x1a3c007879d06c6 0x9e10d8011000a 0x10a428782b70d0d) (w 0x66c16583611296 0x1a3c007879d004e 0x5640474027800a 0xe3404b87990c32))))))) (q (q (q (q (w 0x1a1c3d885e3056e 0x1a3c007879d06d6 0x156c1c94049800a 0x1a3c0ac845f0ba2) (w 0x12c30c82388097 0x1e6400c84af0916 0x12427d85070a16 0x1e2c32280830eca)) (q (w 0x9c3c282c70022 0x460028363000a 0x12013c3630009 0x12024c64f03be) (w 0x8cc0ba40218042 0x1e40ae818f00ea 0x14441488797003e 0x26fc02480210cee))) (q (q (w 0xb1c327868f004e 0x193c4b4401f800a 0xfc405b82708043 0x184c28e894b0976) (w 0x282446485c30766 0xb2c00f87850f8e 0x843cb829108ba 0x178c1c683cb137e)) (q (w 0x1a3c3f6864f0d06 0x86007879d000a 0x15b43c481c90f15 0x178c0108641066e) (w 0x1a3c3f686830a6e 0x1e142cb864f000a 0x198c007879d003e 0xd0a00fc00506c6)))) (q (q (q (w 0x77c343862f02c2 0x14347866306c6 0x262010c011003e 0x28ac3c5858d06c6) (w 0x15b40fa80050d1e 0x7c3cc86430a6e 0x8415b85890bc6 0x46a013c00f0f3a)) (q (w 0x27c0a3844702e2 0x1d9400c8963064a 0x8043c282c70bd6 0xdfc39482d10b1a) (w 0x4425380050d1e 0x7d41c686190bde 0x1e6432185370ada 0xadc2c485e3003e))) (w 0x1e24007879d0042 0x11804e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,60480052191273),(2,1573020),(3,2080793),(4,810740302977589293),(6,128657491853377),(7,1876124),(8,17114038327),(10,589330793883406368461481697377),(11,128657491853475),(13,118757792677932),(14,240186966424658279866619338758),(15,17114521756),(16,17114710172),(18,15772139683),(20,1126006021392851088),(21,12953518176),(22,9445602264932790157408),(24,29319771836858589518340102),(25,108312969625746),(26,15638241382),(27,531481937547124774),(31,13423403111),(32,98966247776308),(33,3800358072196287201305),(34,4362526773),(39,3579064689608527888401),(40,217899512134945349225232408582),(41,125907571646617),(43,974901),(44,11745452076),(45,9408659225637147746329),(47,824257699197952052),(50,160630891404973662652131333246892238225474),(53,70126147119322284827148440),(54,900803498022609028),(55,529870376669163829950157144080),(56,79724056453164),(57,86321394720812),(58,112709673787436),(59,86321126219820),(61,8560230603689764724775),(62,130306625126605),(66,125907236061286),(69,255046176163251007742227619872),(70,118210989703264),(72,1031444174589943852),(77,100067035119783),(78,32988905971753),(79,11678236816),(81,3557138468),(82,9445881521095505600608),(83,1153027620230922398),(84,9408839394920741650528),(85,17614360282423149048046542276857847845),(86,864790088193048621),(88,117661167190105),(89,8670771446647633502252),(92,9408776336827094974560),(94,633899656173319997991035486375),(95,9445732885817342435424),(97,35666890743346461774700575),(99,31435318265738588806365201),(103,10967449453086248512873184473846513670),(105,98966919389236),(111,217711557312578),(114,9445881521099197046880),(125,3911142140323983564866),(127,55529699647529),(129,106114751537196),(130,140213118480176266029821571869199432884230),(132,1153061708849668198),(134,9076766467048917327968),(135,100065961246871),(136,117658147291287),(138,9445795925763610640428),(139,26900997842411247316148249),(140,9076667383459068944550),(145,9224444023324234039398),(147,11879653420),(148,29318886388639451832328198),(152,106115154387046),(153,14831591477),(158,1067481769849749549),(160,125905155432492),(166,19608263130766042024916703137822720066),(170,1108007568553853024),(171,92919806599212),(172,14564270176),(174,15906480172),(175,1126019765556764716),(176,122609909063777),(177,61027257909295),(178,15906725932),(181,633883637795493608714627383340),(186,1062946280089681964),(187,125905424130092),(189,88521357631584),(190,140750441873561),(191,1062946280492531756),(193,486421748661985321),(196,88521223315552),(197,106113677893728),(198,125905088069676),(200,106113677860960),(201,106113677795424),(202,14647012067838475476998),(204,463924643527991334),(205,12953460780),(207,8671014675663201566822),(208,75566940379783134308384871),(210,9408839397670125191322),(219,130307497500716),(229,6641584561993418833965),(230,12886253632),(234,125905155678252),(236,1648378493627015228),(237,11476951084),(238,128657491853511),(241,9224480048271284691107),(242,463904850170945558),(244,130307900350508),(246,15771983916),(247,12885426217),(249,137451906982042),(253,584377824357790933357278576736),(255,15369789542),(257,10846928735012546469922),(258,140200484061280),(259,110513871888480),(260,92919941062758),(261,9224362946982444843104),(262,96218610196582),(263,100616656707686),(264,100616522457190),(265,100617059360870),(266,819750800968704165),(267,4026966035),(268,819750800901554279),(270,292180447668748317349927657494),(272,106114751782956),(274,130303604662316),(275,56631627194404),(276,125907571646627),(277,1108009768114151602),(279,55529028624429),(280,70730204146705235390537773),(283,1126000522693836844),(291,1031425481080111148),(293,129205368447020),(294,131403116462125),(296,9224403479381037998243),(297,472936922368302842318548049924),(299,59377654865956),(300,3578965623612878725126),(301,1126006021661343888),(303,106114751643692),(304,12080922676),(306,302087898541575205822409383942),(308,14899962013),(310,10940031020),(312,1153027620230922284),(314,923330843350638636),(315,328785315336847385),(317,125907840032812),(318,141304358510688),(323,819752450236145829),(324,125907571097644),(325,131403519107230),(326,9408965512753543888998),(327,67405547480326508163293320),(329,1071982617677865062),(330,609136625364764877852272533606),(331,391847256133115929),(335,292184982579589072035701514265),(339,125905423613996),(342,97318121750572),(343,1044961021389996076),(344,105557210341421),(347,17114718310),(348,1031414485225668652),(349,9076843043634604195911),(350,9224434986983156326444),(353,35737819324452),(356,1126035162142490787),(358,1058442680797257772),(362,5172633493307652616791786362437735),(363,1026930678283706420),(370,4501537032623337472050),(377,360328107062009881),(379,9445723876418326364256),(382,292182262275129489041381335062),(383,9076870068534930620518),(384,125907236102188),(386,15905292341),(391,77078245480484180512456806),(394,828762947690086502),(395,55529364168745),(404,1058473471150161964),(405,1067479020399124524),(406,125355198488676),(413,12953575568),(414,125906228920364),(415,12752076954),(420,8449514118697630974054),(426,15771418668),(429,2324532972958062346246),(432,12953460894),(434,12148080680),(435,1126024166086426726),(439,1107986675685253289),(440,125908779868256),(449,1062975417483051052),(450,1148518520830689324),(451,1112518865701904428),(462,15906676780),(464,89070240825411),(469,108312768168068),(470,109412279795844),(471,14161297540),(475,1053963822531018776),(476,32039854976034099578814468),(477,163424709612943488351884935172),(481,128657491828933),(484,8412706208291262922952),(487,1785032804014341061554635765129222),(488,118210990497894),(489,14362935495),(490,9076870068534930358374),(491,148380726074053605918843234574035759185924),(493,9482770417124356038681),(494,1148555358362189920),(495,9445881513397984215084),(498,495452590638293065),(499,7969961814379738636420),(500,9445881521097921052768),(501,77077802447801610599366700),(507,1062975421308510252),(508,9445804952206936621100),(510,35737819275309),(512,633902378211971616316691226668),(516,112710814679172),(517,30528955910892999875665926),(519,887299843549888613),(520,4056937535863762914958918949142660),(521,120407396073604),(523,10200907800),(524,9076870065234516426854),(531,16846201029),(532,140200686117008),(533,9445804952208547586144),(538,1148536115969925216),(541,95668317429856),(543,3911142140323983622210),(547,2361466993502127783942),(554,1513262256791060496),(555,8707854107422362206348),(557,14027432032),(559,14027399264),(561,9445804950007443751057),(562,14026940512),(565,64681110387066617347891225),(567,100067035111527),(572,1126035161941237907),(584,35737685041193),(591,15638012006),(592,128108474212454),(596,3579060208551909056537),(601,4501537032623471943730),(604,14564384864),(611,17248559200),(614,977398780306587745),(624,30529029805961730265759748),(625,4353900032388126728239),(631,14832853088),(634,14832738400),(635,14832345184),(640,16577388646),(643,140202699612256),(644,122610244640864),(645,140202699579488),(647,140202699120736),(650,11274616856),(652,141304291393633),(654,1049464070926041191),(658,122610379268192),(659,122610110832736),(660,9445732885817342951520),(662,9445732885817342558304),(663,9445732885816805687392),(665,9445723876418527690848),(669,57181383073837),(675,128108473950310),(678,30240126902313),(698,14610114065644726198278),(699,15637749862),(700,131404995551334),(701,16577650790),(702,17114783846),(703,16040943718),(704,140203773485158),(705,292185285143085369019565654038),(706,140203772993638),(718,16040452198),(719,7969961829224621981798),(720,125907571605606),(721,17249067104),(728,1071984266945257574),(758,129757741351014),(760,1108014716520022118),(761,262470491963644302907209203716),(762,9445602259984987791520),(763,1108007568621101206),(767,869299193029853280),(769,56631627259949),(784,490943490231255076),(806,1062977070777794662),(835,1153061708313116862),(836,54429986775078),(843,1031443075883933894),(845,1153042464376094816),(850,18112881600839644942529369742768226310),(860,122060220735590),(871,1053969871523299533),(887,2760999),(890,486445941139071012),(892,1044961022799724708),(894,1053962173263970376),(896,10200973336),(899,756693807639068712),(910,3006759),(917,810737003167514676),(919,140202162569312),(921,864780198695960640),(932,1108014713231712358),(933,75566940379783685070979175),(935,9076870068531105128550),(936,463922444504809545),(937,7010587004609315913830),(941,1108014716520284262),(942,55528894341161),(945,89070240825409),(953,125908847091913),(958,10872881176),(968,819744202422255670),(982,7181475932),(984,106114550341728),(989,12214337590),(1007,8191327264458147430550),(1009,1004417622379003936),(1012,1071965574308085862),(1018,16577446042),(1030,4353927053985891147849),(1038,11879653534),(1046,120409476751517),(1060,125909249630372),(1067,3691421741),(1073,990910679371497629),(1074,9445881521099733450896),(1078,1031445275444134089),(1080,117657945514073),(1093,1031434827733975136),(1094,4362510386),(1095,15905800252),(1097,4026982453),(1101,468429893160771625),(1102,486445391383207977),(1103,97318120980524),(1104,201218077835327),(1105,574459795051730762488013561893),(1107,436884902144081945),(1111,1153043564894724192),(1113,90713400713261),(1114,129757741654118),(1115,463904850171019305),(1116,67401968339036117913903126),(1117,13758644381),(1120,3691421732),(1121,75566940555442764048277682),(1124,56631627382820),(1126,1044961022799585444),(1130,109961364119641),(1132,1044949474571313261),(1137,55529699713069),(1143,8707894651363879518261),(1144,55531511750701),(1147,128658230165701),(1154,119989614136328148010287110),(1156,6174507059),(1158,3837319124235667931153),(1159,10846928735012479344649),(1161,59380540940324),(1164,129208187396292),(1169,1044961022799323269),(1171,1031445275444134093),(1175,29140413947940),(1181,1130532163022225472),(1190,3837377668281373466665),(1192,292764215905984553),(1195,125909249663177),(1201,391847256133091353),(1203,30240126902308),(1207,30240126844950),(1209,140202900865207),(1212,2080921),(1215,6174507061),(1222,50581092016169),(1225,6174449709),(1229,129207985578148),(1237,1026913077574344741),(1238,8560262142083443769353),(1239,7248552027),(1241,34088551882790),(1252,9445602264933259804825),(1253,90713266470957),(1254,486445941139087396),(1257,4353823444802960932889),(1261,900819991233503286),(1273,83567246286872),(1274,4362510372),(1279,1053962173263904832),(1280,1053962173263806516),(1281,436897545118228497),(1283,468429891147669549),(1285,5905784839),(1288,1053962173263708200),(1290,9224480051020600803506),(1291,48380659310599),(1295,48382739734553),(1297,1148548761561784510),(1303,1062975419295498403),(1308,31435318265738591692202009),(1310,141302545809504),(1330,8412706208290927378632),(1331,100065826226228),(1334,55528894382085),(1340,864789545618538560),(1344,120960776331460),(1349,486445941139406884),(1350,1108004270018969695),(1354,486445941139406916),(1355,3984965149811873849380),(1363,12148088985),(1364,6510305340),(1365,3247018808627530489881),(1366,3800421132487614578713),(1368,7181140013),(1371,454899300183744557),(1383,8560081976655387877385),(1384,4353900032388126613551),(1388,7248248883),(1390,118210789040281),(1391,7181475900),(1393,328789163828871193),(1394,531481937547378695),(1397,531485236149411907),(1400,7248289845),(1402,59380608049219),(1407,125357748199527),(1408,9445804936813304217769),(1413,574464631308560197744541761668),(1414,1130529415317094610),(1415,1107991623554752678),(1426,55529699713065),(1428,1126020316118007965),(1430,1108009767845642418),(1435,6778429485),(1436,15771918490),(1439,1153052362061488304),(1444,531454995149824019),(1446,109413420777604),(1455,4989948188904125261088249311592598),(1460,119860458971290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2470910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2c3c191832105a9 0x198c008878b0ca2 0x15b40fa800506c6 0x7c3cc86430a6e) (w 0x8415b85890bc6 0x163d0800f0f3a 0x162423282b70c21 0x162415b400f8b0e)) (q (w 0x1e00387828023 0x1200cc18b0009 0x13dc002401f81de 0x9e07180048043) (w 0x218a003c979000d 0x1a024c005075e 0x117c05c404b87d2 0x1760708004809b))) (q (q (w 0x1ea2030c3cd0b05 0x2b43ec406983de 0x1fe21d800480f3 0x2d7a041c17b0009) (w 0x12047c5010ea6 0x62429940978312 0x81c002409988ca 0x12d408980b1015f)) (q (w 0x2de25a8435016b 0x2e632f858101c9 0x10a43d885850d0d 0x2fe13e80bf0a5a) (w 0x2fc27784f50df9 0x2dc397803f0172 0x128c13e80b50a16 0x249a05ac4b7096a)))) (q (q (q (w 0x142c00340b789ea 0x12d408980b10173 0x30600f8040817f 0x116c26380190a65) (w 0x32625184b509ea 0xd3445785a307b5 0x12d400280ef0082 0x202c05f84a30226)) (q (w 0x218c00240bf8192 0x2c423884a30193 0x3b400240cb8226 0x3cc59b826c819b) (w 0x32c00580130226 0x2c34128400b85da 0x11c4251800b107e 0x30406581130162))) (q (q (w 0xd3408b400b8226 0xc3c10583530082 0x43c0d286fd0cbe 0x1cbc054880b007e) (w 0x12d405a864f0a16 0x276c05f80b108e2 0x8400381130016 0x614002400b896a)) (q (w 0x2a627980048027 0x2d623982e31659 0x6e00281590035 0x1205fc0d90009) (w 0x2fc39940c1905a 0x17b41a8888e817f 0x26c2e040cb831a 0xa1c00a82148137))))) (q (q (q (q (w 0x142423e852c802b 0x13bc0fd8465013e 0x16742bf87b111ee 0x10fa06ac4c70c9a) (w 0x19bc2e585510966 0x1ba06bcadf0ce2 0x2b941ee806f8912 0xf404080870112)) (q (w 0x172c2a983d70072 0x3660d981bd00ae 0x3c02283850fed 0x441f585a3009a) (w 0x107c2ab85950b12 0x1c06c8673087e 0x196430d861d0cba 0x85c1778a6d01ae))) (q (q (w 0xd3402b8adf166e 0x183c22d8a10801f 0xadc1ef840107d6 0x2cdc2d180ab0afa) (w 0x6f42e182d115be 0x1c1a6861f0cde 0x71450583d7099e 0x2b7c59b8217037a)) (q (w 0xd3430f866f05a6 0x3c002401193ea 0x141c134400f8022 0x49c1668275001a) (w 0x6f400380050f56 0xd3459b82ef0352 0x199c0064011801e 0x1416682bd04ea)))) (q (q (q (w 0x6a40de87ab024e 0x19bc3f985c305ea 0x3c008861f05a2 0x2bd2007c34d166e) (w 0x49c2d78aeb11b2 0x162446481bd0f56 0x208c046845f0c06 0x1a008c0570746)) (q (w 0x70408a80458b46 0x170c00784b70016 0x37c16882e4809b 0x23448286a5020a) (w 0x85c02687b50e5a 0x172c2e285510aaa 0x2c008834d00ae 0x70400784af096e))) (q (q (w 0x285c205400f837a 0x461a68173096a 0x3e578800f13e9 0x11344d640118022) (w 0x13ec07a8521023e 0x127c35c83d10b3e 0x2a32026c4bb08e2 0x14641f685210c9e)) (q (w 0x1834305823d089a 0x7d42e187ab0b5e 0x155c4a681a90bc6 0x16244648aeb006e) (w 0xe8c02b84bb009a 0x80a026c4b50752 0xdc4a688a10e3a 0xc02b858915d6)))))) (q (q (q (q (q (w 0x23a001c4030746 0x1944001828d0c6a 0x1c07a84fb0fe6 0x208c24484850952) (w 0xe9402b82ed0226 0xe1a984b5074e 0xc02680511031 0xe3c14c8279166e)) (q (w 0x3c4538173096a 0xd341bf80110e82 0x178c57582b68007 0x174c2ec800c801f) (w 0x16ac0078a230c1a 0xf8402a844d0f56 0x3e1d183a507c6 0xa9c15b829300b5))) (q (q (w 0x3c2cd858f0f56 0x229c1a980031056 0xd340b9838f0532 0x1dca007c057096a) (w 0x3c00340118266 0xc41580111032 0x2841528236801f 0x1c3f9835b0cc6)) (q (w 0x3c41180c30952 0x143a083a7074a 0x229c0b9838f04f2 0x3e02b84b5069a) (w 0x1a5c48c80b703b9 0xf0422f85a908e2 0x12bc005882306e2 0x2da008c4a3096e)))) (q (q (q (w 0x24640ee86cf0c6e 0xf0422f85a90d2e 0x1152026c37102b2 0xf840b1890f0dde) (w 0x2434575803707c6 0x187c0d480cb0b1e 0xd3417882f51126 0x441fd83a3074a)) (q (w 0x3c026881900ae 0x12007c0031056 0x7b4091401181d6 0x1463318006806f) (w 0x12046c2b7000d 0x55c0ba408f9652 0x1c604982ad00e2 0x1d421c840f02e9))) (q (q (w 0xec4b7873880eb 0x15fc1ea40938072 0x1b3a050c0350a86 0x2f408c40ab881a) (w 0x3205bc31b05b6 0xcb205ec1b703d2 0xc061c00504da 0x26432888648007)) (q (w 0x20043318099814a 0x15d41fe8007147a 0x65427b8759071e 0x1d640018005069a) (w 0x26402d40a59056 0x1ee40038a3d0cc6 0x13dc00180a50542 0x534338405b800a))))) (q (q (q (q (w 0x2bfc40683cd0c36 0xd4c14b88008133 0x2642be82050212 0x56441f85a303b2) (w 0xd3455884b910b6 0x128c00181950e2e 0x1d64415805700b6 0x1d644158129000e)) (q (w 0xe00188e3069a 0x12dc25a804d0015 0x170c56c405b8006 0x21b431b88ef111a) (w 0xd34010800302b2 0x18dc23d85648133 0x35e4b98006814b 0x32206cc507000d))) (q (q (w 0x6a405280d70a8a 0x170c44987f705ea 0x264446861f0cde 0x2961a680210006) (w 0x104a064c0db0009 0x11f451780c9019a 0x187c33785c3014a 0xbd40d48003111a)) (q (w 0x22ec00240d7869a 0x15942a180d70dfa 0x170c052847d145e 0xbd430f81a90cde) (w 0x264001834d111a 0x97450583cf0133 0x223430f866f05ea 0x33a052c05b069a)))) (q (q (q (w 0x97456880a502de 0x19bc3118a0b001e 0xbd40d480cb0b1e 0xc446861f069a) (w 0x29604c805700b6 0x5bc0b484e306b5 0x163c052838f0712 0x187c31181a90196)) (q (w 0x282c44682f51126 0x16c001834d0132 0x3c00e400380ae 0xc02d8173142e) (w 0x2f41fb4003869a 0x12bc07e82fc801f 0x14942938a64803b 0x12dc005405b8c5a))) (q (q (w 0x26628087488017 0x57a052c39d070d 0x199401b40cb85d2 0x33e3338478806f) (w 0x67a06bc3a30771 0x191c03040db806a 0x76325801c80c3 0x1a06ec4bb0bed)) (q (w 0x193c00340df8ca2 0x38e32f800681c3 0x1a072c661000d 0x1a3c00340e98afa) (w 0x3b61b9800681d7 0x1a077c67f000d 0x19f400340f18bde 0x3de1b4800681e7))))))) (q (q (q (q (q (q (w 0x1a07cc363000d 0x144400341018a26 0x41e1b68006820b 0x1a084c377000d) (w 0x143c003410f86ea 0x45e3438006822b 0x1a08cc683000d 0x1a04003411b8d0a)) (q (w 0x1e34580068243 0x12091c12d0009 0x4bc00241258256 0x4ae27c80048253) (w 0x12096c1870009 0x4fc002412f8272 0x1de03b80048267 0x12039c0730009))) (q (q (w 0x514002413582f2 0x4de28e808c800b 0x23209cc9130119 0x184a09dc5e307ca) (w 0x564293860f026e 0x4fe0788118826f 0x2c020a1c16507f1 0x25c04f4145903a)) (q (w 0x4600880be828f 0xd1a05fc0ed0e95 0x32e0ed80cb0252 0x24ea0a4c0ed0231) (w 0x52e17480cb0cca 0x3240a7c0cd0e65 0xf3425683e282a3 0x165c0de8a9682bf)))) (q (q (q (w 0x5a618b881282c7 0x128440883d100d5 0x1dbc251800b095e 0x204c04e839c80d7) (w 0x230a0b1c5c302c6 0x1ccc1d78427019e 0xb3c18a85650a02 0xbc407a81a90fe2)) (q (w 0x7fc08e82f51126 0x15404e81ff07ee 0x58c03588b51016 0x1dbc10d82ed066a) (w 0x10aa035c169004e 0x1cc002409d893e 0x2e406e87de823b 0x37623884b901c2))) (q (q (w 0x51e084810f028d 0x27a0b1c49f08c5 0x5b60ad8169825a 0x3a40b7c0f90231) (w 0x5c6028808d01d6 0x38c0bcc1dd05fd 0x5ee074863101ca 0x60606f80f70235)) (q (w 0x5e20c2c00d13fd 0x1140bd804b01d2 0x52606f814882f3 0x55605c80e102a9) (w 0x482032c0650ea1 0xd820c3c0b901c2 0x1ea20c4c117022a 0x4b41ca406b80d6))))) (q (q (q (q (w 0x1641a0418b858a 0x2340758118831f 0x204400187e6832b 0xbac174872a832f) (w 0x67616e8003019a 0x6520cfc08d0241 0x3a4046833b02f6 0x6960bd81188347)) (q (w 0x63a0d3c1250685 0x69a0c7c051021e 0xc4a0d3c0510212 0x1ec20d5c0df01da) (w 0x6be1cb83990442 0x2de07b80df016d 0x184459f84650345 0x19144e941b1811a))) (q (q (w 0x2e445783c8836f 0x49404f41bf8972 0x3840b041c784b6 0x58602881170232) (w 0x97c04f812d0735 0x72616e818f034e 0x29e0928019014d 0x73e2f180010119)) (q (w 0x14ba0e9c0190735 0x3640c041d78042 0x76607c811a8303 0x1419d8225067d) (w 0x32a002c129023a 0x9c3bf40cb85d2 0x4bc19f41db8006 0x4d4097c09f00b2)))) (q (q (q (w 0x3b412541df825a 0x6c626381b083cf 0x7a600c80f90bfd 0x7ae16385770361) (w 0x7c3f588570185 0x76c40941ed9002 0x28a0edc01f0fd6 0x7c3f580c31356)) (q (w 0x3d40fa80608147 0xb8c07681ab0622 0x62c0e3406181be 0xc8402882e306de) (w 0x37c05181db01ee 0x45429740a383da 0x58c59f81a28187 0x4fa0c5c0eb093e))) (q (q (w 0x1caa09fc051021e 0x76e02880cb0246 0x5220f6c0510195 0x4fc04f414980a2) (w 0xbdc232811500b6 0x4202dc5330a5a 0x65a008c0510196 0x61c1a987f1052e)) (q (w 0x23402881190292 0x1143b7891301d2 0x5744ff418785da 0x364078814307f2) (w 0x20c04b8529013e 0x11434d845f02b2 0x11402d40d98042 0xf34074819e80b7)))))) (q (q (q (q (q (w 0x65c297844d05e6 0x11402d84b9026e 0x51c097405b80a2 0xa6402d8083012e) (w 0x202c0c385c315c6 0xbb40de802101b2 0x16e013876f0146 0x4602d80110fb5)) (q (w 0x47402dc0cd03b5 0x63c0d3809f012e 0x3340f687628107 0x63c04f40978192) (w 0x4604b8010823b 0x61c097c01f0fb5 0x28c00885cd0372 0x28c00880ff004e))) (q (q (w 0xc00f87a48023 0x443d48767026f 0x57421c4011804e 0x394071800c8287) (w 0x17cc062814e828f 0x6cc0e283b50cba 0x2a2c54a866d0f5a 0x14406588070e7a)) (q (w 0xd0c091814e818b 0x14406580ed05c6 0x53e02281be8197 0x7d408b88b90fd1) (w 0x258c0db80fd06a6 0x1fc20cfc05705a2 0xf4c09d819f0196 0x202c005814f1022)))) (q (q (q (w 0x9c3b7804501b2 0x843ed80a30022 0x7040c340cb803e 0x32c013812f0b9a) (w 0x69c08e40cb8146 0x47655b80a281b3 0x1e209dc027082d 0xbec09d811d003e)) (q (w 0x1f409e411d8196 0xf540ac809d0c6e 0x83c04c80450eea 0x180c2c38595011a) (w 0x1db420b80df0a76 0x28c0088027023a 0x20a03ec0270e02 0x6740018021003e))) (q (q (w 0x2bd407d8a068107 0x19bc32e88f11562 0x2b204cc34f0b9a 0x32c0018083003e) (w 0x8408a85288107 0x117c022808d028a 0x20e041807c813b 0x144076805b0685)) (q (w 0x674001801f0fb2 0x16e065808300fa 0x162416b81590139 0xc05180110132) (w 0x7c02d80cb00fa 0x16e07c81c88023 0x3e416e80a70685 0x76203ec4c700a2))))) (q (q (q (q (w 0x3e4138408380a2 0x27600c84c70133 0x42053c0f90021 0x15fc08c409d813a) (w 0x622065c0e901c6 0x64263839b039e 0x1e9200cc011014e 0x643b3805d045e)) (q (w 0x1eea00cc09d0146 0x1eea02ec37f01ee 0xdfc02e81af0646 0x74a02ec011098e) (w 0x1743b680f70336 0x17600c8011098e 0x299a07dc75d0145 0x6426380fb1392))) (q (q (w 0x29c02e80110322 0x1e9c07b89c881f7 0x44263819101f6 0x1d743b340fb8032) (w 0x47405b876a823b 0x131c05180fb0eda 0x6602e80190022 0x7d413b86890fed)) (q (w 0x14d40c583d30832 0x165c2e6889d1136 0x3bc07983530372 0x41c1b080f70172) (w 0x17423281d680bb 0x176263833b0326 0x7d413b81b71075 0x4641e986310832)))) (q (q (q (w 0x227437a80e90316 0x165c2e684c7039e 0x9da077c05d0372 0x1fdc318841903ea) (w 0x2340c5811907a6 0xd84077889d01d2 0x173426381150172 0x28c008805d0372)) (q (w 0x45c44e808c81df 0x173426380ef01e7 0x3be051801100ba 0xf4c20c82130059) (w 0x2340ca849f0c62 0x2e41b0889d0362 0x1742e684c7022a 0x3bc06f80a30022))) (q (q (w 0x1740798019013a 0x173400c8011098e 0x1e9200cc0a3013a 0x6c2016c22f00fa) (w 0x4202ec5870b12 0x2a5a016c0a3005a 0x17608a836100ba 0xd4402e8139022d)) (q (w 0x3dc05b87a50382 0x173400c802d0f4e 0x4426380a3013a 0xb1c26381d28033) (w 0x4600c80a70022 0x28c0138b250ed5 0x6628a801f00d2 0xb606480cd0ec5)))))))) (q (q (q (q (q (q (q (w 0x1ae202ec0ff012d 0x1f8422c83bd051e 0x4440238055001a 0x3d41a1811f0252) (w 0x2fc0d580ed03ce 0xc089805101b2 0x28a006c0df033a 0x1ea202ec06900ba)) (q (w 0x6600c805d026e 0x23a01bc57f006d 0x9c3b7405d81da 0xc0c03d809e80fb) (w 0x1c1a98109021e 0x1834226851b09f6 0x1440748577011a 0x1dc237841080f7))) (q (q (w 0x1de0ba817f00e6 0x48c06c82530685 0x1dc0ab873305d6 0xcbc1688a6d00f6) (w 0x15c25a88070fe2 0x7b402881130fb6 0x48c0388408811f 0x1741a180d913fe)) (q (w 0x23c07681e705c6 0x7b402880c50b86 0x50a038c3d90fb6 0x27c4ff80730176) (w 0x155c08081050766 0xd4c40884e1000e 0x8344d981b71692 0x1cf4121823b03ea)))) (q (q (q (w 0x15dc07482d100ae 0x1e0288355011a 0x13ec082829f1021 0x614239812909ca) (w 0x1c03b815d02ca 0xf6402889cd0352 0x15c3f882d114da 0x992003c113096a)) (q (w 0x1a03bc66b0cd2 0x13a427584e7065e 0x1f6c089807100ee 0x1d2003c73d100e) (w 0x3644ff815d08ba 0x1c0f382e300ba 0x1cf403884e700ee 0x1e3ed8051100e))) (q (q (w 0x19c0318a7901b1 0x1740c2406383da 0xcbc20d830b03ce 0x6a445180d7047a) (w 0x26bc54a8a8b0046 0x18c2d78051113e 0x8e3ed87ad1016 0x86439982eb031d)) (q (w 0x90c120807b02ae 0x15c3f8832f05a2 0x4ac22b40678fb6 0x3644ff83c300e6) (w 0x19c0f382e300ba 0x14444f80230b86 0x202c03185af03da 0xcbc45189cc8047))))) (q (q (q (q (w 0x115a033c1130fb6 0x27fc1e1807302ba 0x79c171805d01b2 0x228c310405d80a2) (w 0x1fc4197806705a2 0x18c01184e700ba 0x12d4003880b0b5e 0x1e3ed8113113e)) (q (w 0x17419781cd0485 0x2a40c2402380c6 0xd5440580230256 0x1c2c385890b2a) (w 0x7c44f807d0226 0x1e00c80110146 0xb2011c0d70aad 0x37c2bb808d0e9e))) (q (q (w 0x1e04b800680bb 0x95a02fc05f00f1 0x4bc2e682b10382 0x17a031c0070146) (w 0x28c0038aa7166e 0x8bc056405f8032 0x1dd42ca853a80cf 0x22c02e40718ed6)) (q (w 0xc0b980790fc2 0x1c6033834f00e2 0x1d63b680030fb1 0x197432d84eb0045) (w 0x89c33786730386 0x1d402e85370b12 0x1734033807107b2 0x18c02f801f069e)))) (q (q (q (w 0x1c00c80110146 0x6616f83aa800f 0x4fc1cd816d0235 0x8e075805101f2) (w 0xe641cb815b0515 0x14407c816f0236 0x71c127824c80bb 0x1fd4096834102c2)) (q (w 0x144011839b0c5e 0xb1c02fc0eb01f2 0x89c0dc87a500c7 0x1c00880a30c06) (w 0x1c6096833a80cf 0xc9c16385f5072e 0xe5c038839e80ef 0x3ac03b836480e3))) (q (q (w 0x17a03bc067000e 0x6e42c4821f0532 0x3ac05b87bb03fa 0x28c033807706fe) (w 0x5ba008c0070022 0x3ac046806780a2 0x1ee07c819480ef 0x440748077000d)) (q (w 0x1de09a81688023 0x66c1cd80f9000d 0x1f600380110026 0x1f2045c0e90be1) (w 0x16a03ec00701d6 0x3ac04c405b81d6 0x19a009c013011f 0x4b406c40678c5e)))))) (q (q (q (q (q (w 0x3ac011816b0c5e 0x3e40ef402381f2 0x105a04bc0f9072a 0x1c203ec01100fa) (w 0x8a038c0eb0336 0x3c40a4819b0226 0x23c09a812d013e 0x1f4008800701d6)) (q (w 0x8c02d80068047 0x3ac0be40078022 0xd0c09283608023 0x16419f40238736) (w 0x3343c84059813e 0x4ac1db405b8192 0x23e00f826080fb 0xe741c1833d0f49))) (q (q (w 0x41437c4099800e 0xb2c0b1821507a6 0xf5417f8121012a 0x23407581a302f6) (w 0x7fc01a80ab01d2 0x9ec0c24095800e 0x3c05e872b006e 0x14431e847508e6)) (q (w 0x1f6c03c819d01d2 0x5c400f800703fe 0x151c04682fe801f 0xde00380e903fe) (w 0x2ac046875b02f1 0x1c07481ff006a 0xf140a3836680f3 0xdc2b185a107a6)))) (q (q (q (w 0x1c0ff854703c2 0xf4c23a8348806f 0x5ec17f83670c7a 0x7fc01a808d0156) (w 0x1a04ec00701d2 0xa9c003409f8512 0x3940718a008147 0x2de0f58094814f)) (q (w 0x634055801507a9 0x7fc01a839d011a 0x1daa00ac00701d2 0x3e00f800f004e) (w 0xdc2b182e10031 0x7fc2a3892303c2 0x7d415d4019800e 0x166c1d9827707c6))) (q (q (w 0x1f8432681a900aa 0x7fc144839d031a 0x1c01a80410ed6 0x246405a8230806f) (w 0x2ac28083c10b42 0x156003803503fe 0x23407580f70349 0x14040ff80350156)) (q (w 0x3940c040bb800e 0x2ec00740bd898e 0x140401b8098818b 0xd9c02a83d2806f) (w 0x234053829305fe 0x14040ff80350156 0x1dac0ce8037000e 0x16c406940378fb6))))) (q (q (q (q (w 0xdc0038035011a 0x1a007c00f018a 0xf0400340378b5a 0x2660f0800680ab) (w 0x1a053c5ab000d 0x151400340c5873a 0x35e2b3800681a7 0x1a076c561000d)) (q (w 0xf1c00340ef8abe 0x3d61e2800681e7 0x1a07dc5d9000d 0x74400340ff8b52) (w 0x4162b180068203 0x1a083c5d3000d 0x248c0034109848e 0x44e4ab8006821f))) (q (q (w 0x1a08cc8cd000d 0x1dcc003411b84f6 0x47e47b8006823b 0x1a090c2b9000d) (w 0xca400341258602 0x4de4778006825f 0x1a09cc32b000d 0x244003413b8bda)) (q (w 0xd601a80068123 0x1a09ec5a1000d 0x2124003413f83fe 0x51644580068287) (w 0x1a06dc0db000d 0xa4c00341478df2 0x53e45a80068293 0x1a0abc229000d)))) (q (q (q (w 0xb240034085810a 0x56e0f1800682b3 0x1a0aec1d5000d 0xfdc0034161855e) (w 0x296052800682c7 0x1a0b2c177000d 0x14c00341418282 0x5a60c6800680a7)) (q (w 0x1a0b5c99b000d 0x35400340a18142 0x136026800681ab 0x272003c0ab000d) (w 0x7c007409d85b6 0x3bc0648032801f 0x57401a813f018a 0x199c0ac40ab82d2))) (q (q (w 0x54408d814a82db 0x3c42b81688297 0x15fc04d808a82df 0x4e4077811f01c6) (w 0x3a409f8295075a 0x22e0a0815d02ca 0x6a44b381650129 0x1a204ac00f02de)) (q (w 0x6a4161896702ca 0x1a6007809502de 0xc61a88aa90061 0xbac02880f90685) (w 0x5740a087910246 0x1d43f8803102d2 0x3c17680690e72 0x18f204ac0b700d3))))))) (q (q (q (q (q (q (w 0x15e406e817b01a2 0xebc1d5807907a6 0x2c2c082820901ea 0x3a409f8577021e) (w 0x25443b34079827a 0xcbc03c806b0006 0xbb40b48351012a 0x1fc204ac069001e)) (q (w 0x25404dc075016e 0x256034800f05da 0x114045817b0095 0x4fc01a8007011a) (w 0x22e04a80690097 0x1a404a88b30135 0x1a600782ed0116 0x18f40ce807b100d))) (q (q (w 0x208c2bd847100a2 0xe9c1d2813f0952 0x1ee03487f30ee2 0x1eac045c59b1471) (w 0x51404c88190016 0x12e0258168812b 0x7ac403409980f6 0x1e40f5832f0032)) (q (w 0x2064005808b0f56 0x1dc41d183a5027a 0x1f7200cc07b00d2 0x26400c88b3012a) (w 0xe8c3b887f300f6 0x51a00cc069074a 0xca034c0db0462 0x4ec07785b10012)))) (q (q (q (w 0x2609f803501aa 0xe9440c800b0115 0x2cc00b40798746 0xebc08d821102ba) (w 0x14431e401788e6 0x58c28082e3002e 0x5e00c80c5027e 0x18943a3811d00dd)) (q (w 0x9dc27384eb1562 0x1cb40da898d125e 0xec04080870112 0xc45548039007a) (w 0xe625a805706a2 0x640988017001e 0x4c417680088077 0x8c404240098032))) (q (q (w 0xf407d8008807b 0x3dc26380cb023e 0xbb400c8131017a 0x2600b800f0076) (w 0x1ac01dc08d0291 0xc00b80090562 0x62004c00f0032 0x12443b3403d8076)) (q (w 0x2ec3b7803d00af 0x3c00c8009002e 0x5c1a881828013 0x1eac03c814f0b86) (w 0x1f7400188070262 0x640048771013a 0x72c10880a08013 0xf9c115814703ba))))) (q (q (q (q (w 0x42c238849b01ce 0xec280800915ba 0x5e01a813f000e 0x4fc01a800700d1) (w 0x665a68366800f 0x56051809f0029 0x33c0b680e70825 0x54025403d88e6)) (q (w 0x1d3c00c83d2802b 0xbfc0048053021e 0xf40034019827e 0x4fc04680350032) (w 0xbb402880e90012 0x72a003c015001e 0x12f400b4015805e 0x5409e40098012))) (q (q (w 0x16c417f800907a6 0x3a409f808d006a 0x2ac00782ed0076 0xcec02c4007800e) (w 0x4a4002812d026a 0x260898a00800b 0x12007c3310055 0x18c431c8a150152)) (q (w 0x58409780d70c56 0xdc02a81650232 0xe9c23587f2800b 0x560498031074a) (w 0x1df2002c0630009 0xb3c0e34017896a 0x25c0db82210206 0x663ec87e700a2)))) (q (q (q (w 0x4740548091011d 0x1dac3d281fd0032 0x6600380550fb2 0x280c00082830775) (w 0x6ec0d6821d116e 0xb4446083a10e0e 0x1904066805b0192 0x50a015c77d000e)) (q (w 0xac017c0d302ba 0x6600283310032 0x79427f8283088d 0x407e801d009e) (w 0x1dac3d287e703fa 0x600387d90e6a 0x543b6854d0ecd 0x264c04740018002))) (q (q (w 0x56000811d09ce 0x4ac054813316d1 0x6400a8001023a 0x2ce200ac00506fe) (w 0x5c540807d0266 0x5425184b510e2 0x14450a401580aa 0x104c06f82e303ce)) (q (w 0x5e06680c90812 0x1c0f981110341 0x1df41d080388033 0x5c04780cd0192) (w 0x660288018802f 0xd7406080250011 0xc1409b400981a6 0x34c004802f06a2)))))) (q (q (q (q (q (w 0x7c0028015002e 0x261c88022800b 0x17c07580f900a2 0x440758067002b) (w 0x1601380048023 0xba4076803301dd 0x17e416580290c72 0x17c028801501e2)) (q (w 0x1405740158022 0x11bc036823c800b 0x5d4079817f00e6 0x14062812502ca) (w 0x3b200bc007058e 0x12200ec0d302ba 0x29c00b4025819a 0x45a00bc0710662))) (q (q (w 0x1dc078860f0fc6 0x3140cd839b02ce 0x3dc00288d501d6 0x38402e4017802e) (w 0x3ac03183310002 0x5c00288d506fe 0xb8c004805c8003 0x37c07b805100be)) (q (w 0x6000801701d6 0x17c0be85fd0029 0x400980eb0022 0x2c2002c1e90003) (w 0x26003803f02aa 0x3e0028001001d 0x4626380b90105 0x4406f80f70031)))) (q (q (q (w 0x4002800f01be 0x4543178082800b 0x1440e983610046 0x1407c8191098e) (w 0x111a000c01f0002 0x122c063820102a6 0x1607e8aad1556 0x202a007c01d0059)) (q (w 0x4600087e10006 0x4241d9804702bd 0x1f6a009c007024a 0x4403873d0062) (w 0x57c5678198802b 0xeac29a810d032e 0x741d980f301da 0x4940528165024e))) (q (q (w 0x442c7803f018a 0x400380a7009a 0x66000814a802f 0x5600c801f0029) (w 0x163c320873d0009 0x160008007079a 0x6600081cd01ad 0xad440e807f0185)) (q (w 0xecc1f0844d0c26 0xf342c780450032 0x202c01f81551022 0x40038021009a) (w 0x11cc0ad81508033 0x3ec083818501ca 0x13400580a70032 0x6600080df0ede))))) (q (q (q (q (w 0x42c7833500c1 0x1fc400c801f000e 0xfc0aa8811000a 0x54026800b1016) (w 0x1600080070ede 0x31400280a7001d 0x1407f800e8017 0x1cc090400f818a)) (q (w 0x10c06c81a70352 0x5600387a50fb2 0xcd40078011001a 0x12d40b9800b0f4a) (w 0x40028003033a 0x29c00e877c8017 0x14405f400d818a 0x224c03a800701be))) (q (q (w 0x1dac4f9800d066a 0x2e00080050016 0x163c00b832f0025 0x52006c0070002) (w 0x24006833500c2 0x163c0028003033a 0x4401f8155032e 0x4003800b0036)) (q (w 0x287c1ad400b882e 0x2b41c7829d054a 0x12d40b988a70e6a 0x2c002834f0006) (w 0x55c3be40018002 0x24244e5816a801b 0x141a784e700fa 0x1440ac877c801f)))) (q (q (q (w 0x2d2008c47101c2 0x40403a814701be 0x1334012825901a6 0x29c006800f0022) (w 0x1dc400587250ed6 0x1dac02b80050002 0x600580050002 0x187432e85cf00c9)) (q (w 0xf340a686710ce6 0x1f840aa858f0fce 0x1040268ab1007e 0xd3c00086410fba) (w 0x3600380050016 0xf34558814d12fd 0x1dd40aa858f0ef6 0x1dc4026803f0012))) (q (w 0x141a7800d0006 0x1c000800b0c82 0x27003e 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h14 h28 h56 h58 h60 h62 h63 h64 h74 h93 h94 h106 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470910 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4044,(R u1 Z5 1),(R u1 Z5 1)⟩,Z935,(R u37 Z1880 37),(R u120 Z2896 120)⟩,⟨(R u7 Z303 7),(R u7 Z1148 7),Z2170,Z3258⟩,⟨Z512,(R (R Z1362 u28 28) u155 155),(R Z2406 u63 63),Z3689⟩,⟨Z794,Z1608,Z2644,Z3955⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4084,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1911 37),(R u57 Z2926 57)⟩,⟨Z334,Z1193,Z2222,Z3323⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1425,(R (R Z2460 u64 64) u176 176),Z3866⟩,⟨(R u65 Z849 65),Z1659,Z2677,(R (R Z3979 u14 14) u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4109,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1021,(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z370 71),(R u120 Z1223 120),Z2256,Z3424⟩,⟨(R u74 Z691 74),(R (R u93 Z1495 93) u94 94),(R u121 Z2516 121),Z3911⟩,⟨Z882,(R u106 Z1752 106),Z2748,Z4000⟩⟩,⟨⟨⟨Z182,Z4147,Z182,Z182⟩,(R Z1100 u150 150),Z2055,(R u121 Z3143 121)⟩,⟨(R u74 Z478 74),(R u121 Z1271 121),(R u101 Z2316 101),Z3610⟩,⟨(R u71 Z746 71),(R u93 Z1582 93),(R Z2589 u122 122),(R Z3937 u63 63)⟩,⟨Z905,(R Z1839 u164 164),(R Z2804 u126 126),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4066,(R u65 Z21 65),(R u65 Z21 65)⟩,Z947,(R u101 Z1890 101),(R u120 Z2906 120)⟩,⟨(R u7 Z312 7),(R u71 Z1163 71),(R Z2194 u171 171),Z3262⟩,⟨Z526,(R (R Z1366 u28 28) u155 155),Z2412,Z3745⟩,⟨Z799,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 Z2649 60),(R Z3962 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4090,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1001,(R u101 Z1933 101),(R u121 Z2935 121)⟩,⟨(R u7 Z341 7),(R Z1205 u56 56),Z2230,Z3328⟩,⟨Z597,Z1432,Z2482,(R Z3897 u14 14)⟩,⟨Z864,(R u37 (R u1 Z1678 1) 37),(R u120 Z2685 120),Z3984⟩⟩,⟨⟨⟨Z155,Z4118,Z155,Z155⟩,(R u93 Z1054 93),(R u101 (R u71 Z1999 71) 101),(R u57 Z3014 57)⟩,⟨(R u74 (R u65 Z415 65) 74),(R u120 Z1227 120),(R u106 Z2264 106),Z3488⟩,⟨(R u7 Z710 7),(R u93 Z1499 93),(R u121 Z2529 121),Z3916⟩,⟨Z887,Z1761,(R u62 Z2762 62),Z4005⟩⟩,⟨⟨⟨Z187,(R Z4157 u63 63),Z187,Z187⟩,Z1109,Z2064,(R u62 Z3166 62)⟩,⟨(R u106 (R u74 Z482 74) 106),(R u121 (R u93 Z1279 93) 121),(R u62 Z2332 62),Z3635⟩,⟨Z764,Z1586,Z2594,Z3941⟩,⟨Z909,Z1845,(R u120 Z2834 120),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4071,(R u65 Z26 65),(R u65 Z26 65)⟩,Z958,(R u101 Z1896 101),(R u120 Z2910 120)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1171 71),Z2205,Z3300⟩,⟨Z541,Z1389,Z2420,Z3756⟩,⟨Z803,Z1649,(R u60 Z2656 60),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4094,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1007,(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨(R u71 Z361 71),(R u120 Z1212 120),(R u60 Z2240 60),Z3372⟩,⟨(R u93 Z637 93),(R Z1444 u124 124),Z2486,Z3901⟩,⟨Z871,(R u101 (R u65 Z1704 65) 101),(R Z2697 u124 124),Z3988⟩⟩,⟨⟨⟨Z159,Z4122,Z159,Z159⟩,(R u93 Z1067 93),Z2029,(R u121 Z3038 121)⟩,⟨(R u65 Z427 65),(R u57 Z1239 57),(R u37 Z2278 37),Z3500⟩,⟨(R u7 Z723 7),(R u62 Z1518 62),Z2548,Z3923⟩,⟨Z894,Z1799,(R Z2776 u56 56),Z4010⟩⟩,⟨⟨Z285,(R Z1124 u94 94),(R u121 (R u106 Z2093 106) 121),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u106 (R u74 Z486 74) 106),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2359,Z3647⟩,⟨Z776,(R u93 Z1591 93),(R Z2619 u179 179),Z3946⟩,⟨Z914,Z1866,Z2843,Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4079,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,(R u101 (R Z1904 u69 69) 101),(R u57 Z2922 57)⟩,⟨(R u71 Z327 71),Z1182,Z2218,Z3319⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1393,Z2435,Z3823⟩,⟨(R u1 Z814 1),(R Z1655 u94 94),Z2663,(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4104,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1017,Z1957,(R u121 Z2943 121)⟩,⟨(R u71 Z366 71),Z1219,(R u106 Z2250 106),Z3385⟩,⟨(R u74 Z679 74),(R u93 Z1489 93),(R u57 Z2493 57),Z3905⟩,⟨Z877,(R Z1734 u42 42),(R Z2722 u181 181),Z3993⟩⟩,⟨⟨⟨Z163,Z4140,Z163,Z163⟩,Z1081,Z2050,Z3105⟩,⟨(R u74 Z472 74),(R u57 Z1251 57),(R u37 Z2290 37),Z3545⟩,⟨(R u71 Z739 71),(R (R Z1577 u29 29) u63 63),(R (R Z2563 u58 58) u178 178),Z3927⟩,⟨Z901,Z1818,(R u120 Z2791 120),Z4017⟩⟩,⟨⟨Z292,(R u7 Z1137 7),(R u121 Z2109 121),Z3253⟩,⟨Z499,(R (R Z1336 u94 94) u122 122),(R u106 Z2373 106),Z3665⟩,⟨Z787,Z1597,Z2639,Z3950⟩,⟨Z922,(R u37 Z1873 37),(R u120 Z2889 120),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4045,(R u1 Z17 1),(R u1 Z17 1)⟩,Z938,(R u37 Z1883 37),(R u120 Z2897 120)⟩,⟨(R u7 Z305 7),(R u7 Z1149 7),Z2188,Z3259⟩,⟨Z515,(R (R Z1363 u28 28) u155 155),(R Z2408 u63 63),Z3691⟩,⟨Z795,Z1609,Z2645,(R Z3959 u63 63)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4087,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨(R u7 Z336 7),Z1194,Z2223,Z3324⟩,⟨(R u74 Z573 74),Z1426,(R (R Z2461 u64 64) u176 176),Z3868⟩,⟨(R u65 Z851 65),(R u37 (R u1 Z1666 1) 37),(R u120 Z2679 120),Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4113 u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1022,(R u37 (R u7 Z1974 7) 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z386,(R u120 Z1224 120),Z2258,Z3425⟩,⟨(R u74 Z696 74),(R (R u93 Z1496 93) u94 94),(R u121 Z2519 121),Z3913⟩,⟨Z883,(R u106 Z1753 106),Z2753,Z4002⟩⟩,⟨⟨⟨Z183,Z4148,Z183,Z183⟩,Z1103,(R u120 Z2056 120),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u106 (R u74 Z479 74) 106),(R u121 (R u93 Z1274 93) 121),(R u101 Z2317 101),Z3612⟩,⟨(R u71 Z748 71),(R u93 Z1583 93),(R Z2591 u122 122),(R Z3938 u63 63)⟩,⟨Z906,(R Z1842 u164 164),Z2806,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4067,(R u65 Z22 65),(R u65 Z22 65)⟩,Z948,(R u101 Z1891 101),(R u120 Z2907 120)⟩,⟨(R u7 Z314 7),(R u71 Z1165 71),(R Z2195 u171 171),Z3263⟩,⟨Z529,Z1369,Z2414,Z3746⟩,⟨Z800,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2650,(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4091,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1002,(R u101 Z1934 101),(R u121 Z2936 121)⟩,⟨(R u7 Z342 7),(R Z1206 u56 56),(R u60 Z2231 60),Z3351⟩,⟨(R u93 Z628 93),Z1434,Z2483,(R Z3898 u14 14)⟩,⟨Z865,(R u101 (R u65 Z1692 65) 101),(R u120 Z2686 120),Z3985⟩⟩,⟨⟨⟨Z156,Z4119,Z156,Z156⟩,Z1056,(R u101 (R u71 Z2000 71) 101),(R u57 Z3015 57)⟩,⟨(R u74 (R u65 Z418 65) 74),(R u120 Z1228 120),Z2267,Z3489⟩,⟨(R u7 Z713 7),Z1511,(R u121 Z2532 121),Z3918⟩,⟨Z889,Z1765,(R u62 Z2770 62),Z4006⟩⟩,⟨⟨⟨Z188,(R Z4161 u63 63),Z188,Z188⟩,Z1112,(R u57 Z2076 57),(R u62 Z3178 62)⟩,⟨(R u74 Z483 74),(R u121 (R u93 Z1280 93) 121),(R u62 Z2343 62),Z3641⟩,⟨Z765,Z1588,(R Z2615 u179 179),Z3942⟩,⟨Z910,Z1848,(R u120 Z2837 120),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,(R u101 Z1898 101),(R u120 Z2911 120)⟩,⟨(R u71 Z320 71),(R u71 Z1172 71),Z2207,(R u120 Z3310 120)⟩,⟨Z546,Z1390,Z2427,Z3810⟩,⟨Z804,Z1652,Z2657,(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4101 u63 63),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1011,(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨(R u71 Z362 71),Z1213,Z2241,Z3380⟩,⟨(R u93 Z641 93),(R Z1445 u124 124),Z2487,Z3902⟩,⟨Z873,Z1712,(R u37 Z2703 37),Z3989⟩⟩,⟨⟨⟨Z160,Z4123,Z160,Z160⟩,(R Z1072 u69 69),(R Z2034 u56 56),(R u121 Z3039 121)⟩,⟨(R u74 Z467 74),(R u57 Z1244 57),(R u37 Z2281 37),Z3501⟩,⟨(R u7 Z725 7),Z1553,Z2554,Z3924⟩,⟨Z895,Z1813,(R u120 Z2780 120),Z4011⟩⟩,⟨⟨Z287,(R Z1126 u94 94),(R u121 (R u106 Z2096 106) 121),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u74 Z487 74),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u106 Z2362 106),Z3651⟩,⟨Z777,(R u93 Z1592 93),(R Z2620 u179 179),Z3947⟩,⟨Z916,Z1868,Z2850,Z4036⟩⟩⟩,⟨⟨⟨⟨Z35,Z4080,Z35,Z35⟩,Z970,Z1905,(R u57 Z2923 57)⟩,⟨(R u71 Z331 71),Z1183,Z2219,Z3320⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1421,(R (R Z2456 u64 64) u176 176),Z3824⟩,⟨(R u1 Z825 1),(R Z1656 u94 94),(R u60 Z2667 60),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4106,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1018,Z1958,(R u121 Z2944 121)⟩,⟨(R u71 Z367 71),Z1220,(R u106 Z2251 106),Z3386⟩,⟨Z682,(R u93 Z1490 93),(R u57 Z2497 57),Z3906⟩,⟨Z878,(R Z1737 u42 42),(R u101 Z2729 101),Z3994⟩⟩,⟨⟨⟨Z164,Z4141,Z164,Z164⟩,Z1087,(R u120 Z2051 120),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u106 (R u74 Z473 74) 106),(R u121 Z1265 121),(R u101 Z2304 101),Z3547⟩,⟨(R u71 Z740 71),(R (R Z1579 u29 29) u63 63),(R (R Z2565 u58 58) u178 178),Z3928⟩,⟨Z902,Z1819,(R u120 Z2792 120),Z4019⟩⟩,⟨⟨Z293,(R u7 Z1139 7),(R u106 (R u74 Z2152 74) 106),Z3255⟩,⟨Z500,Z1341,Z2382,Z3666⟩,⟨Z788,Z1598,Z2641,Z3952⟩,⟨Z924,(R u37 Z1874 37),(R u120 Z2891 120),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4049 u63 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z944,(R u37 (R Z1888 u5 5) 37),(R u120 Z2900 120)⟩,⟨(R u7 Z306 7),(R u71 Z1158 71),(R Z2191 u171 171),Z3260⟩,⟨Z522,(R (R Z1364 u28 28) u155 155),Z2409,Z3694⟩,⟨Z796,Z1614,Z2646,(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4088,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1914 37),(R u57 Z2928 57)⟩,⟨(R u7 Z339 7),Z1196,Z2228,Z3325⟩,⟨(R u74 Z588 74),Z1428,Z2463,Z3895⟩,⟨(R u65 Z856 65),(R u37 (R u1 Z1672 1) 37),(R u120 Z2680 120),Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4116,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z387,Z1225,(R u106 Z2260 106),Z3427⟩,⟨(R Z702 u94 94),(R (R u93 Z1497 93) u94 94),(R u121 Z2523 121),Z3914⟩,⟨Z884,(R u106 Z1755 106),(R u62 Z2758 62),Z4003⟩⟩,⟨⟨⟨Z184,(R Z4152 u63 63),Z184,Z184⟩,Z1105,(R u120 Z2057 120),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u74 Z480 74),(R u121 Z1276 121),Z2325,Z3613⟩,⟨(R u71 Z751 71),Z1584,(R Z2592 u122 122),(R Z3939 u14 14)⟩,⟨Z907,(R Z1843 u164 164),(R (R Z2830 u56 56) u63 63),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4068,(R u65 Z23 65),(R u65 Z23 65)⟩,Z950,(R u101 Z1892 101),(R u120 Z2908 120)⟩,⟨(R u7 Z315 7),(R u71 Z1167 71),Z2201,(R u120 Z3298 120)⟩,⟨Z535,Z1378,Z2415,Z3752⟩,⟨Z801,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2651,(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4092,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1005,(R u101 Z1936 101),(R u121 Z2937 121)⟩,⟨(R u7 Z343 7),Z1209,Z2232,Z3352⟩,⟨(R u93 Z631 93),Z1437,Z2484,Z3899⟩,⟨Z866,(R u101 (R u65 Z1698 65) 101),Z2689,Z3986⟩⟩,⟨⟨⟨Z157,Z4120,Z157,Z157⟩,(R u93 Z1058 93),Z2011,(R u121 Z3036 121)⟩,⟨(R u74 (R u65 Z421 65) 74),Z1229,(R Z2274 u124 124),Z3495⟩,⟨(R u7 Z714 7),(R u62 Z1513 62),Z2537,Z3919⟩,⟨Z891,Z1773,(R u62 Z2771 62),Z4007⟩⟩,⟨⟨Z189,Z1121,(R u57 Z2080 57),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u106 (R u74 Z484 74) 106),Z1288,(R (R Z2351 u14 14) u42 42),Z3644⟩,⟨Z768,Z1589,(R Z2616 u179 179),Z3943⟩,⟨Z911,Z1851,(R u120 Z2839 120),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4074,(R u65 Z32 65),(R u65 Z32 65)⟩,Z964,(R u101 Z1899 101),(R u57 Z2919 57)⟩,⟨(R u71 Z321 71),(R u71 Z1174 71),Z2214,(R (R Z3313 u124 124) u126 126)⟩,⟨Z551,Z1391,Z2430,Z3820⟩,⟨Z805,(R Z1653 u94 94),(R u60 Z2661 60),(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z88,(R Z4102 u63 63),Z88,Z88⟩,Z1014,(R u101 Z1940 101),(R u121 Z2941 121)⟩,⟨(R u71 Z364 71),(R u120 Z1215 120),(R u60 Z2242 60),Z3382⟩,⟨(R u93 Z644 93),(R Z1446 u124 124),Z2488,Z3903⟩,⟨Z875,Z1724,(R u37 Z2706 37),Z3991⟩⟩,⟨⟨⟨Z161,(R Z4130 u63 63),Z161,Z161⟩,Z1076,(R Z2035 u56 56),(R u121 Z3040 121)⟩,⟨(R u74 Z469 74),(R u57 Z1245 57),(R u37 Z2284 37),Z3505⟩,⟨(R u71 Z733 71),Z1558,Z2560,Z3925⟩,⟨Z897,Z1814,(R u120 Z2783 120),Z4012⟩⟩,⟨⟨Z289,(R Z1128 u94 94),(R u121 (R u106 Z2100 106) 121),Z3247⟩,⟨Z493,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u106 Z2366 106),Z3661⟩,⟨Z778,(R u93 Z1594 93),Z2632,Z3948⟩,⟨Z917,Z1869,Z2858,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,Z973,(R u37 Z1907 37),(R u57 Z2924 57)⟩,⟨(R u71 Z332 71),Z1184,Z2220,Z3321⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1422,(R (R Z2458 u64 64) u176 176),Z3825⟩,⟨(R u65 Z840 65),Z1657,(R u120 Z2674 120),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4107,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1019,(R u37 (R u7 Z1962 7) 37),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z368 71),(R u120 Z1221 120),(R u106 Z2253 106),Z3388⟩,⟨(R u74 Z683 74),(R u93 Z1493 93),(R u57 Z2499 57),Z3909⟩,⟨Z879,(R u106 Z1749 106),(R u101 Z2742 101),(R Z3998 u63 63)⟩⟩,⟨⟨⟨Z179,Z4142,Z179,Z179⟩,Z1089,(R u120 Z2053 120),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u106 (R u74 Z476 74) 106),(R u121 (R u93 Z1268 93) 121),(R u101 Z2311 101),Z3550⟩,⟨(R u71 Z742 71),(R u93 Z1580 93),(R (R Z2567 u58 58) u178 178),Z3929⟩,⟨Z903,Z1822,(R u120 Z2795 120),Z4020⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1143 7),(R u106 (R u74 Z2158 74) 106),Z3256⟩,⟨Z503,Z1353,Z2383,Z3668⟩,⟨Z790,Z1604,Z2642,Z3953⟩,⟨Z926,(R u37 Z1875 37),(R u120 Z2892 120),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4065,(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,(R u101 Z1889 101),(R u120 Z2904 120)⟩,⟨(R u7 Z311 7),(R u71 Z1161 71),(R Z2193 u171 171),Z3261⟩,⟨Z525,(R (R Z1365 u28 28) u155 155),Z2411,Z3703⟩,⟨Z798,Z1620,Z2647,(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4089,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1000,(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z340 7),Z1199,(R u60 Z2229 60),Z3327⟩,⟨Z589,Z1431,Z2466,Z3896⟩,⟨Z859,(R u37 (R u1 Z1677 1) 37),Z2683,Z3982⟩⟩,⟨⟨⟨Z141,Z4117,Z141,Z141⟩,(R u93 Z1051 93),(R u101 (R u71 Z1997 71) 101),(R u57 Z3013 57)⟩,⟨(R u1 Z401 1),(R u120 Z1226 120),(R u106 Z2262 106),Z3469⟩,⟨Z705,(R (R u93 Z1498 93) u94 94),(R u121 Z2525 121),Z3915⟩,⟨Z885,(R u106 Z1758 106),Z2760,Z4004⟩⟩,⟨⟨⟨Z186,Z4153,Z186,Z186⟩,Z1106,Z2059,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u106 (R u74 Z481 74) 106),(R u121 Z1277 121),Z2329,Z3632⟩,⟨Z758,Z1585,(R Z2593 u122 122),Z3940⟩,⟨Z908,(R Z1844 u164 164),(R u120 Z2833 120),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,(R u101 Z1895 101),(R u120 Z2909 120)⟩,⟨(R u7 Z316 7),(R u71 Z1169 71),Z2203,(R u120 Z3299 120)⟩,⟨Z540,Z1388,Z2418,Z3754⟩,⟨Z802,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 Z2655 60),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4093,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1006,(R u101 Z1937 101),(R u121 Z2938 121)⟩,⟨(R u7 Z344 7),Z1210,(R u60 Z2233 60),Z3353⟩,⟨(R u93 Z635 93),(R Z1443 u124 124),Z2485,Z3900⟩,⟨Z869,(R u101 (R u65 Z1703 65) 101),(R u120 Z2692 120),Z3987⟩⟩,⟨⟨⟨Z158,Z4121,Z158,Z158⟩,(R u93 Z1060 93),Z2022,(R u121 Z3037 121)⟩,⟨(R u65 Z424 65),Z1235,Z2276,Z3496⟩,⟨(R u7 Z722 7),(R u62 Z1515 62),Z2541,Z3920⟩,⟨Z892,Z1787,(R u62 Z2773 62),Z4009⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R Z1123 u94 94),(R Z2086 u42 42),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u106 (R u74 Z485 74) 106),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 Z2356 106),Z3645⟩,⟨Z775,(R u93 Z1590 93),(R Z2618 u179 179),Z3945⟩,⟨Z912,Z1865,(R u120 Z2841 120),(R Z4033 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4078 u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,Z966,(R u101 Z1901 101),(R u57 Z2920 57)⟩,⟨(R u71 Z322 71),(R u71 Z1175 71),Z2217,Z3317⟩,⟨Z553,Z1392,Z2434,Z3821⟩,⟨Z811,(R Z1654 u94 94),(R u60 Z2662 60),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4103,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1016,(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨(R u71 Z365 71),(R u120 Z1217 120),(R u60 Z2243 60),Z3384⟩,⟨(R Z647 u69 69),(R u93 Z1487 93),(R u57 Z2490 57),Z3904⟩,⟨Z876,Z1728,(R u37 Z2714 37),Z3992⟩⟩,⟨⟨⟨Z162,(R Z4131 u63 63),Z162,Z162⟩,Z1077,(R u120 Z2049 120),(R u121 Z3041 121)⟩,⟨(R u106 (R u74 Z470 74) 106),(R u57 Z1250 57),(R u37 Z2287 37),Z3506⟩,⟨(R u71 Z736 71),Z1559,(R (R Z2562 u58 58) u178 178),Z3926⟩,⟨Z899,Z1817,Z2786,(R Z4016 u63 63)⟩⟩,⟨⟨Z290,(R u7 Z1135 7),(R u121 Z2106 121),Z3251⟩,⟨Z496,(R u74 Z1317 74),(R u106 Z2368 106),Z3663⟩,⟨(R Z780 u14 14),(R u93 Z1595 93),Z2637,Z3949⟩,⟨Z919,Z1870,(R u120 Z2886 120),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4083,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1910 37),(R u57 Z2925 57)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1187,Z2221,Z3322⟩,⟨(R (R Z571 u28 28) u140 140),Z1423,(R (R Z2459 u64 64) u176 176),Z3854⟩,⟨(R u65 Z843 65),(R Z1658 u94 94),Z2676,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4108,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1020,(R u37 (R u7 Z1971 7) 37),Z2999⟩,⟨(R u71 Z369 71),Z1222,Z2254,Z3390⟩,⟨(R u74 Z685 74),(R (R u93 Z1494 93) u94 94),(R u57 Z2503 57),Z3910⟩,⟨Z881,Z1750,(R u101 Z2745 101),Z3999⟩⟩,⟨⟨⟨Z181,(R Z4146 u63 63),Z181,Z181⟩,(R Z1098 u150 150),(R u120 Z2054 120),(R u121 Z3142 121)⟩,⟨(R u74 Z477 74),(R u121 Z1270 121),(R u101 Z2313 101),Z3551⟩,⟨(R u71 Z745 71),(R u93 Z1581 93),(R Z2588 u122 122),Z3930⟩,⟨Z904,Z1825,Z2798,Z4021⟩⟩,⟨⟨(R Z298 u69 69),(R u7 Z1146 7),(R (R u106 Z2164 106) u122 122),Z3257⟩,⟨Z509,Z1358,Z2389,Z3670⟩,⟨Z791,Z1606,Z2643,Z3954⟩,⟨Z932,(R u37 Z1879 37),(R u120 Z2895 120),Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
