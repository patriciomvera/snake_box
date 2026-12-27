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
private def s2470910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274838056) (lf 57349) (lf 57349)) (lf 29140078338053) (lf 811075) (lf 7047274569)) (node (node (lf 95118293049477) (lf 126457259802696) (lf 95118293049477) (lf 95118293049477)) (lf 101716168335497) (lf 14027432133) (lf 1153052362061512880)) (node (lf 1482885) (lf 35737416605713) (lf 53332287348809) (lf 3227941)) (node (lf 14966595743) (lf 106115288719529) (lf 53332555735073) (lf 10200743943))) (node (node (node (lf 873787397950718084) (lf 117659287601196) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229469349) (lf 15369543813) (lf 15638012073)) (node (lf 1433735) (lf 129204227498147) (lf 1827023) (lf 1126035161941164210)) (node (lf 100615985488019) (lf 11879686289) (lf 15101272217) (lf 3277117)) (node (lf 10625612834976808763408) (lf 137451705548954) (lf 6778806307) (lf 1105987))) (node (node (node (lf 188423) (lf 13087719478) (lf 188423) (lf 188423)) (lf 30239724216359) (lf 3837319128084159971396) (lf 7315693613)) (node (lf 10805715085) (lf 97318390292621) (lf 6107619411) (lf 7382745150)) (node (lf 88520954929289) (lf 12282388627) (lf 1810525) (lf 3342663)) (node (lf 123708011454617) (lf 12953575607) (lf 486445941139456068) (lf 92369177608216))) (node (node (node (lf 79790579942186610048679940) (lf 13422362691) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 6715398561535624495238) (lf 1794253) (lf 16040943847)) (node (lf 14161240211) (lf 7449468967) (lf 52232641470487) (lf 3326217)) (node (lf 88521223397517) (lf 34088551858198) (lf 6510338079) (lf 3342685)) (node (lf 15235080355) (lf 35738154827808) (lf 495453140528414758) (lf 12080873524)))) (node (node (node (node (lf 286739) (lf 117659019165736) (lf 286739) (lf 286739)) (lf 88253503491431971867082756) (lf 1859779) (lf 7047258153)) (node (node (lf 918828892453707908) (lf 15034081376) (lf 918828892453707908) (lf 918828892453707908)) (lf 128105521225897) (lf 13758931085) (lf 679987)) (node (lf 47830433718291) (lf 11215908654132547092496) (lf 48934106505241) (lf 3211559)) (node (lf 12819095703) (lf 106115288703129) (lf 436899747296051232) (lf 11274616839))) (node (node (node (lf 4630814725) (lf 100067638165556) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 98530627489893313900199942) (lf 7449960547)) (node (lf 927837191354318982) (lf 15771984035) (lf 53331750395921) (lf 135805122822326)) (node (lf 7895918115861830975622) (lf 12953460881) (lf 1794139) (lf 3211583)) (node (lf 106113677910173) (lf 4362575917) (lf 15504023779) (lf 1695751))) (node (node (node (lf 1237127) (lf 123157516910646) (lf 1237127) (lf 1237127)) (lf 56628540203047) (lf 8560262142083443769540) (lf 15906726061)) (node (lf 14026940553) (lf 130303739076749) (lf 1761491) (lf 3187075)) (node (lf 12416393353) (lf 33538661834789) (lf 15101305051) (lf 3260747)) (node (lf 2617548835) (lf 106115691372703) (lf 486445941139210276) (lf 105563317338136))) (node (node (node (lf 92919001325701) (lf 1695939) (lf 92919001325701) (lf 92919001325701)) (lf 1384489) (lf 1794243) (lf 16040730801)) (node (lf 12147990675) (lf 11745452199) (lf 423386749323591702) (lf 3244303)) (node (lf 990879889489084556) (lf 105015777091735) (lf 123710025195735) (lf 3318163)) (node (lf 24741763391523) (lf 141300197744801) (lf 135805726941351) (lf 1597596)))) (node (node (node (node (lf 1204357) (lf 98967589650476) (lf 1204357) (lf 1204357)) (lf 125905424130211) (lf 11953832472922519257092) (lf 128108608659657)) (node (node (lf 385031) (lf 125358687682646) (lf 385031) (lf 385031)) (lf 8560118005452542083208) (lf 8707854109071898083468) (lf 2023635)) (node (lf 47832446984211) (lf 106114751783081) (lf 6510288921) (lf 3195179)) (node (lf 1318945) (lf 864792845495894168) (lf 8302034753247350751392) (lf 12080021511))) (node (node (node (lf 13221568645) (lf 109963242962996) (lf 13221568645) (lf 13221568645)) (lf 8412490009117514285188) (lf 7896134315035445444742) (lf 16846282987)) (node (lf 2214731785) (lf 33538393350181) (lf 14027432137) (lf 884828)) (node (lf 48380659310614) (lf 3557187603) (lf 16846135515) (lf 3350935)) (node (lf 123708011454623) (lf 35738356211759) (lf 15504007331) (lf 14362402902))) (node (node (node (lf 13745036271621) (lf 13087801408) (lf 13745036271621) (lf 13745036271621)) (lf 96218610196643) (lf 8560262142083443753096) (lf 15906480301)) (node (lf 7674638256168252833928) (lf 1062944631225090188) (lf 14430134419) (lf 3260675)) (node (lf 10671595675) (lf 4026966052) (lf 15101304989) (lf 3293521)) (node (lf 6644097059) (lf 1581121) (lf 1062975421309026468) (lf 10201194520))) (node (node (node (lf 110512261177481) (lf 15033983072) (lf 110512261177481) (lf 110512261177481)) (lf 468400752277372964) (lf 1679437) (lf 17248919729)) (node (lf 12147990681) (lf 16040583343) (lf 122609976533143) (lf 3211543)) (node (lf 6375596059) (lf 9076653869361651925158) (lf 1008928926708973774) (lf 3211631)) (node (lf 55528357404707) (lf 1153027620231119008) (lf 8781695141208057757862) (lf 14362574934)))) (node (node (node (node (lf 1335431) (lf 13087637548) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 15369576645) (lf 128108608430249)) (node (node (lf 1302673) (lf 126459138850916) (lf 1302673) (lf 1302673)) (lf 58827026554915) (lf 778319) (lf 2056371)) (node (lf 100615582834835) (lf 97318390276241) (lf 14564384921) (lf 3326257)) (node (lf 35736342700049) (lf 16845889691) (lf 9445746396616225063072) (lf 12885426183))) (node (node (node (lf 1613957) (lf 125356405981236) (lf 1613957) (lf 1613957)) (lf 1368103) (lf 44535120453701) (lf 7315742821)) (node (lf 5436088337) (lf 33538124849165) (lf 14027399313) (lf 7449862207)) (node (lf 10805780631) (lf 1482931) (lf 14967070875) (lf 3342661)) (node (lf 123705863938193) (lf 4362592287) (lf 59930162520101) (lf 15301927012))) (node (node (node (lf 22541666230281) (lf 117660629778496) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 876635) (lf 7449960551)) (node (lf 1237139) (lf 7449485359) (lf 1777861) (lf 3350935)) (node (lf 14698143899) (lf 34638307680279) (lf 53332690034775) (lf 3342675)) (node (lf 12013838499) (lf 35738221944865) (lf 61029808365639) (lf 125354526933016))) (node (node (node (lf 1155085) (lf 15436636262) (lf 1155085) (lf 1155085)) (lf 92919941079177) (lf 6241755205) (lf 1153052362330144976)) (node (lf 1482905) (lf 35737416622125) (lf 9076770979996205891734) (lf 3277083)) (node (lf 3468267126628559306774) (lf 9076653868811560468630) (lf 53332690051161) (lf 3342703)) (node (lf 55528357437477) (lf 1597507) (lf 1908841) (lf 94569274638376))))) (node (node (node (node (node (lf 155653) (lf 13087604776) (lf 155653) (lf 155653)) (lf 55528894341157) (lf 1614019) (lf 7047274537)) (node (node (lf 112711552966797) (lf 14362001487) (lf 112711552966797) (lf 112711552966797)) (lf 128105521160359) (lf 15906513101) (lf 1153051262549885104)) (node (lf 810733705035399300) (lf 35737416572945) (lf 6510288983) (lf 3260709)) (node (lf 10671579287) (lf 106115288719513) (lf 436900847076180048) (lf 10201653272))) (node (node (node (lf 1089541) (lf 123156845821996) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 8412634141899923931268) (lf 1049465172316979368)) (node (lf 1433759) (lf 15772000427) (lf 1958095) (lf 16577781975)) (node (lf 118209782145171) (lf 106114751733905) (lf 14564270233) (lf 3309885)) (node (lf 10625756950164884619280) (lf 137450900242586) (lf 7181492323) (lf 1597575))) (node (node (node (lf 319495) (lf 109963377180726) (lf 319495) (lf 319495)) (lf 56628003282983) (lf 3837319124235667931144) (lf 7315497005)) (node (lf 14026940557) (lf 130304007577771) (lf 5839151123) (lf 17248821441)) (node (lf 119307817394327) (lf 1466531) (lf 6510321755) (lf 3162443)) (node (lf 123708011454609) (lf 12953575599) (lf 486445941139456036) (lf 94568200896536))) (node (node (node (lf 79791760533807327459983364) (lf 13423370312) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486285992611741450374) (lf 1925325) (lf 16040943791)) (node (lf 10537345171) (lf 7449600047) (lf 47834326425623) (lf 3178765)) (node (lf 10537361549) (lf 30239925518358) (lf 6376087639) (lf 3211615)) (node (lf 15235113123) (lf 106115691389089) (lf 468430992672604198) (lf 12215091254)))) (node (node (node (node (lf 548883) (lf 123156577386536) (lf 548883) (lf 548883)) (lf 88255274378863047984037892) (lf 1613893) (lf 57731139051561)) (node (node (lf 139271) (lf 15302516836) (lf 139271) (lf 139271)) (lf 6789194545579406164104) (lf 15906611405) (lf 6577340466)) (node (lf 30238650343447) (lf 97318524526761) (lf 5973401625) (lf 3227943)) (node (lf 14966579351) (lf 106115288604825) (lf 141302345490641) (lf 11275395112))) (node (node (node (lf 9463472261) (lf 105565196386356) (lf 9463472261) (lf 9463472261)) (lf 125906229436549) (lf 98531217785703672605851654) (lf 7449960491)) (node (lf 1187857) (lf 1053937981860438178) (lf 53331750363153) (lf 2056427)) (node (lf 1253401) (lf 1466419) (lf 6376104027) (lf 3244351)) (node (lf 123705863954589) (lf 4094074925) (lf 15772459235) (lf 1105999))) (node (node (node (lf 1368199) (lf 125356540198966) (lf 1368199) (lf 1368199)) (lf 88858040197222780681601030) (lf 8560226109437932765320) (lf 130307900350637)) (node (lf 11879587985) (lf 792728653582860428) (lf 1794259) (lf 3195139)) (node (lf 119309428072601) (lf 32988906012708) (lf 123709890977949) (lf 3293515)) (node (lf 3422855203) (lf 12819292335) (lf 1062977070778040516) (lf 10201096216))) (node (node (node (lf 110511187370117) (lf 14362001475) (lf 110511187370117) (lf 110511187370117)) (lf 26940786663461) (lf 1925315) (lf 17248919785)) (node (lf 1286291) (lf 12819226795) (lf 396364601467912214) (lf 3260687)) (node (lf 2214846487) (lf 135802505339063) (lf 123710025195679) (lf 3342691)) (node (lf 29139809902627) (lf 141300197695649) (lf 131407143297191) (lf 13423050824)))) (node (node (node (node (lf 1335429) (lf 100067101294636) (lf 1335429) (lf 1335429)) (lf 99517413499043) (lf 11953940561512599404548) (lf 128108608659625)) (node (node (lf 385055) (lf 126458199326806) (lf 385055) (lf 385055)) (lf 8560118009301034123400) (lf 1695823) (lf 2023603)) (node (lf 84022336846697872777953286) (lf 11879702697) (lf 5973286937) (lf 3178801)) (node (lf 35736342749209) (lf 864792845361676440) (lf 9445746397716005191840) (lf 12080701492))) (node (node (node (lf 1155205) (lf 13893009460) (lf 1155205) (lf 1155205)) (lf 8412526037914533249156) (lf 8486430125394151096454) (lf 16040943787)) (node (lf 3288473609) (lf 59926672416805) (lf 15101206733) (lf 884796)) (node (lf 48380189523976) (lf 3691405347) (lf 14832853147) (lf 3178821)) (node (lf 88521223381137) (lf 35738356211743) (lf 15772442787) (lf 15033171975))) (node (node (node (lf 22541666164741) (lf 109964048269376) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707747) (lf 630851) (lf 130307497500845)) (node (lf 1204243) (lf 1062946280693858444) (lf 14698569875) (lf 3285391)) (node (lf 120407194837147) (lf 12416622757) (lf 14832738461) (lf 3342673)) (node (lf 3615787041520735256611) (lf 35738356260913) (lf 1062977070777794724) (lf 13892780056))) (node (node (node (lf 110512261243017) (lf 15301640259) (lf 110512261243017) (lf 110512261243017)) (lf 468396903785332744) (lf 5436448837) (lf 17248886993)) (node (lf 1286297) (lf 8781505959783715651750) (lf 9076798002144061571270) (lf 3227927)) (node (lf 4228112407) (lf 9076653869361651925142) (lf 1008928926708908190) (lf 3244399)) (node (lf 55528894275619) (lf 1153027620231053472) (lf 9076843046387410583718) (lf 15033663584)))) (node (node (node (node (lf 1335443) (lf 109962706092076) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 13490495621) (lf 15638241481)) (node (lf 1433745) (lf 1342130966160048171) (lf 909391) (lf 1859795)) (node (lf 118207768879251) (lf 11879686313) (lf 123709622509721) (lf 3178813)) (node (lf 53328528744465) (lf 104465551409306) (lf 1859683) (lf 12886007872))) (node (node (node (lf 13221798021) (lf 126455917625396) (lf 13221798021) (lf 13221798021)) (lf 25841275035683) (lf 48933166964805) (lf 59930565189677)) (node (lf 5436219409) (lf 59927477723173) (lf 15101206673) (lf 901214)) (node (lf 10268893321) (lf 12148170915) (lf 14698569883) (lf 3162439)) (node (lf 123708011454621) (lf 4228309039) (lf 55531981545509) (lf 15435874311))) (node (node (node (lf 40133852274697) (lf 123158187999296) (lf 40133852274697) (lf 40133852274697)) (lf 127005875314855) (lf 12175328519692063703106) (lf 7449960495)) (node (lf 1269907) (lf 4228243499) (lf 1810629) (lf 3178761)) (node (lf 14698111123) (lf 30239992635415) (lf 6510338139) (lf 3178845)) (node (lf 15235063971) (lf 35738289143856) (lf 61029808365607) (lf 126454038577176))) (node (node (node (lf 1207006484530044932) (lf 13893173320) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 128104447402149) (lf 7315497029) (lf 1153052362330144944)) (node (lf 12147990661) (lf 35737416622121) (lf 9076798002144061472918) (lf 3178785)) (node (lf 10805829787) (lf 106115288719541) (lf 53332690051153) (lf 3252619)) (node (lf 29139809902597) (lf 565315) (lf 7047274597) (lf 98967321215016))))) (node (node (node (node (node (lf 286725) (lf 109962437656616) (lf 286725) (lf 286725)) (lf 55528357404677) (lf 1630403) (lf 57731273269289)) (node (node (lf 918820095555379332) (lf 14362992726) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318121808009) (lf 14027432077) (lf 811091)) (node (lf 1237015) (lf 11215841098488869093392) (lf 53332287348761) (lf 3309861)) (node (lf 12819095707) (lf 101717107875993) (lf 436900847076180000) (lf 1277959))) (node (node (node (lf 2483101701) (lf 125355869110316) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 1630279) (lf 7449976939)) (node (lf 1695903) (lf 11745452195) (lf 1712209) (lf 16577781943)) (node (lf 118209782210711) (lf 12953460905) (lf 123709622395033) (lf 3326269)) (node (lf 10625756967207516225552) (lf 35738221977645) (lf 6913024035) (lf 13422362631))) (node (node (node (lf 581639) (lf 12214460470) (lf 581639) (lf 581639)) (lf 56628540153895) (lf 3837319128084159971336) (lf 13429720636300764741676)) (node (lf 10805715081) (lf 130303739125925) (lf 6107586579) (lf 17248813248)) (node (lf 119307280507017) (lf 1466515) (lf 6510321741) (lf 3195211)) (node (lf 8264866511433774596240) (lf 12953575583) (lf 468429893160960036) (lf 98966247473176))) (node (node (node (lf 79791760605864921497911300) (lf 1695811) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8486322021408760414342) (lf 1794255) (lf 16040911023)) (node (lf 12147957907) (lf 4058562945784431853606) (lf 52232641372183) (lf 3162383)) (node (lf 14832345243) (lf 34088551759894) (lf 6376054815) (lf 3244383)) (node (lf 8338730055520019054755) (lf 141300197744825) (lf 495453140528185382) (lf 12886179904)))) (node (node (node (node (lf 9518817198302440767492) (lf 125355600674856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552483) (lf 55530505183301) (lf 7047028777)) (node (node (lf 253969) (lf 15435874383) (lf 253969) (lf 253969)) (lf 8560118009301034123428) (lf 14832738445) (lf 2056439)) (node (lf 47830836387863) (lf 106114751783085) (lf 6510288969) (lf 3309863)) (node (lf 14966841503) (lf 864792845495992472) (lf 123709622460577) (lf 11543085063))) (node (node (node (lf 1122437) (lf 12080144436) (lf 1122437) (lf 1122437)) (lf 6641602578041397330052) (lf 98531217821735768159698950) (lf 495455339820105770)) (node (lf 2214731789) (lf 1417261) (lf 12396576851988690042896) (lf 2056411)) (node (lf 18143619768329) (lf 3691421747) (lf 6241869907) (lf 3277119)) (node (lf 106113677910169) (lf 1423172670715232300) (lf 15369789603) (lf 1695879))) (node (node (node (lf 1630343) (lf 126456051843126) (lf 1630343) (lf 1630343)) (lf 88859811084653856798556166) (lf 8560262138234951729288) (lf 15906676941)) (node (lf 14027071633) (lf 1062946280693907620) (lf 1728659) (lf 3227907)) (node (lf 7969822190145161576584) (lf 4026966066) (lf 14832853149) (lf 3342667)) (node (lf 6644080675) (lf 12819292319) (lf 1062977070778040484) (lf 13087473688))) (node (node (node (lf 110512261111941) (lf 14362894422) (lf 110512261111941) (lf 110512261111941)) (lf 22542605918217) (lf 1925339) (lf 15906709681)) (node (lf 1482899) (lf 16040452267) (lf 423386749323493398) (lf 3293455)) (node (lf 4228128799) (lf 105015642841255) (lf 123710025162911) (lf 3178861)) (node (lf 55528088969251) (lf 869299194036617376) (lf 9076870068535266394310) (lf 1278031)))) (node (node (node (node (lf 1597573) (lf 105564659515436) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 13758963909) (lf 15638257865)) (node (node (lf 9961593105864873607174) (lf 125359358771296) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034107016) (lf 663631) (lf 2056419)) (node (lf 84023517438318590189256710) (lf 12953460911) (lf 15101272279) (lf 3244337)) (node (lf 53328528793625) (lf 12819259547) (lf 9445746397716005126304) (lf 12214255623))) (node (node (node (lf 13221601413) (lf 117659824472116) (lf 13221601413) (lf 13221601413)) (lf 8412526040113556504708) (lf 8486466157489704943750) (lf 9224444023324234498218)) (node (lf 5435957257) (lf 33538393350157) (lf 14027432081) (lf 753724)) (node (lf 396334361072549896) (lf 3691405331) (lf 14967070931) (lf 3195205)) (node (lf 106113677893785) (lf 4362592311) (lf 1876069) (lf 15033491552))) (node (node (node (lf 40133852209157) (lf 12885549120) (lf 40133852209157) (lf 40133852209157)) (lf 127004935774371) (lf 745549) (lf 1067481769849749676)) (node (lf 3422740499) (lf 3288719399) (lf 1728709) (lf 3293443)) (node (lf 10537361555) (lf 101167217918116) (lf 1008927827197264028) (lf 3227987)) (node (lf 11208532131) (lf 35738356260897) (lf 1892455) (lf 117657945423896))) (node (node (node (lf 6198790635083801870468) (lf 15302418532) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 468400752277372936) (lf 6241787981) (lf 17248886961)) (node (lf 12147957893) (lf 1450033) (lf 8191327264458147414166) (lf 3277079)) (node (lf 6375596055) (lf 9076626847213796245654) (lf 1004422578034032798) (lf 3285391)) (node (lf 29140078370853) (lf 9445602264933327044768) (lf 9076870068535266164902) (lf 15302099044)))) (node (node (node (node (lf 1597587) (lf 11543371820) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 125907571875973) (lf 15638241449)) (node (lf 1695889) (lf 11745468587) (lf 1712335) (lf 1859763)) (node (lf 100615985504407) (lf 106114751766673) (lf 119311441666201) (lf 3195197)) (node (lf 53330676293657) (lf 137451705614506) (lf 6913040483) (lf 548871))) (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (lf 30239321546787) (lf 40136939708425) (lf 7315742765)) (node (lf 2951695242168969035784) (lf 3984712917445207425036) (lf 8265082710607389065360) (lf 901182)) (node (lf 12416393367) (lf 1499315) (lf 16846119067) (lf 3211591)) (node (lf 106113677861009) (lf 4228309023) (lf 59930430971941) (lf 15436144742))) (node (node (node (lf 40134926016521) (lf 125357211287616) (lf 40134926016521) (lf 40134926016521)) (lf 127005875298467) (lf 1695949) (lf 7449927727)) (node (lf 1466515) (lf 7449468971) (lf 120960776290500) (lf 3211529)) (node (lf 981871590655615122) (lf 34638307581975) (lf 6510338135) (lf 3244381)) (node (lf 11476983971) (lf 35738289143840) (lf 61029808136231) (lf 11275567144))) (node (node (node (lf 95117487743109) (lf 117661166649416) (lf 95117487743109) (lf 95117487743109)) (lf 101716705222823) (lf 7315628109) (lf 1071986469257216176)) (node (lf 1286277) (lf 35737416605737) (lf 9076798001593970114710) (lf 3293473)) (node (lf 10805829783) (lf 101717107974313) (lf 53332690051105) (lf 3187075)) (node (lf 55528894308389) (lf 581699) (lf 57731273498697) (lf 100066832859176))))) (node (node (node (node (node (lf 548869) (lf 13892911144) (lf 548869) (lf 548869)) (lf 55528894275589) (lf 1728707) (lf 7047258185)) (node (node (lf 918828891648401540) (lf 15033172047) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104984289445) (lf 15906480325) (lf 811059)) (node (lf 30238247673875) (lf 11215908654132681342992) (lf 5973401673) (lf 3326245)) (node (lf 14966579355) (lf 106115288703145) (lf 436900846807679008) (lf 1278087))) (node (node (node (lf 4630585349) (lf 126455380754476) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 56630687899719) (lf 7315742819)) (node (lf 1695919) (lf 15772016811) (lf 53331750395977) (lf 16577650871)) (node (lf 6715326495144419672198) (lf 11879653521) (lf 1008925627905540248) (lf 3162431)) (node (lf 88521357631641) (lf 4362575925) (lf 106993846205060452603936802) (lf 13422878792))) (node (node (node (lf 1122439) (lf 13893025846) (lf 1122439) (lf 1122439)) (lf 56628540137507) (lf 3837319128084159954952) (lf 15906726117)) (node (lf 11879456905) (lf 130303739125901) (lf 12470404365078690807826) (lf 3162371)) (node (lf 10805780617) (lf 1482805) (lf 1567305453124927564) (lf 3244363)) (node (lf 1335331) (lf 106115691372719) (lf 486444291670442020) (lf 100065759117336))) (node (node (node (lf 92918464454789) (lf 1597519) (lf 92918464454789) (lf 92918464454789)) (lf 8486322024707295297670) (lf 1925327) (lf 1076488969238724782)) (node (lf 1253523) (lf 12819243183) (lf 423386749323591750) (lf 3211535)) (node (lf 14832345229) (lf 105015777091751) (lf 105784551419033653416149022) (lf 3277151)) (node (lf 1351717) (lf 141300197744817) (lf 128108608413863) (lf 1278019)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 99517145063587) (lf 55530236715013) (lf 15638257893)) (node (node (lf 253959) (lf 15436734566) (lf 253959) (lf 253959)) (lf 8560081976655523119240) (lf 15906480269) (lf 2023651)) (node (lf 47832447000599) (lf 11879702701) (lf 53332287234073) (lf 3326247)) (node (lf 8191210140627843104918) (lf 833265998702641304) (lf 9445746397716005191888) (lf 11543830572))) (node (node (node (lf 11074084997) (lf 13087703092) (lf 11074084997) (lf 11074084997)) (lf 8412526040113757855906) (lf 127008023060679) (lf 16040960235)) (node (lf 5435957261) (lf 33538124898341) (lf 12396644407632502292496) (lf 7315628093)) (node (lf 48930482233367) (lf 3557187619) (lf 14967087323) (lf 3326271)) (node (lf 123705863954585) (lf 1564735) (lf 15772475619) (lf 14362001415))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (lf 88859811120685952352403462) (lf 8560262142083443769480) (lf 15906676909)) (node (lf 14027202705) (lf 1062946280693907596) (lf 14698602707) (lf 3252619)) (node (lf 155037179559963) (lf 3557179428) (lf 15101305037) (lf 3178833)) (node (lf 2886000675) (lf 864796144030826654) (lf 1044961022799544484) (lf 109961363914776))) (node (node (node (lf 92919001391241) (lf 15033172035) (lf 92919001391241) (lf 92919001391241)) (lf 216195324652584968) (lf 1053962173398220994) (lf 17248919761)) (node (lf 10537345157) (lf 12819226791) (lf 135804653084887) (lf 3326223)) (node (lf 6375612447) (lf 7010591510958326464662) (lf 122610245099679) (lf 3244397)) (node (lf 29140078338083) (lf 1153027620231119024) (lf 9076870068535266394278) (lf 1695900)))) (node (node (node (node (lf 1204359) (lf 11543273516) (lf 1204359) (lf 1204359)) (lf 125906229436579) (lf 125907840344261) (lf 15638257833)) (node (node (lf 1187975) (lf 126458870415456) (lf 1187975) (lf 1187975)) (lf 1400875) (lf 647239) (lf 2056403)) (node (lf 84023517546408279781031942) (lf 106114751766697) (lf 14564384969) (lf 3309873)) (node (lf 53330676293663) (lf 12819194011) (lf 9445746397715736690848) (lf 12214919222))) (node (node (node (lf 1351813) (lf 123157382692916) (lf 1351813) (lf 1351813)) (lf 8412526040113757855876) (lf 1646665) (lf 1941613)) (node (lf 3288604689) (lf 59927477755949) (lf 15101206729) (lf 7248511036)) (node (lf 48380659310600) (lf 12282405043) (lf 16846151899) (lf 3227973)) (node (lf 106113677893777) (lf 4362592303) (lf 57731139264549) (lf 15301640199))) (node (node (node (lf 40134925950981) (lf 13893107776) (lf 40134925950981) (lf 40134925950981)) (lf 100617059377319) (lf 745539) (lf 1957999)) (node (lf 5570224147) (lf 4228259887) (lf 1810649) (lf 3326211)) (node (lf 14698127515) (lf 1499191) (lf 1826911) (lf 3277139)) (node (lf 11476967587) (lf 35738356162593) (lf 61029942616135) (lf 123155503644696))) (node (node (node (lf 7379382255801213173892) (lf 15435874371) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 468400752277356552) (lf 7315529805) (lf 15638077617)) (node (lf 1253509) (lf 26941189365801) (lf 9076798002144061571222) (lf 3326231)) (node (lf 6375858207) (lf 9076653869361651826838) (lf 1843297) (lf 3309935)) (node (lf 24741763391493) (lf 1153027619828400288) (lf 9076870067985174806694) (lf 15436316774)))) (node (node (node (node (lf 1597603) (lf 13892943916) (lf 1597603) (lf 1597603)) (lf 99517145063557) (lf 15369609413) (lf 128108474212521)) (node (lf 1302663) (lf 11611234467) (lf 1695943) (lf 1728691)) (node (lf 118209782161559) (lf 12953460909) (lf 15101272265) (lf 3244349)) (node (lf 53330676293649) (lf 137451705614490) (lf 7181475939) (lf 1597447))) (node (node (node (lf 73735) (lf 12214362166) (lf 73735) (lf 73735)) (lf 56627600613411) (lf 44535120453641) (lf 7315693645)) (node (lf 9731940489) (lf 3984766962290204639244) (lf 1728595) (lf 770110)) (node (lf 14563877015) (lf 12282388643) (lf 9224371956933029675162) (lf 3227975)) (node (lf 123705863905425) (lf 11732417495893667069982) (lf 59930162274341) (lf 10470227992))) (node (node (node (lf 40134926082057) (lf 126456722931776) (lf 40134926082057) (lf 40134926082057)) (lf 127005875364007) (lf 1679555) (lf 13503516619794991923246)) (node (lf 10403111059) (lf 4228243495) (lf 1761367) (lf 3227913)) (node (lf 10805813403) (lf 34088551858214) (lf 53332690001951) (lf 3277149)) (node (lf 12013854883) (lf 35738289045536) (lf 495453140528414790) (lf 11544002604))) (node (node (node (lf 95118293082253) (lf 125357748158536) (lf 95118293082253) (lf 95118293082253)) (lf 97318121824393) (lf 3984911095072614285324) (lf 1153052362329948336)) (node (lf 1482909) (lf 26941055115281) (lf 1777753) (lf 3178789)) (node (lf 12819112095) (lf 101717107974297) (lf 53332689952801) (lf 3219847)) (node (lf 55528088969221) (lf 680003) (lf 57731273498665) (lf 105564391079976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f5244dc41909b9 0xd8244ec5030a22 0xd7a44fc4e90d12 0x9142f088a18d0e) (w 0x11ae23580209147 0xa4a452c1d70556 0xb3a453c61704b6 0x3cc3f548a9872e)) (q (w 0x1b943be87129157 0x1b5a456c095060a 0x1aca36bc00d0db2 0x1dec3a348af8c6e) (w 0x22c6006845b0d9a 0x1b32459c32d0699 0x1b9a366c00d0d9e 0x3404a86cb0efe))) (q (q (w 0x22d60fc85c28d9f 0x134c35048b78b3a 0x22e603f82d289a7 0xd2a45dc19d07b9) (w 0x1bc14948bd83fa 0x89c2e648bf864e 0x132427e48c18c9e 0x2316122835e9187)) (q (w 0x99a463c31f07e5 0xe9c1a648c983ba 0x23360fa834a9197 0x1b6604a86d90ddd) (w 0x150435846ef8e82 0x234630e887e919f 0x234e2f0868706c5 0x194372877d0db5)))) (q (q (q (w 0x180c44046db812a 0x235e19c835491ab 0x21f246cc4c909e5 0x9142f048db8a16) (w 0x237e26484f691bb 0x1612470c5570d75 0x37c09348e38aba 0x184c2f748e58306)) (q (w 0x132427c48e78b52 0x23ae1da83da91d3 0xdc41ba81890251 0x1b9c3bf874491db) (w 0x572477c09508b6 0x234440248f1830e 0x23ce192867a91a3 0x23d642e81c11129))) (q (q (w 0x113a47bc0e70041 0x1dfc38848f9896e 0xc6c19288148e23 0x8641c3828a91f7) (w 0x16b447b48fd862e 0x23fe19d835491ef 0x2a2480c20f06a9 0x127c22749038622)) (q (w 0x95c1494905893a 0xf1c1b749078622 0x242e0bf80a89213 0xcfc1b742e785ce) (w 0x1a4c1bb490d84a6 0x95c48483c7121f 0x24461e280a89213 0xb2c166848f0109))))) (q (q (q (q (w 0x2456196834e9227 0x8420184050899 0x16742fd85c4922f 0x94c19f83749233) (w 0x247620c85ce9237 0x247e18b82190529 0xdcc490c68d073d 0x249632086b29247)) (q (w 0x249e21786a309f1 0x19f2494c25b0521 0x84c1aa492b8c6e 0x24be2d485ca925b) (w 0x2a2498c2110521 0x87414a493385d6 0xa7c16649358636 0x24e612b80a8926f))) (q (q (w 0xa5249dc3c106e5 0xdba49ec29303aa 0x2a249fc2570796 0x5fc49949418616) (w 0x24ce0bd839f0746 0x24424a1c55d0d7d 0x55c23749118786 0x251e14f83a2928b)) (q (w 0x63a4a4c32507d9 0xf2c1ce494b82a2 0x253e3a2845a929b 0x1efa4a8c5ad0b99) (w 0x193c2e9495381fe 0x255e20c8955843a 0x247a4acc4190b95 0xbbc149491f870e)))) (q (q (q (w 0x253614e894c92b7 0x25760a883cd073d 0x11024afc94d0152 0x15ca4b0c443016a) (w 0x17024b1c1870a72 0x92a4b2c6250c52 0xf7a4b3c26d0392 0x10c24b4c0b30162)) (q (w 0x1b2a4b5c4350c32 0x16742e1496d8efe 0x1b243a1845a92df 0xca418a80a88d93) (w 0x1ac20d844c92e3 0x191c2d585ca80d7 0xc4e18980a892e7 0x173a4bac3a90d65))) (q (q (w 0x173a4bbc2230842 0x25e62d484190c22 0x1cb24bdc41f09b9 0x235a396c6eb0eea) (w 0xeac1a5497d8712 0x8bc009823692ff 0xcf41e0839e845f 0x9143028272846f)) (q (w 0x1ab40c1815c9303 0x9c24c1c39d0736 0xd8a4c2c5ff048a 0xdd24c3c0410086) (w 0x144c0994989823e 0x145c26e498b80be 0xb4a4c6c697082a 0x1b4c3a4498f8106)))))) (q (q (q (q (q (w 0x1d263af86d388b6 0x1a0a3afc41f0ba1 0x50414549918c42 0x265630985cc9327) (w 0xdca4cbc1e7069d 0x4da4ccc11f070a 0x8e4138499b80be 0x267e2be8130933b)) (q (w 0x116a4d0c11f09f1 0x183c2e647478e8e 0x269624485d09347 0x269e110838706a9) (w 0x105e20b861b0b95 0xf824d4c25b06e1 0x16742ef49ab85fa 0x1b9e3738094935b))) (q (q (w 0x26be18e830d0151 0xd824d8c4270bc5 0x7f448a49b3821e 0x42c08386ce936b) (w 0x26e6196897e936f 0x8da4ddc69b0bed 0xbbc48549bd8d56 0x1112485c37506e6)) (q (w 0x1a4426e49bf8956 0x270e19683629383 0x116a4e2c23906f1 0x51c03b474d8e9a) (w 0x15ca062c0c5005a 0x51e27c84fb099e 0x1b7a267c3811211 0x1cc14946df8ef6)))) (q (q (q (w 0x271e1d7835e9213 0x3239bc77b0e6d 0x139a4e4c77d0d8e 0x24522acc4c10ab2) (w 0xa7c0f249cb83ce 0x83414f82ca939b 0x18ce31982aa939f 0x27462d485ab0ccd)) (q (w 0x274e082855709ed 0x1a024eac3ab0d69 0x27524ebc4a3093a 0x16ac2e649d98a82) (w 0x18744eec64713b7 0x278603780d093bf 0x240a044c0330111 0xcb41a549038646))) (q (q (w 0x235646a880493c7 0x23543068601101d 0x80c0fa880c91ab 0x27961d788c4901b) (w 0x279e1e483c70151 0x27a61d7810506ed 0x1af24f5c10509d1 0x27be1d789ed8cae)) (q (w 0xfc24f8c25706e1 0x27d61c189f38782 0x24e24fbc61d0ba5 0x24e61b98371023a) (w 0x13da4fcc5410d69 0x46c27b49fb823e 0x27f6027844e8237 0xfca4ffc32d1179))))) (q (q (q (q (w 0xebc35f4a01875e 0x2816196835e9407 0x281e2988533073d 0x2092504c32d1189) (w 0x1a641cd4a0b83fa 0x1dd4375439b8742 0x1bae39680948743 0x13d627a869109f5)) (q (w 0x13ee372877d0df5 0x74a0d0c0950342 0x13ec04a46fb847a 0x15942b188ee89f7) (w 0x283630e88068e5b 0xe7a507c38f07ed 0x7f43ec4a1182ba 0xa8c1ce4a138f82))) (q (q (w 0x285e19e8a158d56 0xcf4024804b06dd 0x286e08f84f49433 0xb3a50ec0230d99) (w 0xdca50fc48b091a 0x222510c6a7024a 0x1dc2044c9e1091a 0x116c32f87450efe)) (q (w 0x1dc62ab86be8e8b 0xe724f0c6ab0739 0xc3c0544a23853e 0x28960a8830f8642) (w 0x170c513c687069d 0x1df43b686449453 0x1bfa3a1c45b0e86 0x3410586c70efa)))) (q (q (q (w 0x28ae34385c28d8f 0x792516c651059d 0x32c1734a2f8b5a 0xa8615082cc8197) (w 0x1652173c24504e5 0x1b0c1f94a318d86 0x1b2e365800c9467 0xefa51ac25905e5)) (q (w 0x7ec36646eb8dd6 0x1bc251bc331065e 0x2524b6c00d12da 0x10bc2f643a18742) (w 0x16742f04a398d46 0xf0450b89449477 0x23924a2c7ad0f46 0x12844b148e58092))) (q (q (w 0x31602380c492c7 0x10ca319c2ed0c65 0x12c1324433880a 0x199e251866684cb) (w 0x10d2218c4050861 0x12842b84435880a 0x15d625085748ae3 0x15ca211c4030845)) (q (w 0x12c13345738942 0x986025826084cf 0x2322131c04b04c5 0x12409348c985d2) (w 0x4a60248128824f 0x1da25ec49d0979 0x11c03a4077808e 0x24b619d892c80eb))))))) (q (q (q (q (q (q (w 0x4524e8c4a313a1 0x10408b41158082 0x12be24a84ae822f 0x10aa214c0450851) (w 0x114216442b808a 0x18601f8060885b 0x192031c03f00c5 0xfec2084065807e)) (q (w 0x104e1fd84128823 0x197a2b3c4990acd 0x1254256465f8936 0x169e20085a6895b) (w 0x932263c3ff098d 0x104089424d8086 0x92e021824a8227 0x241a127c043049d))) (q (q (w 0x187449a49078702 0x24fe19e893e926b 0x25aa4a6c33d1299 0x17ec4b7496b880a) (w 0x259e01f896692df 0x248a035c52300d5 0xfc36d4923867a 0x22de2ff88b68db7)) (q (w 0x24ca47bc40911ed 0x126c3a24933814a 0x257e19e895e8e8b 0x24e24dbc041136d) (w 0x1b440064939870a 0x3636a800c8da3 0x25236ac6e90129 0x1bb404a46e58dca)))) (q (q (q (w 0x116e3a5845a812b 0x131a374c757098d 0x1d5426346ed8eb2 0x169e3b585a6898f) (w 0x1c9a39dc77d0e75 0x1df437247278efa 0x1c763bf871c8dcb 0x1b2a39ac77f0e69)) (q (w 0x1dfc4a746cb8efe 0x1cfe3bd873e8e97 0x1c02379c77b0de5 0x1dec38547018ef6) (w 0x131e3bd84c68e17 0x1b42381c7750e05 0x1da43a846d18eea 0x1bf63b486fc8ea3))) (q (q (w 0x252006c7690019 0x1da422d40958ed2 0x1b8639886e088b7 0x1c1a37bc7310ded) (w 0x1cc438747078e62 0x1c6639887188e1f 0x1cba392c7310e49 0x1024010472f8e62)) (q (w 0x100e20180208813 0x8222fc45f0041 0xfe40104407880e 0x1016202802087f3) (w 0x82234c4690041 0x219c01047318f3e 0x1d5e43480208eab 0x823acc8630041))))) (q (q (q (q (w 0x200c01047699032 0x1dd643a80208ed7 0x823bdc7e90041 0x21b4010477d90f2) (w 0x1e7e41780208eff 0x823f4c8510041 0x1f3401048039082 0x8643880208f9b)) (q (w 0x11ba00ec01d08dd 0x7c2374015802a 0x11be3d1846e803f 0x10aa214c3fd0851) (w 0xff4216442b87fa 0x10a624b8428885b 0x10b2215c4970855 0x1eb43ab442d892e))) (q (q (w 0x10ce24f84328eaf 0x10d2218c49f0861 0x12c4644435893e 0xfe63d083f88f47) (w 0x1cc2202c04d0809 0x1eac3aa4731807a 0x11be3d6846e8eab 0x1d6240cc49f12d5)) (q (w 0x1e3c3b447598f4e 0x1dae3c5876a8ed3 0x1dea3bac7b90ee9 0x1ef43be477b8f0e) (w 0x1dfe3d8877e8efb 0x1fa23c3c7930f3d 0x1e5c401478f8f36 0x1f363c187cc8f3f)))) (q (q (q (w 0x24ca010c7b50041 0x5411947b5813e 0xb2c324864f003e 0x18fc10547e9859e) (w 0x272436686ff0e8e 0x21601a80849007 0xa7414f87570151 0x21061d78942905f)) (q (w 0x17d2428c15b08d1 0xe8a2f8c5f10d1e 0x1ab42348851068a 0x218e19683608beb) (w 0x219e3ee81fd0fe9 0x17d4434c3430745 0xe6a2fac5330d5a 0x21b648880a902a2))) (q (q (w 0x1ba436b85a10d15 0x156c2ae874d0da6 0x21d6349892090e3 0x21e6186831d10d9) (w 0xe6a464c06701a1 0xe7a490c151079a 0xde2499c6ad10a2 0x56411b494f8d1e)) (q (w 0xcc4366496b8d5a 0x1ab411b4a3d865e 0xd0c2344a3f82ae 0x16ac3504a41868a) (w 0x13dc35184329487 0x14343e74a4589ea 0x144c3ea4a478a22 0x236c3e74a498a0e)))))) (q (q (q (q (q (w 0xf9c16748db9492 0x144c3e34a49872e 0x1ab429f4a4b9086 0x8428887cc949b) (w 0x1f34285877e949f 0x294e26684dc94a3 0x295643d850d1111 0x295e44485110fa5)) (q (w 0x28561a28a150039 0x7a519c31f1465 0x98a4f0c29f13c2 0x1a34352839d053e) (w 0x296619e836f06e6 0x574092818709ed 0xe2c1f64a5b8d4e 0x47452c4a5d862e))) (q (q (w 0x29741f6830d135e 0x1b3a52cc3c10706 0xb2a52fc3f90eaa 0x7e413b4a6180fe) (w 0x8f40f4827294c7 0x299e11e89b694cb 0x299a3b3c7670acd 0x743bd4a678482)) (q (w 0x7c3b44a69803e 0x109427a4a6b803a 0x2543bb865e94db 0x7400a878e94df) (w 0x543c34a71803e 0x29aa539c01f003a 0x14c1394a6b802a 0x26ee4dd84fc94eb)))) (q (q (q (w 0x29de02c819b026d 0x29e62ad856111dd 0x17fc53dc59d0bc5 0x1cfc2154a7d848a) (w 0x129c53c4a7f8daa 0xcdc1aa4a818956 0x5400e879e9507 0x4ca542c847003e)) (q (w 0x20cc5394a87820a 0x12b4364874e94e7 0x16742ff85c29513 0xedc1dc86d49517) (w 0x10401f8132951b 0x282e0fa8a0a951f 0x29c2534c01514d1 0x4141bc4a7190ae))) (q (q (w 0xf244d74a918472 0x1c32549c3f707e2 0x743b547518ea2 0x764038015003e) (w 0x2a561ff84010d15 0x2a5e24d84990d75 0x1afa54cc4fb0349 0x45a54dc16d02de)) (q (w 0x6641ef496d92da 0x1d8c2b34a9d8606 0x14c01482768ec7 0x125424c8586953f) (w 0x101c20486a09543 0x10401f81349547 0x2a9e2d285e2954b 0x1f32554c05f04e5))))) (q (q (q (q (w 0x9d2555c0e901f6 0x4da556c271004a 0x2ac602c8aaf8332 0x654559c1730261) (w 0xcdc1bd8354956b 0x2ae60f685c2956f 0x1b9a55dc1fd1451 0x5e255ec3bd0776)) (q (w 0x26dc3738561032a 0x6741f04abf957a 0x2b0e25b85949583 0x1742562c2ff04ed) (w 0x20c2484ac78816 0x9dc0e482749593 0x14c0ff82769597 0x2b3e2d685d0959b))) (q (q (w 0xd82568c1990da9 0x2aba569c35f14ce 0x205c4774ad592d2 0x2ae240ec81d0f1a) (w 0x261c3ca4ab98b42 0x125424c858295af 0x1da407487de95b3 0x2b6e1158227042e)) (q (w 0x151a56ec05f0889 0x17c22147498e92 0x654085813495bf 0xc0c0cc83e095c3) (w 0x2b9605b813695c7 0x254573c717060d 0x2bae06b868a95d3 0x2b2a576c1170269)))) (q (q (q (w 0x2543658717060e 0x89c1aa4acb8dce 0x16c412e85ee844f 0x2bc630a8aef8d4a) (w 0xbec579c3b707b5 0x2bde17e8ac095eb 0x2be63c287e711dd 0x2bee3a385a10d99)) (q (w 0x177a57ec6850bc5 0x167c2e04aff8cb2 0x2c0e16c87449603 0x2c1617082d904e1) (w 0x1612583c3af118d 0x28ca584c16b02ea 0x167c45a4a33875e 0x2c3618e88b89617))) (q (q (w 0x1a2a460c5a91181 0x3ec3cf4b0f8c52 0x8ac3b44b118fc6 0x22d632088b49627) (w 0x1aea58ac31f07ed 0xed435f4b178aba 0x2c6e12282749633 0x2c7619983350d95)) (q (w 0x42608681090d9d 0x2c7e19f83410805 0x2c86353811f11d1 0x2c8e26084c31161) (w 0x108a585c63b1615 0x2c9e26e8b258072 0x10a2594c17d024d 0x17842ef82430dde)))))))) (q (q (q (q (q (q (q (w 0x10a439f87468ddf 0x24ee19e893a9657 0xd82596c21911ad 0xc4a597c32d076a) (w 0x7741554313864e 0xd140aa839e9663 0x288e1a18a229667 0x2cc259ac207069d)) (q (w 0x1cf42144b3185d2 0x1bd408a4b378d96 0xd8c1af86d102e6 0x2ce60cb83dc822b) (w 0x17ca59dc05f088d 0xdc2e94b3d8b52 0x6741ef4b3f8842 0x2d0e21385de9683))) (q (q (w 0x2a2a5a2c42509d9 0x1a242744a8b83fa 0x2d1e08785051366 0x13d25a4c6850bbd) (w 0x132426e4b4b820a 0x2d3e2078a3c969b 0x51c34f818d1441 0x49a0a3c4f509f2)) (q (w 0x13e4279818b01b2 0x2d4e06986ca96a3 0xcfc352825d06f1 0x2d5e1d483da96ab) (w 0xd8c0fd81eb136d 0x17c19682451302 0xb401b829096b3 0xf744f4813496b7)))) (q (q (q (w 0xd4451b834c93d3 0x2d7620c85d2946f 0x2d7e1db83b911dd 0x25e45b0c1e706a1) (w 0x2d96515834a96c7 0x1b545b3ca3d0699 0xc0c0cf83e096d3 0x2db6295874496d7)) (q (w 0x11f45b7c5430e8d 0x1ad25b8c6b50d66 0xed45024b738a86 0x1b9c58e836296eb) (w 0x7fc0f68303136e 0xecc1d8827304ea 0x2de634484ea96ef 0x49a5bdcb1d0dcd))) (q (q (w 0x9b40994b7d8316 0x90411e86ce96ff 0x2e0e21384ec9703 0xc145c2c63d0d65) (w 0x1ad42a185450e9a 0xecc36c86e50e26 0xc6c33d43b38762 0x2e2621384e6970f)) (q (w 0x161a5c5cafd09cd 0x2c8205ac0b50162 0x8742e64b21885e 0x23625c6c5a90c9e) (w 0x6a40544b8f8a2e 0x2e4e18d898e9723 0x2e5633085af0bdd 0x2e5e19283870519))))) (q (q (q (q (w 0x28e633085af1471 0x23025c8c1b71721 0x80c18248c18c1e 0x2e6e0f986cc9733) (w 0x17125ccc1fd1731 0x22f25cec34b0d0e 0xb542f048bd8d0e 0x5dc36a4b9f85b2)) (q (w 0xb5c2c485850176 0xe1408e814c9743 0x24a61c289289747 0x27264e487330821) (w 0x13742058a270b89 0x1a9c28c88e8944f 0x4741bb4ba5823e 0xc8c18889e70152))) (q (q (w 0x167c57d43778716 0x2e9e374868a95f7 0x25fa5d4c55b0b09 0x2eae32082031456) (w 0xd3a5d6c6390d65 0xd8a5d7c1fd0662 0x85c47f4b7f96fe 0xbac17781e491ff)) (q (w 0x17c287813685df 0xdbe487836e9763 0x17ca3f7c7ef14d1 0x16a41118211080a) (w 0xa340638290921f 0x4400d8232818f 0x2ece19f840494d3 0x5322f3c5e70865)))) (q (q (q (w 0x9741ba4bb5805a 0x15409b4bb7867e 0x2eee0c181289773 0xa525dec19d1761) (w 0x1cc14a4bbf80e2 0x48609083729783 0x2a2317c62f0ccd 0x4861a089e70242)) (q (w 0x1afa5e1c59b0d15 0x2af43738bc58ac2 0x2f261e083ee978f 0x100a175c2eb0555) (w 0xfb25e5c4dd01da 0x13c14a4bcd9722 0x2f461d48924979f 0xa52480c33b1201))) (q (q (w 0x2f560368bd38446 0x2f5e1db865d0d79 0x21b40c189bd0555 0x2f3418b83230152) (w 0xdcc1b8825704a6 0x2eea4dec33d0782 0x2bf42754bbb81be 0x19c10d829495fb)) (q (w 0xbc1494bd98632 0x12c1ba4bdb851a 0xe9c3e44bdd8092 0xdc25f0c7c517bf) (w 0x22c20c4c3750312 0x111a5f1c40d081e 0x2eb45b84be58956 0x17f42ce89b097cf)))))) (q (q (q (q (q (w 0x134409184fc9363 0x29ee2fe8a7a97d3 0x2fae2d882550bdd 0x137401c80d90811) (w 0x95c1e5837097db 0x1dc1484bef867a 0x28840544bf1818e 0x1dc4834a2193ce)) (q (w 0x1342184bf38136 0x23b65ee88ec8863 0xc445f9802f0519 0x2cf2017c90704ae) (w 0x3ac3c34b3d8c26 0x187c2e54bf381fa 0x15742ad8b2a97eb 0x2fde3538bba9657))) (q (q (w 0x2fe61e0833d06e1 0x2cf2191c323177d 0x17325fdc25b0d4a 0x2d242754bfd8d1e) (w 0x24cc17583a29693 0xd1400d801108da 0x75c15542eb82b6 0x1ad25ffc3c30746)) (q (w 0x81c2e24c01874e 0x15c367440f881e 0x32403a46cf80ba 0x301615183a29807) (w 0x2dee02c805316f5 0xa82603c1dd04c5 0x13421942a1842a 0x10d602684348867)))) (q (q (q (w 0x21240cc04d1031 0x12c2f340858912 0x29ae40f8a6a8bcf 0x28e2555c0f11555) (w 0x1a9c5f44a398c2a 0x1ed604c87b497d3 0x268a20bc64d082d 0x1a9c4d049a38b52)) (q (w 0x2f5630f8bd49343 0xa82175c6ad05d5 0x290449942a18c96 0x2e4e3288b929267) (w 0x243a017c381005d 0x2f74485490f8c26 0x27861a189e09217 0x2c8a57cc7ed15f1))) (q (q (w 0xfec4e44b2387fe 0x2e363078b8c9393 0x26f2090c0170241 0x1a6c5f649bd8702) (w 0x2cae24c8b2a97db 0x297a53cc49914f1 0x144455a4a5f8e62 0x1cb624c872c956b)) (q (w 0x2e02084c0410211 0x12645404b818086 0x2f8e1fd8be29503 0x2e825bdc03f16f5) (w 0xf4c1d94ba19542 0x126624c88708767 0x21c624f84a30be1 0x3026025804d0be1))))) (q (q (q (q (w 0x2caa175c01705d5 0x2a5424c4b2b87fa 0x302e34d85ca8933 0x18d2606c1571499) (w 0x303e15186490cc2 0x7fc18182fb136d 0xd944c082750666 0x2606122805f118a)) (q (w 0x3046196824506c5 0x91402f8b771301 0x298e3058a629303 0xd0c2d8820d1399) (w 0x68e27d81a2939b 0x1b3227dc38306e5 0xd425bbc1fb03d6 0x17c09a4c13874e))) (q (q (w 0x18fc2a188ee982b 0x305e5d686b30d6a 0x1ade31f85450d6d 0x22d260cc1fd1825) (w 0xed44254c1b8bfe 0x46e268811a983b 0x307e3568157073d 0x2a12610c29d0595)) (q (w 0x308e24586490a9a 0xb3c14f80eb0f3d 0x3f418f81671846 0x21a6355886882cf) (w 0x20a40b389d91025 0xa9c1ce416781fe 0x19043584c238786 0x66c02c8134984b)))) (q (q (q (w 0x1afc17186ba984f 0x30ae04082d29853 0x24440a8897107d9 0x19040fc82be985b) (w 0xafc1d58828857f 0x75c2e9884b11ae 0x1ff423184890556 0x19d403c8033010e)) (q (w 0xbd419283150ce2 0xfb41f881690736 0x1e5c4238911185a 0x249215fc81302ce) (w 0x3fc4144c2d8756 0x1742618cc2d185f 0x123c15585ad03ae 0xcc04384630912))) (q (q (w 0xc540a8886d02d2 0x75c4d24c3392e2 0x4c0b4839b010e 0x19cc2e549a58b5a) (w 0x1aac542841f0922 0x55c05482a5073a 0x211c4d2816302a2 0x19ce2d683430f2e)) (q (w 0x21c542815702d1 0x4c33986470c9a 0x2a1407e89328ce7 0x24ce3cb86470c9a) (w 0xdc01c89f7071d 0x3ac3cf8b1101de 0x30cc1f986731266 0x211c4888c311096))))))) (q (q (q (q (q (q (w 0xafc40981670f2e 0x38c074838e857f 0x2c44077838e8ce7 0xe3a339c6730f3e) (w 0xaa4434493381e6 0x18743338673134b 0x22bc33f86830c1e 0x58c0618c2d1096)) (q (w 0xca440983ab0136 0x792339c829057e 0xe3c2d682110502 0x524016884b0f3e) (w 0x20a419480d1185a 0x2dc41008a3c81a3 0x16ac4f686348293 0x2494359884b0c6e))) (q (q (w 0xe5406884b5150a 0x36c0ab83970732 0xfcc1d7867302d2 0xeac15f832902ce) (w 0x522068c8291026 0x5261a68351170a 0xeac06886c31092 0x21143ca883f1052)) (q (w 0x155c50140d19026 0x34607f80d08503 0x20a41cac3ab0291 0x21143ca883f01fe) (w 0xfdc36184b59092 0xafc194881301a2 0x19443248a8481a3 0x5a44548157057f)))) (q (q (q (w 0x1e5c423891100fe 0x59e068831f02ce 0x3ac1c789cf0f3d 0xe6a339c0f301fa) (w 0x3ac0b1879f053e 0x30bc1a386730102 0x34418f816707da 0x58415f82ce81a3)) (q (w 0x59e14e839b02ae 0x302a15fc3ab0d65 0x120c33d46738c36 0x12d440944838d02) (w 0x6a44b88b9102ce 0x3440dd88470f2e 0x211c06881b71222 0x2cc09b40d18f2e))) (q (q (w 0x1ab4520894682cf 0x1ae427344b582ae 0x23142f185e50d0a 0x181412284270a0e) (w 0x212602e89be908b 0x22a620a855309b9 0x7a4a3c16509b9 0x19443f449f78ca6)) (q (w 0x61405447e9859e 0x7c2d9886905de 0x8344e78a610106 0x6400984b50686) (w 0xb2431a4a61853e 0x257c1e782ef05e2 0x16cc43486ab030a 0x20c03f801f1222))))) (q (q (q (q (w 0x6400984b50686 0x43c60a42c9853e 0xf6c1d387c485df 0xcb44d942f1833a) (w 0x2a161d383da8b67 0x7a4fbc64b13ed 0x12d40b488690aa6 0x2c4614f80190026)) (q (w 0x1d7a178c2f107bd 0x1fa23afc2150ca6 0x12d41878a6194c2 0x61416480190026) (w 0xd0c14f839d0746 0x1fec4c2883a985f 0x30c654288391052 0x30ce10a89f705a1))) (q (q (w 0xb2407f80cb14c1 0x6400984b5053e 0x2c441cc8c2e94c3 0xe6607f82c914c2) (w 0xb2c31b81e70b85 0xc644a04a61859e 0x1fa24a0c019139e 0xe6c0a8894101fe)) (q (w 0xe644f08083053e 0x1fa600c8013096a 0xe641cd8151061e 0x27321ccc29f0032) (w 0xb244f0425584aa 0x6400984b50106 0x2736512839a8593 0x1afa4f0c5b103c9)))) (q (q (q (w 0x122c0b449d393a6 0x2d5409e8370944b 0x20ea09ec6a504ba 0x7a588c89903fa) (w 0x6400984b50c92 0x2d5418782ce96ab 0xb2400f886902a2 0x6400984b5053e)) (q (w 0x2d561348c3090d3 0x217442f89851079 0x30cc0f3821316aa 0x4c25a829f0592) (w 0x12d600c82f5075e 0xb2425a865105a1 0x1fa44e68869053e 0x28b225ac29f0032))) (q (q (w 0xe6c0a887e9861e 0x21a400c829f0592 0x273614f8a2c930b 0xb441098a850ff5) (w 0xbd41d787ff0ca2 0xa7c43484b5139a 0x289225ac9850592 0x8344a082d102a2)) (q (w 0x26144e680cb096a 0x21a400c829f0592 0x12d443c8a2c896b 0x21a400c829f0592) (w 0x12d449087e8896b 0x6414f82c910d2 0x6245f780a88593 0x21a61da85b2896b)))))) (q (q (q (q (q (w 0x188433580c51629 0x3165cb838711fa 0x119c22e81b50fdd 0x5a43f7487988ca) (w 0x119c22e83f3072e 0x26ea1cbc54108ca 0x43c44288fd8d46 0x17c2898135020a)) (q (w 0xe5c0c888790fa6 0x248624f84a10946 0x20cc4a0c0ff0fdd 0x215c4ddc3a7130b) (w 0x117435986b11242 0x185443d846508ce 0x21c4335888f10e2 0x18dc053826904c2))) (q (q (w 0xb0c14f8847111e 0x11742da8655058e 0x11744dd492188ce 0x1acc4ddc46508ce) (w 0x281407f8832939b 0x1194233845d0fde 0x28b607d8756944b 0x554542c0fd0ead)) (q (w 0x1a8c4614b5582d2 0x4d4082810f110a 0xa543e98a57009e 0x2d540c883eb10f2) (w 0xed442b86c30fde 0x11743588541144a 0x127c23284670942 0x127434088710472)))) (q (q (q (w 0x248440386170946 0xa7c16282c3058e 0x119c22e85b50caa 0x230e423888f0c6e) (w 0x193c3078b3110e1 0x28b43f7492188ce 0xd541b3839f01b6 0x18242e181fd1066)) (q (w 0x96c2cd8695100e 0x119c22e88710bda 0x1a9419e849f08ca 0x18dc4e643678946) (w 0x4144e28272944b 0x17c09a883303fa 0xfbc3e9837b0a26 0xe5c1e0819110f2))) (q (q (w 0x201c3588a2510ae 0x1854335861710f6 0xcf435283670bf2 0xa7c44586371186) (w 0x195416382c3058a 0x119c22e888f1242 0x20cc545880686cf 0x215c5e4837b0702)) (q (w 0xd8a461c88b139a 0x2724490c335020e 0x11e41cb88790fa6 0x7fc12287a90d62) (w 0x10dc4b785c11572 0x222c2ce85d50c46 0x2e9a4e2c8070bf2 0x4c4083810f0da2))))) (q (q (q (q (w 0x21e40dd87d314aa 0xe5c29687ef0322 0x25bc20786b103e6 0x21ec419832d0d16) (w 0x11744e28621018a 0x21943d4846508ce 0x17e4445859d058e 0x175446188470f46)) (q (w 0xb14161864f0cd6 0x4043ab40c58c6e 0x215a4e2c0ed072f 0x18dc0628a25939a) (w 0xb403a40c586ce 0x2cc61d386b2945b 0x201a512c6371449 0x295c5458137179e))) (q (q (w 0x6441f588790fa6 0x1ac42a087ef16aa 0x289436189c51066 0x193c44580c513ae) (w 0xa7c16282c3058e 0x18dc232846708ba 0xeac4c240c586ce 0x1194233845d0d66)) (q (w 0x1652162c6370587 0x1ac42a087ef0376 0x119c24e84a108ba 0xea4475436788ca) (w 0x314162881e96ab 0xb1630b8870818b 0x22ba5cbc96f111d 0x9f44eb4bc98752)))) (q (q (q (w 0x2f2440f49d78506 0x2f3e31b82be9793 0x884617c38711ad 0x19545e788331863) (w 0x30ce40f846708ba 0x215a61ac30111dd 0x2f264038c331792 0x41c619ca5d0fa5)) (q (w 0x81c16586d702c2 0x21943d481e703e6 0x124c3a6834f186f 0x215c403831b10ca) (w 0x1ac42a28543074e 0x1fbc062839b065a 0x193c44586370d66 0x117423284671792))) (q (q (w 0x112c03687569873 0x181c205825510f6 0x25bc2e185c7111e 0x30ca036c49f093a) (w 0xb2c3768161021e 0x35c03681e7186e 0x55461c859f0d16 0x28141b183af0736)) (q (w 0x201c18d80c5065a 0x117423387ef0cd6 0x215c36188890a86 0x222c35886b3074e) (w 0x18dc2328bc90c9e 0x17ec0b08a6080db 0x223c1f6839b0b3a 0x298612d83810782))))))))) (q (q (q (q (q (q (q (q (w 0x1fbc530806d108d 0x117435983a710ae 0xc6c062863708ce 0x193c4458465100e) (w 0x2cb2036c2391792 0xe6c1e78a6186fa 0x58c1e7c0a7014a 0xf3a617c219185e)) (q (w 0x44015815d123e 0x2741658c2f1226 0xc6c10c8465014a 0x31403688330cd6) (w 0x2362015c8071792 0xf3e442806d8d4e 0x29c541890104cd 0x1a0430b827b13ae))) (q (q (w 0x247e18d84a3093a 0xebc4e683ef10ad 0x275c11c8847140a 0x247c41988c30636) (w 0xac3408617111e 0xc6c31b849d0946 0xae5e4864f100e 0xd0c0f286950745)) (q (w 0x20407581630eae 0x25bc0f382cb0fde 0xc6c31b846708ba 0x193c44582c5111e) (w 0x201c5e484650056 0x271c1ce402b818a 0xb160fe827282c7 0xb0e32782c3103d)))) (q (q (q (w 0x267443842cb8c6e 0x119c22e89409187 0x222c30488c2923f 0xc7c40f81f9172e) (w 0x222a461c68105ea 0x128c461494192de 0x230e4458637093a 0x11744a081fd1309)) (q (w 0x2506445846508ce 0x98400980ff1225 0x79c0fe8833156e 0x244e13480a7013a) (w 0x1a8c1ce88411109 0x7840ef85ed0d1a 0x127c05384a304c2 0x170a053c87104d2))) (q (q (w 0x29c35285ed0b36 0x250444788711226 0x19c436188890caa 0x222c3048a251186) (w 0x119c22e84a30596 0xac0628637093e 0x1fbc0698a84814f 0x1ac42cf854317c6)) (q (w 0x244c55c85c30b92 0x1194233845d1112 0xd9c43d87a90926 0x2adc41941e184ba) (w 0x170c0f381fd0597 0x1a940f085f70b36 0x17e424f84a30c2a 0x20cc0f38ab683c3))))) (q (q (q (q (w 0x7844478a8b12de 0x19c6232891e83c3 0x222c4478a8b1066 0x271448989e090e3) (w 0x7f4419833903ce 0x221417787d29187 0x145429084ff0322 0x1274250858f0b2a)) (q (w 0x1c9448a83ac85df 0x17242cf840d0e9a 0x219424988c30b86 0x78442382ad07a2) (w 0x17e4062866d0cd6 0x185443d86370056 0xbbc4448543014e 0x211c35986b10a82))) (q (q (w 0xac336866b03c2 0x185443d8637018a 0x117432a8871014e 0x18dc015888b08ce) (w 0x29e02f8a628057 0x2892062c2ad0ca9 0xae31b82c30056 0x11743f781b513e5)) (q (w 0x24ea0f0c46508ce 0xb0e1c186a7023e 0x250c1d7887907d9 0x19d4161888505df) (w 0xfc232ac8890706 0xe0c4a183af10f2 0xb0c442466d9112 0x78232ac6550cda)))) (q (q (q (w 0x7861c186550d86 0x9dc0f381f50595 0x222c30d887b00be 0x207c17a83670c82) (w 0x1f4c2fc86c3063e 0x128c361867f03c2 0xf3a165c49d0056 0x127c25084ff0a16)) (q (w 0x4144c5887a879f 0x132446c84fd0a2e 0x1f4c353849f0942 0xd4232ac85703c2) (w 0x21c60fa866d8756 0x124c53b8ab50dd5 0x15744a18c290f52 0xb2c4448655110a))) (q (q (w 0xd5c0f087d3079e 0x41447e41e190ae 0xd7c1b0888f0472 0x127c25084a3118a) (w 0x21ec02f87d28597 0x222c419861b12fa 0x9d40f381f903ea 0x207c17a85f904e2)) (q (w 0x3c43f74655863e 0x17c41987d310f3 0x222c43d8bab14c6 0x914447860f0c2a) (w 0xbd418f881f0caa 0x17e4232846708ba 0x1a540da8a109187 0x1a8c1d785f707da)))))) (q (q (q (q (q (w 0xbbc06988850596 0x2f1c1c48b1d0d96 0x15c02f805d0fa6 0x124c23280a50946) (w 0xce443287a9093e 0x1d5c112881e91fb 0x16c445a88d701ca 0x221435185f70b36)) (q (w 0x127c251838905de 0x17dc2d889c49227 0x108a48fc49f0946 0x251c36a84c3143a) (w 0xe7c61384e90fde 0x149c2ae8841021e 0x1a4434686a3110a 0x244c3e98ae1123e))) (q (q (w 0x119c22e833911fa 0x21943d4849308ca 0x295443d888b108e 0x26d441948418aee) (w 0x183c30a888b1082 0x8f41228241111e 0x211c2fc88c30472 0xbba420c85703c2)) (q (w 0x26d444542ef8712 0x138c2f148fd8c1e 0x222c2ce89138d16 0x223c422887b0c36) (w 0x20cc196836311fa 0x215c46185f905de 0x41428c84f485df 0x127c250832d06c6)))) (q (q (q (w 0x119c22e88789187 0x2214461883308ca 0xbbe0f0884705de 0xeec1de8b7b0265) (w 0x2194249836306ca 0x7dc53b8ae890f3 0x230e3d48493155a 0x222c02f861b10f5)) (q (w 0x26dc0f481ed1596 0x17e443287a90926 0x230c53b81070216 0x21e41dd810b1187) (w 0x19044b748fd8bf2 0x223c4458307123f 0x1b9430a861b0e26 0x9c402f805910f6))) (q (q (w 0x124c1dd88fd04e6 0x295c43c810b0f52 0x78442385f90aee 0x9ca47ec2ef0fa6) (w 0x21942498b7b1186 0x21ea461c10b0bf2 0x223c13a861500be 0xb2c461865d05b2)) (q (w 0x21e444288fd0d7a 0xbbc3e9857714ae 0x43c2fc81e1108e 0xbbc3e98a5710f2) (w 0x15dc0f088471082 0x223c12286548597 0xd9a177c8470c1e 0x1b0c177888b0c82))))) (q (q (q (q (w 0x1b0c33f831f103e 0x128c0f082cb1112 0x78642b802b093a 0xe1c0768901072d) (w 0x20bc10682cc8597 0x1eb4052809d0eae 0x86c01982d285df 0xe5e07587ee86cf)) (q (w 0x119c22e836705de 0x2d9c5f342ef88ca 0x195643287a90926 0x207a3abc21b1855) (w 0xb2c4198bab05de 0xc94445880710ae 0x215c0f088070c3a 0xd920f0c5f90056))) (q (q (w 0x67c36c42cb848a 0xf840c8859485df 0x127425082f50cea 0x21ec5a1888e8ceb) (w 0x18e4445861b0c1e 0x21062fc86270c4a 0x14ac54d80b711dd 0xf7431282d908fa)) (q (w 0x1afc35e86b30d6a 0x1ea424983b511d6 0x28f41a5487990ca 0x7f445e840f1187) (w 0x1854445887b17ce 0x21943d484930c1e 0x27a247ec5f91112 0x1f4c1c9819d00be)))) (q (q (q (w 0x9144238ba50d4e 0x21042f088850472 0x16d43a186270c4a 0x124c43d8a550c46) (w 0xf442fc8865093e 0x9a44198889074e 0x7f41a84941911e 0x250430d888b133b)) (q (w 0x1acc2a2854311fa 0x20cc1d388891802 0x195247ec1e10ce2 0x223c43d859d081e) (w 0x187430b86211116 0x22241d388fd100e 0x7842fc86711066 0xee42b34655855a))) (q (q (w 0x189442086bd0d76 0x1d9443284930e8e 0x20bc5f488848acf 0x178c040887b084e) (w 0x92c16682d30c42 0x1aec0fe865f100e 0x14ac32287ef1852 0x1dcc386856708b2)) (q (w 0x28f40f3800d0ede 0xd44343832f0662 0x119c250845d069a 0x127c23280a5013a) (w 0xac43287ad0f52 0x19d42bb82ad0bf2 0x11f443c88470a82 0x1b2052c3a71662))))))) (q (q (q (q (q (q (w 0x159e24f84a10a2a 0x81c0fd8a0d1115 0x300432a80a506a2 0x7843388833074e) (w 0x9dc1dc86ce814b 0xbf4197833116ae 0x21ec57a81f5119a 0x222c30e861b100e)) (q (w 0x21943d48493124a 0x29440f83a70bf2 0x2960f086711066 0x1fba0f0c1f506a1) (w 0x1194233845d01e6 0x19c608c83748cab 0xf842a081910b21 0x128624e84a10d6a))) (q (q (w 0x19e436189bb10ad 0xac24e84a3014a 0x139c213865e8ceb 0x14ac442887b0d76) (w 0x159c28f84590a5a 0x1d843bc85770a8e 0x2a6c42385678db2 0x2bd43598ae308fa)) (q (w 0x128435a83e111d6 0xbd43d484930cea 0x1b0c42b86550fa6 0x19f418d88070cf2) (w 0xac24e84a3014a 0x112401880748ceb 0x13fc289887b120a 0x127c04e831b0cea)))) (q (q (q (w 0x127425180a50cfa 0xc632a87d30056 0x1d61e78b55108d 0xedc42386430acd) (w 0x64c5ab88eb0d66 0x128435a83e10332 0xc440f83a900ea 0x1ea424986c310ae)) (q (w 0x29433c867d05ea 0x1f4c251849d0056 0xea41f040318caa 0x1d640f82f5033a) (w 0xc9440388711309 0x117440f807510ae 0x22243e9846508ce 0x1d418f86c480eb))) (q (q (w 0x29433c867d0062 0x1954251849d0056 0xc608284ec8057 0x74a03ac1dd04c1) (w 0x6d41f6409d8b42 0x2fdc1b740a58706 0x2ffc1cf426186e2 0x343828208879f)) (q (w 0x117639f8428801b 0x1196353833d1331 0x161a233c33d06e9 0x226a249c58508ea) (w 0x1aac607449d8a2e 0x14dc350449f8b5e 0x3741a1879e8943 0x32406782928947))))) (q (q (q (q (w 0xe601c84dc8acf 0x195610d802d051d 0x205233ac3a70fc9 0x217a367c3a70756) (w 0x193c4ac4705874e 0xac05447618b52 0x1d9601589108153 0x25c23d4c02b12bd)) (q (w 0xac48547ad8056 0xc3e015830e8fa7 0x32a403c02b1271 0xac4f340cb8056) (w 0x20be0158a58903f 0x21b200fc02b003d 0xac4d748338056 0x211e0158a149083))) (q (q (w 0x2a4a00ac02b0029 0xac18948578056 0x21960158b908627 0x28820a3c02b028d) (w 0xac090486d8056 0x21e601589bc8243 0x2f321bbc02b06ed 0xac1cc487b8056)) (q (w 0x221601589f68733 0x1fa2444c02b1205 0xac16447e98056 0xae01584b48593) (w 0x13ca24ec4c90939 0x10843bd44b596fa 0x203450587f89117 0x233620184dc911f)))) (q (q (q (w 0xdba47ecbbb073d 0x2da2481c239075e 0x5cc09a490585ae 0x244600f87589217) (w 0x23b249cc1050269 0x194c2e948ed84ba 0x16b43504941883e 0x7c00a877c92bf)) (q (w 0x231c4134971872e 0xe5c00f8402930b 0x107c4d7c46f1333 0x12b42c149bb8842) (w 0x271600a822c937b 0x1dfa4e3c1e704e5 0x273600a8397003e 0x26ea4ebc3411765))) (q (q (w 0x145c45449e18d5a 0x26ec2e748a98992 0x27a612b80a893cf 0x27ce12d89d71679) (w 0x1a824fbc4790881 0x184c2d4897713e6 0x17cc5ed89d693e7 0x1f8a505c69d04b6)) (q (w 0x12c5fc40d181a2 0x1b5a43cc38110f2 0x20642f74a0d83e6 0x38c3c748198bee) (w 0x28563128b029423 0x2ed406580370515 0x96c5ad40cb80d2 0x290c4dd4a1d870a)))))) (q (q (q (q (q (w 0x24c612989309443 0x19ea512c25d0be5 0xc4c45340cf819e 0x295e0d980a894ab) (w 0x2e1a52cc3970f99 0x6b40544a638c2e 0x8a42e84a83837a 0x96c1bb4a858842)) (q (w 0x2ad64eb83749527 0x2ad459e4acb828e 0x2ad61c2825b143a 0x287630b8a1d1595) (w 0x19d2565c0f30fc5 0x3cc3f24ae981e6 0x5400f8a58967b 0x2d5607b840494b3))) (q (q (w 0x25840304b5b974a 0x3cc3fb40618886 0x1b2a5bec7db16d3 0x6c4764b8783e6) (w 0x28962d88a2491db 0x1dfa5c8c4cb1819 0x1aea5cbc0e301de 0x29525d5cc290e8a)) (q (w 0x20420a2c189028a 0x2eda5d9c3a70752 0xe940f04bb78d4a 0x151431287449793) (w 0x2cc43f88b170a86 0x2bd43f385190d6a 0x1f8433a87dd0baa 0x125c53f4bcd81e6)))) (q (q (q (w 0x44c06a834c892f 0x2ce61dc8b3894ff 0x2f345edc0f30fe5 0x1a241a64bcd967a) (w 0x119c5ee814497ef 0xe1412d86a5067a 0x1a7440c4145979a 0x1aec1d7865706e2)) (q (w 0x157412d86a51286 0x2066077878688cf 0x5125e6c46710b1 0x3d43bd4bff81e2) (w 0xdfc5db80e581ca 0x3d609f8bff028a 0xde41ce82e904c5 0xe9417e83da827f))) (q (q (w 0xde40ee839c828b 0x303e5e487de97ff 0x30ae020804509d9 0x1faa607cc0f0fc1) (w 0x30ce3fb8c2f884e 0x2e0a09fcbff027d 0x2c40d14bff82e6 0x2bd41dc8277186f)) (q (w 0xbf40a281f51356 0x15742734c39874a 0x30ee1fe83ff10d6 0xc0c61ec0b504ed) (w 0x19643a188ef03fa 0x15142a187f70d76 0x2bd459c86b50d66 0x2c5a61fc55d1856))))) (q (q (q (q (w 0x303c1568c3f0936 0x235428c8c3b0fe2 0x19d43ee84ff0a46 0x2f6c07a80f30fc2) (w 0x2a6c05c81a0981f 0x30fe61485850b06 0x148c1df8bff10a5 0x15142a1874b0e52)) (q (w 0x2c5c6148c3f0cb2 0x146442c855d1286 0x215427f83570256 0x216c42f8799109e) (w 0x301a394c0f5181e 0xe741b8885585d2 0x15f41ee4bff867a 0x1ca607c8728980f))) (q (q (w 0x1f92607c0f10fe5 0x27a41b74c3f81e2 0x69c52b49e99432 0x157428c87f094af) (w 0x1fc461984ec9883 0x2a5c32c8b709867 0x1fc453f86f3162e 0x1f8433a8c3b1672)) (q (w 0x30cc3fb83570256 0x3cc62046f381e6 0x3d427f85190de6 0x3bc5084a7f8a46) (w 0x1afc1d7890d1423 0x310653f8729070a 0x1a1435f89030bc5 0x31043f2490389ce)))) (q (q (q (w 0x2e0c4294c4194fe 0x41408f88590a46 0x3d442f84ff1882 0x3bc3f24b8394fe) (w 0x10cc27e8be9080e 0x1a9c08f851d1236 0x2e0c2ab855d10b2 0xe1407a8a7f0f36)) (q (w 0x240407240f58e52 0x3d439480f1070a 0x83c10f877e81cb 0x3bc071802081eb) (w 0x1b2c384824a8e53 0x3960728bda94ff 0xa2c18583190151 0x275c4d04b83841a))) (q (q (w 0xcf409f49a18d3e 0x275e3678350827f 0xb24620c81503ea 0x175407780e30f1e) (w 0x140c3f84c438fca 0x1b2c5b586e6988b 0x1fb4197833103f6 0xd341a887e70f0a)) (q (w 0x3cc33a8af51672 0x312605d8586988f 0x1964477819f07c2 0x150c5eb86bb1672) (w 0x157428186b50a8a 0x313607987dc9897 0x3cc3f04c47988e 0x311e1bf8c47189f)))))))) (q (q (q (q (q (q (q (w 0x2cf2628c47b1391 0x1fb46254c47988e 0x157461587e10cea 0x1fb66228c3b0fe2) (w 0x312e20c861b0891 0x27aa60dc59d1835 0xa0427b49eb97ee 0x1a9c08f84c906e6)) (q (w 0x311c07287ed067a 0x20aa140c0f301f2 0xa043ff8c3f1886 0x1ca416488228503) (w 0x175409587f31872 0xb2630187b3110e 0x202c1648c0f106d 0x1712140c28110b6))) (q (q (w 0x301c35f42c9917a 0xe9c35a813d075e 0x39c3fb87e10ef6 0xa0419e80f301ee) (w 0x2d413a413d81f2 0x4f609e8b3c8503 0x78441183990e51 0x202c41b83a70fe6)) (q (w 0x4f4607813d10b6 0x51e08f8146827b 0x180421380311205 0x246c07784048063) (w 0x3be1c2811f028e 0x1132394c93d122d 0x1fb603984190c3e 0x1884189806b0e51)))) (q (q (q (w 0x38c077472980e6 0xe1408f8a1c81df 0x119c42dc25b0d4a 0x1fc4072813d070a) (w 0x184c487892888cf 0x27a245ec25b0d4a 0x5340d981a71406 0x140c018885300e6)) (q (w 0x2f320d3c3850aba 0x39c5aa41b390b6 0x47c0a389039236 0x4f41c280e50d4e) (w 0x150434888cc828f 0x161450c8373121a 0xd3435f832b075e 0x3dc07381910cea))) (q (q (w 0x19d44f58385029a 0x23363f8855d0fc2 0x157446680730de5 0x51c0798c450fe2) (w 0x119a0a3c13d01ca 0x3940a3885b01e6 0x1a9c0774147827a 0x474394885281df)) (q (w 0x140c0d380310232 0x3bc21a88590aba 0x1e6c09e838501ca 0x51c0d987e510be) (w 0x2f6c09e838501ca 0x177436040e581f2 0x4f624d8a6e81df 0x51e32b82390be1))))) (q (q (q (q (w 0x68a0d3c0b71891 0x11f42e441b38172 0x1b0617e8b5688cf 0x1bce36783991421) (w 0xbba01ac0350845 0xb841af4197832e 0x108e109893685df 0x28ea394c2d90d79)) (q (w 0x10945a5485b848a 0x91430185e511a6 0x5546028396919b 0xd14269491b868a) (w 0x24a60c2815c89a7 0x20a220ec41d0ba5 0x3e43fd493781f2 0x1574281858493d3))) (q (q (w 0x1de425486d893d7 0xe8a254c65f0e8a 0x101a494c39d1252 0x28461cc84cd01fa) (w 0x2e2a4e9c9d310c5 0x28762808605084e 0x2ff2537c30b1841 0x86c1474b3d843a)) (q (w 0xf7c05d85889697 0x724126419f833e 0x26b62fd89ac87bf 0x22ca592cb251699) (w 0x3945658ae995d2 0x1bb2072c0f9189e 0x181c4b24acb8dae 0x2dd42ed86bc92cb)))) (q (q (q (w 0x2d5619683b50d16 0x2d5443184e10d7d 0x1745c04b55876a 0x23de07b88f696eb) (w 0x119a5c5c6091575 0x156c35f446788f2 0x8e4027828e979b 0x1ea419088b897b7)) (q (w 0x28f4263868a8643 0x22e605a81348f53 0x19f25fbcb851869 0xb7c2f04c058cae) (w 0x29e43a989bc980f 0x3ec3b547538db2 0x1f743fc839901d2 0x1f0c1cc8aaa937b))) (q (q (w 0x1ac2555c7bf0752 0x183413b4c0f8c72 0x195c4954c2180be 0x134409184f69257) (w 0x30d6327868289a3 0x1daa4a8c21712a1 0x8963fc82250426 0x864107821f0ed1)) (q (w 0x1a944d44225844a 0x1f7410f877a9353 0xff420085de843f 0x23e631088f89873) (w 0x2a240cc0e31031 0x2efe3108313177e 0xc4c5df82570519 0x1aac1cb4c438c42)))))) (q (q (q (q (q (w 0x17c13a491b9236 0xfec20085c0988b 0x2b460c98ad0988f 0x1b320d1c16f0345) (w 0x2442624c1f703d2 0x2622488c397002a 0xfc61b49898d4e 0x314e3528370986f)) (q (w 0x2a262acb1d06c1 0xd3262bc049024a 0xba403a4c598662 0xd6244803480eb) (w 0x2892174c33d0945 0x1a9c26844a38d4a 0x3c6078881889a3 0x1d7a40cc04917d9))) (q (q (w 0x183c3b0475f8b5a 0x289628b8b208ec3 0x125a4aec33d12b9 0x1a4c5054497808a) (w 0x23b619f88ec9417 0x2e0a549c6a51525 0x17fc42d4b218032 0xae5ee802a8bff)) (q (w 0x27ca42dc6131569 0x3c06549f38d4a 0x2ad62008afa8197 0x12a20d9c4950365) (w 0x182c4c044958936 0x12a61d48bf68937 0x89a3a9cad90ea5 0x1a9447642278672)))) (q (q (q (w 0xae19e802a91db 0x12a242dc6a510b5 0x2dc0d144a985f2 0x87a0d1c3dd07b6) (w 0x5c435f421f9202 0x5400f8aa282e3 0x1a9412d83789203 0x2a8e31f85c09303)) (q (w 0x2b6602280430bc5 0x2bee08080ed0f99 0x2e0e07580fd0f99 0x13725bac05716e9) (w 0x2f7635586ad1376 0xec2014bed8d2e 0x268c2e584a317ef 0x247262dc5a90c1e))) (q (q (w 0xd9247bc61f11ee 0x51e08786bd028e 0x110a564c6511591 0x13042734c5d8b7e) (w 0x13a2630c52b18bf 0x3ac2014c638982 0x1544632c4dd0072 0x31a6080877a98cf)) (q (w 0x319a5e5c0391795 0x2de44d94c678732 0x319e5088c6696f3 0x31ae022803f0889) (w 0x177a5bcc10f16f1 0x28da636c6250b46 0x1ab43504c6f874e 0x31ce32685ca98e3))))) (q (q (q (q (w 0x12ba63ac23906c9 0x290a63bc6e50e9e 0x18f43a64a438d56 0x11f43a44c798c86) (w 0x1acc35a8b8518f7 0x31fe2a18c7898fb 0x174c640c5291375 0x11f42958a149907)) (q (w 0x2b2250ac6b30d6a 0x28b2258c4150962 0x106422684490192 0x11440168102945b) (w 0x137420a89ae805b 0x15745a344518072 0x141628288e2935f 0xd841248247136d))) (q (q (w 0x7f416448e386be 0x1d2c3b18baa8593 0x2aac5f04763952e 0x5c00787cc9557) (w 0x28f40f7897e9593 0x301435d41ef8d9a 0x30161008350968f 0xe72555c3d11555)) (q (w 0xdc1194c858552 0x94612881e4990f 0xf82644cab50b89 0xa6c04e4c8b82ce) (w 0x21ac3d788ee8537 0x23c629c88f08f5f 0x2aca3d7c8830f5d 0xe5c480488382da)))) (q (q (q (w 0x43c098490188de 0xdce1c983729567 0x22b2144c2890721 0x112a646c6d518de) (w 0x12e44c8407180e2 0x323e16a83da8897 0x32648c5370ae9 0x269400f400d866a)) (q (w 0x32565c9846e9927 0x174264bc1fb1229 0x10b462e4c99910a 0x326e1d287e098bb) (w 0x81c5cd4c9d8fbe 0x327e2a68a6a9737 0x31ca650c2110519 0x18844ab4c739376))) (q (q (w 0x276e32589da92af 0x89205ec05b0179 0xecc45d422581da 0xea40ce83e10602) (w 0xec417c8b568767 0x2d5e07f87de8763 0x328e5b382011825 0x218a652c0ff0fe5)) (q (w 0x2402097c3dd025e 0x1324521849d0a9a 0x11e42e04ca79152 0x242e0b6890a9953) (w 0x32ae21386010bc5 0x32b60df8a8301c9 0xdc20bac17510c5 0x4a20ecc1d503b2))))))) (q (q (q (q (q (q (w 0x8ac2024caf82fa 0x1dd2658c979042e 0x101a659c77d0bf6 0x19342e84cb5842e) (w 0x32d61158cb4996f 0x30d2112c225156d 0x94c5904c358c3a 0x182e30588b49643)) (q (w 0x32e607e80eb0f1d 0x24a265dc5151699 0x3fc3f24cbd8d56 0x3ac10a878e997f) (w 0x20ac01b86750d9e 0x3ac33a4cc1997e 0x20ac01b820d0f1e 0x33041a84cc3997e))) (q (q (w 0x330665f882b03ce 0x32fc41581e713ad 0x275c661835093af 0x275e65f882b03ce) (w 0x8bc11983990fc9 0x32fc660803713ae 0x275e1cc8cb8845f 0x109c27389610e59)) (q (w 0x33060fa89b89973 0x1ad423e8c6d0e85 0x5b461b4c6d8d66 0x2a6c5ef83dc9987) (w 0xb84127870d012a 0xcbc3e880430d7a 0x230c36a424f8f92 0x10c1ed8b3904d6)))) (q (q (q (w 0x1f340118bdf0486 0x1f0c05580eb0732 0xf341e581450152 0x1f1c1e88783075e) (w 0x1f2c3e887bf048a 0x230e1308874828b 0xcf40a2837186e2 0x1f0411c82450f8e)) (q (w 0x5161a383d10726 0x22cc3e3833d18a5 0xd1c1e883930472 0x2f7e1e88bde98a7) (w 0xf6c135824f0695 0x314c5b588b3075e 0xf443e085d517be 0x93c0a287da849f))) (q (q (w 0x10c0d186be828b 0xcf41d78370849f 0x2bd4459824f0f8e 0xf441c987d10472) (w 0x1f040a28bdf068e 0x2eac2be83e0828b 0x151459c8b850952 0xe645c1424f8a86)) (q (w 0x1ad4127826b8f86 0x1e043e887bf17be 0x1f12127c7d70f96 0x1754127837192a6) (w 0x1f462ae84ec849f 0x1efa3ebc21715f5 0x9545c14bdf8aa2 0xe940a287c30f7e))))) (q (q (q (q (w 0x254c3e288b3140a 0xf6a629c7c7076a 0x285635f86bd142a 0x2d8c35084c911b5) (w 0x30b43ec85a917da 0x13fc3c18c670f86 0x2f8419e87c50d4a 0x314c12783d112a6)) (q (w 0x93e1278bdf0f7e 0x1a825b1cb830f7d 0x1aac4f04bdf8d56 0x2f8606d839e93c3) (w 0x2d72622c6051889 0x66c09a4b5d8c36 0x9b41ef4c5380b6 0x100c20384dc87bf))) (q (q (w 0x11bc00f8015072e 0x33161d2892498cf 0x2d8620c8b610ba1 0x331e3cd83a70f25) (w 0x2662664c15d0735 0x2ca220dc41b082a 0x1f6a09cc13901b2 0x2f8c551424f849e)) (q (w 0x266626184c11646 0x1d92551c68b081e 0x6f61fb83ef037a 0x129c36580570889) (w 0x2ca642488ef0dce 0x332e30b8a0b1351 0x2e9220ec61f0839 0xe14353811f1206)))) (q (q (q (w 0x26562d489949207 0xa42666c52d0d15 0x29c2667c0730c32 0x275c6204cd18d5a) (w 0x275c07f882a93af 0xb8c0888b2893af 0x16942d188a106c6 0x15642f2855f0d0e)) (q (w 0x9142138a1d1956 0x186c4ac455f8c1a 0x162405d82769143 0x308250ec19b00b2) (w 0x238a594c2b70576 0x25bc2e08029001a 0x304a006c5fb0b3a 0x334e5f38c419736))) (q (q (w 0x18744aa89e10641 0x31bc651880f104e 0x335643b87bd0f76 0xf8422c82b30c89) (w 0x1d743b78ad10a8e 0x22343dd81e719aa 0xd4423e86370b6a 0xedc2bb86b51662)) (q (w 0x21dc50a83b5109a 0xb7c61b4cd58fee 0xf6c138827702da 0x1ad463f86b282db) (w 0x133464c8406986f 0x22145674c7f8d36 0x14042558582910b 0xd1c58883508a03)))))) (q (q (q (q (q (w 0x25c4643898e9933 0xc7c1cc86ad0d56 0x209c3fb8c990e0a 0x22641a386370c82) (w 0x18245144c87901e 0xd1c44c8b11190e 0x27842e84b1184d2 0x1acc31b869503ce)) (q (w 0x1df2643c3511622 0x335e1148c9981d6 0xe6434a89e10ba2 0xeac41387f70c9e) (w 0x25c2588cb11190e 0x31ca4b8c6ad0d56 0x1aac4b8861d0d2a 0x203e588880f0d5a))) (q (q (w 0x3262588c5510fed 0x1fdc643c39901fa 0x33661d58c99904e 0x31fa66dc0ff0fed) (w 0x13f263fc4cb09aa 0x4144c54cdd8ee2 0xfc41e4888899bf 0xc541f74ce187ee)) (q (w 0x33960dd87f699c7 0x4c4441816f113d 0x18dc3584ce78216 0x147c6254ce98a82) (w 0x150c3584ceb896e 0x144407987da99db 0x944824cef8fee 0xf741f081730166)))) (q (q (q (w 0xd440ce8131026e 0x21dc3dd8b7d120b 0x33bc66d883b111a 0x336c382883a96fb) (w 0x2d9a382cb7d07a2 0x12743a388811772 0x1af4449857d0c4a 0x21dc3dd89430d7e)) (q (w 0x226466d883b111a 0x22062a185450a82 0x1df25b3cc0516cd 0xebc1cc8b3301fa) (w 0x1acc0a48881104e 0x203c44688770f76 0x336c41d85110d6a 0x3cc3fb88990fb6))) (q (q (w 0x335c16941498fee 0x217c327831f0732 0x1df44b88b32901f 0x1fc04080830eca) (w 0x1fdc4138399101e 0x336c41d87bd0756 0x3282382c70510be 0x1a45e9477d84a6)) (q (w 0x22643828148901f 0x1a04317844a8293 0x112e25c809b0c42 0x31645f38b9b06a1) (w 0x1c1664388268c5f 0xfc41fb83290ec9 0x21943b28ce2904f 0x3262432c827036e))))) (q (q (q (q (w 0x336c41d8149185a 0x1a9c1c0893a8293 0x25c65cd87469103 0x2df648a8b871579) (w 0x1fb25c3c02906a1 0x50c26747ed8a46 0xcf41ce41439506 0x335444c4bd38782)) (q (w 0x16cc1e0884c9133 0xebc3ed8cdb1076 0x12ec3b2484d9126 0x1ef442685150b32) (w 0x21360a488970d86 0x164c2b687ad07e5 0x225c36187bd0a2a 0x2612643c84d0292))) (q (q (w 0x189432f877316ce 0x21dc3dd8c290d76 0x225c3618cdb1076 0x31f44c247bb8292) (w 0x336435987bb0ac6 0x336c41d888d10ee 0x21340a488970d86 0xfca3ddcc871126)) (q (w 0x2c4444b484d864a 0x33943dd48778292 0x1eee0a4889710ee 0x1c143dd8bd110bd) (w 0x1f6c0a488971132 0x20ec3dd885f074e 0xe7a0a4c7f719b6 0x2da40a4470591e2)))) (q (q (q (w 0x19e0338b4a8293 0x1ec428a877109e9 0x1eee02680491366 0x154c4ea89450ed1) (w 0x6400780170a82 0x1da425889448fb7 0x1dec11b87db072a 0x3c00b837b0f26)) (q (w 0x1e843d5803d0032 0x4da258c7970d1a 0x150c54487db816a 0x14142c384930cb2) (w 0x140c3d087ab0d76 0x3c3c7819d0aba 0x10dc2588019002e 0x286435281490a4e))) (q (q (w 0x6400780170042 0x4ac3cb86a70f62 0x103c0f989988963 0x32cc65c859d144e) (w 0x107c20587a70f72 0x251c2388553082a 0x285c43a8c1f08de 0x3fc3c983950ed2)) (q (w 0x1aec61486590ef6 0x1e843d5803d0962 0x1a940a48691067a 0x5c010855d0a06) (w 0x1a9c3d88019001e 0xe0c07244158f2e 0x1e5c50c84150f06 0x1056079877a81cb)))))))))) (q (q (q (q (q (w 0x6400780170f06 0x1d242d18afe8963 0x1eac300842718c2 0x147c47c47838f42) (w 0x1ad423e87830f4e 0x1340238cc71662 0x3c3c787930aee 0xe4c2858019002e)) (q (w 0x5c3bd47838256 0x1fde07f8019001e 0x286435281490f06 0x1e0e35387b10962) (w 0x17c22284a51461 0x2b0a41dc1bb084e 0x142c41d87a70d86 0x1e2c30187b10962))) (q (q (w 0x1a940a48a190702 0x1a9c51f85750376 0x27c07287970f06 0x5c3bd80e50aa2) (w 0x31ea072c019001e 0x1af459885630cb2 0x1eac1d386b50d7e 0x12c62bb87b10f42)) (q (w 0x12c43c1c0ff0f25 0x6400780170ef6 0x250c01044b18292 0xebc1e0878f0962) (w 0x1a9435387b101ca 0x1e5c00c800f002e 0x12c607f8cc681cb 0x12402583790782)))) (q (q (q (w 0x31ec359483b867a 0x1e843d5883b0d6a 0x196435f85631286 0xcf41bc83af0d7a) (w 0x285241dc0490096 0x1e843bd883b0962 0xf043c787b1075e 0x5c007833d06f2)) (q (w 0x12c6024804b0032 0xebc25884c919b9 0x12419e80e506f2 0x3963cb804d0096) (w 0x6400780170829 0x1c1607f87048963 0x1e4c3c589b50f71 0xebc38288f919d6))) (q (q (w 0x1a4c34685570d7e 0x144c47484f50f4e 0x5c2588ac914a2 0x11c00c800f0092) (w 0x1c1627f80e5009a 0x5c3828415149d 0x4c220ac019001e 0x297a382c10b032a)) (q (w 0x1e4c48a80250392 0x130c1b182df01fe 0x15f4274889f0d12 0x4cc098877b0162) (w 0x3c00b810f19ce 0x21d23cbc0e50032 0x23a44b186bf075e 0x13402484f50aae))))) (w 0x9eb 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,80824604080933737044191304989248878136249008674439174),(10,128657491853445),(14,1053962173263708200),(15,128657491853475),(16,1008895386771816544),(21,9076626847213192265872),(22,4706053881015717916517360525836434),(23,70125077104573321095487640),(24,55617339674526364304334921),(26,125357748953229),(28,120960776290437),(48,5354813653491273922465216791248900),(49,9740205143287027277828),(50,9740205152083120300036),(51,70124191570778093304029317),(53,1044945627757355141),(54,999917878962077879),(56,70125372288515545213771921),(58,100067035119783),(59,900803498022609028),(66,108312365498509),(68,4482927558662444386088048768786577),(74,14942214005766452543494),(78,3726467505962992566307),(82,7121298996998213705881),(83,3726571092053426774041),(84,95668115996806),(90,436900846807162889),(94,24181209833117721066348556),(98,1067481769849749549),(99,8560118005452542083217),(101,534847829968333896031388483717),(103,9445804952208547651729),(104,12953501750),(114,1105974),(119,463922443430903847),(120,89070979194932),(122,7896021708000048857174),(132,1764762774112797123438590556241924),(137,10256632915856673923090),(138,14290539729910203940206604704790134788),(139,10256777044239291965458),(141,9076798002144061104275),(144,74356059178275094559613072),(147,819742003801809042),(148,963857191877664914),(151,26900997842411247316148249),(156,12215132311),(158,33551602663442038795665414),(159,75566940559930968700682390),(161,65591346981557735961862278),(162,6198790591647454650392),(163,70126220825171105082171417),(164,1884262),(177,9224173771050627514406),(179,396343707391172625),(182,17281911249664150295023735497784827928),(184,4161003547),(186,427876053152079903),(196,9076626847213796245663),(203,123616244075262640916799494),(207,3579082729848245305361),(208,193137990638882247014325813254),(209,1947346554134476421422183438548998),(211,436900846807425041),(217,29017208250474767954673670),(222,9445602261634255102086),(236,9076653869361651818659),(240,32988905971753),(247,119988322805685195720671236),(271,55617266184826682099253288),(274,869295345543512104),(275,125906430894253),(279,12886253632),(283,137451906982042),(293,10846928735012546469922),(294,10847144907794660253730),(295,684603224426553368),(296,68310876637340193592213667),(298,127005204226211),(304,57430765657770610398552216),(305,1035923583082487970),(306,1035927981128999074),(307,1035927981531652258),(309,86321863688216),(320,257520848090868980952139612177),(324,8597047531194147020952),(333,6044420535703748113821091779346467),(336,1058471818326024355),(351,7248191533),(353,118210453495961),(354,3837377660033761067016),(356,3837377668281373466665),(357,463904850170945558),(371,3837386668332527419400),(372,12013568054),(373,14698250387),(375,499933647189983279),(376,6641512467009475428400),(391,97318390186118),(393,97318121750662),(400,75566571413370964899242118),(401,70125113998062017867710609),(435,1062946280693899397),(439,855785096552431766),(440,10200973336),(441,4989948188904125261088249311592598),(443,609124836751509062139663032454),(458,3579019667358028767238),(459,128657491853459),(460,11611168925),(461,12752076954),(464,14794640053176776130566),(472,35737819275309),(473,1967586870150014898539452464046086),(487,75566497671433415650746522),(495,10847144907794593128457),(508,89070240825411),(513,887298196832829572),(514,109412279795844),(515,950348591616016516),(516,1022406185653944452),(519,3837377684774920298501),(520,1459208065542299652),(521,1459221259950268420),(522,1106009),(523,125909249663177),(525,1053962173062619270),(526,8707894637617837539461),(529,1062949029674328227),(532,179226167279687),(533,179227241021511),(534,179227241136199),(536,14362935495),(537,15436677319),(538,15436792007),(549,9445768904166316777617),(552,8634067138275356328137),(557,14942340130748496445506),(558,218258830065735),(559,923326993851793540),(562,968378385771602073),(563,468429892825489444),(564,986377388634980484),(565,1058434982672908420),(567,128657491853447),(577,1153052362061488304),(585,436900846807654432),(586,18445188629502782599727253331441336326),(587,3763460089245669244944),(588,2150185511194969061083761239703556),(589,17115859162241472142339606384952418310),(590,125908847091913),(591,15772475565),(592,9076816020391130185906),(593,1044962120432017571),(596,1825610005946804693134737693458438),(598,1513254010118275088),(599,1513262256791060496),(600,1253511),(602,4990007617582793537179848369430674),(606,1008921229187940496),(611,1787978535861379090),(615,869295345141883030),(616,999917878961954963),(617,1126035161941237907),(634,123159799586951),(637,74356059205296692592320662),(640,3579091739247999787025),(642,436899747228549145),(684,436899197540294726),(687,17115778057366090004492059910343041030),(691,8560230603689764896913),(696,123160269373654),(697,123160269373598),(698,122610177982622),(723,15053020601789300105250),(729,391847256133115929),(755,128106528039079),(760,1071984270166769830),(762,995415925581725828),(767,495452590638030889),(773,454917443333496873),(791,30528955964936745159925766),(793,131403183644834),(810,8560081978854747717765),(815,1648378493627318318),(819,131407344877742),(822,3557138468),(824,74355727132375418844422291),(825,1062975420302434500),(826,105563585749045),(859,55531847393340),(864,35738289020969),(867,2028404381750012634529708617285636),(868,14352044320389790793794),(869,14499438098204019703812),(870,14647012050793696116740),(871,105564659490869),(872,14794586003383372529668),(873,14794766178158820032578),(874,14610172612439680614406),(875,15089733908562725355524),(876,15089787958356128956422),(877,193140408490553001469529890820),(879,3252489),(880,3350793),(882,14351918195407746891782),(883,14462598659850004201478),(884,1801489334743490578),(885,193137991266166129909121024006),(886,1837518131762454546),(887,149741523498488979248837703033949887004678),(889,7084256873562899980341),(891,3350807),(893,29620711947609596695445539),(894,3318049),(896,3252517),(897,3285285),(898,436897546057801753),(899,3350821),(901,3252519),(903,3350823),(904,3219755),(908,3350833),(910,3219773),(914,3350845),(915,3187007),(916,4161151023),(918,262472003526792244405626601478),(919,3350847),(920,89070240825351),(922,3219781),(923,3252549),(925,3187015),(927,3252551),(929,269902968788186869195566759980),(930,33551602663466231138893870),(931,14610298737421724516418),(932,32040076413534073967444034),(933,14499618272979467206722),(934,15053020595190753755202),(936,2760999),(937,144295842330126384568544899230639667150854),(938,89070240825423),(939,8707655931444424056965),(940,900808995714924616),(943,125907840114851),(944,127008962584749),(945,262474119479081024725367406622),(946,106115691053190),(947,14757827656764711682078),(948,774708206148550700),(949,756693807639068712),(952,1826878),(954,1026909785281298532),(957,89070912028804),(958,70126146975197199670255779),(959,963859390498111574),(961,10537197620),(963,810737003167514676),(967,864780198695960640),(971,4981057800198630858777),(975,819744202422255670),(977,126456052408487),(980,8052359276101417171417487135260676),(982,106114751643782),(983,529870376669163829950157144080),(986,137450900168863),(989,8301642853207545102361),(998,729666712316706840),(1000,436897548205604886),(1001,74355727132375418508853392),(1003,1031423831544365080),(1005,3579091737045285150737),(1012,7563944286425543966854),(1014,1031434828875374745),(1015,128657491853468),(1019,1482887),(1025,1215534907998890583072978362745919069040459780),(1027,609123930057148854766536884358),(1030,1026913077574344741),(1031,70126146975193350909665413),(1036,1022438076188999831),(1038,425883413369146834369548369936),(1039,869299743725060230),(1043,1153027619828269190),(1047,7121267466302190198918),(1049,7121226932256075022470),(1056,869292046472691846),(1058,3800421132487614677033),(1059,981896881704902803),(1060,31435650374687562276347921),(1062,1153027620230996128),(1064,986377389238960260),(1066,126455314186407),(1067,77378373727311667429376134),(1069,8523427186985137283222),(1073,34088551882774),(1074,1153027619828244614),(1075,1026913084486623269),(1076,391848905400557593),(1078,532372554352735999789439778950),(1080,3557138473),(1082,16577446042),(1084,1107991623487529117),(1085,58337681387912967446831238),(1088,968380035039043734),(1089,48382739734553),(1090,8449590678241492107427),(1092,869292046204256390),(1093,1031432627436093586),(1095,1026915284315185189),(1101,1031445275444134089),(1102,117657945514073),(1104,129757741859017),(1105,4058752127206357917737),(1106,52594619603403980974112900),(1107,8523224525002375504008),(1108,118211258949789),(1109,13423026248),(1110,193133457167108237248782532614),(1111,1941564),(1112,2150158270771006118228631549427716),(1113,4026982453),(1114,468429893160771625),(1115,486445391383207977),(1116,29319919509874975954878481),(1117,436884902144081945),(1118,69823915515782244624121992),(1119,8560118005452541993105),(1120,127008962420909),(1121,74658179952714309864571032),(1122,463904850171019305),(1123,1153027620231028896),(1124,62870636635070970534658181),(1125,4362510386),(1126,67103352950386161659338793),(1127,1810540),(1128,1049448671051579432),(1129,4058752127205888016406),(1130,126457260343401),(1131,12349513892),(1132,1108007568621101254),(1133,117661167190105),(1134,4058752127208773836841),(1135,1108007568621101206),(1136,1826926),(1137,2089281327771814240621441486815236),(1138,100065961246871),(1139,9076870067985375895718),(1140,1108004270018969750),(1141,35738154885168),(1142,8523359633541422145688),(1143,2150158270771006118235229424582662),(1144,122606016749714),(1145,9445804952208547520681),(1146,8412440461270913384512),(1147,8449514102203815764102),(1149,97318120980524),(1150,9224335911640584355991),(1151,125906430894243),(1152,9224480051020600803506),(1153,118209782292633),(1154,1967611632577615003521228873080838),(1155,8560158545546373832840),(1156,70125113957525223174881433),(1157,396351403905458184),(1158,7010591510957722460310),(1159,74357461333478982599090322),(1160,1053962173263970376),(1161,31435871780660138303864855),(1162,3691421732),(1163,574469467638996418572978274436),(1164,56631627382820),(1165,981896880563921043),(1166,1044961022799585444),(1167,56631627194404),(1168,30239120105491),(1169,855785096552333462),(1170,6778486829),(1171,8523368657784919367830),(1172,9224353919441487233170),(1173,1044949474571313261),(1174,101167217877155),(1175,1062977070912282820),(1176,70126146975197199200444552),(1177,833265998702641309),(1178,1031425481348817032),(1179,100065826226228),(1180,680091924392255496),(1181,1107991623554752662),(1182,8560118009301034098824),(1183,828762948495548566),(1184,1044961021390069924),(1185,6510272574),(1188,869299194036560032),(1189,8191210140627843129494),(1190,137451235827885),(1191,8375677594010597507222),(1192,1062977070777671843),(1193,12147949592),(1194,1044961020786090153),(1195,125907571679401),(1196,1062977070778040521),(1197,70124745022643749386526856),(1198,137451235696797),(1199,9224480048271284650147),(1200,3837319124235667931153),(1201,15034212507),(1202,499958389288804420),(1203,10846928735012479344649),(1204,35738288791561),(1205,120409476751519),(1206,1744450650320982405170890815881220),(1207,59380540940324),(1208,17614319690372888063741562890643193862),(1209,129208187396292),(1210,7248289837),(1211,1044961022799323269),(1212,127008962584740),(1213,1031445275444134093),(1214,106115020128409),(1215,29140413947940),(1216,8523251546600273944726),(1217,7010564482212260143250),(1219,3691397127),(1220,7932928714643804045465),(1221,40134926082070),(1222,1130524467179135177),(1223,8707786537483153735837),(1224,9445795929614049476777),(1225,455615133428830169469295992983),(1226,1062976521021759652),(1227,11073396786),(1228,144297005587189144928536317850731700862980),(1229,396356902134743065),(1230,55529364168745),(1231,3579096243397449687062),(1232,7969961814379738636420),(1233,129757876101284),(1234,15771918490),(1235,1031430429688086697),(1236,8523251547150365376681),(1237,292766964148150304),(1238,60480052568134),(1239,436896996771946521),(1240,463926292795432998),(1241,391847256133091353),(1242,55529028624425),(1243,1582191373794443236556237485244420),(1244,30240126902308),(1245,128658230165701),(1246,99517076963368),(1247,31435650374687562276151304),(1248,135804451750084),(1249,30240126844950),(1250,579421832369809290518511001762),(1251,743151115872550920),(1252,22972247214591635689095172),(1253,11073413173),(1254,1053962173935091798),(1255,792728653515743372),(1256,131407009308846),(1257,74356907868128909537501237),(1258,6174449709),(1259,105563652882473),(1260,14831493165),(1261,1058473471150235812),(1262,129208187396260),(1263,129207985578148),(1264,16846201029),(1265,32989040255012),(1266,860244157367992361),(1267,8634121187518869880996),(1268,92369244815400),(1269,53332488675360),(1270,1957950),(1271,1958079),(1272,74355948497810652570968233),(1273,9224412494276874133673),(1274,1153027619761160345),(1275,31435502800738821360656454),(1276,1810492),(1277,74357129233564152391721113),(1278,8560262142083443769353),(1279,454896551404675113),(1280,1153027619291398207),(1281,1564766),(1282,34088551882790),(1283,121510733267122),(1284,463904850171043881),(1285,70126220762173494709846185),(1286,1012665479947595263106229518340),(1287,633883637500336694137533497496),(1288,116010087850118),(1289,8412471985915394564120),(1290,459403450238091324),(1291,129205368447149),(1293,8191327264457341984921),(1294,257520848017082000808675057681),(1295,995408229403304106),(1296,75566940555442764048277682),(1297,137451705573539),(1298,1040449724912951449),(1300,486445941139087396),(1301,486445941139071012),(1302,70126147119322284827148440),(1303,8449410519962276364451),(1305,1013416030641586239),(1306,71939609518613187676946601),(1307,14647012065089696374790),(1308,129208120172745),(1309,495453140528439334),(1310,14647012061241271173124),(1311,120409476751517),(1312,120408536825988),(1313,1108014716319056050),(1314,67103352950441143751065734),(1315,109961364119641),(1316,77682191642742458437296268),(1317,900819991233503286),(1318,999920078253867162),(1321,120960776175763),(1322,69822255308815611099938950),(1323,783714856385847430),(1324,1053962173263577112),(1325,539807147055730798064091488402),(1326,7121298991500185829529),(1328,100617462063273),(1329,9445804952208480247977),(1330,3837170490052855488520),(1331,1582191373794258791633498526580740),(1332,1026919682362613907),(1333,1053962173263740972),(1334,999917878961684551),(1335,788225053888381068),(1336,1053962173263904832),(1337,1053962173263806516),(1338,3837107435809445978117),(1339,436897545118228497),(1340,262472608284849956899566780422),(1341,463926291855884326),(1342,463926291654434857),(1343,1338772745269375909803418336673796),(1344,262472608284872478747336753158),(1345,869290396399902854),(1346,1062975421308838021),(1347,83019033681928),(1349,486445391383273513),(1350,14610172622887255670790),(1351,5905784839),(1352,9076653868811559428119),(1353,69822587350213336656715910),(1354,548914),(1355,79),(1356,237708063957665923211175526406),(1357,270367),(1358,292768063391211537),(1359,3837233542096906035205),(1360,53332220174368),(1361,144297005587189144928351827881002426187782),(1362,48380659310599),(1363,468430990793293859),(1364,3837251552646923583513),(1365,83567246286872),(1366,468400752277372933),(1367,396352503014367240),(1368,396352504088174609),(1369,396364599655661593),(1370,250093812170447533423001124868),(1371,106115154485412),(1372,486445941138989091),(1373,486445941139087401),(1374,14462598669197530759174),(1375,4371078101431679193988903564659964559499509764),(1376,436884902009765913),(1378,3837125451857222836232),(1379,1062975421308764229),(1380,89070643503128),(1381,222855202038946936513196244996),(1382,3837377657284981891077),(1383,1062975419295498403),(1384,119686534126683053747281926),(1385,1582191375910395534341555578077188),(1386,396352505497460753),(1387,12214222855),(1388,57181517660167),(1389,125906229436460),(1390,31435318297265438485454873),(1391,31435318265738591692202009),(1392,3579064697305511960584),(1393,292766963879583761),(1394,396343706921345032),(1395,14905257468874591666192),(1396,105563384373301),(1397,53879425392659),(1398,5638727773255976118991888419274760),(1399,1071984270166646947),(1400,1071983718397567139),(1401,35738154827823),(1402,35738154819625),(1403,3578961117263801163801),(1404,47152018080079915230937104),(1405,99516675194904),(1406,31435871735624143372337174),(1408,486447590608248900),(1409,33551602663466231138893873),(1410,499956736397221924),(1411,1153027619090071615),(1412,436899747295649815),(1413,481942341511651369),(1414,8707732492637753811089),(1415,61030076661810),(1417,69217681669002059599462444),(1418,1153027619828375712),(1419,7382769751),(1420,6308765751),(1421,3837386668332997222408),(1422,14499438109751106387972),(1423,887309743919513732),(1424,55617339989819574940057736),(1425,262469585527588075253608267780),(1426,8412706208291262922952),(1427,8412706208290927378632),(1428,4021719004379605180441),(1429,3911146645022183063623),(1430,101167217877161),(1431,35737819324438),(1432,7248289845),(1433,137451705442451),(1434,55528894382085),(1435,212947450041573385342862540804),(1436,53330676514847),(1437,31435318297265438351237145),(1438,9113754549483296104617),(1439,129757943210117),(1440,436884902143983641),(1441,4058752127208774099017),(1442,896268008799526934),(1443,1062977069368344670),(1444,33249297426088779860983830),(1446,120960776331460),(1447,982954919263072627079889969158),(1448,74356907868128918665347224),(1449,14499802907367096500228),(1450,463918594737496117),(1451,12148113452),(1452,17115392654439071734999309483184955408),(1453,968374536071487634),(1454,129757741654180),(1455,2150158270771006118245676999639046),(1456,8707894651363879518261),(1457,10872881176),(1458,3984965149811873849380),(1461,436884902009708561),(1462,274854729019137892834475524142),(1463,119687567288492211101597762),(1464,14610298741270015131708),(1465,6510305340),(1466,1582208708279871308746537518120969),(1467,119988322805682997972582406),(1468,3247018808627530489881),(1469,1582191373794627758048966672064521),(1470,16783085638160775522413307502805434372),(1471,26598397398572473734340630),(1472,1582191373794258791636246970105860),(1473,89070979186712),(1474,7181140013),(1475,37937178124293),(1476,3800452665933491224649),(1477,59380406329385),(1478,127008962355369),(1479,1108007568553877702),(1480,122060556427421),(1481,923333042709495965),(1482,1108014716520554662),(1483,963859391236481110),(1484,91882088771732427979923472),(1485,119989614136321549866778630),(1486,3837377668281373466660),(1487,468430992672432175),(1488,980477830959744093445263982598),(1489,65288746528717261757423752),(1490,118210789040281),(1491,14757836661214918623250),(1492,436899747497443360),(1493,3911169162471503659074),(1494,7181475900),(1495,55528894308371),(1496,436889298781077529),(1497,98967589756989),(1498,7969822190145161576581),(1499,1040432681274597526),(1500,396356901530705925),(1501,117658147291287),(1502,436889300391763993),(1503,60755311621173496046141574),(1504,70125113957525223174865049),(1505,15234383922),(1506,6510067743),(1507,118478309341894969366020102),(1508,35737685041193),(1509,8117540285412583686278),(1510,6510305342),(1511,15905234989),(1512,6778527789),(1513,137451906982058),(1514,8449514110450958409861),(1515,6912745519),(1516,8560118007651766509701),(1517,8560081976655387877385),(1518,1130529415317094610),(1519,1108014716117729458),(1520,137451705614483),(1521,2150185509078721673959301611405318),(1522,31435650374687562141933576),(1523,14610276223271878279228),(1524,999917328065290387),(1525,9076870068535265927331),(1526,138004079018200),(1527,1107986675685253289),(1528,574464631308560197744541761668),(1529,98966919422004),(1530,8707894651363880632489),(1531,887299847174111366),(1532,1107991623554752678),(1533,1040457421293019305),(1534,1112518865903722660),(1535,75566940559930968767914152),(1536,6174548021),(1537,941344691298836612),(1538,32988905971717),(1539,4058752127208773902383),(1540,130857454854279),(1541,1062977070777917636),(1542,999920078253867165),(1543,7181475932),(1544,463901001746030614),(1545,4362510372),(1546,3246955742287815188502),(1547,2048763553912928799536269800636422),(1548,55529699713065),(1549,56631627194409),(1550,1026920777310019647),(1551,120409275383965),(1552,328789163828871193),(1553,1126029112412356783),(1554,6778748973),(1555,3579064689608527888401),(1556,770095),(1557,51682952798215),(1558,6778429485),(1559,900805694293991495),(1560,125907034874025),(1561,69521130735110418923716630),(1562,9445764404414980137129),(1563,15052980056196232216621),(1564,60480119693379),(1565,117654254452803),(1566,257520848090868980952139595793),(1567,105565264224320),(1568,119989614136328148010287110),(1569,60755311661705892692476038),(1570,3800358068347996520473),(1571,59380608049219),(1572,119988322769654200953618438),(1573,1031443075883933894),(1574,11275542568),(1575,12080848948),(1576,32945885226412326380421124),(1577,3579064707200713932817),(1578,118779397026608461018873860),(1579,968374536876777616),(1580,4026966035),(1581,71335146784458353721622662),(1582,54168251868404479359304285120224337928),(1583,423388398658183238),(1584,418884799030812742),(1585,423388398658183190),(1586,8117540285411308576902),(1587,1053963273715253452),(1588,99516675227794),(1589,468422745127460871),(1590,2109625644654332768045398711828524),(1591,14647012067838475444230),(1592,1108009767845642418),(1593,8634121187518869881037),(1594,91813382119446),(1595,237708971168674583382570696710),(1596,15053034105989635784749),(1598,3542180229004080414765),(1599,8449559140399112568964),(1600,128658229993563),(1601,8707917172662431154267),(1602,1126029112211030179),(1604,17282012691426659095524608977703845892),(1605,3246919723936156688401),(1606,12961311758884995953257537927433551878),(1607,292768064666460199),(1608,138003676315806),(1609,119860458971290),(1610,70730204007087599359598727),(1611,30240126869509),(1613,810733699196231725),(1614,810742501396193341),(1615,8634071634175449079852),(1617,119988322859736639935455238),(1618,15033868384),(1619,75566940555441114176700573),(1620,3984965149814424313933),(1621,463924643527991334),(1622,783714856117346438),(1623,963858841145106578),(1624,8523427196882755428498),(1626,8449559144797226287238),(1627,1031448573240705188),(1629,123709823836356),(1630,8670951597230200684690),(1631,12886384704),(1632,30240126902313),(1633,29017097646578666389569545),(1634,55529699713069),(1635,105565196967997),(1636,8043636193535657738386),(1637,8523251547150365360297),(1638,53882311630898),(1639,69822882502617717389164697),(1640,1130532163022225472),(1641,2048763553912928822061966062403590),(1647,83018027180057),(1648,77378373727311667160940678),(1651,396364599655653401),(1652,1941725),(1654,7248552027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470910,get4 s2470910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8427a87970f61 0x12c4564800f002e 0x1ee23cbc4150032 0x302421c89650c1e) (w 0x17743de8495092e 0x66c2608b170cae 0xef4282858309d2 0x1e8401e855d0fa2)) (q (w 0x43c196836305be 0x10e607284150b66 0x8421c84f50f61 0x12c4564800f002e) (w 0x10e63c987970032 0x10e424ac0ff0ef5 0x10e600c800f002e 0x1e2a27ac5dd06c5))) (q (q (w 0x125c6048c270c32 0x2c5c2ee86570f7a 0xeec1de868906c6 0x15744d787d109d2) (w 0x141621b80e5021e 0x1e5e4b780290b81 0x149a41dc19b1171 0x5c01084df0a0a)) (q (w 0x645648439001e 0x145c21c4505882a 0x4ca42fc5050f62 0x4cc564487780be) (w 0x3252446c4150032 0x307c1d587690546 0x5c349868d073a 0x11fa449c019001e)))) (q (q (q (w 0x129c2a2840d0c7e 0x82c35d865911de 0x5a41558079055a 0x135c1cd846d0a52) (w 0x13f42ab89630ae6 0x79c0e483df1126 0x223402a89151166 0x1fdc3c988770f16)) (q (w 0x1c3442f87a70992 0xb7c37280950dfe 0x1241b08363075e 0x1343d087ab007a) (w 0x105421c80a1013e 0x64428287b101ca 0x2b243bd81950336 0x3c00b80190042))) (q (q (w 0x1a7416385d08143 0x5a41cf839b010e 0x135c26c84610a6e 0x2e6c4b185730f72) (w 0x1eac01e800f0daa 0x79c04f80970f42 0x245408383bb075e 0x10e407280191592)) (q (w 0x1eac0fd8a66812f 0x1ef204fc0e50f42 0x1ee459a88e30c2e 0x3943d087ab0c3a) (w 0x82c192828e8417 0x25c502809f0f16 0x66c0c8804b008e 0x1dec0ce879b032a))))) (q (q (q (q (w 0x79c00780170042 0x6456480a1122a 0x15fc077404781ca 0x238c01484470886) (w 0x3943d087ab140a 0x224c3c540978336 0x25c1d783bb16b2 0x13f435181490c02)) (q (w 0x132428b87a7008e 0x1343d087ab0092 0x66c28287b10872 0x3c00b80210ef6) (w 0x24540f388b3025a 0x105400c8ac90142 0x5c3bd878301ca 0xb9a023c019001e))) (q (q (w 0x272c3c9404980be 0xb3204bc0e50fee 0x11bc32482a3063e 0x11ba04fc54d0aa6) (w 0xc7c4c782cd0546 0x16142ab8b910143 0x19640a440ef813e 0xef432b88ef0bee)) (q (w 0x1afc35d8c290d3a 0x280c2c38c1f0956 0xf45c8855709de 0x13402587a10f56) (w 0x12e28b87a701ca 0x3bc2a285430142 0x14143d88439013e 0x3c00b8021082a)))) (q (q (q (w 0x124c025404d8032 0x19442378b910aae 0x13431b8ced0c92 0x331c1d58769013e) (w 0x14143d88439082a 0x6401087930ef6 0x1b42025c00f002e 0x180437485e1048e)) (q (w 0x189c31281490d16 0x18bc3dc87431346 0x1eac01e85450a86 0xe540728c590f42) (w 0x12c45786b30d6a 0x843d087ab007a 0x1e4c5dc800f002e 0x145c3d384150fee))) (q (q (w 0x2b2428287b10872 0xf604b80470032 0xf419687f70f25 0x22cc3c9403d81ca) (w 0xf6258803c808f 0x12e13880b304e5 0x11a026c32d1195 0x1eea023c0e50fee)) (q (w 0x1da40798ac91466 0x3c00b81bb0756 0x1e4c196803d0032 0x11c3cd80e50fee) (w 0x6400780170ef6 0x1e4c66388b2801f 0x3c1e880e50fee 0x5e2ea86a8801f)))))) (q (q (q (q (q (w 0x52200cc60f0291 0x1754219403d914e 0x25e2ea8264808f 0x10d204fc5d50ccd) (w 0x16a40a440a18baa 0x3be2d7814881cb 0x522105c5e90291 0x17cc0a442658bda)) (q (w 0xaae2f781488547 0x522173c5f10291 0x175413343df8bee 0x98e2ea826284cf) (w 0x52220ac5d50f45 0x18440a444338c2a 0x10e63528148886b 0x522237c5d50c45))) (q (q (w 0x184c0a444b18c32 0x14de30b81488a0b 0x5222d4c6a30291 0x16c40a4425b84b6) (w 0x16c633081488b5f 0x5222f4c6650291 0x9740a4442f885e 0x17ae2f5814884bb)) (q (w 0x52212cc2590291 0x249c0a4425f84be 0x17be4bc81488bdb 0x5222f8c5d511a9) (w 0x2bbc0a445f3946a 0x183e57881488bef 0x522308c9a30291 0x28e40a44613972a)))) (q (q (q (w 0x185e49781488c2b 0x52230ccb8d0291 0x243c0a446239182 0x95612a81488c5f) (w 0x52224fc49f0291 0x175442a46618ec2 0x199e42d81488ccb 0x522251c4a30291)) (q (w 0x29540a446a393e6 0x1aa653181488d4b 0x52237fca0b0291 0x23b40a4476191ce) (w 0x1e2e54981488f07 0x5223c9cbb70291 0x175409f479b944a 0x1e8645e8148827f))) (q (q (w 0x5223d1c5d517fd 0x26a40a447a797f6 0x1ec65f581488f57 0x5223dccc5b0291) (w 0x51c0a447bb9302 0x1ef62ea8c32828f 0x5223fbccb10291 0x333c0a448559996)) (q (w 0x5264ca814890b7 0x13e2225c5d50895 0x31843a444b5896a 0xe9c59886b50c7e) (w 0x109c2ce85df0cb2 0x181c2bb875507f2 0x10e412d82a28bab 0x12e4038485f8a6e))))) (q (q (q (q (w 0x175442f40718c42 0x1d643ba899d0ed6 0x840f3851f0ba2 0x1504633890506a2) (w 0x21a431b86b50f3e 0x11ac2028b31074e 0x1cc41fc840308d2 0x3c204845f0eaa)) (q (w 0x175624a87868973 0x241401044b98972 0xe9c35a85411976 0x12e43bf84950f0e) (w 0x1d5439883f90806 0x13fc6334495801e 0x11a42358541092a 0x1754600800f08be))) (q (q (w 0x12e628b84f2892b 0x17562b08a9b0b09 0x25b23aac0d11079 0x10a455348698082) (w 0x223600788a490ef 0x1d92054c00f0151 0x3c3d64765801e 0xc3e007830e8f5b)) (q (w 0x207a403c00f100d 0x3c417481f801e 0x224e0078a44905f 0x117a419c00f1065) (w 0x3c2fa445f801e 0x101e00784068beb 0x245a235c00f08d5 0x3c2344897801e)))) (q (q (q (w 0x1026007840888d3 0x2102201c00f0805 0x3c5204841801e 0x214600788509133) (w 0xc4a42bc00f10ad 0x3c58f4313801e 0x21b6007886c913f 0x21ea1bbc00f06ed)) (q (w 0x3c444487b801e 0x1fa600787e89113 0x2a0a352c00f0d49 0x3c3c548a5801e) (w 0x229e0078a108f17 0x310a190c00f0641 0x3c5e548b9801e 0x1ee600787b8917b))) (q (q (w 0x23da460c00f177d 0x3c63248d5801e 0x6f600781bc91cf 0x295a476c00f17ed) (w 0x3c20d48f7801e 0x23e60078cb48837 0x31fa487c00f1959 0x3c4134917801e)) (q (w 0x21960078864904f 0x33820a1c00f0285 0x1ed41f6400f801e 0x1a823dac7650152) (w 0xde2493c4c90b52 0x149c26e492f8872 0x20ec24b84bf086e 0xeec1de84ed09d2))))))) (q (q (q (q (q (q (w 0x15742bb89af021e 0xa7c1cc8928897f 0xac413a49458036 0xa94128494784e6) (w 0x16c4df42518686 0x258e01b8102854b 0x216e1c2825b10b5 0xe941f081f502d9)) (q (w 0x1eae1c287aa92cb 0x22244b6c11d06dd 0xfd21f3c38b07ce 0x1bc40f4979903e) (w 0xf1c452498190aa 0xe7a4c2c9f507de 0x13c543498f8eca 0x10e437f803d06ea))) (q (q (w 0x22940a6437584b6 0x20de65288368dff 0xb9a4cac5170bd9 0x6b43d649a38a6e) (w 0x1fda4c2c9851353 0xe2c48447f781da 0x26be2d684089213 0x84411180e7112d)) (q (w 0x22ca46ac07311aa 0x79c4dc49bf8756 0x18dc6418c789373 0x80435986d713ba) (w 0xd341a8832f03ce 0x23b24f9c3ab18b2 0x27742e584cd0422 0x187432385ab1486)))) (q (q (q (w 0x21bc3d989f29417 0x1ece30e8823110e 0x208c3d98c2d1129 0x1ecc438880a8f67) (w 0xeac63e47b39046 0x186c48e480b8ac6 0x1ece3d988369047 0x228241bc43917f1)) (q (w 0x3ac010486f81ca 0x1fcc07e87b30732 0x19c61a086708043 0x19ea3d9c6211781) (w 0x193c30e82cd05da 0x10bc5a842ed843a 0x5ec49147f38b52 0x260401e488782fa))) (q (q (w 0x95c4c984ce807b 0xc2c0544895914a 0x1094151430b8632 0x6c00981028633) (w 0x242c1ee83069247 0x4d44348093011a 0x1c5456883068127 0x3f422f4981816e)) (q (w 0x25c43a1499381d6 0x1386270868a92e3 0x2a8455283a71209 0x151459c84a893e7) (w 0x2f12508c6b50a86 0x12ac05e4a199106 0x129c2a28588817b 0xe6445388e6944b))))) (q (q (q (q (w 0x289e032890a914f 0x27ce0ce851113e5 0x246c324875707f1 0x11b423188170732) (w 0x15145b747578fce 0x2e22518caa11742 0x144c56e4a338a0e 0x24261928908946b)) (q (w 0x28d251cc10f09d9 0x8740a44a358c1a 0x16a421782a29483 0x28c04c88328547) (w 0x147e28f80209067 0x820ddc1bb0041 0x1b0c01045218a42 0x6e60dc80208d87))) (q (q (w 0x822a8c5510041 0x12cc010454f8a9e 0x15ae2b580208967 0x822c5c58b0041) (w 0x12dc010456d8ada 0x12ee25d8020896f 0x822c6c58d0041 0x146c01045258a4a)) (q (w 0x145628a80208a37 0x820e0c1c10041 0x152c01045498a92 0x15a62b480208a97) (w 0x820d8c1b10041 0x6ac01041af835e 0x70e0e180208357 0x820dfc1bf0041)))) (q (q (q (w 0x163c01045998b32 0x164e2c980208b1f 0x822cac5950041 0x165c01045918b22) (w 0x15c62bb85708043 0x12f22b9c5770ae5 0x15dc29344bd8aee 0x15562bb85548a4f)) (q (w 0x1b120e2c5770389 0x18744aa45778aee 0x1b1604d890e8b2f 0x3a487c54d1721) (w 0x5fc443400f8702 0x221e310890882ff 0x314a484c3a915ed 0x143c15249558a1e))) (q (q (w 0x143e1c18984854b 0xf246ac52311a9 0xe2c44a403d8716 0x11862308c72912b) (w 0x1224c2c04314fd 0x14dc1ba40498c0a 0x14940e0859886eb 0x1eb42f486808c0b)) (q (w 0x12dc3414a458152 0x164c066858e949f 0x295621784b894a3 0x88411580f91805) (w 0x10642f7844d0892 0x8ae21a851f0fee 0x1fde259854f0b1d 0x10bc30a841b0891)))))) (q (q (q (q (q (w 0x185625b851f0ad2 0x1a8252bc4b70891 0x128229ec53b0a7a 0xd6c2f144a18a6a) (w 0x143c4fa435b8d0e 0x14d600f89c48a1f 0x20a24e2cbf30fc1 0x1d824fac55717d2)) (q (w 0x6c116476184b6 0x12cc2cc4a5f8022 0x98e0ea826294c7 0x26da36dca970db5) (w 0x2a5c40149b7952e 0x1b5654b86d49007 0x1b923a3ca970e8d 0x2a5c04a46e5952e))) (q (q (w 0x1b9e54b86e6812b 0x1b621d0ca970741 0x2a5c3a646d9952e 0x1d2e54b874a8e9b) (w 0x1b22369ca970da5 0x2a5c22d46c9952e 0x1d2654b874888b7 0x23ba3a1ca970e85)) (q (w 0x2a5c55e48ef952e 0x29fe54b8a8c94cf 0x2afa541ca9715a5 0x2a5c54c4a87952e) (w 0x1bbe54b86ee9513 0x2c8a084ca970211 0x2a5c5c04a8d952e 0x2a6654b8b709527)))) (q (q (q (w 0x2f8a550ca97178d 0x2a5c5f34aa7952e 0x2afe54b8c16957b 0x2dea24dca970935) (w 0x2a5c0d04ac3952e 0x1bae54b86ea8343 0x2ad20cbca97032d 0x2a5c4564ab5952e)) (q (w 0x12a654b84a8915b 0x2b420d1ca970345 0x2a5c5ba4ac9952e 0x2b4e54b8b5e95a3) (w 0x3222471ca9711c5 0x2a5c63b4add952e 0x2bc654b8c7c95df 0x31e2458ca971161))) (q (q (w 0x2a5c1d94af7952e 0x2bfe54b8cc28767 0x2a8a588ca9718d9 0x2a5c4cc4aa3952e) (w 0x157e54b855e9333 0xe52482ca971209 0x2a5c6694395952e 0x3654b800c963f)) (q (w 0x5b2591ca9716f9 0x2a5c646416d952e 0x2d6654b8c369697 0x202a4b2ca9712c9) (w 0x2a5c4c0480b952e 0x25c654b89709303 0x2a22508ca971421 0x1b3436a40b18162))))) (q (q (q (q (w 0x1cd639a8410952f 0x10445afc7370e8d 0x16a42648a5496cf 0x70c19483f294ab) (w 0x12e4219861496d3 0x12e626485a9085e 0x185626585491135 0x198420b89730a6a)) (q (w 0x39420c822b0bde 0x279e4ee89e696df 0x1b0c0e181b11489 0x2dc629c8572948b) (w 0x127c52f81d711d9 0x25cc32386ab0c6a 0x18d607285b113ba 0x2dd623e86250e85))) (q (q (w 0x2e6a3b0c4390ec1 0x70c3b24b7b98b2 0x293a5becb1507de 0x16344bc4a4f8c42) (w 0x6ec1f9458d8976 0xbdc17f89b692f3 0x1246228a6503ee 0x82532c24500be)) (q (w 0x12dc2274b818976 0x4be1da812e971b 0x2e460d881c30151 0x195c5cac30f0cfd) (w 0xf143b286bd0976 0xc6c4c84ba1875e 0x14dc18d828c9323 0x2ede10c837d04b6)))) (q (q (q (w 0x2efe40f81c3001d 0x2f06283855d0061 0x2f161d780ab11c5 0xfca225c3270895) (w 0x2db25e3c1a9078a 0xd7c35e86bf0482 0x2db653b88ee8483 0x2a25e5c7650739)) (q (w 0x18045a141b98372 0x295e3108a569687 0x199e33381190f41 0x21b22c6c6c30b19) (w 0x1e86353881f13e2 0x21b631386251685 0x24724f8c06f0d49 0x2941304be38c3e))) (q (q (w 0x29d2052c3c1046e 0x22644c7426183fe 0x8e44e5828a94eb 0x2f9e1c5806f140a) (w 0x2ad40f683330df5 0x8f436546fb8d9a 0x2c7462a835f020e 0x26dc39f887697d3)) (q (w 0x21de087810b0daa 0x2fae1c0825b106d 0x2a62479c6c311e5 0x18e41a58b9d169e) (w 0x3b46344b4f8d66 0x1d9e369876697ef 0x2c609880b10265 0x2ac31282e114f1)))))))) (q (q (q (q (q (q (q (w 0x1d9435f86bd06be 0x1b0c5df4bfb875e 0x2efc36183ee977f 0x2c6a5dfc381064a) (w 0x19d43f043038606 0x2ffe4968bf69637 0x1efc02d8513155d 0x3b43bd4aaf81f2)) (q (w 0x1f945578b1a9807 0x2c6e07c87be955f 0xfd2604c55d034d 0x32aa60bc6c30382) (w 0x1ef4342894306ba 0x141c26f84371466 0x22941f64c338aba 0xc9429b82e704b2))) (q (q (w 0xa0212cc6570716 0xc1a140c55d1812 0x10fc13a82731892 0x1b9436a85870e26) (w 0x1f7430682810342 0x13a4088835d04b2 0x4ac1e88a3309ce 0x10dc26f84310a0e)) (q (w 0x157461487850fce 0x250c1de83af162e 0x9d44a3830684b3 0x7a45bb83ac887f) (w 0x10fc02b86cd03a6 0x1a14312862b0d66 0x1ddc58b82590cbe 0x25436a87210e26)))) (q (q (q (w 0x1efc14083a10dca 0x43c088835906ba 0x1e143f3855f0c1a 0x1f941dd83bd0a06) (w 0x7fc3fa4057876a 0x74e183801904ee 0x74c00c8b0b0fe9 0x2a4c38987770cbe)) (q (w 0x2b443c286e5012a 0x22d41d641d38fce 0x1ce420986b303fa 0x1b3436b86250e3e) (w 0x9dc23c80291162 0x12ac6048501088e 0x2b4432b82e703a6 0xd8c58b8239047a))) (q (q (w 0x1a2434284c30982 0xef41dd805709d2 0x157c306855d076a 0x10c428187850fce) (w 0x15e4a184df086e 0x161a0e9c0b90b05 0x20e2056c0ad015e 0x1f143fd88310fda)) (q (w 0x7a62ec8b16815f 0x9662ae868509ce 0x13a213bc91306c5 0x9dc140c68906b2) (w 0xd66122860304b2 0x15742818c091879 0x1406312865e89cf 0x8e41ae8b4505cd))))) (q (q (q (q (w 0x74e0e985848bb3 0x5a206ec0dd17c1 0x148c44d47138066 0x3cc25f87c49227) (w 0x106428184df0fc2 0x15742818358897f 0x13d458b43599286 0x2bc087828109da)) (q (w 0x140c26f80a106b2 0x2562057c9430aba 0x39421a84bf19d2 0x2be2da8437015e) (w 0x1ac40e9863f0ea5 0x43c0d044bf981e 0x12b421585870fa2 0x23bc3a787410cb2))) (q (q (w 0x12b62ae86e50db2 0x43c27ac0f30f89 0x196421985d906c6 0x13b23a7c6570502) (w 0x17ec13b835d0bba 0x15744a1828104b2 0x1d3c3a2435d8a06 0x1f841ae882d0776)) (q (w 0x2c5c25f85430a8a 0xeec1de855d0a06 0x10dc05788391286 0x2292057c82d0f22) (w 0x318c47743118622 0x18940d084a7021e 0x1ac42c281d30b06 0xef41da855d0a06)))) (q (q (q (w 0x20e2253c9430776 0x14dc00c87fb0c16 0xd8c35985d9075a 0x43c31486590c4a) (w 0x299c0d088ef0e3a 0x20b41dd83bd076a 0x182e32b82810f22 0x1574305819b09e9)) (q (w 0x129c2a285430fc2 0x20c42818b171286 0x2be4168791015e 0x2bc0798ab30f89) (w 0x32fa057c5030fc2 0x1f72253c943076a 0xe1c07f84f580ae 0x87c46b44a7894e))) (q (q (w 0x15c27a821f81da 0x9da02bc4a701fe 0x125c12c85d70bba 0x157414083bb077a) (w 0x43c41d84ed092f 0x7dc36544a78aba 0xeb415e81c9049a 0x1c3c31586250d66)) (q (w 0x1cf43a0871d0e96 0xd8c26185dd0856 0x1d1a2ebcc2b09d2 0x18a4215860b8e7e) (w 0x175c271868b03d2 0x2b460485450a86 0xeec1da849703a6 0x137c61d80af00ae)))))) (q (q (q (q (q (w 0x140c35d89430502 0x275c3f240578aba 0x43c02b87d0815b 0x2bc28180f912a6) (w 0x299c02a86ca80af 0x130c41d84a70266 0x1efa057c55d09d2 0x7244e141e984d6)) (q (w 0xeac0f4810f015e 0x2a544a189151166 0x1aec1ab832d15ae 0x2be02b85030aba) (w 0x6842ac84930959 0xef41da855d092e 0xe2c4a441a18776 0xa0607980ae84d7))) (q (q (w 0x219c3f583590cc1 0x1f7c27a87dd0857 0xd341d5826b0502 0xebc02b832d015e) (w 0x176413742819286 0xd6405a8c090866 0x13d43ee81a10fd6 0xcb456b8a951286)) (q (w 0x195c057812b06ae 0x140c02b855d0d76 0x15c14089148343 0x9bc37987e484df) (w 0x2bc4a183b5069a 0x17ca137c057065a 0xbb414e885d06ba 0x1b3c47b87ff0636)))) (q (q (q (w 0xebc2bb87e513ae 0x9bc35d834d0cae 0x15c19680af0aba 0x1fd2140c943076a) (w 0x30cc1ae87eb0fda 0xebc26f85f30142 0x229414e83150cae 0x1aec1a683ab0fbe)) (q (w 0xa040da855d065a 0x15c4a180af04de 0x1f7421581a086b3 0x6d43ef835909ea) (w 0xd341d5826f0502 0x68602b832d015e 0x9be134843516dd 0x1d4349868d02c5))) (q (q (w 0x6417382650472 0x195c134832d06ae 0x9bc26f843101ca 0x1fd203ac1a10a42) (w 0x1d603a8163936a 0x9be29284b71895 0x21142ce87eb0fea 0x284301824504ee)) (q (w 0xcb40d084df00ea 0x234c27286ba80eb 0x9de30182450bca 0x164c31a85490fdd) (w 0x70436180190fee 0x1aec1da85570fca 0x9dc13483470d7a 0x684290816300ea))))) (q (q (q (q (w 0xebc5f3876480eb 0xeac3ef831714ba 0x22ca0b1c1c11166 0x1d43ee81630cea) (w 0x3e43f040758342 0x644098407580ea 0x2e8418f816387e6 0x43c3f286370d86)) (q (w 0x1b4c2b184e884ef 0x170c23386850b3e 0x1b3419a8b7e8503 0x182455c828103fe) (w 0x692140c50b021e 0x4cc0988ce700b2 0xce408789a70fba 0xe1c59641a58fca))) (q (q (w 0x6943fa82810fba 0x1c7c39087230dfa 0x9dc35986b1075a 0x1e143f381a1055a) (w 0x1efc3f283470a16 0xe1c10f41a580ea 0x158c3a442778fba 0x2c2c233868509d2)) (q (w 0x9dc30481f9116a 0x1f9c0d086410d62 0x1efc08787e50a16 0x9de0d287df00ea) (w 0xbdc17f8a890269 0xd92140cc2100be 0x2dfc561826d0776 0x186c516426d8266)))) (q (q (q (w 0x8ac28f80a105ef 0x2a6c136828086b3 0xd643f5805f026a 0x9dc3fa89a70fba) (w 0x137c3f281a50fbe 0x142c3c287e70342 0x1d43df810f0672 0xe4412a8494834b)) (q (w 0x1f7c5ff810101da 0xd942ee8a150752 0xf441da8b790d7a 0x142c3f38357034a) (w 0x69603a87bf021e 0x2c2136c6c31099 0x2cbc43183bd0776 0x43c28581a50fc2))) (q (q (w 0x6843c280750f7e 0xa3c00b853680eb 0xe8c0f181dd0942 0x2fc2348899079e) (w 0x5a407580fd00fe 0x15d4648846d02ae 0x2f1c3b284bb0b2a 0x1b0c0dd832504da)) (q (w 0x3fc49940178aa2 0x5e00b86c310ca 0x6961ab84df0342 0x77628f84b70b31) (w 0x1b520f1c4bb0ec9 0x101a13bc30105f2 0x2843334281899a 0xbe603989030fda))))))) (q (q (q (q (q (q (w 0xd6623d84770881 0x18e45a78b7b1531 0xf21aec6070d66 0x22541f6403d8f16) (w 0x101e037881f070a 0x1a4c203827f06ed 0x22541b683ec84ff 0xe1413f83250516)) (q (w 0x1dfc5e0875884ff 0xdde0238ba501ce 0x50e0a183c104d5 0xfb2135cbc10d85) (w 0xa2c203c06f103e 0xf9e1c283e7112a 0x47c215cb970fe1 0x10aa249c3e704a6))) (q (q (w 0x124c0a6806f0f42 0x2294129827f070a 0x9fe0a183e704ae 0xe1413f826b0079) (w 0x1d6407187ea84d7 0x5345da807304d6 0x95c4528253070a 0x1d62071c14307ce)) (q (w 0x137c050840300e2 0x9fc129803d01ee 0x38c08e80a90232 0x2bf2038c3e704ae) (w 0x17e403884270a0e 0x47409d8889052a 0xe1413f80e3020a 0x1c601e83e70472)))) (q (q (q (w 0x141c213860115f9 0x3c188889481c7 0x14940a6400f80e2 0x187441c407180e6) (w 0x1bc40f836e8287 0x9ae007838504f2 0x11a422f855518cd 0x133c37f427988d6)) (q (w 0xc4601b800e84ff 0xf41f3c3851781 0x12ec04485988857 0x83460b86c3103e) (w 0x7040078287070a 0x1b0c5c0881e8113 0x11a42ba81c1182e 0x14845d180f30112))) (q (q (w 0xa1c1c2842b0382 0xf40238ba5001e 0x30b4448408981ce 0x20d410682111042) (w 0x3c044877f01ea 0xf40238ba51156 0x9fa044c31101ce 0x188404440f5870a)) (q (w 0x225c444893c8113 0xe14291806b1746 0x2840738907114a 0x38a13fc03d1206) (w 0xa4c3ac877f0472 0x2e8c0828889127a 0x241c452838501ea 0x9fc073803d1206))))) (q (q (q (q (w 0xf41c2837681c7 0xf613f80e30a42 0x2224071c3c912d9 0x3c1c281d5127a) (w 0x3c01b803c81eb 0x1f8201ec08901ea 0xfa4179408981e2 0x50420340f1914a)) (q (w 0xf4142838504d6 0xf341b7400f801e 0x94c3be8313023a 0x83c148403d870a) (w 0xf3405440f584a6 0x83e17089848283 0x1194135c0f30fe1 0x6fc1b687d284ff))) (q (q (w 0x47c1c28bb50196 0x9ac28d827f0d4e 0x1bc0df814c8197 0x6340238a1a837f) (w 0x6fc3e980a900e2 0x26844c4825704b6 0x47c1c2851b0196 0x1c613f826b0d4e)) (q (w 0x222065c90304d5 0x2f0441841bf8026 0x1bc362814d0a46 0xe143c983cd0152) (w 0x39c3c3426b8196 0xf2c0df826b050b 0x6fc4868088837f 0x94c2b341bf870a)))) (q (q (q (w 0x148c035844f0f0e 0xa4a135c06f070a 0x20c44d88239064e 0x137c1c280a104d6) (w 0x20e406581bf0232 0xc4c149426b80de 0x128a143c257070a 0x10c441887871782)) (q (w 0xe14143807300d2 0x20c2034c0cb09be 0xa1e3d58bc10c42 0xe14034833d0796) (w 0x32c0df811d0232 0xcf41d7828680d3 0x32c2ae83850d7e 0xa1c13586a4850f))) (q (q (w 0xe1403480a900de 0x1e1a034c1bf023a 0xe14189803d101e 0x474034861d04d7) (w 0x2e32034c1bf0232 0xa120dfc0730a4a 0xa162da8143007a 0x4740d785211769)) (q (w 0x1a41c2814304d6 0x9ae14280110b6a 0x92c142c70f0e99 0x110c32e8659081a) (w 0xc42b18a7b0bbe 0x16742fe84270a0e 0x1cc09d88310f26 0xe141ab8269009e)))))) (q (q (q (q (q (w 0x9ac41c882d0196 0x3dc0738787038e 0xa1e64e89248277 0x5340d78b211022) (w 0x14841358839070a 0x39c3c380f300d2 0xa1a034c13b01ee 0x474590881101e6)) (q (w 0x3dc073878700d2 0x9ac41c813b070a 0x4ee21883de80d3 0x6fa0a6c31b0f65) (w 0x22e403b41af8c42 0x4400d82350516 0xfd465781c302fa 0x2fe20bec38106de))) (q (q (w 0x23a20dfc33d1186 0x9ae09182358a2a 0xa1e3618b9107e9 0xa2e06b810f098d) (w 0x2f7a0c5c18b0ae5 0x62c46c40ef81de 0x312a188c42f0bda 0x12dc28f822b0142)) (q (w 0xc4e07f88108457 0x16b45f143278fbe 0xdde10b8b1286db 0xf2621982a30f05) (w 0x266a1efc4b70b1d 0xd3419343d787ae 0x26c41078b4287d3 0xac0c489f0841f)))) (q (q (q (w 0x103c107843904b6 0xfa4343832f0662 0xe1419e8357102e 0xc9c3fc80cb0c0e) (w 0xc9a0c4c3270d9e 0x1884035420f8d9e 0x137c05082530ed2 0x2e72035c0e70196)) (q (w 0xa4422681e70816 0xcc45c38c508523 0xd2c5ce8b65065e 0x1ac310829087d3) (w 0xc9c2fd80a10a46 0x1cc06584df070a 0x83c3fc81891036 0x12c445f802a80d7))) (q (q (w 0x206c035843904b6 0x1ae3fc83850312 0x19c4015862f018d 0xe1421c850504b6) (w 0x24c4111876880e7 0x19c4015806f018e 0xe1445f402b870a 0x5041b7406f8ff2)) (q (w 0x84412840c7927e 0x47408c80a90ed2 0x1a3c4bb806f018e 0x20943fc83850056) (w 0x1ac412861d00d6 0x1874412402b8ff2 0x1da2037c7f900d6 0x32ac2cd80e712ee))))) (q (q (q (q (w 0x1ac41280730196 0x1fe401582530472 0xbe440d402b80de 0x1ac41287f90056) (w 0x1a842d688e68057 0x1ae26486a70a2a 0x1a842d680eb0ed1 0x2ff40f38c1280df)) (q (w 0x1fe430e80fd00de 0x20543ef8b310c6e 0x26ea037c33d064e 0x1a442658c0b1416) (w 0x27842e540738c3a 0x18dc039806f0d2a 0x1fe430e833d1662 0x92a037c815064e))) (q (q (w 0x13fc26e40c785c2 0x46628588210992 0x31e2ef80c70bc5 0x1cf438481418852) (w 0x81c0f98c590d96 0x144c28583a71232 0x102c0c4c59d0bf6 0x205c3c684b90232)) (q (w 0x142c4108511102a 0xc9c1ab85131036 0xac3e1806f104a 0x14442a887de8233) (w 0x46601587c30232 0x83e12582df191d 0xa4617182d907b5 0xbd431b84b70cf9)))) (q (q (q (w 0x2b241f086b3163e 0x83c2f086570522 0x81c0f986cb0e12 0x10dc2fd859d07d2) (w 0x83e1d38c591882 0xebc059893906f1 0x2b241f083dd060a 0x1f0c19e88150f1a)) (q (w 0xbe638a81190056 0x2bcc40b82d71429 0x83c21c825b05f2 0xe9c3108c591882) (w 0xc9c1ab88170f1a 0xac3e187f9102a 0x2d32107c06f104a 0xcbc04942f98a2a))) (q (q (w 0xf845dc80b30d16 0x2b2453f859d1712 0x1aec61486bf0cbe 0x18fc2a3852b0a5a) (w 0x2eb435986b5163e 0x31043b9875d0e2a 0x24e40b878d18b2 0x2ce11c8a3b04b5)) (q (w 0x83c40d86cf0125 0x1f0c03788250232 0xd5c40a83270056 0x31bc17d89808057) (w 0x205c3c683dd07b6 0x2b8c6378a7e80df 0xac40b878d00de 0xae40a83270d9e))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c037c0f30fbd 0x29aa015c02b0127 0x1eb41f9411988c2 0xc165f587f8841f) (w 0x4144c6898b1035 0x75441983790252 0x1a3434c802b03ae 0x1ab43558a6b0aa6)) (q (w 0x3ac07e87690256 0xcfe19f895e8253 0xdbe412888f1451 0x6407286350231) (w 0xd1c5f5836f0233 0x1a34052436f8056 0x23ec1c088790166 0xf44412896f111e))) (q (q (w 0x21d2052c33d0056 0xe0443c894902be 0x1b0c4bc40b38056 0x257441087ad162e) (w 0x57e015868d0d4e 0x206c2bc857d1829 0x1f0c5dd8ca700d6 0x1e8c09f8383020a)) (q (w 0x150419e802b046e 0x4a42e8406b8ff2 0x29ac079864d0f86 0x4a634a86ab13c2) (w 0x2cc3fc815f00d6 0x1f7c60f86bb014a 0x1da2035c6b1067a 0x132419f80a581fa)))) (q (q (q (w 0x1e8c09f83831776 0x209409482371666 0xac43c87f91516 0x29aa094c33d183e) (w 0xaa40eb89bb196e 0x11e4546413f814a 0x7cc1a485c10d16 0x20944b7859d040e)) (q (w 0x2f4c5998821027e 0x4a4347868d0d4e 0x307c1b7806b0cb2 0x1acc3ef86b1067a) (w 0xc12035c02b0f1a 0x4a601586090bf6 0x2cc3fc86030231 0x4a4412833d183e))) (q (q (w 0x1ae03583470fbe 0x180c40d886f1049 0x249a059c60d0c12 0x297c3dc843113c2) (w 0x21bc00c86110b96 0xde208cc34701ca 0x9cc094c23919be 0xb0c35387c300be)) (q (w 0x158c62f413f8056 0x109c43683590e86 0x17820afc8170a0e 0x1a9c31386250252) (w 0x11ec23b84468253 0x13145e185d0860b 0x7ec5bb89bb147a 0x1dbc09f8a4303ce))))) (q (q (q (q (w 0xc143a186450a52 0x1f0c289805f0252 0x208426486a7174a 0x1e3440d804702be) (w 0x16d431b80b3102e 0x76c59f822c8253 0x186c20c88a10ba6 0xd1c19e81190252)) (q (w 0x12fa08cc6370ff2 0x2c5c2ae85d50cba 0x6ec2a881dc8253 0x140c09441db8d86) (w 0x1d4c32e86ee8253 0x1f0c2888a1d0baa 0x76c09488210586 0x1e3421b83e90d5e))) (q (q (w 0x18fc31b80b3102e 0x4a62ce802b0c72 0xcc45198563154d 0x26c411f8aa31332) (w 0x206c09f840f1042 0x2cc2ce89190252 0x20943ef86390c6e 0x223c19e878d0ff2)) (q (w 0x1f0a094c06b0232 0x25e428782f51842 0x1baa09fc02b0d86 0x250c2738b050baa) (w 0x1afa0eec507162e 0x9cc16a8a790dd6 0x1f0c02f8c21143a 0x143441085d50586)))) (q (q (q (w 0x4fc1ae86af03ba 0xf441ab88170f1a 0x4fe31c863f0056 0x77626485170621) (w 0x139c58285d50ea5 0x7744108b170a06 0x206c1f481db0d5e 0x28fc0948439027e)) (q (w 0x223c31f86390fbe 0x1fe40598119104a 0x18dc01588170f1a 0x2a6c40e40b380d6) (w 0x161c23e85430336 0x197433e84a50b06 0x2c5c2ae86570c4a 0x293a08cc50b0c6e))) (q (q (w 0x1a9c43c41298d86 0x4a43ef81191042 0x3c3e186370c42 0xf4447d838110aa) (w 0x21e43ef41198056 0x5f2094c6a70056 0x29ec2da86c30472 0x2084213815f1782)) (q (w 0x46440d86010252 0x3c47d838110aa 0xd1c1e8806b0166 0xf04015406b8056) (w 0x1eb2015c32700d6 0x1b0c1f883ef0362 0x2ce3068aa880d7 0x237208cca671505)))))) (q (q (q (q (q (w 0x1eb450041298c06 0x155c0f18594827f 0x5f61d7815f8d7e 0x24a0f1c6c31029) (w 0x22cc40940938a26 0x6943ef423f8056 0x69601588130d9e 0x1a842d682eb0ed1)) (q (w 0x1084265889913c2 0x155c5018c1e860b 0xc1434987df121e 0x245440843059376) (w 0xac40981e706ee 0x243c27786a08623 0x29aa1b7c4c90d5a 0xd0c567836f0c9a))) (q (q (w 0x3ac3b483110b5a 0x6844108b4d01fa 0xac40983050fbe 0x16cc1dd8a888623) (w 0x16c196834d074e 0x339c09881331022 0x24c3ef878d01fe 0x20840158813021e)) (q (w 0x1bc3e1831105f2 0xd0c350406f860a 0x14b435a43058b5a 0x1c2c36a43118d16) (w 0xa940d2842c86df 0x8f43658a930e7a 0xb145d7804915c2 0x1fe444789ff00be)))) (q (q (q (w 0x181c04988170f1a 0xac409832d166a 0x30a44db423d904a 0x245409b81f30afe) (w 0x204c1968b35102e 0x2ad45d342c58056 0x24e04982c486ef 0x1a2c2e18a0d0dd9)) (q (w 0xb163588545156a 0xcb459a805b1645 0x1ac431f874c87eb 0x196435d4407981e) (w 0x1514206c57d11de 0x167434584c5080e 0x1b6404a870d049a 0x4c4431895505be))) (q (q (w 0x2449081070e0a 0xb12215c32d0a1a 0x270a162c5430d5e 0x1b2c0498501048e) (w 0x1b6437383f50ef2 0x160c61486bf0d76 0x175431f849903a6 0xd741628c0f0d62)) (q (w 0x143459a86070342 0x8f4134842b065a 0x205c01588130b6a 0x15422140938f1a) (w 0x10b419986cd154e 0x197439f892106be 0x156c35e874705c2 0x181c0d08a790776))))) (q (q (q (q (w 0x61c5b840558a1a 0xac48a8812830f 0x8f62da8269111e 0x9e2088027026d) (w 0x42c0b8856102f1 0x155c082889286bf 0x9141da86bf06ca 0x10ae1ec88b287eb)) (q (w 0x1c443658b9b0535 0x28140b986e70daa 0x2eca14dc32d1386 0x147c30a444d96ae) (w 0x13242d489d288bf 0x1134459832688cb 0x1d1a226c02b1026 0x1ad45bd85b9199a))) (q (q (w 0x1acc31c863f0696 0x466365811888d7 0x30420eec5a903b9 0x188433d4477821e) (w 0x13243f9447b91f6 0x8fe11f83268927 0x7b41b1804b10ed 0x2fa43658b1d05c6)) (q (w 0x29f449084290e7a 0xd8e30482450bfe 0x6560ca83bd06bd 0x327a0f1c44d03c5) (w 0x106444d88a912e6 0x209430d835f8992 0x2d5c40887df047a 0xd7c3ef423d8ff2)))) (q (q (q (w 0x2fec43d435f8c42 0x29ac31f86ab1846 0x1e342a085530d62 0x204c2268815102e) (w 0x2f143da44978056 0x128e3558c2310f6 0x125c251841b1699 0x2cd447d881703ba)) (q (w 0xac4098313065a 0x3cc3e1835f104a 0x113440a823d0fbe 0xf0c46041e383c6) (w 0x55c60f856f079e 0x78c23686ad121e 0x113440a823d0fbe 0xd0c1a280a483c7))) (q (q (w 0xe741548768814b 0x22a453586ab1666 0x8f60528c1f01fa 0x1f7c05281e307ca) (w 0x1fe2052c44d102a 0x2942328a090896 0x1f7c01588130626 0x113440a83af0eca)) (q (w 0x29628b87df047a 0x208411f81a51021 0x2a4a052cb57014a 0x1d9403541a5959a) (w 0x3cc134838f0156 0x2054193802b068e 0x1aa0f1c7df089a 0x325c0f18a83075e))))))) (q (q (q (q (q (q (w 0x1f0c40b8269071e 0x204c196834701e6 0x113440a83270056 0xd0c64241e38fbe) (w 0x2ccc3b4823d8d56 0x294211fc6ab0fbe 0x1d9435f85150aae 0x1b0c1368017075e)) (q (w 0x113440a81bb0056 0x78c3fc87df0aa2 0x1bc07e823e802f 0x1be3ef80a51036) (w 0x3cc3e180931049 0xc9c3ef80a51036 0x1243fc4093802e 0x174430e801903ce))) (q (q (w 0x3cc3e1864712e6 0x10842d5802b1026 0x154c2a68a6b047e 0x29440d87df00de) (w 0x7442d3406f8126 0x1bb43458b0f0bb6 0x1af42ad82e10db2 0x2ac083810b0d7e)) (q (w 0x1d944d98a0506c2 0x24c2da806f075e 0x1f0c193832d002e 0xac409878d01e6) (w 0x5e3ef844d102a 0x20d2015c6a7067d 0xdb202bc82900ae 0x183c09d406f8422)))) (q (q (q (w 0x24e2d7825d0872 0x6e2052c0cf0979 0xb7c12540cf8356 0x6ae1718c068277) (w 0x1f520dcc55b0d75 0x145446c41d18a2a 0x130408688ee83c7 0x8fe2138b8909da)) (q (w 0x16c22280b90269 0xfec5af84128173 0xaa6082883a8497 0x1b5210fc269043d) (w 0x30a43a9431388ba 0xc7c00b432783a6 0xf3e42b801686bf 0x104e61481d30dcd))) (q (q (w 0x2fca222c5650d7d 0x15443f0444b8732 0x2ecc492444d8a22 0x20e43f0844b002e) (w 0x142c41a844d093a 0x1f82225c5131062 0x144c418851103b6 0xefa226c44b1056)) (q (w 0x20c222ec74d0e5e 0x12a2236c8390c0e 0xf7454d86430a56 0x1acc35f88eb0d6a) (w 0x20ac41683a9076a 0x123416844978f22 0xa7c2fa85550916 0x40407684d704f2))))) (q (q (q (q (w 0x128e4a580a884f3 0x324253c93d04cd 0x32625e85670136 0x102210ec21d002d) (w 0xe5c20244a98b5e 0x5a256c01f002a 0x10c41734215842a 0xb9e30985b10b52)) (q (w 0x1a0c2ca856b0f59 0x29d2258c6c3148a 0x55c0b4871300fe 0x12fe35681bb0a96) (w 0x5a263c4b70c09 0x2a6c0bc44cf8cc2 0x15841de8b0902e2 0x3f4075877482e3))) (q (q (w 0x135e30e8b3c82f3 0x29ca271c0691051 0xa0c1c844e78a92 0xa7c5118a2f06d6) (w 0x13a6327801686d7 0xa04218862f06d9 0x78a277c4c9099a 0x227452b44f58d4e)) (q (w 0x152e27f88db0142 0x7a22aacaab0d65 0x2bea2acc5550c82 0x159e30e88af12a2) (w 0x1f642b388b30f89 0x27e45a645678ab2 0x27722a5c4ff0a96 0x48c52c87cd0422)))) (q (q (q (w 0x1a9c46c88e90ad2 0x1f3c46d80470a1a 0x13fc20c8421083e 0x15343df45738c3a) (w 0x15cc2a5457994b2 0x2aac12785670f8e 0x236a2a5c5590fb2 0x13fc5a684dd0ce6)) (q (w 0x15a45218a588ab3 0x1f1c44f86a711b2 0x11c28684c907ea 0x108420f87cf11b6) (w 0x18dc2a085590832 0x13fc55586b30d6a 0xfd6127854b0f82 0x1f6448c8a1306e1))) (q (q (w 0xfa421d8a7a86e3 0x3fc3e283a7028a 0x180c3c085bf0f7e 0xfd41b887c10fb2) (w 0x5162aa824f0a96 0x2a2127c92d002d 0x18745f843719192 0x40457d836d04a6)) (q (w 0x226a129c37d0442 0x3204458436d8a3e 0xd440f3820113ba 0x13741a68331065e) (w 0x44c37b8af68403 0x13b463083b901ae 0x202c21386bf1712 0x14540e884310f4e)))))) (q (q (q (q (q (w 0x1f141b687cf0402 0x1f2c039861d04a6 0x2e1435a85410f02 0x190c31b89250fb2) (w 0xd5c1d481450d66 0x2b3c5c14073867a 0x111c0b6840b03ce 0x15041b687cf0c1a)) (q (w 0x24943ec86370d6a 0xee40d987bf05fa 0x26ac359878115fe 0x51436083a915ea) (w 0x1ee45c487ce82db 0x133445087d50862 0x14b40b6869b0992 0x1cc3e08af10a56))) (q (q (w 0x1acc31b86b50f96 0xea40a289250fb2 0x2c641d881a280e7 0xea403987c7076a) (w 0xedc50a40738f02 0x1cc0f4414597ae 0x2d640cb83e080e7 0x7a40b6c1451422)) (q (w 0x2aac03987810f96 0x26c05181c480e7 0x65e03987c88147 0x9c20d1c1ab0dd5) (w 0x7a20d9c2bb056e 0x1f1445987c50756 0x330400b41d192a6 0x31145568b368403)))) (q (q (q (w 0xaee29586ba84a7 0xec623e85a30e86 0xec453282ff0625 0x1ad4359825305ae) (w 0x16943db810f0216 0x17fc45188d30bca 0x180c4908c390252 0x6ec3fa42ff848a)) (q (w 0xbd41d786c307e6 0x234c08785e504a6 0x21cc09485a50f6e 0x180c45182451242) (w 0x266c214431390ba 0xec62888a310e7e 0x4b404a8717087d 0xb5c18983b10336))) (q (q (w 0x43c085825307a6 0x234c2f285a50b46 0x1edc49081291146 0x91430185ff10e6) (w 0x2b9a096c1d105fe 0x2dc4cd42ff812a 0xc4c1eb82fe8627 0x42c020860314ca)) (q (w 0x14c57243b185ae 0x1cf43a086cb0db2 0xb5c08583b10852 0x180c122804104a6) (w 0x132447088928217 0x13fc17b84ff11b6 0x4142d284250216 0x30e409485e51146))))) (q (q (q (q (w 0x180c134892111a6 0x42e0e8812d048a 0x914301810f11a5 0x2f92085c1d10216) (w 0x3cc3fa412d958e 0x313a0e8c5ff0216 0x1fc2129c10b01f2 0x22cc12942f7985e)) (q (w 0x155c14e84a284a7 0x42c0da8b0d0d76 0xebc12288d3020a 0xc7c16686031146) (w 0x1dea1d8c1d10c9e 0xa7c54283d381ce 0x2b418f82cd0762 0x193c094859b0216))) (q (q (w 0xbfa18fc01703a2 0xec6138804b05ae 0x1041d881e7063d 0x228c12288d302e6) (w 0x313c085431f8c06 0x30fa1ebc31f03ea 0x1e3a1fac8ff0712 0x42c1eb83f512fa)) (q (w 0x74606981e703a2 0x4540e880f70215 0x10461c810b0256 0x1a1c122860311a6) (w 0xc7c0fb81290b4a 0x1b7405a8062822b 0x157c08884e50d96 0x42c09581f7022a)))) (q (q (q (w 0x234c02085e51872 0xc7c4a381290b4a 0x18e301824504a6 0x2a0421e854508fd) (w 0x6e435d84290e9a 0xad436c87410342 0x9c402582d7056e 0x94c18f894700c6)) (q (w 0x5cc02085e51872 0x180c451824511a6 0x228c1da81290b46 0x180c451404b8c06) (w 0x24540f3882280c7 0x224443e80f9106a 0x42c286859b0bfe 0x2d602585030252))) (q (q (w 0x2332088c885002d 0x13fc05a811591c2 0x109c2f2404b8096 0x4a641a8831016b) (w 0x42c42e88f5118d 0x13442e86c30096 0x312c50485ff075e 0x12c0858525096e)) (q (w 0x1b0c5aa885282e7 0x7445838a0883a3 0x2d402688530382 0x42c0258603048a) (w 0x231a0b9c20102e6 0xe9c42c81c10d86 0x42c50483af1166 0x5cc66080170096)))))))) (q (q (q (q (q (q (q (w 0xe2403541738142 0x42c02588a3075e 0xed442c41d18c06 0x20d430188a303a2) (w 0x63403541f782e6 0x1b0c25b80210aea 0x12dc26380210a5e 0xe242ff887f0a4a)) (q (w 0x180c12281f7016a 0x12c361810b0382 0x842ff88388043 0x9bc094402182e6) (w 0x180c01081d10253 0x284025810b048a 0x180c094402182e6 0x284025810b048a))) (q (q (w 0x12c115412982e6 0xed403141298252 0x180c12280b510a6 0x2d601081f70252) (w 0x18c2ff8c1d10b9 0x861ab8021016a 0x452031c551114d 0x42c02580210a36)) (q (w 0x1efc08787f08043 0x33b42a28af88097 0xff420085e2816b 0x45622687c48217) (w 0x155c2b6813f0d7d 0x18c00b41298d86 0x20f406587fe80c7 0x5ce0fe8918827f)))) (q (q (q (w 0x5d20c6c61f11a9 0xb8c502417582ee 0xe420141d185c2 0x7de2648b4d01ce) (w 0x7da100c29d002d 0x108c00b41f78a32 0x18dc605836c84a7 0x106435a86b30a82)) (q (w 0x2de4212814684df 0x251c15986b284e3 0xa7602f80b304ea 0xd6a15ac0591589) (w 0x2314165810514da 0xb2e18e8016856f 0x5a10cc219002d 0x8a400b431b8636))) (q (q (w 0x84e10980168453 0x5a106c20d002d 0x194400b421b8436 0xc7e3248016863b) (w 0x5a169c2d3002d 0x194c00b42cd859a 0x20e041801686db 0x5a167c2cf002d)) (q (w 0xab444642d185a2 0x21e156808687af 0x8c2116c2ad0459 0xc5c00b4231855a) (w 0xa7e14f8016862f 0x5a040c081002d 0xc3400b43f58c96 0xb061608016861b))))) (q (q (q (q (w 0x5a163c2c7002d 0x1fc00b407d80fa 0x108e49a801680ff 0x5a21dc94d002d) (w 0xc3c00b443f942e 0x11361568632861f 0x5a23fc9cf002d 0x287c00b44a3905e)) (q (w 0x14965248016898f 0x5a297c841002d 0x231c00b454b908e 0x15665c980168aab) (w 0xbaa2afcbd9002d 0x1d7c00b42eb855a 0x15ce51180168acf 0x5a150c2a1002d))) (q (q (w 0xd9c00b45758caa 0xe661cc801686cf 0x5a2c7c7e9002d 0x250400b45a58c32) (w 0x175e15686ce8b4f 0x2eca2ecc91b002d 0x298400b45db855a 0x89e11380168be7)) (q (w 0x5a190c321002d 0x165c00b45fd92ae 0x18164ed80168b2f 0x5a307ca6f002d) (w 0x2c5400b4613986a 0x186635480168c2b 0x5a311c623002d 0x95400b449f893e)))) (q (q (q (w 0x189e48b801684ab 0x5a033c067002d 0xab452f46299482 0xab615685348c57) (w 0x5a176c2ed002d 0x251400b430b8616 0x18ce5db80168a6b 0x5a324ca85002d)) (q (w 0x2ffc00b464b9322 0x193e5be80168c9b 0x5a328cb95002d 0x9e400b414d829a) (w 0x12fe25f801684f3 0x5a26bc4d7002d 0x122c26e401786d6 0xa7c168436b890e))) (q (q (w 0x22f463384870912 0x24a2243c69709ba 0x12543e64653853e 0xe5e1cb80150cab) (w 0x1a5c08085350501 0x199e313889a8cc3 0xe5a338c19b14cd 0x2dc5cc4397803e)) (q (w 0x16741ed83dd173e 0x129c14940b78bf6 0xfc44d481bc8527 0x6f4194876487e3) (w 0xea465141bd87e2 0x129e4e8867c87e3 0x19ce3b281c3104d 0x1a161e8832d0ea9)))))) (q (q (q (q (q (w 0x22b2348cc59163d 0x266c09b888300b6 0xcc081469385ae 0x1a9634983dc8067) (w 0x18741c0802f050d 0x7bc54c402f864a 0x91413041ef970a 0xdd2143c60906c6)) (q (w 0x4421b1c3250702 0x8ec04e4111842a 0x11453e87b6813b 0x120c05584bc8477) (w 0x69c17f43758d02 0x19341a982788d53 0x15042a78c250fc2 0x1b1661486ea84f3))) (q (q (w 0x272367cbcd0ab6 0x1d1c4588af9147a 0x1e143f385d50d9e 0xec204ec35703fa) (w 0x1a1454181711526 0x8cc011809d0eaa 0x303c50e82d303ae 0x131c3048511052e)) (q (w 0x2ebc60987e506be 0x309413c834703fa 0x150423887850fce 0x16d42a7848b091a) (w 0x7dc3f8409d84d2 0x10ec2b987550342 0x7041e886ad0a66 0x229410083c30736)))) (q (q (q (w 0x179c33e41718756 0x6f402385e901e2 0x46c27e814b0a3a 0x13ec3aa81a10fe2) (w 0xc740c3868d090a 0x152c070839d0b1e 0x5c40ae834501be 0x6b410083c30736)) (q (w 0xd7c1e881c1114a 0x1a342b940e18756 0x146407b84f70ef6 0x60c03a87f10992) (w 0x1d54478815d078a 0xf441d580e10946 0x46e18e87ee81e3 0x1f72078c0db01e1))) (q (q (w 0x11944498245110e 0x1d43f8814b8a32 0x28141b08239020a 0x128c3aa8685075e) (w 0x14e41e883ab01c2 0x1dea0b8c0f10a76 0x56c0b8857301ee 0x3c61d580f10d5a)) (q (w 0xa7c0b8c0f707a5 0x3c607883ab0736 0x1fc42ab84c90295 0x8e408280750d7e) (w 0x1a141d78a0506c2 0xeac07084a30eaa 0xb2070c0f107a2 0x16742e0840b14a6))))) (q (q (q (q (w 0xb659284930bf6 0xcc078c60f06e1 0x15cc0ac815b10a2 0x15bc078414b8d5a) (w 0xe7c52682c71132 0x28a40f3814b0736 0xb428b87eb0c0e 0xd5c057838f0fe2)) (q (w 0x1ab427487f5068e 0x132c337866b07da 0x150418f831d0fde 0x18dc07086c30d62) (w 0xb61d5835f07e6 0xe04057cb8b0fb9 0xf441f6802d0eaa 0x13a43fa863706be))) (q (q (w 0x19ac2af402d8756 0x1f741c080f187de 0x10ec42880a91716 0x18dc1af823712d6) (w 0x1ab42b984e90fea 0xeac18f831d0fde 0x3c61af80f08297 0x4c40f981ab136d)) (q (w 0x14dc4b7859d11c6 0x12a0acc5110bf2 0x17ac4e1820b09fa 0x1a04033823904ce) (w 0x33407883eb02b2 0x239429c81c50156 0x18dc3f3835f02f6 0xf443aa86ad0ae6)))) (q (q (q (w 0x1fd40a58685166a 0xb40c884cb09d2 0xc743f780e10f7e 0x13f20adc3ab063e) (w 0x195c2f5804b11c2 0x8e413386811386 0x3c4033812707d6 0x15cc1af8099019a)) (q (w 0xf440a587550d5a 0x38401684cb0022 0xeac18f831d0fde 0x14fa033c15b10ea) (w 0x1fbc3568637119e 0x3c61d5831f063a 0x714055815900cd 0x1f9c0ad80f10302))) (q (q (w 0x2cd41e887550c6e 0x13a43fa814b0d0a 0x1efc01681910996 0xc7c18e87ef01c2) (w 0xb407080a30756 0x2e44019860e80cf 0x3841a3821b00ce 0x46008802d0756)) (q (w 0x13a43fa8637015d 0x22641cf402d8756 0x15cc016801110a2 0xc7c18e87ef0d5a) (w 0x126420940118756 0x28f428885d50e96 0x91c32f402d8e8e 0x1b2c37587770536))))))) (q (q (q (q (w 0xb8c20981d3012a 0xb45e6855b0372 0x1af2016c5110baa 0x1104216865d0356) (w 0x66c2bf806515f2 0x4cc370873d0826 0x35c203874b0262 0x16fc34584c3098a)) (q (w 0x2ebc1a785b90b7a 0xeac2ea802d0662 0x18e435787850fce 0xbfa032c5110c7e) (w 0x12ac0598c2105aa 0x41c368837680cf 0x33b43aa854500ea 0x1940f983810d62))) (q (q (w 0x17f431087f5052a 0xd7c3c287e707a2 0x4c41a481e70756 0x144409b8025009e) (w 0xb92051c0e10f7e 0xa640e483bb0cb6 0x1b6436981170612 0x1ba437b87190dae)) (q (w 0x1b1a057c0d70dda 0x1d52078c1cd156a 0x1a2c07881071102 0x1f9c1e887f1015e) (w 0x2be08282690f0a 0x6842ae86c51285 0x2bc2a18ba881e3 0x1fac512805b01e2)))) (q (q (q (w 0x4c409b80250146 0x14443c283ab07a2 0x28e1a480e10f7e 0x21a2057c29f0ef5) (w 0xc341f740f189ca 0xe0c1e788a5078e 0xf0450487e2822f 0x3844594127875e)) (q (w 0x566129877a8297 0x16a40adc0750fe1 0x606070867482f7 0x23aa0c1c4c91329) (w 0x56c3f141ad85fa 0x1fac21983c90546 0x12542548c2103aa 0xd543df810103ce))) (w 0xbf419c80f901da 0x2b7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(6,9866284677846362649636611053864856330289438392326),(7,106115154387097),(8,8744625990130484092981),(10,128657491853445),(11,340323411561676794965047863960745201041452),(12,15638241382),(14,1053962173263708200),(15,128657491853475),(16,60480052191273),(19,97926238358055094761816089),(21,9224403479381037998243),(22,9683574666994603658470267234327174506482392678404),(23,567036991404983894360278106208),(24,55617339674526364304334921),(25,810733705035399309),(26,125357748953229),(28,120960776290437),(30,8560320675132556468377),(35,13423403111),(36,3800358072196287201305),(37,963856092365250583),(38,4362526773),(42,144296507045553656205326592070849537376262),(43,963870387895803956),(48,5354813653491273922465216791248900),(49,118757792677932),(50,3164325799627180700919300337377284),(51,16118532504828590916540500399706284038),(52,6752319071829623316532),(53,106115624271968),(54,999917878962077879),(55,125907571646627),(56,824251650809790550),(57,10201079832),(58,10469695543),(59,900803498022609028),(62,79724056453164),(63,86321394720812),(64,86321126219820),(65,112710479093804),(66,108312365498509),(67,918813498284212269),(68,98966919389236),(73,1071974371340607590),(74,1823983139865886726),(75,819747502366670951),(78,8154384204271918063641),(79,131407344418919),(80,14362927207),(81,3914923524389736758424289679769630),(82,633897239908289924001361887329),(83,3726571092053426774041),(84,11678236816),(86,12885426217),(87,770201307986296876),(88,237711086272214958134509355014),(89,328785315336847385),(90,386269937165314884676901650448),(91,752698677451901354793912148005),(92,31435318265738588806365201),(94,29319144566479895058849804),(98,1067481769849749549),(99,727940178971584252433408524322),(100,38551851406509712621966464366888673377),(101,100616656592982),(103,95668317429856),(104,12953501750),(110,16778772627),(112,869280500257628213),(113,7121271975399778410649),(114,15369789542),(119,1108014715043725414),(120,1927004719781755639414248110702596),(122,70124486763725866201800840),(132,215421515808933400127878594564),(133,57181517406246),(136,1031444174589943852),(137,10256632915856673923090),(138,98966247776308),(139,1153027619761102892),(140,10967246621560153466009999684698947588),(141,1067481769178267692),(144,74356059178275094559613072),(147,7121303485749534302249),(148,1004420927356928096),(150,39216871107052722036145141128234147848),(151,3283813212085119524889),(156,12215132311),(157,10846969271807239315490),(158,33551602663442038795665414),(159,7084238822330750910504),(160,54172004114181457039098139679637438498),(161,1049437680566042676),(162,36288246284335),(163,70125002907716676024197145),(164,1062975417483559014),(165,869280500257579061),(166,7416419872882415575084),(172,71333301871337110288498732),(173,55617266126245246219427881),(175,77379369892028441565069374),(177,77378373754329411197542422),(179,396343707391172625),(182,3578965623613214269446),(184,10872914073),(185,463926291520200745),(186,52230493741087),(188,125355198488676),(189,135800155848759),(190,9445723863773003120736),(191,101167351996575),(192,85772175122485),(193,118210990096486),(195,14966546529),(196,140213118480176266029821571869199432884230),(197,122610177466465),(198,125907571646617),(202,53330005188633),(203,12886147096),(207,3579082729848245305361),(208,6510272567),(209,2109625644048910559983458307932166),(210,141574247481332407117613531112983203299344),(211,436900846807425041),(213,468430992672546863),(214,292766964819271721),(215,905332388095271008),(216,106113677910112),(217,4021858615968053665830),(220,7382769755),(221,106113677893728),(223,7121298997548439355544),(224,106113677860960),(225,106113677795424),(226,5940563246247708852321),(232,61026586763311),(233,436900847076179985),(236,9076653869361651818659),(237,110513871888480),(238,981902929756471393),(240,32988905971753),(241,1108007568553853024),(244,10200907800),(247,240180317111235419077429215236),(251,120960708788377),(256,11745452076),(262,92919806844972),(263,1153027620230922398),(265,99516876611628),(266,125905155678252),(268,99517145063468),(269,92919806599212),(270,125905424130092),(271,101167217844380),(274,869295345543512104),(275,125906430894124),(276,125905155432492),(277,1031441975902380128),(278,6641584561993418833965),(279,12886253632),(280,8412471993069535789101),(282,1108003719121911904),(285,1026877343580626951),(286,15772139683),(287,1182079707477508471090761952156408778940612614),(288,2150187985865420790925484179734569),(293,3911160153072286081028),(294,10847144907794660253730),(295,101167217795116),(296,1017909734395904163),(297,1062949029674246188),(298,92919672127532),(300,463925193955016791),(301,100616656707686),(302,100616522457190),(303,100617059360870),(304,3837377653436489867269),(305,783718705347731559),(306,9076870068534930620518),(309,9076766467048917327968),(310,869299193029853280),(311,1044961021121003580),(312,70121461069804129007099929),(315,14610114067294798987270),(319,855784545856987222),(320,14161297540),(322,1328620170230988866),(323,2089338279058619450611052665053190),(324,8597047531194147020952),(325,14647120164125271072791),(328,61027257909295),(329,574459795531526292528778248295),(334,3837251554846148182041),(335,11476951084),(336,1058471818325942316),(338,3837359656632313913361),(340,5571353611107091816465),(341,9076870068534930358374),(342,70730204146705235390537773),(346,3837125451857222901777),(347,549710667369536414716009046057),(349,7382736987),(351,7248191533),(352,97318255829036),(353,118210453495961),(354,1159776240518604388429977401677748858783842308),(355,130303604662316),(356,3837377668281373466665),(357,106114751537196),(358,1062946280492531756),(359,1062946280492335148),(360,1062942981554798636),(361,1062946280089681964),(371,1058473469204021350),(372,12013568054),(373,14698045485),(374,9445764386822726950956),(375,499933647189983279),(376,6641512467009475428400),(379,963880281889890375),(380,120960709066848),(383,19344621101943064459608070),(385,31435871632023757810442248),(386,1126035162142490787),(389,97318121750572),(391,11879563308),(392,53882177159218),(393,3246955746686465679377),(395,106114751733804),(396,9076843043634604195911),(397,11879653420),(398,15906480172),(399,15906725932),(400,9224434986983156326444),(401,70125113998062017867710609),(403,17614238570642225454478464715552178182),(415,9224480048271284691107),(428,4021858630813608386630),(429,3837386676579804274711),(430,30528955942418747023073286),(431,12953460780),(433,7121267464099274096665),(435,1062946280425168940),(437,130306625126605),(438,130307497500716),(439,1328587180855132166),(441,4989948188904125261088249311592598),(442,77380034150460429452451857),(458,436885451295793158),(459,1053962173263577153),(460,10940031020),(461,12752076954),(464,1805968741356404742),(473,240180317295711867015256023046),(491,6420237143906712584237),(495,9445732885817342894176),(499,55314591935973572918042697),(500,31435797876575409948360710),(504,14647012067838475476998),(506,130307900350508),(508,89070240825411),(513,108312768168068),(514,109412279795844),(515,1837524179479117890),(516,124805442584708),(518,140212453947362484370571764878481408786438),(519,3837377684774920298501),(520,1459208065542299652),(521,118478309413972907187748870),(522,100067035111527),(523,125909249663177),(525,128657491828933),(526,8707894637617837539461),(529,1031425481080111148),(532,179226167279687),(533,292764215906017313),(534,179227241136199),(535,118210990497894),(536,14362935495),(537,15638012006),(538,128108474212454),(540,16577388646),(541,137451235827756),(543,129205368447020),(546,5838979103),(549,810696865556627481),(550,131403116462125),(552,8634067138275356328137),(557,1824016129241743426),(558,2150158270166174264548588851150878),(559,125908779868256),(560,1053969871523299533),(562,7969961769841665171509),(563,468429892825489444),(564,120407396073604),(565,3726539573453641891846),(566,1026930678283706420),(567,1049464070926041191),(571,3800421122591875735577),(573,77380034168475377247715372),(575,792726454089646124),(577,1153052362061488304),(579,621516629999257649716453998636),(586,729663412841750553),(587,864790088193048621),(588,2150185511194969061083761239703556),(589,2089338275129389171431023705268230),(590,125908847091913),(591,15771418668),(592,1108009768114151602),(595,71335183677962445737296046),(596,124804368728166),(598,128657491853511),(599,1513262256791060496),(600,584377824357790933357278576736),(601,14027432032),(602,609131789255712101706524459154),(603,14027399264),(604,118210989703264),(605,14026940512),(606,941364485729419361),(607,986394431803097132),(615,125907571097644),(616,999917878961954963),(617,1126035161941237907),(619,1112518865701904428),(624,441404996123508759),(625,6641589058989466239028),(627,8634071634175985451060),(628,15906676780),(631,609135718117002341121772257382),(634,999917328065290336),(640,1648378493828644910),(642,128108473950310),(647,140750441865369),(650,14564384864),(653,119311441272928),(655,14564270176),(656,14563876960),(658,77682191642742457229213740),(659,977398780306587745),(663,106114751643692),(666,1126019765556764716),(667,15637749862),(670,1108009767845380251),(676,14832853088),(677,981896881704689708),(679,14832738400),(680,14832345184),(682,1153027620230922284),(684,923330843350638636),(691,125907840032812),(692,122610245099616),(693,122610244640864),(694,122609976205408),(696,122610177982561),(697,137451705491500),(698,8560081976655522865196),(699,17248551009),(700,1053963822531018776),(709,141302211158112),(710,65591937322412338755010656),(712,8191345279406278180960),(713,9445732885817342558304),(714,9445732885816805687392),(715,125907236102188),(716,9445723876418527690848),(722,125905423613996),(723,1044961021389996076),(724,16577650790),(727,15235047526),(728,16040943718),(729,391847256133115929),(746,53332488683551),(747,105557210341421),(748,981896879490097196),(749,98960409075757),(756,16040452198),(758,7969961829224621981798),(759,125907571605606),(760,109962437927015),(761,100617462030380),(762,121510733103236),(763,1071984266945257574),(766,125907571646508),(767,495452590638030889),(770,1058473471150161964),(773,1472735358306844738),(776,129757741351014),(777,9445764404414980104236),(778,1153027619828269100),(779,1062977070777794662),(780,9445804952204318916652),(785,125906228920364),(787,1031440324151509036),(788,1062975417483051052),(789,810740302977589293),(791,74357387276285060783947878),(793,824258248953348140),(794,8671014675663201566822),(804,1062975421308510252),(805,9445795929614049419308),(806,101167217737772),(807,9445602261634254635052),(808,9445804952206936621100),(809,75565907308060815123431468),(810,729666712316706881),(815,1648378493627318318),(816,981900729391661100),(818,94019519832167),(819,69219120713217983892193324),(822,3557138468),(824,118478309274340974083121158),(825,1153027620298227808),(826,105563585749045),(834,106115086327859),(840,30528955910892999875665926),(841,217899512134945349225232408582),(849,9224403476630446874726),(850,1785032804014341061554635765129222),(852,1967626490880327118079514537869318),(859,55531847393340),(864,35738289020969),(865,17248559200),(868,1751958535203815490),(869,14499438098204019703812),(870,14647012050793696116740),(871,29319808721336237604077574),(873,1806001730732261442),(874,1783450743219552262),(876,1841997538375368710),(877,21762362033678585266511876),(879,3252489),(880,3350793),(882,1751925545827958790),(883,1765436344710070278),(885,19345137646807024857645062),(886,1837518131762454546),(893,540385181999502115706661357786036221034500),(896,3252517),(897,3285285),(899,3350821),(903,3350823),(910,3219773),(914,3350845),(915,3187007),(916,4161151023),(918,262472003526792244405626601478),(920,89070240825351),(922,1769956439830863876),(923,3252549),(925,3187015),(927,3252551),(931,1783483732595408962),(932,3911142140323983622210),(933,1769972933713297474),(934,1837526928123854914),(936,2760999),(937,144295842330126384568544899230639667150854),(938,12214337590),(939,1058442680797257772),(940,900808995714924616),(944,1071982617677865062),(945,262474119479081024725367406622),(946,12953575568),(947,262472306053458114634186244126),(949,756693807639068712),(952,1826878),(957,89070912028804),(959,963859390498111574),(961,7896035226495378194534),(963,810737003167514676),(967,864780198695960640),(969,828762947690086502),(971,3984965150914137309189),(973,968384433085423718),(975,819744202422255670),(979,1031433178601300070),(980,8052359276101417171417487135260676),(981,7010587004609315938406),(982,12953460894),(983,529870376669163829950157144080),(984,9076870068531105128550),(988,8707894635969509474406),(989,7010587004609315913830),(990,64684910749630317695008790),(1003,1031423831544365080),(1005,3579091737045285150737),(1015,128657491853468),(1025,148380726074053605918843234574035759185924),(1027,74355948493304303560368272),(1030,1026913077574344741),(1036,1022438076188999831),(1039,106115691372688),(1041,125909249630372),(1051,869295895434543206),(1053,3579091737044815364113),(1058,3800421132487614677033),(1060,31435650374687562276347921),(1064,120407396147332),(1069,7416415369282788204646),(1071,1017922379719188582),(1073,34088551882774),(1075,1026913084486623269),(1076,212945636025510547506212257796),(1079,129757741654118),(1080,3557138473),(1082,16577446042),(1093,1031432627436093586),(1097,8191327264458147430550),(1101,1031445275444134089),(1102,117657945514073),(1104,129757741859017),(1106,106114550341785),(1110,14811038588914364519153670),(1111,1941564),(1112,262470491963644302907209203716),(1113,4026982453),(1114,468429893160771625),(1115,486445391383207977),(1117,436884902144081945),(1118,990910679371653282),(1121,74658179952714309864571032),(1122,463904850171019305),(1125,4362510386),(1127,1810540),(1128,1049448671051579432),(1133,117661167190105),(1135,1108007568621101206),(1136,1826926),(1138,100065961246871),(1139,990910679371497629),(1140,1108004270018969750),(1142,108312969625746),(1143,262470491963644309505084358662),(1145,8781713156154108223584),(1148,1031440325292630162),(1150,9224335911640584355991),(1151,125906430894243),(1152,9224480051020600803506),(1153,118209782292633),(1154,240186966424658279866619338758),(1156,436884901003075609),(1157,396351403905458184),(1160,1053962173263970376),(1161,1031445275041407129),(1162,3691421732),(1164,56631627382820),(1166,1044961022799585444),(1167,56631627194404),(1168,30239120105491),(1169,98966986522776),(1171,1126024166086426726),(1173,1044949474571313261),(1175,7010587004609114587238),(1179,100065826226228),(1180,680091924392255496),(1181,1107991623554752662),(1185,6510272574),(1188,869299194036560032),(1191,8375677594010597507222),(1192,1062977070777671843),(1194,436889297707253777),(1197,70124745022643749386526856),(1200,3837319124235667931153),(1201,810738653106208914),(1202,257520544789345295033002434584),(1203,10846928735012479344649),(1204,35738288791561),(1207,59380540940324),(1208,18112881600839644942529369742768226310),(1209,129208187396292),(1210,7248289837),(1211,1044961022799323269),(1212,9445602264932790018144),(1213,1031445275444134093),(1215,29140413947940),(1216,119685464129957286161620998),(1217,7010564482212260143250),(1218,163424407381515613989675089924),(1219,3691397127),(1221,40134926082070),(1223,1126006021661343888),(1225,13758644381),(1227,11073396786),(1229,396356902134743065),(1230,55529364168745),(1231,3579096243397449687062),(1233,1071965574308085862),(1234,15771918490),(1238,60480052568134),(1239,125909316288644),(1240,463926292795432998),(1241,391847256133091353),(1242,55529028624425),(1243,163424709612943488351884935172),(1244,90713400713261),(1245,128658230165701),(1246,99517076963368),(1247,3691421741),(1248,135804451750084),(1249,30240126844950),(1250,12080922676),(1251,743151115872550920),(1252,22972247214591635689095172),(1253,11073413173),(1254,1053962173935091798),(1258,6174449709),(1260,14831493165),(1263,129207985578148),(1264,16846201029),(1265,32989040255012),(1266,860244157367992361),(1267,1044961022799724708),(1268,92369244815400),(1269,53332488675360),(1270,1957950),(1271,1958079),(1273,436885452101165081),(1274,64987068525668260530012212),(1275,31435502800738821360656454),(1276,1810492),(1277,74357129233564152391721113),(1278,8560262142083443769353),(1279,454896551404675113),(1281,1564766),(1282,34088551882790),(1283,121510733267122),(1284,463904850171043881),(1287,633883637500336694137533497496),(1290,459403450238091324),(1292,53332219781145),(1294,257520848017082000808675057681),(1296,75566940555442764048277682),(1298,436897547534540832),(1299,5354774034573944441828098336489476),(1300,486445941139087396),(1301,486445941139071012),(1302,70126147119322284827148440),(1304,8032096675654088038385333802631174),(1305,463922444504809545),(1306,360328107062009881),(1307,14647012065089696374790),(1308,3468384250458058186777),(1310,14647012061241271173124),(1311,120409476751517),(1313,1108014716319056050),(1315,109961364119641),(1317,900819991233503286),(1318,999920078253867162),(1322,122060220735590),(1324,1053962173263577112),(1325,539807147055730798064091488402),(1329,9445723876418326364256),(1330,2109625636493197938334576721207319),(1331,1765445692236627974),(1332,1026919682362613907),(1336,1053962173263904832),(1337,1053962173263806516),(1339,436897545118228497),(1340,262472608284849956899566780422),(1342,463926291654434857),(1343,1783461190794608646),(1344,262472608284872478747336753158),(1347,533578869560255623964763404196958982684676),(1349,486445391383273513),(1351,5905784839),(1352,9076653868811559428119),(1353,163424709428498568361369796612),(1354,548914),(1355,163421989087109479419942584324),(1356,1783483733065089084),(1357,270367),(1358,292768063391211537),(1359,3837233542096906035205),(1360,14462684233191800307718),(1362,48380659310599),(1363,262473817026188621641226010630),(1367,864776895261548561),(1368,396352504088174609),(1370,30529029805961730265759748),(1371,106115154485412),(1373,486445941139087401),(1374,1783480984286019644),(1375,250093206822012929285193596934),(1376,436884902009765913),(1380,14610114065644726198278),(1381,222855202038946936513196244996),(1382,3837377657284981891077),(1383,1062975419295498403),(1385,262470491963644319952659415046),(1386,396352505497460753),(1387,12214222855),(1388,57181517660167),(1389,125906229436460),(1390,2109620689871344523598971118075908),(1391,31435318265738591692202009),(1392,3579064697305511960584),(1393,292766963879583761),(1396,105563384373301),(1397,53879425392659),(1398,5638727773255976118991888419274760),(1399,29017208385589903601303558),(1400,432395046680494125),(1402,35738154819625),(1405,99516675194904),(1408,486447590608248900),(1409,33551602663466231138893873),(1410,499956736397221924),(1413,481942341511651369),(1415,61030076661810),(1416,257522661700968351075976839212),(1419,7382769751),(1420,6308765751),(1421,12147982360),(1426,8412706208291262922952),(1427,8412706208290927378632),(1428,4021719004379605180441),(1429,3911146645022183063623),(1432,7248289845),(1434,55528894382085),(1436,53330676514847),(1437,31435318297265438351237145),(1440,436884902143983641),(1441,495452590436966473),(1443,1062977069368344670),(1444,33249297426088779860983830),(1445,1338799982066192445419089700192262),(1446,120960776331460),(1448,74356907868128918665347224),(1449,14499802907367096500228),(1453,968374536071487634),(1454,129757741654180),(1455,1463728159052103746),(1456,8707894651363879518261),(1457,10872881176),(1458,3984965149811873849380),(1459,32039854976034099578814468),(1460,1153027620230799456),(1461,436884902009708561),(1462,144295842289561565361020107379119323553798),(1465,6510305340),(1466,33551713334925124348428332),(1467,119988322805682997972582406),(1468,3247018808627530489881),(1469,119989614136325399231373318),(1471,26598397398572473734340630),(1472,9445732883614561083488),(1474,7181140013),(1476,3800452665933491224649),(1479,1108007568553877702),(1480,106114550341728),(1485,119989614136321549866778630),(1487,468430992672432175),(1493,3911169162471503659074),(1494,7181475900),(1495,55528894308371),(1496,436889298781077529),(1500,396356901530705925),(1502,436889300391763993),(1503,106115154387040),(1504,6789226034488282898505),(1508,35737685041193),(1509,1126006021661474960),(1510,6510305342),(1511,15905234989),(1512,6778527789),(1513,137451906982058),(1514,8449514110450958409861),(1515,6912745519),(1517,8560081976655387877385),(1518,1130529415317094610),(1525,106115154387046),(1526,138004079018200),(1527,1107986675685253289),(1530,8707894651363880632489),(1531,12148031644),(1532,1107991623554752678),(1536,6174548021),(1537,99516675227780),(1538,32988905971717),(1542,999920078253867165),(1543,7181475932),(1544,463901001746030614),(1545,4362510372),(1547,7121298997547969486944),(1548,55529699713065),(1549,56631627194409),(1552,328789163828871193),(1555,3579064689608527888401),(1556,770095),(1557,51682952798215),(1558,6778429485),(1559,900805694293991495),(1560,125907034874025),(1564,60480119693379),(1565,117654254452803),(1568,119989614136328148010287110),(1570,3800358068347996520473),(1571,59380608049219),(1573,1031443075883933894),(1574,11275542568),(1575,12080848948),(1579,968374536876777616),(1580,4026966035),(1582,54168251868404479359304285120224337928),(1584,418884799030812742),(1589,468422745127460871),(1591,14647012067838475444230),(1592,1108009767845642418),(1594,91813382119446),(1605,3246919723936156688401),(1609,119860458971290),(1611,30240126869509),(1613,810733699196231725),(1620,3984965149814424313933),(1621,463924643527991334),(1630,8670951597230200684690),(1632,30240126902313),(1634,55529699713069),(1636,8043636193535657738386),(1638,53882311630898),(1640,1130532163022225472),(1647,83018027180057),(1654,7248552027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2470910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b4080849515f5 0x56c3f241bd81f2 0x56e326821f0fba 0x1f8a0e6c2550379) (w 0x6f43f241d782f6 0x1ddc32f86ba8417 0xee456980950a56 0x792119c1450d6a)) (q (w 0x3e41c8825d053e 0x56c3f28213039a 0x736105833b0b5e 0x2b8c57884550465) (w 0x1f8c1bf87bf1212 0xea43608b85035a 0x56c3f287e70f0a 0x27b43d841ad839a))) (q (q (w 0x14dc3f1817b076a 0x82c0d687dd06fa 0x1ad20adc7e502b6 0x175c0b68af10576) (w 0x195c3f3878504aa 0x1f8402687e30bee 0x13629b87e502b6 0x219c0bdc4e90c21)) (q (w 0x9743f189e3035b 0x16bc14f867503ca 0x56c3f0804d0686 0x1f8402687dd1792) (w 0xd42026c7e502b6 0x1f8402681e70cea 0x9a40d6404d82b6 0x6b60f3815b0fc2)))) (q (q (q (w 0x200a0e6c43903ad 0x2cc435a865f0576 0x81c0f98bad028a 0x1e1462c8b9b0ee6) (w 0x5ec3fa86750fce 0x79c3f2815b0fc2 0x1f843f28c13035a 0x326c1a841ad82b6)) (q (w 0xbac4f341d78fc2 0x14144bb877b03ce 0x1fd407281f50fba 0x1f9402681d70406) (w 0x1360ad87e1035a 0x1ef20adc3f104ed 0x240c0c687eb0a0e 0x5ac0b787bf00e2))) (q (q (w 0x10ac3f1815b0326 0x1f7402687e70f0a 0x1f8a038c7e505fa 0x39c3bd803d15d2) (w 0xee40ad403d81ee 0x1f9c3c283dd07c2 0x1b520adc7e5074a 0x187401e416b87e2)) (q (w 0x1efc4b2803d8fba 0x5be0ad80710fca 0x5bc1f8819914fd 0x1e140ad807107b6) (w 0x1c63f283a50fce 0x2843f7854f0939 0x147c25b8c4b12e6 0x18043f5841908be))))) (q (q (q (q (w 0x1c602680710bf2 0x1c44f9803d0f7d 0x1f945e487e70fca 0x1a9c19f81bc807b) (w 0x28cc3f540718992 0x1c20adc7f10456 0x14b40ad851517da 0x1ad457885410a56)) (q (w 0xf43f0804d0fce 0x27da038c7e50752 0x56e630874908ea 0x1c42958b190fc5) (w 0xea43f386b515e2 0x208c3f540718fca 0x6f410b85ad177a 0x1f8407c87bf0fca))) (q (q (w 0x3d20b7c071007a 0x5bc3ee837d0c3a 0x6742888137009e 0x1c407c81bd0f7e) (w 0x3d63f2803d0fc2 0x3e40b783b30f7d 0x1f8403887e70f0a 0x3d43f187e5007a)) (q (w 0x1c60c98b4a807b 0x1fac617850709d5 0x5be2a08c0081eb 0x151c35e8b6b14fd) (w 0x1dbc32284590c4a 0x6b623e8a370eba 0x180447482f71621 0x1fac02388190a52)))) (q (q (q (w 0x165c2fe84d91376 0x2cc435a81ad0fba 0x6f43f0816f0cea 0x1e1434785ab0b5a) (w 0x1f942da804d0fce 0x18743ee41d7807a 0xd440f381ad0b9a 0x1e1433a8b310d6a)) (q (w 0xf43f285b50fce 0x5c35041ad83ae 0x5e56d822713c2 0x1af435f852b16e9) (w 0x189c00b420b8d66 0x6f419b85d10b9a 0x6b43f08adb01f2 0xf43f281d70c92))) (q (q (w 0x94c1448950802f 0x1f8407c81bd044e 0xf43f28017035a 0x322a00bc03d09d2) (w 0x7f40c4803d9592 0x29fc0a286b30b7e 0xcc45cd8715016e 0x1f9c1a8834d0f0a)) (q (w 0x1fd43f283a71166 0x3d20d6c04d002e 0x1efc089827f035e 0xebc1dc8425035a) (w 0x1bc438480b7018e 0x2e6c36587151532 0xcc443381fd040e 0x2eb43f18689065e)))))) (q (q (q (q (q (w 0xe9c459834d06a2 0x16742fd87e70f0a 0x1f9400b87f5009a 0x31e5bd83e8816f) (w 0x3e405bc0b70fc1 0xa0c13e848281eb 0x9440f28577013e 0x194c65e86950fde)) (q (w 0xd4c0768339009a 0x2dc0de829f0c9a 0x18dc16641138fca 0x6144b4830b001a) (w 0x1ab42b983a3075e 0x1f8c1c882690226 0x1fd402687e70f0a 0x4ac19c8347002e))) (q (q (w 0x67409b864d06a6 0x6f414f81c70a22 0x2baa006c7e5016e 0x2f5c084886901aa) (w 0x1f7455880531432 0x71c00683570be6 0x1f9c0de8131026e 0x5c3fa804d0b3a)) (q (w 0x1f940ce8511016e 0x29e2006c0b71636 0x1cdc56440d597ae 0x4244c581310822) (w 0x1f8c2f987dd1562 0xbe43f880750a16 0x2f5c358854108f2 0x1e5c00687e70f0a)))) (q (q (q (w 0x16742fd85c10816 0x6f40e380f50f7e 0x2dc00b87f5009a 0x94c0de41098fca) (w 0x1f941ab83910636 0x42431b80b70c9a 0xcdc26586608227 0x2dc07a81130fc6)) (q (w 0xda40578982830b 0x1a9c28a84f709a2 0x1afc2ab872d0fe2 0x343f38785153a) (w 0x42431f86390c9a 0x2f5c19b80170fea 0x1f743f287bf009a 0x3d408987e30be6))) (q (q (w 0x2be05b8101030a 0x22f41a984870a69 0x27632687ef013a 0x1ab42a485731179) (w 0x2abc577409d813a 0x30bc0ad8a350d6a 0x145428f87f10fd6 0xee421f809d09fe)) (q (w 0x1f740c280af075e 0x1f8c19b85f317ae 0x18fc07a87bf0226 0x1f9c3c281090c72) (w 0x5c3fa804d0bf6 0x363f2800d016e 0x3400b86410fe9 0x3600687e512ea))))) (q (q (q (q (w 0x341bd88ff17ed 0x316460281ee802f 0x1f9c3c280170fc2 0x1f9c3c28394802f) (w 0x2ec42c08446809b 0x187420587dd00be 0x85c4a885d10bf2 0x3e43df8bf70b5a)) (q (w 0x1fac35a804d0fc2 0x1f82026c6b30c6e 0x16b44df809d97ee 0x13400b88a10fc6) (w 0x279a00bc6b30c6e 0x299400c89270d5a 0x1f8c306898b0096 0x85c4118ab70fd6))) (q (q (w 0x1f743f38bf70b5a 0xce407c87bf1862 0x11843f7404b801a 0x734072801901de) (w 0xeac02587e0809b 0x1f8200bc017015f 0x1fc407c849d13b2 0x144428187eb0f7e)) (q (w 0x199a00bc0170a1a 0x854088829f0bea 0x106407b80e70ef6 0xfd43f740b78a46) (w 0x4443bd864906da 0x3be34d84cb099a 0x3d656d8acf17ed 0x21d41cd866506f1)))) (q (q (q (w 0xba409380db01b2 0x24543ee877b0fc6 0x2d740f3821d0452 0x21bc07a87e11246) (w 0x3420c80b709d2 0x21d41bc40b7802e 0x2cc1e0823901eb 0x36448a87bf0fc6)) (q (w 0xd1400680e701b6 0x1f743bd87e10213 0x8741148adb042a 0x2dc3f5801703ce) (w 0x12602486108227 0x91454980e50259 0xb5c18989b6825b 0x4b413a8a051386))) (q (q (w 0x325c570804903d6 0x17c306850d0fce 0x69c07888488093 0xb5c35e40f1984e) (w 0x3c436a412d85b2 0x3c4046830681e3 0x2ddc0f58715025a 0x1e1413a827303f6)) (q (w 0x143400683d10fce 0x3d2078c05f0c1a 0x3c411c80db01b2 0xd1402487e30782) (w 0x44c05b87eb01a6 0x3c63df8017001a 0x262c3248105129d 0x341e087bf0206))))))) (q (q (q (q (q (q (w 0xcc16940f5867a 0x8e413a82f5025b 0x1efc02f860d01ea 0x124083898a81eb) (w 0x1efc07880f50fc6 0x44c05b87eb002e 0xb2c1664049868e 0xa7c1a189e11796)) (q (w 0x1240b880b7959e 0x1260898017001a 0x272078c01709d1 0x3407880b70092) (w 0x129a024c113002e 0x187404285cd0186 0x21618b82d30b2e 0xc5c08982cd0402))) (q (q (w 0x5c00680490fba 0x13200bc01709d2 0x12634c86970d5a 0x1fc431b88cf05f1) (w 0x1dec03a86490842 0x1a8419e83450fc6 0x3940e68017060a 0x3bc29a888a809b)) (q (w 0x13434f84cb099a 0x18d44dd404d8092 0x6432b861711e6 0x18dc294852b0d76) (w 0xeac35a86b315e2 0x343f387e1009a 0xcec5fb404d802e 0x1d455b87e2813b)))) (q (q (q (w 0x1a843f884cd11f2 0x124026809d124e 0x12607281cd001a 0x1aa026c61b04dd) (w 0xe7a035c6c30ce6 0x374195868514b6 0x132428a834d17da 0x1343f58a330fe2)) (q (w 0x14a4295852d1406 0x12400685410e92 0x18f402587e1015e 0x1ad43f380170c86) (w 0x2bc359404b815e 0x1454268404b8096 0x1ab406d815c809b 0xe3c100843b0736))) (q (q (w 0x15540e08b910362 0x1f7436187e1024e 0x56204ec00d00d6 0xd7c04e810101da) (w 0x12c00b84e9001a 0xbb404240498092 0xd7c2748049043a 0x3400b804b0d86)) (q (w 0x1261c3821e802f 0x32025c37b0c99 0x2d417c40498092 0x9043f883bb077a) (w 0x2c2c2a087e700ea 0x1a1c35884671836 0x3e43df82b5116a 0x19040fc85c90816))))) (q (q (q (q (w 0x1f8402487dd0c12 0x21600b87f5185a 0x2adc0ec80370461 0x2143f183c106f6) (w 0x1243ee8c1b039a 0x1fd40068c2d0fc2 0x12c0064037802e 0x29a44b1404b806e)) (q (w 0x341c1804b002e 0xde411c8260810b 0xcc08480d91392 0x1a1c19782d30b8a) (w 0x28a41a786370c7e 0xe0c3df8baf010a 0x9a401b835f0f0a 0xcf400683c10c12))) (q (q (w 0x1fd402587e103fa 0x14440984033802e 0x4140c888a50f7e 0x20dc49d83ed04be) (w 0xd7c0e6803300d6 0x1ae00683c1006e 0x19941cd80df1305 0xcf41e08bf91276)) (q (w 0x199445281be810b 0x2143468bd30876 0x4b2042c3c107da 0xcc43a80db12c6) (w 0x2a2c31b80850706 0xf0402587e100d6 0xdc1af80170fea 0xe3a019c269001a)))) (q (q (q (w 0x12e019826917ee 0x3e4035c14b0fc1 0x3434685730096 0x12e01987e3006e) (w 0x1ae006838900d5 0x2161cd829f1805 0x145204ec0370202 0x239427e88e9030e)) (q (w 0x1094035838f013a 0x9a400b87f514fa 0x1f8c03a87f10992 0x94c29e811a80d7) (w 0xd7c0768bf70952 0x40419c849f001a 0x12c0358085006e 0xcc134838f0202))) (q (q (w 0x3844ff404b806e 0x3402583890fc2 0xcc3f180170fea 0x19344da87e08097) (w 0x1f8c00b87f5006e 0x7b4458406b8066 0x196c2a28acd1242 0x101c16c82e1160a)) (q (w 0x1c9438e8bcd1542 0x27628a8b80810b 0xb7456689210df5 0x1adc55f82d905c2) (w 0xd1c04283ad157a 0x1f9c3c287bf071e 0x9a401b800d07a2 0x1f8c00b87f50c12)))))) (q (q (q (q (q (w 0x1f82042cbcd0d7a 0x14641c482b708ca 0x155c04e8561010a 0xf941f18a030156) (w 0x1ac02583af0eca 0xcc3f180750fe2 0x5c3fa800d0c12 0x2d41458b0e8067)) (q (w 0x101c0c086af0f7e 0x1fd43f38bcd157e 0x1b644318685002e 0xebc35e81d10daa) (w 0x1f8c50181750f0a 0x343b280ab0782 0x14540e18b808097 0x1d43f8804b0d86))) (q (q (w 0x1d9450187e30aae 0xb32025c00d0782 0x2e4400882011396 0xdc1af826d069a) (w 0x1f84196804b001a 0x1ae01987dd0092 0x341a680a31229 0x1f7402487e1065a)) (q (w 0x21603581950066 0xcb400680e10699 0xcc3ee80490fc2 0x34c2cf87a8813b) (w 0x30a408186d5016a 0x33b42a0857d0072 0x214032819b0d62 0xf443f38785069a)))) (q (q (q (w 0x1d43f884c9001a 0x5c3fa832d166a 0xcc3ee80490fc2 0x1ac04e87bf032a) (w 0xd9c5a98102810b 0x66c2be86bf14ce 0x1ac448a81f30146 0x1fac1ae801100ca)) (q (w 0x2cd40ca80850a2e 0x1fc4035809d0f7e 0x1f9c3c28075065a 0xd7c00b87f507a2) (w 0x1f84025800d006e 0x5e01987dd0092 0x196169827b0cf9 0x19431b80110d65))) (q (q (w 0x71404f80c1019a 0x25240df817f04ae 0x2fac1c0800f087e 0x12c00b87e3177e) (w 0xcc3ee80490fc2 0x36006803706be 0x463618b910aa9 0x3200bc1bb0019)) (q (w 0x93c0de403381fe 0x109c0ad40378722 0x12e2a8800c8093 0x13ba032c0f30019) (w 0x39421c86a312ee 0x1ae3d3850504b6 0x239a03ac1eb1229 0x19d2042c00d0502))))) (q (q (q (q (w 0x2ac3b2406380c6 0x28e3d68c16813b 0x5b2057c54f0039 0x2b43ff40b58752) (w 0x33624b88288183 0x3206dc7650aa9 0x18ec2e140cf819e 0x1eec1b940dd8b3e)) (q (w 0x11bc2f440df8872 0x3322070c6830cfe 0x152c4bc82a70362 0x461af85550022) (w 0x3b625d83290cfd 0x25ea077c1db0019 0x17e41f440f18a9e 0xe9c35d86570cfa))) (q (q (w 0x622079cbd1063a 0xe9c29b86b30b7e 0x7f44028b4703fa 0xc3c18e84b301e6) (w 0x1e941d38bd1025e 0x1324078887f10c2 0x236c2b6855709fe 0x452079c5110256)) (q (w 0x4ac07980f58066 0x1b0c00b859881e7 0x13fc288854f0966 0x78c1cc84048203) (w 0x4bc42186a7009a 0x3fc08a83a717a2 0x3c443f800d01fa 0x4ac46d84c90a22)))) (q (q (q (w 0x40442980f309fe 0x3ce473800c809b 0x4ac46d84c909fe 0x40607e800c81ff) (w 0x4ac0818c2d0731 0xd1c07f80130036 0x21fc5ee802a8027 0x236c26484ff0026)) (q (w 0x4ac07a80ff0256 0x6e1d3812e8027 0xe6407e85d90eb1 0x22cc1d5800d097e) (w 0x134288801b10a6 0x3d409580131496 0x4e288804b0256 0x32015c1b50019))) (q (q (w 0xcf4638404d8a9a 0xe9c41840f58996 0x3fe39583be81fb 0x32074c0e90019) (w 0x3a43c74103947e 0x29cc07c8a5881d3 0x8b421c833e8213 0x244c07b88290a62)) (q (w 0x44e26585ef01f2 0x42408987d70f89 0x394267841712e6 0x1842084c5ef0832) (w 0x164a089c17b179e 0x12ec054856b09b2 0x2e444dd85490962 0x1b0c30b85e90b62)))))))) (q (q (q (q (q (q (q (w 0x128426c84d08237 0x2960528678824f 0x3b2096c6c316d1 0x150432b86b10c6e) (w 0x4a41d785950d7a 0x1b0c25d81c316d2 0x16e4666874881db 0x2eb435a86b30c7e)) (q (w 0x52e27587ae825f 0x4be1d3812f0695 0x51435f803d14fd 0x2a3c62088030a56) (w 0x30b462c81fd040e 0x1acc35a832f175a 0x10c139403d874e 0xf4609403f807e))) (q (q (w 0x4be54a803d825e 0xc842ac86ad072d 0x200418d800d0eae 0x18dc1a881e703fa) (w 0x4bc19686b3107e 0xe9c0958c2d007a 0x30e44958c46807b 0x7f4400831b0c42)) (q (w 0x12dc61685fb1232 0x4be1fd886b0972 0x261429585e10ec5 0x1af435a86bb0772) (w 0x19f432b81450036 0x142c097831b0c42 0x7cc10381fd0406 0xf42898013096e)))) (q (q (q (w 0x16e431c863f0c6e 0x6e1d385bd18b2 0x25c40c4832d0621 0x6c40487890972) (w 0x18e42dc85bf18b2 0x4c09783a70c7e 0x80c01e850b0a26 0x2a94348401b83fa)) (q (w 0xf61d3819d0a22 0x6e598801b1825 0x12944fe403d807a 0x155c0828587026a) (w 0x10cc52a842f0bda 0x19ea097c5170992 0x18dc40086210aee 0x30e42e082c90cae))) (q (q (w 0x10041fd812f0bf6 0x144461d41598a22 0x564349886082bb 0xf8417a8c2d02ba) (w 0x6c45d819d0a22 0xe9c1e8803d0f3a 0xf60b7849c8037 0x180460689bb0c2d)) (q (w 0x12942c384410aae 0x17c40041598d06 0x5642fc861d0886 0x20fc2a086a71486) (w 0xed435a832b0c6e 0x21842bb8a951662 0xff41e884c9007a 0x3400d887307f6))))) (q (q (q (q (w 0x6741f082f51176 0x144461d8511074e 0x25cc07884ac807b 0x12dc30d84c91896) (w 0x4c435845f0832 0x56627f85130a16 0x12b4230869b01e1 0x12dc30d8c4b12e6)) (q (w 0x57622f851f0832 0xa444b38751095d 0x30e408584430882 0x79c089860112c2) (w 0xff41d383511166 0x21840ac845307f6 0x6c439803d02ba 0x56619e80de807b))) (q (q (w 0x5b62a384590c89 0xf7207dc0fb0019 0x2b8c6378ac914fe 0x64c0b5416f828a) (w 0x5ae35a83dd0416 0xfc43ad876d02d9 0x5ac1dc8a7f0dca 0x5ae35986b508fa)) (q (w 0xc2c03e821b05a5 0x270c3ca407d8132 0x118204cc0410086 0xe640bc416d88c6) (w 0x6e00d8171801a 0xf841ee830114fd 0xe9c1f881451592 0x331443987b70036)))) (q (q (q (w 0x574009401b8036 0x51600d85130a22 0x226c34d88af16c1 0xe9c025801b0a3e) (w 0x1a6c26a85d082eb 0x17340b788d082f3 0x5be3d285b5074e 0x5e40b785ad01e5)) (q (w 0x18dc1a881e7007a 0x12c00d81750d66 0x3ac00640f3874e 0x3ac080846881d7) (w 0x18dc07984d9159e 0xd440f3801b0d66 0x264c006416f874e 0x17442d5816f1222))) (q (q (w 0x18dc07984d9159e 0xe9c1a881e70d66 0x1a94079c1750036 0x1acc1a882b3151e) (w 0x1c20b7c145074e 0xacc5cf816f0332 0x1acc3438a8f007a 0xd440f381130c02)) (q (w 0x51400d88cb074e 0x6ac0b5407181e6 0x1c41f083db0332 0x1a1c0f381130c02) (w 0x3cc54788cb06a2 0xf400d85b5074e 0xf4482401b828a 0x6c0a2819d154a)))))) (q (q (q (q (q (w 0x174181401b874e 0x1e9c26f8430807b 0x144c009405d8196 0x1c6111841c8027) (w 0x135a065c38301c5 0xc6c30940e389d2 0x5161a1853481e7 0x266a0b5c6ad09a5)) (q (w 0xfec5b3416f8a26 0x2de10a80b682eb 0xba0bcc0190c69 0x175c031402f801e) (w 0x5fe1dd872880c7 0x49a008c4630021 0x141c01841278682 0x6062ce87968063))) (q (q (w 0x104a058ca8f0161 0x30ac11f41858baa 0x62628b88de830f 0x320aac1550019) (w 0x544006416182c2 0x54e0a9800c82a3 0x320abc1570019 0x20c00641918aa6)) (q (w 0x64e0db800c8107 0x320b2c1650019 0x1fc00640818102 0x6660d4800c80ff) (w 0x63a006c1690019 0x3a20b4c3cd02a2 0x1a540f240e981f6 0x63e14f878e81f7)))) (q (q (q (w 0x2c920c5c18b09f1 0xe8a0d4c4c906d6 0x6ae14f814502ae 0xd0c0d586ab19a1) (w 0x3ac080878e835b 0x109c2848442835f 0x18240fe8b64836b 0x34160839a836f)) (q (w 0x6f64ce885c8377 0x10d442c842f1459 0x1f2427f80130a16 0x21740f084e8837f) (w 0x28820dbc637036e 0x1e3c14089e102d6 0xcac3c985d10872 0xd3408281e7107a))) (q (q (w 0x39409983511166 0x17c0f080e50c92 0x6dc0df886f10a6 0x1f2413483470726) (w 0x320b5c1bd00ca 0x3ec0d541b780fe 0xed44fa40fb853e 0x2d0c35e86bb106a)) (q (w 0x15242c58a4c837b 0x195c33e867b0aee 0x100c428859b037a 0x17341828831008e) (w 0x38c18d85fd0842 0x1ab41e8859709d2 0x169c3028a730996 0x6f610e817b043a))))) (q (q (q (q (w 0x29c20dfc1930151 0x5c1fb41c3872e 0x8840628218838b 0x71e00c8264818b) (w 0x1b0c1c383250389 0x5ae0b587fe838b 0x28e1c180cb0145 0xebc1da81591051)) (q (w 0xcf43d540cb87a2 0x736343840e82b3 0xcf412b88c317dd 0x216400d883483af) (w 0xd141a1878683b3 0xce400d810103b7 0x10dc023850083cb 0x74c04a87530eee))) (q (q (w 0x13dc2ab86bb1852 0x2562ea84c911d2 0x160c216855b0c15 0x175419341ef946a) (w 0x18fc65484068407 0x15942b1872d0db2 0x84e00b85948417 0x78a08ec11d02d1)) (q (w 0x20e20b4c5151382 0x29c244848f159e 0xf5c3e280870f0e 0xe6c07580650202) (w 0xd7c18a8151001a 0x4b43fd82f50f5a 0x5f400b826d07e6 0x28e43e240a7802e)))) (q (q (q (w 0xc74539412d9052 0x27bc1f941e3863e 0x2ec54f42178d86 0x6d4239824b11de) (w 0xbc3fd805f146a 0x168c16f83af1052 0x179435e810f1072 0x158c5a489ad0bbe)) (q (w 0x180421386bb0aca 0xbe4188791105a 0x139c2ca8669042d 0xbc2f485b11722) (w 0x13fc28f85210f8a 0x2ee41a86570d86 0x16c45c884e70b25 0x164a10bc6c30bd2))) (q (q (w 0xba10cc6c30096 0x1f1408a84e707be 0x8645c881c10cc6 0x195c36180bb042e) (w 0x2ee32b88e1106a 0x85e36187ad0cf5 0x76c41481f701bd 0x85c4158b190096)) (q (w 0x25cc0ea84f10076 0x279c15582650c8e 0x3c400c80e514e6 0xebc2d484c90a2a) (w 0x15a447086570d7e 0x2a201dc5570ada 0x4c2078c98f02a2 0x83a0eac0b11536))))))) (q (q (q (q (q (q (w 0x83e0a881f7802e 0x80a10bc01707e5 0xbfa10cc5430ab6 0x2a4c13a821b82fe) (w 0x8860768764843f 0xe6a111c04b0b31 0x6dc0068765058e 0xd0c0d5422782ae)) (q (w 0x6c03287d88357 0x5460a881ba8453 0x6ee18b838107d9 0xcc41c89bf02e1) (w 0x8a442e422b9096 0x19b2114c0331072 0xcc41c8171101a 0x8ac5df8228845b))) (q (q (w 0x21cc3db8395045a 0x5c60b880331072 0x1fea114c0331055 0x8b600d822b8066) (w 0x283a118c3490d15 0xdac593423786be 0x90618b8216847f 0x15142cf8b5f004d)) (q (w 0x33b435885c90b86 0x40424a42478a22 0x8b43ff424f81d6 0x976357835c84a7) (w 0x97e1968987152a 0x403085bf06a1 0x2af412e86df008a 0x2b6442d40618a1a)))) (q (q (q (w 0x16e45bd80990f4a 0x99655e835103ce 0x99e3e3801b1051 0xd2a137c95b0525) (w 0x6640df42738d0a 0x43c0c18834837f 0x2b5c55a4183820a 0xe6a13bca2b0b86)) (q (w 0x1cd4580416182c2 0x1b6a13cc8ef0dce 0x6fc4a4427b8776 0x9f61c083c103ae) (w 0x145c0ee82eb0969 0x9fe26485a9085e 0xcb403a8c970231 0xa0e61681708233))) (q (q (w 0x20b43c880b51055 0xa461418c4e8513 0x5c42fd827f08d9 0xa4e41481a1106a) (w 0x2a1a14ac6590c59 0x41c0a7824912aa 0x5d445886f91242 0xabc14a86d30e96)) (q (w 0x247c0c085c103e2 0x1ac42a285430b3a 0x53e0b886410d66 0xa6602a810712a9) (w 0x17242d08bab154e 0x3760b885c301ba 0x5c45d582991161 0x9344aa836e8533))))) (q (q (q (q (w 0x2f214dc921020e 0xa6c54b40bd8336 0x2f42cf862d0cb6 0xac415c82af0532) (w 0x20c406e81f1040a 0x20d4149814f04fe 0x1e4441481a1032a 0x1ac42a28543105a)) (q (w 0xa0c14887c50d66 0x6fa06ec1710c82 0x9f406e414f83ae 0xa0c14482910ff6) (w 0x91c2168a3481bb 0x15742be857b0e7e 0x22dc5858bab0e8e 0x151406e81f90c12))) (q (q (w 0x190441686b10a86 0xa0c14887c502e2 0x1b0c2a0817c81bb 0xa5c0fc82bc83af) (w 0x341cd87fb00f2 0x85c107826d05ea 0x20ac00b86c303ae 0xa0c358854117a2)) (q (w 0x1e606e81710c82 0x1e206ec0d70261 0x42c14340798066 0x17ec2ce8ad9048a) (w 0xeec1de80b08217 0x3820ebc3d10163 0x12cc0d88b910f5a 0x1b0c0d48b2514c6)))) (q (q (q (w 0x299c35f40e18a2a 0x2a4100839a8353 0x62e0c584f28363 0x7c63fd80791379) (w 0xa2c4d686b906c1 0x86410187471656 0x1a2c3588c0f0c7e 0x7e619681710b3a)) (q (w 0x1964083899f0d75 0x17040f981751392 0x150c2a286af12de 0x16742fd846b03f2) (w 0x7e60b8832d166a 0x12c120801702f9 0x83e3618079040b 0x90627686b916f1))) (q (q (w 0x1dc2136c20105e5 0x9fe09184d10196 0x17ca141c3cb04d9 0x11fc127428980f2) (w 0x20ac21f81c30106 0x70e1d7819700f2 0xa240e1801b03a9 0x155c2b486bf1852)) (q (w 0x1a9c474806d020a 0x65c00980470a2a 0xf5402d813680db 0x19645eb86bf030e) (w 0x16e0b8859d1686 0x16c35c8ad50415 0x56c35886b50c7e 0x2f5c2138b430cb2)))))) (q (q (q (q (q (w 0x2b64415882d1062 0x5c42fd859d0026 0x1304086845c80b7 0x109c35f8b8909da) (w 0x2e451e84e0821b 0x4342b1820b0e8e 0x19640ad86b10c7e 0x2d0c20784270cba)) (q (w 0x16c00d884f10a6 0x2b6403685f303b2 0x5c403c859d0bf6 0x1b61ab81970026) (w 0x9542ba827f0f0d 0x145412d80791056 0x15d4075878e821b 0xc6c086801b04aa))) (q (q (w 0x1e43198537032e 0x23f4497410d84b6 0x1a7432b86bd075e 0x10c442f89a30d2a) (w 0xc6c036825b021a 0x11aa036c20f00f2 0x20f4086c32d00c6 0x9020c3c84f1056)) (q (w 0x20f42138b43021e 0x70e009885310b2 0x2c62d9810f0161 0x65c009882b107a) (w 0x99c1da814683ab 0x10c40cb81d903aa 0x61c0b841d58a6e 0x4e400641878a2a)))) (q (q (q (w 0x5a4449803511ca 0x99c0258b190aae 0x11c2648515030e 0x5c42fd859d15b2) (w 0x1e640c341398066 0x206463a82aa82d3 0x1af44498657020a 0x12c58c83b50aae)) (q (w 0x145412a816904ce 0x4e42d485370992 0x76209cc03300f2 0x6c019805b80b6) (w 0x65c0b8859d0386 0x5a401981d482d3 0x1b6107806d0272 0x2e3c22485690835))) (q (q (w 0x95c14141398a3e 0x195c2ab8591019e 0x33e03c86bd0d7e 0x48c202820d01f5) (w 0x178c11c83790aea 0xebc21f8139084a 0xc6c025833d019e 0x188428f84b700f2)) (q (w 0x12e42fd859d0d4e 0xa1409d40fb82e2 0x178435d81c90ac6 0x18fc33e86570d7a) (w 0x24642e086370c72 0x17ec05084490816 0x37a09cc1710b3a 0x15d41d7878f01b2))))) (q (q (q (q (w 0xcf412a804b019e 0x216409c863304b6 0x12dc03c831b109e 0x3ec1ab86210a3e) (w 0x93a067c20f00da 0x20b409c80d984aa 0x33c00d85f3106a 0x1e418d835701f6)) (q (w 0x147c25b820f032e 0x432067c06d0c42 0x17ec2ce8ad90a3e 0x8a441e884f02e2) (w 0x11e40ba40df8972 0x1ac42e081810a56 0x195c32c867d0c6e 0x99c58c83b50d7a))) (q (q (w 0xcc0b885fb0b3a 0xc6c25c80df01f7 0x188425b843700f2 0x113c027813281bf) (w 0x142c087851f0142 0x2c2050c859107a 0x20aa058c83d0a16 0x28412a80b101d2)) (q (w 0x9c2050c07910b2 0x764133844b076a 0xcc058c1970036 0x33c06f80a101f6) (w 0x1b421b84b70c42 0x83c03c831b032e 0xf0410b406d80ca 0x1b0c03c80a186be)))) (q (q (q (w 0x743b28010819f 0x38407685490a9e 0x4603680790d86 0x13b412486590415) (w 0x109c4d88b430172 0x43c0b886070b3a 0xd7c0098162803b 0x57a05cc0790d86)) (q (w 0x193c05c83af07c6 0x2e603c835f0d86 0x127c05c8549015d 0x44404810f003a) (w 0x200403c80cf0ffa 0x1f0440280130f12 0x1b4116401180da 0x2be0ad86b4803b))) (q (q (w 0x1f04008801d0ffd 0x94c077806500da 0x46032806d0f82 0x7607581010f3d) (w 0x1b634b86ad08a1 0x103c16a8a3d1301 0x1e461080b302de 0x7f434385c507f6)) (q (w 0x10c1a781710c12 0x2e60b881fd0166 0x137411f803505a1 0x41c10f403580f2) (w 0x86c566805f1316 0x33e0b8860900f2 0xd7c361817d07e5 0x37e03c804b002e))))))))) (q (q (q (q (q (q (q (q (w 0x38634b84cb0289 0x2672074c0b11055 0x44019882b00c6 0x214a076c0df02e2) (w 0x65c076851f0172 0x4406f80331056 0x2cec41840b980ca 0x12cc248840b0836)) (q (w 0x10fc57783970106 0x1afc13383af0772 0x1d24294852b1632 0x2eb457186370c7e) (w 0x1e43598af50d6a 0x37c0cb86090096 0x30643c8882d022a 0x20e0b880110172))) (q (q (w 0x2712036c6ab00d9 0xcc025806d0356 0xd40f38c2080db 0x5bc070829f07b2) (w 0x1b407e8079138a 0x30640cb804b0106 0xcc0b880110172 0x271201ac0df00f2)) (q (w 0xf640d2406d8f06 0x11141b28135066a 0xed408789b3153a 0x17c041806d1052) (w 0x20b441a805b1062 0x145428f80330726 0x65c60c803509fe 0x182405c826901be)))) (q (q (q (w 0x46032801102e2 0x14ba01ac6570ca1 0x156c0c2405b82a2 0x18fc390871d0da6) (w 0x1ad43588c0f075a 0x1b6008807902e2 0x7a2041c1910af1 0xb3a05cc06500f2)) (q (w 0x1d94054820102c2 0x37e0cc81930a5e 0x5c455a89c90b81 0x4cc0cd827a81c3) (w 0x3b6083813110c6 0x386008851101c2 0x150c2a286af04ed 0x27fc64b8119143a))) (q (q (w 0x7f45d780990eaa 0x44304851107a2 0x20c207dc0b902e2 0x6ac06786ad03ba) (w 0x271453b8a8f106a 0x68428880790066 0x2e407d8011032a 0x151445840cf87a2)) (q (w 0x196403681ed0a86 0x8ec13089210166 0x33c12285ff0216 0x182428883d10342) (w 0x3ec05c81710022 0x382067c3d10eaa 0x19c443140e183e6 0x864083874b0262))))) (q (q (q (q (w 0x1ac4607863f005a 0xcb459a851100f2 0x28a207dc1710022 0x150c2a286af01c2) (w 0x4459a819501f6 0x386196817108d6 0x41c14d83bb10c5 0xb207dc0110012)) (q (w 0x1e43588c0f0c7e 0xb1407ec1710022 0x68423580e101f6 0x441968b35032a) (w 0x16f448a40e182e2 0x2b2a07dc1710d62 0x7cc2db868b01da 0x6540d08511122a))) (q (q (w 0x181c008832d166a 0x38407d854302e2 0x92447740e18022 0x41c49084c512aa) (w 0x1ac460780fd0c7e 0x14440fc8b35032a 0x5c4008859d0d16 0x92420640ed865a)) (q (w 0x41c490813112aa 0x97c4b781f31596 0x1a2c07685430a8a 0x2cd4070859d03f2) (w 0x5c40d08195065a 0x1d54070c0110a22 0x3b605c83d10132 0x3ee008851100d9)))) (q (q (q (w 0x2c042e180290821 0x1c8439b86d30b3e 0x1af2014c1710e3e 0xa941d08a670cb6) (w 0xa439f86d3085a 0xeb438f87210e3a 0x6540d080790d66 0xeec1b0410b8022)) (q (w 0x16840838921049a 0x5c42e28add0d0e 0x240e58498820f 0x5c403c81070412) (w 0x14409b41078022 0x5c40ca8511157e 0xbbc35e40518022 0x4da028c0510776))) (q (q (w 0x1a1c2e2810d804a 0x2eac288810700a2 0x1c3c383801102e2 0xa9402a40518e9a) (w 0x1cfc2168051004e 0x2eac3a3857d0e6e 0x144408586390d5e 0x150c2a281710342)) (q (w 0x1a2a028c01101f6 0x82400481cb0dda 0x5c403c84110b8e 0x66c2be81a88013) (w 0x4342e341078022 0x167c0048107004e 0x1c9439b87010da6 0xeb438f87210e3a)))))) (q (q (q (q (q (w 0x68428880790d66 0x4407d85430a8a 0x260b880510c0e 0x20c2085c28b0261) (w 0x15f401981310306 0x181c00486391756 0x3ec2a1854500a2 0x3b400881710a22)) (q (w 0x1461e880b9019e 0xd6c48c80250269 0x6842888429004e 0x2ee40b885fb0022) (w 0x1a2c19983350d9a 0x1cdc39f81070216 0x167428887470e96 0x442a2854302e2))) (q (q (w 0xeb43818720804b 0x6042f081cf0412 0x2eb432c829512de 0x17ec2ce80790c72) (w 0x9403640fb82e2 0x14441e8805101f6 0x4405c80cf01da 0x3ee019879080a3)) (q (w 0x3b407d805101a1 0x53c0dd4051819e 0x1fec067c3810782 0x1e411280b90256) (w 0x14441b140ed80a2 0x16f41a840fb8022 0x2022083c1710d5e 0x442ab855d14aa)))) (q (q (q (w 0x436075876a8217 0x23451340238046 0x1ce439b86e101fe 0x2e6c06b883a811b) (w 0x8c450c80ff0dd6 0x8c04684110b8e 0x2eac32b859f0bee 0x42c35d86bf1852)) (q (w 0x181c40281070d66 0x14441ab83d10bf2 0x4405c85450a86 0x42c402402382e2) (w 0x18e412e8bab011b 0x442a2854302e2 0x8c406b8b9a81ff 0x110451481310b76))) (q (q (w 0x15f4085842d100a 0x1acc288855d0af6 0x1cfc008817101fe 0x15142a187471756) (w 0x37456540d78022 0x44288855d0afa 0x1bac0cd87da81bb 0x286406e86bf1852)) (q (w 0x170c0f982070462 0x3fc35980d70b3e 0xf442a180fb0046 0x3b4288805106ae) (w 0x8e0b880110172 0x35e0958079019d 0x236008808d0405 0x1daa07dc1cd1669))))) (q (q (q (q (w 0xb4c1668081053e 0x41c1988996820f 0x181c07d80fd01a6 0x18fc1af80d7011a) (w 0x8c3588c0f0c6e 0x5c4028807907a2 0x4405c80ed0a22 0x8c06787888047)) (q (w 0x2e4028812b00f2 0x1abc06387468047 0x150c0b8863904ba 0x1172046c0110a8a) (w 0x1aec35f8c290cb2 0x7cc1188a1901ba 0x234359896f0302 0x2b6428885430a8a))) (q (q (w 0x5c4008859d0bf6 0x142078140818f 0x35c05c40058b3a 0xd3c0f3810681af) (w 0x1407e8a3d01a6 0x1c3c39f81850aba 0x144420387470e96 0x18dc607807906be)) (q (w 0xf4406386b10c7e 0x2e42ce85fb15b2 0x1b3a002c1710022 0x35c002855b03a6) (w 0x17ec56c80c70baa 0x5c407680230b3a 0x1444028835707a2 0x2bb2002c0b90022)))) (q (q (q (w 0x20c2001c00300a6 0x28d4011c83514aa 0x155c2ae857b085a 0x1d1c39f8bab0022) (w 0x35e00885450a86 0x15742be816f0045 0xefa06ec0110aae 0xa4393805f1216)) (q (w 0x144403c83ad0e36 0xa60b880110c12 0x2eb406e86bf1852 0x150c2a280d70c72) (w 0x19a06bc1710022 0x17c0f7873f18ba 0x15742ad80230e8e 0x182428880790aae))) (q (q (w 0x19e3c881710022 0x1aec61481d30279 0x303c2ea863f00ce 0x4428880d70d62) (w 0x24e2033c79102e2 0x62448c824312ce 0x2cac41884110bc6 0x5c42ce86090a22)) (q (w 0x442ae88350aae 0x1ccc386800302de 0x1b4c364845b0dea 0x442b0855d0a22) (w 0x1af416d80288007 0x18e45d68659052a 0x15142a181710b3a 0x1a9c00140298022))))))) (q (q (q (q (q (q (w 0x442ae857d106a 0x242c354400386ae 0x144403c8053159a 0x14e0b880110c12) (w 0xb34040829f0f0d 0x1704069863705a6 0x24640f381ed1162 0x16743c8860900f2)) (q (w 0x442a2854302e2 0x23bc0d380bc81af 0x35c0ba805f1216 0x1afc614805300f6) (w 0xa436486e30006 0x19c1af85430a8a 0x14443c883d106ae 0x1e401980b90022))) (q (q (w 0x14441e8879100da 0xe01980b90022 0x7f401f808d1575 0x982014c1710c12) (w 0x1b3c4778acd05aa 0x175450e80fd0c7e 0xfc01486b1181e 0x182400181fd175e)) (q (w 0x1441ab83d1000a 0x2e4008851102e2 0x17546078b6c8007 0x44358863f0a22) (w 0xcc4e2400582e2 0xfe019882c8053 0x10041ff868b065a 0x14e0018051907e)))) (q (q (q (w 0x200430481fd15b9 0x2c003879d17d6 0x5c422b845307f6 0xc0298033105a) (w 0x14c00780ce800f 0x5cc400400b80f2 0xcc41680070016 0xe00183fb02e2)) (q (w 0x1aec2ab80330045 0x1e430c8657162e 0xdc3fd40078022 0x1e4003800b8ffe) (w 0xde001812b0c6e 0x6c04c80e11079 0x154569883c80a7 0x1d1c39f842d054a))) (q (q (w 0x2c5c35d81b918d6 0x1a0c32b84a50d7a 0x1e418d85370c32 0x5c430380110a22) (w 0x18fc02980370016 0xc03c81710c72 0x65a01bc12b0c6e 0x15dc01b805580ca)) (q (w 0x20f201bc0030022 0xc02987990012 0x4bc1ba88ac8013 0x1e418d853701d2) (w 0x195c552812b0022 0x65417886bd02fe 0xcc0058829076a 0x14440298009033a))))) (q (q (q (q (w 0x442bb80790256 0xc02a80370006 0x1af45e68b028013 0xcc41483b505e2) (w 0x44056812b0036 0x5c431f86390012 0x2e00180550006 0x2c642ab8bbd0045)) (q (w 0x4401988290342 0x2b40058b3100aa 0x8a2004c0030012 0x67c456400b8006) (w 0xed4012819505e2 0x2c5eb80331052 0x4ac288805315b2 0x17ec2ce801100f2))) (q (q (w 0x5c400186390012 0x26b459586ba806f 0x1e4429847b0cae 0x18fc31c86370022) (w 0xdc02a406782e2 0x126c14340378006 0x306401988290342 0x17ec2ce801115b2)) (q (w 0xf4595406d82e2 0xed453e86bf14f2 0x1ee5eb801102e2 0x30640368197126e) (w 0x18fc01b80ad15b2 0x17ec2ce80030c72 0x1af201bc1710012 0x1e441da80250cb2)))) (q (q (q (w 0x2c35880331052 0xc02a8009006e 0x940298054804b 0x196403d40258006) (w 0x3e456c88290bfe 0x1b45988545032e 0xdc01280ad0d62 0x5c4004859d0bf6)) (q (w 0x2552004c0110006 0x2b4c0658025820a 0x1c32b86bd0372 0x15dc03c87fb0c32) (w 0xc31f86390c6e 0x6742888171154a 0xcc008800b00e6 0x27a407c84e2800f))) (q (q (w 0x241ab8007006f 0x2ce455f40078016 0x2a94029caf516d6 0x5c40088511033a) (w 0xedc17d8b4080db 0x1abc2c2855b000a 0x14440ce8aa500da 0x14c0b840058022)) (q (w 0x14644fd40538022 0x1afc41a85570992 0x42036c0111286 0x143404a407b93d6) (w 0x14643cd811f1062 0x1b41ea807b106a 0x3e43c880530d5e 0x10e40038005032e)))))) (q (q (q (q (q (w 0x18fc31c80090022 0x1e005800302e2 0x2b0459c8167157d 0x44288819d0d5e) (w 0x192c418405382e2 0x129454080330ff6 0x2f5c02985850b12 0x1cc288819d15b2)) (q (w 0x18dc008857700f2 0x17ec2ce800b0c72 0xdc0018171000e 0x1e005800906ae) (w 0x2c003800500a9 0x1f43c740058006 0xebc3dd8c570246 0x216419e82550d7a))) (q (q (w 0x440608079162e 0x186432b85e90006 0xc00880c10aee 0x2040c7400780f2) (w 0xd3c0f382d3059a 0x5c401680d30662 0xc3cc86370022 0xf9c09f400b80f2)) (q (w 0x234207800b032e 0x18e42bb835700ce 0xc6c05687990c7e 0x167403c80110182) (w 0x1400180070bf6 0x1e0b880090c6e 0x2ac195880701fd 0xebc119834b0d6a)))) (q (q (q (w 0xe9c31f8639142a 0x2e21c81711832 0x2c1d781590f11 0x30641d385bd142a) (w 0x9943c4400b82e2 0xe9c35a808d00c2 0x6c60c8003032e 0x2a016c1710022)) (q (w 0x6c0cb802d0bf6 0x240b88005000e 0x17cc41540058006 0x1e00180790182) (w 0x250c35f85570045 0x3640f8400b8022 0x24003807300f2 0x37415482788047))) (q (q (w 0x7fc1dc83b70196 0x15142a182470016 0x6742888aa50d62 0x1cc0b880110c12) (w 0x1cc008819d1762 0x1c00280230066 0x10a2005c0650012 0x1ccc4d68b170e76)) (q (w 0x14440ba80270cb2 0x22b2011c1710022 0x132435384fd004a 0x1afc0ec85570ac2) (w 0x4403c894305e2 0x10f449c402580e6 0x26b426486a709fa 0x155c2ae86b903b2))))) (q (q (q (q (w 0x11c0b880110a22 0x12ac5694027886e 0x9c35d85870cb2 0x2f5c56c8033004a) (w 0x17040118437008e 0x5c42fd81810b3a 0x144435885430a8a 0x1cc008819d000a)) (q (w 0x2c0018009000e 0x6042e08023177a 0x67435885430a8a 0x1c002801100e6) (w 0x2c2fd859d0012 0x6ba003c06502e2 0xc060807904aa 0x65c06386b08017))) (q (q (w 0x2f040a688528047 0x79c011813f070a 0x2b4060800b12de 0xd5c008817100f2) (w 0x1c00280030012 0x1600280071662 0x213c039801b007d 0xe0328003000a)) (q (w 0x47c073879316b5 0x16d400140058706 0x774026849c800f 0x31441a40098006) (w 0x240d089731012 0x57420c88a10bde 0xc072801902da 0x18a431187fa8013)))) (q (q (q (w 0x29ca005c00309d2 0x76c52186a10d5a 0x4600189771862 0xcc41a84c90b52) (w 0x640b681a10456 0xea011c00301ca 0x12c28a85930066 0x29c41840258006)) (q (w 0xb6361804b004f 0x202408781d7028d 0x94218802d038a 0x4c01186c3002e) (w 0x34400180190012 0x14545f689268013 0xa2011c00301ca 0x5e453986ad060a))) (q (q (w 0x68441a84c90b52 0xc072801902da 0x1b0c0778026804b 0x9e41480250096) (w 0x132401c81db0045 0x9a4013402d8a2a 0xd7c08d867a804f 0xc361801909d2)) (q (w 0x240198026806f 0xc28281bc8013 0xb400c80b0804f 0x33401380250096) (w 0xc095882b1052 0xa004c0090066 0x16940014025899e 0xb610a8088804f)))))))) (q (q (q (q (q (w 0xcc00480650f89 0x110c11c83188013 0x17c306840b0166 0x5ec418861703ce) (w 0x1f1407284cf09d2 0xee0018019022a 0x17bc4b980f50559 0x3940b684390832)) (q (w 0x29ca029c0030032 0xa7411c82e701ea 0xec02988310c1a 0x5b43e287fb0872) (w 0x14e001801901ca 0x195c0e3405597d6 0x157407284310d76 0x422030c003106a))) (q (q (w 0x10e41ab8061086a 0xc002812b17d6 0x5b405d809280c3 0x1e1c00180e50032) (w 0x1403080e701ee 0x2a002c00900aa 0x217a005c4390076 0x8c029815d0862)) (q (w 0x1e4407280b50096 0x2c41587c503ca 0xb40bd400b8006 0x24002800b0006) (w 0xb63c880b48047 0x184407a81790559 0x640b686b30c6e 0xea4034843901ca)))) (q (q (q (w 0x2c01180031056 0xa002c009000a 0x106400140098c3e 0x8e30e80028017) (w 0xa01dc4e90005 0x16b400140538b56 0x1862e9800280ab 0xa033c5d10005)) (q (w 0x172c00140698b9a 0x1ce210800280db 0xa03cc41f0005 0x844001407b8c36) (w 0x2062e7800280fb 0xa044c4230005 0x105c001408d92ee 0x2565ea80028127))) (q (q (w 0xa056c62f0005 0x2fd400140b1923a 0x2e62b38002816b 0xa05dc2a10005) (w 0x26ec00140bd893a 0x31e5218002818b 0xa065c5fd0005 0x181400140cf8b2e)) (q (w 0x34e567800281a3 0xa06bcb610005 0x278400140d981e6 0x1c6038800281bb) (w 0xa070c7b90005 0x44400140e78c22 0x6600c800281d3 0xa072c0e50005))))) (q (q (q (q (w 0x1e9c00140ed8292 0x3de411800281e7 0xa07cc9730005 0x1c0a140fb82f2) (w 0x3fe4f3800281fb 0x92a082c7610005 0x21bc0014007800e 0x1be0378002820f)) (q (w 0xa084c3050005 0x169c001410b842a 0x38e0718002821f 0xa088c21d0005) (w 0x1ac0014119831a 0x47e0bd800280d7 0xa091c9df0005 0x17400140b7816e))) (q (q (w 0x46e08d800280bb 0xa095c15d0005 0x44c001412f82da 0xe4d780028227) (w 0x23b2002c0330009 0x39401d806d01d6 0x47e08f810b0032 0x39a084c6ad0211)) (q (w 0x32073c2bf0c6e 0x39c002413182ae 0xeac13940e7823e 0x47c00280e703ce) (w 0x4ce01380c081cf 0x6c0d780b90359 0x2f3c0764135832e 0x175c0b589b901db)))) (q (w 0x65c00d883d026a 0x144032800501ce 0x39e3068ade80a3 0x960128bcf020d) (w 0x249c00c80dd00d9 0x6ec0e5067a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15234908292),(2,6845644852),(3,477431043625361412),(4,15638012073),(5,1646789),(6,120957017735308),(7,106115154387097),(8,609136625364818933144106639412),(9,13422501913),(10,128657491853445),(11,12953329760),(12,1908838),(13,4362510361),(14,12215140406),(15,128657491853475),(16,60480052191273),(17,1908905),(18,13489717301),(19,11342233644),(20,1327156),(21,12953329817),(22,6641264751987539738669),(23,33234614845368064998224972725241675801),(24,6789226034488081571913),(25,181),(26,9445795929611163263020),(27,106109717970988),(28,120960776290437),(29,1941548),(30,31435871668058053327265809),(31,548916),(35,13423403111),(36,2150192940648630472857590832898114),(37,1810528),(38,1810651),(40,1491046),(41,1925347),(42,1859747),(43,963870387895803956),(45,8117436691625769435180),(46,900820542130692198),(48,129757942939812),(49,972883079071244341),(50,153),(51,129757540286628),(52,129757943185572),(53,137451235778662),(54,129757943185604),(55,13490266275),(56,129755862343813),(57,1613957),(58,30240126869539),(59,900803498022609028),(60,1679557),(61,1908937),(62,11342749859),(63,9731940396),(64,127558517031076),(65,128657692753944),(66,120960775897220),(67,918813498284212269),(68,101166412267564),(70,127558516809861),(73,15168282825),(74,905324691983769733),(75,819747502366670951),(76,12214247431),(78,12953575441),(79,131407344418919),(80,1153027619760635948),(81,7121298996997542584416),(82,77380034168492422027870305),(83,77379369892022389955960884),(84,11678236816),(86,9076559283872664272998),(87,2150192938532715113596965181997116),(88,127558517072036),(89,328785315336847385),(90,1062973770363863209),(91,129755325423660),(92,13758652460),(93,129204428759084),(94,14765711561),(96,12886278208),(98,15705260229),(99,135255702519986),(100,38551851406509712621966464366888673377),(101,13490266156),(102,864791196093284397),(103,13154721836),(104,129208186863660),(105,129755526758563),(106,2150190462955126202613660083421190),(107,1062973770362748981),(108,140751448383532),(109,1153027618217525292),(110,129756801982566),(111,129755325407276),(112,1062958375992705126),(113,16577273900),(114,1859686),(115,3246955758233149841433),(116,119859922100268),(117,147),(118,761198503824629805),(119,13490462816),(120,1126006021661507728),(121,108863933456486),(122,135255098613943),(123,15168250020),(124,15772483780),(125,129204697235558),(126,128105185615924),(127,127558517211300),(128,133),(129,14698422455),(130,130854166012006),(131,15839338598),(132,135254628778147),(133,11074297900),(134,92369849450536),(135,127557107482668),(136,11342749740),(137,11006689333),(138,98966247776308),(139,1153027619761102892),(140,13490266265),(141,8818606644301526777952),(142,999899733328912537),(143,835628),(144,74356059178275094559613072),(145,15771967652),(147,74357276821027540077830291),(148,1004420927356928096),(149,1646688),(150,450664581569994663533170180148),(151,15571108045),(152,120960977207436),(153,105559961894956),(165,291299320180902241421312726965143795318800),(169,14698143899),(170,1269907),(171,1794203),(173,2150192938532899585548998687637570),(178,1810587),(181,7084306385121254539317),(183,40134926139417),(197,74356981659611562715431009),(200,1810637),(201,12953329809),(202,53330005188633),(203,12886147096),(204,12953329823),(209,2109625644048910559983458307932166),(215,12886229056),(216,855770800954933292),(217,4021858615968053665830),(218,31435871731112847029248008),(219,990879889287684140),(223,12953436321),(224,106113677860960),(232,61026586763311),(236,963875885453852697),(237,98968060067892),(240,32988905971753),(241,1067472970534256684),(242,12013019161),(244,10200907800),(251,1153027620230905952),(258,1153027618821111852),(265,9445732885816805957728),(267,1153027620231053408),(272,118210453561440),(273,1153040265822601312),(275,8744747603265825538092),(279,12886253632),(282,1108003719121911904),(283,633883637500336689738950049836),(286,15772139683),(295,10872168473),(296,1017909734395904163),(300,463925193955016791),(301,100616656707686),(305,783718705347731559),(307,819754098429009974),(309,9076766467048917327968),(310,8781505959783715618860),(311,574461911225524617121948041319),(318,106115154387096),(320,14161297540),(334,3837251554846148182041),(342,70730204146705235390537773),(347,549710667369536414716009046057),(351,7248191533),(353,118210453495961),(357,106114751537196),(358,1062946280492531756),(361,1062946280089681964),(383,19344621101943064459608070),(395,106114751733804),(397,11879653420),(401,70125113998062017867710609),(428,4021858630813608386630),(431,12953460780),(458,436885451295793158),(508,89070240825411),(513,108312768168068),(514,109412279795844),(516,124805442584708),(518,140212453947362484370571764878481408786438),(522,100067035111527),(536,14362935495),(540,16577388646),(543,129205368447020),(550,131403116462125),(564,120407396073604),(571,3800421122591875735577),(605,14026940512),(606,941364485729419361),(634,999917328065290336),(647,140750441865369),(650,14564384864),(653,119311441272928),(656,14563876960),(658,77682191642742457229213740),(659,977398780306587745),(663,106114751643692),(667,15637749862),(677,981896881704689708),(692,122610245099616),(696,122610177982561),(699,17248551009),(710,65591937322412338755010656),(713,9445732885817342558304),(714,9445732885816805687392),(746,53332488683551),(749,98960409075757),(760,109962437927015),(763,1071984266945257574),(778,1153027619828269100),(789,810740302977589293),(810,729666712316706881),(834,106115086327859),(865,17248559200),(870,14647012050793696116740),(920,89070240825351),(932,3911142140323983622210),(938,12214337590),(940,900808995714924616),(946,12953575568),(947,262472306053458114634186244126),(949,756693807639068712),(959,963859390498111574),(961,7896035226495378194534),(982,12953460894),(1039,106115691372688),(1058,3800421132487614677033),(1080,3557138473),(1102,117657945514073),(1111,1941564),(1113,4026982453),(1122,463904850171019305),(1133,117661167190105),(1142,108312969625746),(1152,9224480051020600803506),(1162,3691421732),(1168,30239120105491),(1185,6510272574),(1215,29140413947940),(1221,40134926082070),(1234,15771918490),(1243,163424709612943488351884935172),(1247,3691421741),(1251,743151115872550920),(1254,1053962173935091798),(1258,6174449709),(1266,860244157367992361),(1270,1957950),(1276,1810492),(1282,34088551882790),(1283,121510733267122),(1284,463904850171043881),(1292,53332219781145),(1298,436897547534540832),(1304,8032096675654088038385333802631174),(1306,360328107062009881),(1315,109961364119641),(1324,1053962173263577112),(1337,1053962173263806516),(1339,436897545118228497),(1340,262472608284849956899566780422),(1351,5905784839),(1352,9076653868811559428119),(1354,548914),(1368,396352504088174609),(1399,29017208385589903601303558),(1400,432395046680494125),(1420,6308765751),(1428,4021719004379605180441),(1446,120960776331460),(1448,74356907868128918665347224),(1457,10872881176),(1465,6510305340),(1468,3247018808627530489881),(1471,26598397398572473734340630),(1474,7181140013),(1503,106115154387040),(1504,6789226034488282898505),(1511,15905234989),(1515,6912745519),(1517,8560081976655387877385),(1525,106115154387046),(1544,463901001746030614),(1547,7121298997547969486944),(1565,117654254452803),(1570,3800358068347996520473),(1574,11275542568),(1575,12080848948),(1584,418884799030812742),(1609,119860458971290),(1611,30240126869509),(1621,463924643527991334),(1632,30240126902313),(1647,83018027180057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2470910 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x142062c1270189 0x3ac07040dd81ba 0x9402880dd0862 0x39a06ec03b000a) (w 0x18f43218b73000e 0x11400087890f4a 0x61ca82bf0756 0x3d407d82ad01fd)) (q (w 0x374003c019025e 0x14421c80e517d6 0x4ca06ec005068e 0x6c06e8799072a) (w 0x3ec52c40dd800a 0x2fac07a8019025e 0x10e407280dd032e 0x376002834700a2))) (q (q (w 0x18c28a8783035d 0xd1c028816b0726 0x6c06e8037004e 0x18ac4764027800a) (w 0x46c089806d0bee 0x2fac1a380e50032 0x3142184019979e 0x10e4072810700da)) (q (w 0x1ac0568631179e 0x41429b80ed01e6 0xeac00c816b04b6 0x144013801b0872) (w 0x65a013c0dd000a 0x9c0cb8019006e 0x66002805101ba 0x39c4304027807e)))) (q (q (q (w 0xfec1fe80250a22 0x6c4278beb1002 0x6402887cb004e 0x218400980e6804b) (w 0x9409583fb07fa 0x6c4278beb1002 0x643e58051004e 0x1e9405e814a8033)) (q (w 0x15042a28b850d12 0x7d44ea897f0166 0x22c04780910f12 0x2dcc02080450086) (w 0x9628883ab072a 0x88a002c03f0009 0x172013c6c30976 0xd1c00380190232))) (q (q (w 0x14421c811f000a 0x2641ca400581ca 0x6c2003c0571876 0x89c0c981990eca) (w 0x24c539401982ae 0x2a40a9800c806f 0x9c06d400d810e 0x1d9402d40278d86)) (q (w 0x1b0c11b403f8596 0x1fc29281b68083 0x185401f83ed0eca 0x19c2fc89c6807f) (w 0x13400c404380da 0x1a3c34a869d1202 0x2c408780d100c2 0x116004800b0222))))) (q (q (q (q (w 0x2f2028c06f0051 0xeac014405b93f2 0x1bc02dc00700b6 0x14445b14045808a) (w 0x116037804500bb 0x102412b868f0241 0x25414680b10646 0x1bc00483170222)) (q (w 0x3ac20440098702 0xafc31b8071016a 0x24028806f0016 0x3a40144009808a) (w 0x2c02b80bd009a 0x8417189b6808b 0x7ac5bf88c514ee 0x24541fc876b03f6))) (q (q (w 0x40400e80eb065a 0x3da00ecb63000a 0x74028c0550216 0x1f0200ec009008a) (w 0x59464940459982 0x1c05e8191009a 0x2692003c01d00b6 0x1745a6808302ca)) (q (w 0x1c27f8511113a 0x68c4a140078016 0x62a005c00504b2 0x2c3bf86a70a2e) (w 0x10143018a771432 0x2a3c140876b08d2 0xf4408080eb03d2 0x76002805d06ae)))) (q (q (q (w 0x3ac5b183f90049 0x7600e80290202 0xf04081823d006d 0x22bc06b403780aa) (w 0x15401b80510756 0xcc0048007003a 0x9d432c8a30800f 0x26dc36680590336)) (q (w 0x2824608892103a2 0x325c03a82450042 0x9b2004c0050c06 0x6640df87650a5e) (w 0x77c503401d8326 0x1d940f18019012e 0x140c980df003a 0xfb408e87ac8033))) (q (q (w 0xb0c1e081030ae2 0x1ac200ec3830056 0x1430186b50366 0x3bc03280068057) (w 0xde08580d2800f 0x1fc20a8077051d 0x4441698073059a 0xc94003803b019e)) (q (w 0x5541d14051800a 0x1f4476844d03b6 0xf941374059811a 0x55c078839f017e) (w 0x6fc34684db0262 0x4bc008808101fe 0x15403e834304a2 0xc9402b84c90052)))))) (q (q (q (q (q (w 0x292008c00501fa 0x48c07c86ab00b2 0x1ac4539863700a6 0x3f42a08191009a) (w 0x4c4061868080a7 0x3fc0df809f001a 0x1f4128812f0246 0x14c080802900aa)) (q (w 0x3f400380510022 0x360328005064a 0x1d5401189bf00a1 0x36032800d07a2) (w 0x6417f809d07d9 0x197414e8c4506be 0x8412281950cae 0x1fec41488310f8a))) (q (q (w 0x1c2f883d10f22 0xd6453c4011800a 0x201432e86590bba 0x281435f80ab0d62) (w 0x1d942a08a090d7a 0x37c1f6803f075e 0xec00280070be2 0x9601280448033)) (q (w 0xd7c0038a470031 0x2641e88755004a 0xe3c0088685152a 0x9f2006c065001a) (w 0xa2007c00d001e 0x42c0344011816e 0xec008401980aa 0x1ac459486b48023)))) (q (q (q (w 0x5bc50c840c804b 0x142a2854314ee 0x4414e8243004a 0x1f1408a87fb0be2) (w 0x1c41687911062 0x4040864011800a 0xf04548403f816e 0x262c02f8043067a)) (q (w 0x3ac3ac84030006 0x1c08086a703d2 0x10c01d80b68087 0x2dc04240438076) (w 0x1c293803b0202 0x1cc453b800a808b 0x10fc2a589cd002a 0xd5c1e885d50782))) (q (q (w 0x2d8c02681910a82 0x2c05d801e8017 0x10c0228191009a 0x291c01d835f007e) (w 0x3400780070be2 0x2004000400b800a 0x291c1d581e10f82 0x44005800f000e)) (q (w 0x2f0441a4001801e 0x2005c0051062 0x812000c00d003a 0x1f407f400d8d86) (w 0x1b0c1108216801f 0x441a87fb064a 0x85c1e080408023 0x43618017001a))))) (q (q (q (q (w 0x34626401586be 0x1d9a006c001002a 0x1aec35e852b02ee 0x11f431b867b0cae) (w 0xeac35a86b3170a 0x14540948592803b 0x5c1d586b50a82 0x3400086c30022)) (q (w 0x8c192801c802f 0x4400b886b1012 0x3600680010d86 0x2de409686b9005d) (w 0x20c43e28829084e 0x1400384df11b6 0x26fc41f87488023 0x19ec32b86bb0ac6))) (q (q (w 0x1ad45c286370c86 0x1b0c00883ab057e 0x40118325177e 0x190c6308748802f) (w 0xafc21386b50c7a 0x1fec40288010756 0x137c46d8001002e 0x1400a8007001a)) (q (w 0x7042908026802f 0x18dc4f6867a803b 0xe2c60b83af057e 0x9e3618023064a) (w 0x102c051826300c1 0x110440f83150cee 0x165425284bb0b1a 0xe0c01885570b26)))) (q (q (q (w 0x1acc31b89bf0ffa 0x141c21386b50a82 0xeac01385f1100a 0x1b0c00e81c1000e) (w 0x3400b8005189e 0x1294109400d8002 0x1afc2ee8557146a 0x150400388310d7a)) (q (w 0x4940fb4017800a 0x1a9c361833d06f2 0x9144148017075e 0x5414e80250472) (w 0x20c441a87c50d86 0x343018001000e 0x12ec01a4017800a 0x9e36180a0803b))) (q (q (w 0x52017ccdf0469 0x3400b801590e2 0x150436180a6802f 0x40088027004a) (w 0x5c00688310f8a 0x460068015000e 0x1d941e2801d0041 0xd7c08b82171052)) (q (w 0x5600286c30076 0x85c34289e50ea9 0xf44361835f004e 0xaa00ac015000a) (w 0x146c09485930a82 0x20a412286c30382 0x1a1c6554017800a 0x91400b8835108a))))))) (q (q (q (q (q (w 0x1400388311052 0x1e00a86c30a1e 0x25fc361850f0d09 0x400a800703ea) (w 0x60198011001a 0x33c18d84810191 0x1401180cb01b2 0x2644278394800f)) (q (w 0x3600080cd0036 0x1ec0608019049d 0x65c00680070076 0x46000838d0aee) (w 0x4418801b10a5 0xf432c80d4802b 0x1e443fd8a250042 0x6741338b19105a))) (q (q (w 0x542f885110036 0x5e0008005032e 0x1e643ff80091055 0x4288883d109e) (w 0x2400880168013 0x65c2bb800d000e 0x2d42003c001071a 0x1454095804701c6)) (q (w 0x20f2004c0050992 0x3341d5801b1166 0x40cb80070012 0x102c02781b48013) (w 0x3600280cf0112 0x1ad45c2884f02b5 0x3406683ab0036 0xe3400481d9084e)))) (q (q (q (w 0x4ac00980150c02 0x140008197000e 0xcb4031834c8013 0x428a883d1056) (w 0xed42ab82b6801b 0x6c1338b190ff6 0x140cb8515001a 0x11dc415400d8002)) (q (w 0x4002883d0ffe 0x99c1da8b788023 0x340ec84270022 0x4c00a86010012) (w 0x140cb80070256 0x26c04f40078002 0x1e4091867b097a 0x33c088831b0196))) (q (q (w 0x14011803b01b2 0x1e641ca882a8013 0xb2006c001109e 0x36006801b105a) (w 0xa2008c0010181 0x5e01d807b0032 0xa405c8109003d 0x2c35384c9018e)) (q (w 0x4400d81e5002e 0x15dc00680090726 0x260008007032e 0x7640da8bdb1955) (w 0x1a4201859b04d6 0xc6c00c840b00e6 0xec06780e30222 0x4ac00a8601008e))))) (q (q (q (q (w 0x2e00080050046 0x15a4117800301fd 0x13d428a826b0072 0x4ac02386a70992) (w 0x762006c0050002 0x2e142a0800d0092 0x213c41583ab0d6a 0x54300800b0046)) (q (w 0x4002812b0026 0x1954001800e801b 0x145413580390ad2 0x11c35384c909ea) (w 0xe00280230256 0xc0ec8427015d 0x12c2ed882d170a 0x1c005800d0036))) (q (q (w 0x4ac00980150c02 0x400281970012 0x2e353802e8007 0xec01b8001035d) (w 0x341d58af0801b 0xc40da85630816 0x1ffc02f800b03b2 0x1804023884f1056)) (q (w 0x4002812b002a 0x11cc5588aee801b 0xc40da8a350aca 0x17c00581d9084e) (w 0x6c5eb87910ff6 0x18040018393001a 0x4ac0238013002a 0x1400381970012)))) (w 0x3280330002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  intro h14 h28 h56 h58 h60 h62 h63 h64 h74 h93 h94 h106 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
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
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3985,(R u1 Z3 1),(R u1 Z3 1)⟩,Z881,(R u37 (R u1 Z1678 1) 37),(R u60 Z2655 60)⟩,⟨⟨Z290,Z4109,Z290,Z290⟩,Z1004,(R u101 Z1932 101),(R u120 Z2910 120)⟩,⟨(R u106 (R u74 Z486 74) 106),Z1196,Z2228,Z3491⟩,⟨(R u71 Z740 71),Z1425,Z2450,Z3895⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4009,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z905,(R u106 Z1758 106),(R u120 Z2692 120)⟩,⟨(R u71 Z328 71),Z1056,(R u101 (R u71 Z1999 71) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z531,(R u120 Z1224 120),(R u106 Z2262 106),Z3602⟩,⟨(R Z779 u14 14),(R (R u93 Z1497 93) u94 94),(R u57 Z2497 57),Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4037,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z922,(R Z1839 u164 164),(R u62 Z2771 62)⟩,⟨(R u71 Z362 71),Z1105,(R u57 Z2076 57),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z577,(R u121 Z1277 121),Z2329,Z3651⟩,⟨Z803,(R u93 Z1580 93),(R (R Z2562 u58 58) u178 178),Z3940⟩⟩,⟨⟨⟨Z162,Z4079,Z162,Z162⟩,Z964,(R u101 Z1891 101),(R u120 Z2833 120)⟩,⟨(R u65 Z431 65),(R u7 Z1148 7),Z2183,Z3359⟩,⟨Z680,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u63 Z2392 63),Z3749⟩,⟨(R u65 Z853 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),(R Z3962 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3991,(R u1 Z15 1),(R u1 Z15 1)⟩,Z885,(R u101 (R u65 Z1704 65) 101),(R u60 Z2662 60)⟩,⟨⟨(R Z298 u69 69),Z4119,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1014,(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨Z497,(R Z1208 u56 56),Z2232,Z3500⟩,⟨(R u71 Z748 71),Z1432,(R (R Z2461 u64 64) u176 176),Z3899⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4017,(R u1 Z45 1),(R u1 Z45 1)⟩,Z909,Z1787,(R u37 Z2712 37)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u93 Z1067 93),Z2026,(R (R Z3050 u124 124) u127 127)⟩,⟨Z541,(R u120 Z1228 120),Z2276,Z3608⟩,⟨Z787,(R u62 Z1515 62),(R u121 Z2516 121),Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4043,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z935,Z1865,(R u120 Z2783 120)⟩,⟨(R u71 Z367 71),Z1121,(R u121 (R u106 Z2093 106) 121),Z3318⟩,⟨(R u74 Z586 74),Z1293,(R u106 Z2356 106),Z3666⟩,⟨(R u1 Z814 1),Z1585,(R (R Z2567 u58 58) u178 178),Z3945⟩⟩,⟨⟨⟨Z181,Z4084,Z181,Z181⟩,Z970,(R u101 Z1898 101),(R u120 Z2895 120)⟩,⟨(R u74 Z472 74),(R u71 Z1167 71),(R (R Z2193 u59 59) u171 171),Z3385⟩,⟨(R Z702 u94 94),Z1373,Z2409,Z3756⟩,⟨Z865,Z1642,Z2638,(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3999,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,(R Z1734 u42 42),Z2676⟩,⟨⟨(R u7 Z312 7),Z4141,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1020,Z1957,(R u121 Z2937 121)⟩,⟨Z509,Z1213,(R u60 Z2242 60),Z3519⟩,⟨Z758,(R Z1445 u124 124),Z2483,Z3903⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,Z913,Z1813,(R u101 Z2740 101)⟩,⟨(R u7 Z339 7),Z1087,(R u120 Z2049 120),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u57 Z1245 57),(R u101 Z2310 101),Z3613⟩,⟨Z794,Z1558,(R u121 Z2529 121),Z3924⟩⟩,⟨⟨⟨Z152,Z4066,Z152,Z152⟩,Z944,Z1870,(R u120 Z2795 120)⟩,⟨Z386,(R Z1127 u94 94),(R u121 Z2106 121),Z3323⟩,⟨(R u93 Z628 93),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u106 Z2368 106),Z3694⟩,⟨(R u1 Z827 1),Z1606,(R Z2592 u122 122),Z3949⟩⟩,⟨⟨⟨Z186,Z4090,Z186,Z186⟩,(R (R Z992 u28 28) u148 148),Z1905,(R u120 Z2900 120)⟩,⟨(R u74 Z478 74),(R u71 Z1175 71),Z2214,Z3424⟩,⟨(R u7 Z720 7),Z1389,(R Z2429 u127 127),Z3820⟩,⟨Z871,(R Z1655 u94 94),Z2643,(R Z3972 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,(R u106 Z1752 106),Z2683⟩,⟨⟨(R u71 Z320 71),Z4153,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1036,(R u37 (R u7 Z1973 7) 37),(R u121 Z2941 121)⟩,⟨Z522,Z1220,(R u106 Z2253 106),Z3551⟩,⟨Z775,(R u93 Z1489 93),Z2487,Z3909⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4028,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z917,Z1819,(R u62 Z2758 62)⟩,⟨(R u7 Z343 7),Z1093,(R u120 Z2056 120),(R u63 Z3231 63)⟩,⟨(R u74 Z573 74),(R u121 (R u93 Z1268 93) 121),(R u101 Z2317 101),Z3641⟩,⟨Z799,(R u63 Z1563 63),Z2548,Z3928⟩⟩,⟨⟨⟨Z158,Z4071,Z158,Z158⟩,Z950,(R u37 Z1885 37),(R u63 Z2817 63)⟩,⟨(R u74 (R u65 Z415 65) 74),(R u7 Z1139 7),(R u106 (R u74 Z2158 74) 106),Z3328⟩,⟨(R u93 Z641 93),Z1353,Z2383,Z3706⟩,⟨(R u65 Z845 65),Z1620,Z2606,Z3954⟩⟩,⟨⟨⟨Z247,Z4094,Z247,Z247⟩,Z999,(R u37 Z1910 37),(R u120 Z2906 120)⟩,⟨(R u106 (R u74 Z482 74) 106),Z1184,Z2220,Z3446⟩,⟨(R Z728 u143 143),Z1393,Z2436,Z3825⟩,⟨Z877,Z1659,Z2647,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3986,(R u1 Z5 1),(R u1 Z5 1)⟩,Z882,(R u101 (R u65 Z1692 65) 101),(R u60 Z2656 60)⟩,⟨⟨Z293,Z4116,Z293,Z293⟩,Z1005,(R u101 Z1934 101),(R u120 Z2911 120)⟩,⟨(R u74 Z487 74),Z1199,(R u60 Z2229 60),Z3493⟩,⟨(R u71 Z742 71),Z1426,(R (R Z2456 u64 64) u176 176),Z3896⟩⟩,⟨⟨⟨Z35,Z4010,Z35,Z35⟩,Z906,Z1761,(R Z2697 u124 124)⟩,⟨(R u71 Z330 71),(R u93 Z1058 93),(R u101 (R u71 Z2000 71) 101),(R u121 Z3039 121)⟩,⟨Z535,Z1225,(R u106 Z2264 106),Z3603⟩,⟨(R Z780 u14 14),(R (R u93 Z1498 93) u94 94),(R u57 Z2499 57),Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4038,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z924,(R Z1842 u164 164),(R u62 Z2773 62)⟩,⟨(R u71 Z364 71),Z1106,(R u57 Z2080 57),(R u120 Z3310 120)⟩,⟨Z579,(R u121 (R u93 Z1279 93) 121),(R u62 Z2332 62),Z3661⟩,⟨Z804,(R u93 Z1581 93),(R (R Z2563 u58 58) u178 178),Z3941⟩⟩,⟨⟨⟨Z163,Z4080,Z163,Z163⟩,Z966,(R u101 Z1892 101),(R u120 Z2836 120)⟩,⟨(R u74 Z467 74),(R u7 Z1149 7),Z2185,Z3372⟩,⟨(R u74 Z683 74),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u63 Z2394 63),Z3752⟩,⟨(R u65 Z856 65),Z1638,(R (R Z2618 u59 59) u179 179),(R Z3963 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3992,(R u1 Z16 1),(R u1 Z16 1)⟩,Z887,Z1712,Z2663⟩,⟨⟨(R u7 Z303 7),Z4121,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1017,(R u101 Z1939 101),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z499,Z1209,(R u60 Z2233 60),Z3501⟩,⟨(R u71 Z749 71),Z1437,Z2469,Z3900⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4019,(R u65 Z62 65),(R u65 Z62 65)⟩,Z910,Z1788,(R u37 Z2716 37)⟩,⟨Z334,(R Z1072 u69 69),Z2029,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z546,Z1235,(R u37 Z2278 37),Z3609⟩,⟨Z788,(R u62 Z1518 62),(R u121 Z2519 121),Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4044,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z938,Z1867,Z2786⟩,⟨(R u71 Z368 71),(R Z1123 u94 94),(R u121 (R u106 Z2096 106) 121),Z3319⟩,⟨Z591,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2359,Z3668⟩,⟨(R u1 Z819 1),(R u93 Z1590 93),(R Z2588 u122 122),Z3946⟩⟩,⟨⟨⟨Z182,Z4087,Z182,Z182⟩,Z971,(R u101 Z1899 101),(R u120 Z2896 120)⟩,⟨(R u106 (R u74 Z473 74) 106),(R u71 Z1169 71),(R (R Z2194 u59 59) u171 171),Z3386⟩,⟨(R u7 Z710 7),Z1374,Z2412,Z3774⟩,⟨Z866,Z1651,Z2639,(R Z3968 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4000,(R u65 Z22 65),(R u65 Z22 65)⟩,Z895,(R Z1737 u42 42),Z2677⟩,⟨⟨(R u7 Z314 7),Z4142,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1021,Z1958,(R u121 Z2938 121)⟩,⟨Z514,(R u120 Z1215 120),(R u60 Z2243 60),Z3545⟩,⟨Z764,(R Z1446 u124 124),Z2484,Z3904⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4024,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z914,Z1814,(R u101 Z2742 101)⟩,⟨(R u7 Z340 7),Z1089,(R u120 Z2051 120),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R u57 Z1250 57),(R u101 Z2311 101),Z3632⟩,⟨Z795,Z1559,(R u121 Z2532 121),Z3925⟩⟩,⟨⟨⟨Z155,Z4067,Z155,Z155⟩,Z945,(R u37 Z1874 37),Z2798⟩,⟨Z387,(R Z1128 u94 94),(R u121 Z2109 121),Z3324⟩,⟨Z629,(R u74 Z1328 74),(R u106 Z2373 106),Z3696⟩,⟨(R Z833 u145 145),Z1608,(R Z2593 u122 122),Z3950⟩⟩,⟨⟨⟨Z187,Z4091,Z187,Z187⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1906 37),(R u120 Z2902 120)⟩,⟨(R u106 (R u74 Z479 74) 106),Z1177,Z2217,Z3425⟩,⟨(R u7 Z722 7),Z1390,(R Z2432 u127 127),Z3821⟩,⟨Z873,(R Z1656 u94 94),Z2644,(R Z3973 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4005,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,(R u106 Z1753 106),(R u120 Z2685 120)⟩,⟨(R u71 Z321 71),(R (R Z1047 u5 5) u29 29),(R u37 (R u7 Z1974 7) 37),(R u121 Z2942 121)⟩,⟨Z523,(R u120 Z1221 120),Z2256,Z3598⟩,⟨Z776,(R (R u93 Z1494 93) u94 94),Z2488,Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4029,(R u65 Z71 65),(R u65 Z71 65)⟩,Z918,Z1820,Z2760⟩,⟨(R u7 Z344 7),Z1094,(R u120 Z2057 120),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u74 Z574 74),(R u121 Z1270 121),(R u101 Z2320 101),Z3642⟩,⟨Z800,(R u63 Z1571 63),Z2551,Z3929⟩⟩,⟨⟨⟨Z159,Z4072,Z159,Z159⟩,Z952,(R u37 (R Z1888 u5 5) 37),(R u63 Z2821 63)⟩,⟨(R u74 (R u65 Z418 65) 74),(R u7 Z1143 7),(R u106 (R u74 Z2161 74) 106),Z3351⟩,⟨(R u93 Z644 93),Z1355,(R u63 Z2385 63),Z3742⟩,⟨(R u65 Z847 65),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2607,Z3955⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4104,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1000,(R u37 Z1911 37),(R u120 Z2907 120)⟩,⟨(R u74 Z483 74),Z1187,Z2221,Z3469⟩,⟨(R u71 Z733 71),Z1421,Z2437,Z3854⟩,⟨Z878,(R u37 (R u1 Z1666 1) 37),(R u60 Z2649 60),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3987,(R u1 Z6 1),(R u1 Z6 1)⟩,Z883,(R u101 (R u65 Z1698 65) 101),Z2657⟩,⟨⟨(R Z295 u69 69),Z4117,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1008,(R u101 Z1935 101),(R u57 Z2926 57)⟩,⟨Z493,(R Z1205 u56 56),Z2230,Z3495⟩,⟨(R u71 Z745 71),Z1428,(R (R Z2458 u64 64) u176 176),(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4011,(R u1 Z38 1),(R u1 Z38 1)⟩,Z907,Z1765,(R u37 Z2703 37)⟩,⟨(R u71 Z331 71),(R u93 Z1060 93),Z2011,(R u121 Z3040 121)⟩,⟨Z538,(R u120 Z1226 120),Z2267,Z3604⟩,⟨(R Z782 u14 14),Z1511,(R u57 Z2503 57),Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4039,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z926,(R Z1843 u164 164),(R Z2776 u56 56)⟩,⟨(R u71 Z365 71),Z1109,(R u57 Z2083 57),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨Z581,(R u121 (R u93 Z1280 93) 121),(R u62 Z2343 62),Z3663⟩,⟨Z806,(R u93 Z1582 93),(R (R Z2565 u58 58) u178 178),Z3942⟩⟩,⟨⟨⟨Z164,Z4082,Z164,Z164⟩,Z967,(R u101 Z1895 101),(R u120 Z2839 120)⟩,⟨(R u74 Z469 74),(R Z1151 u151 151),Z2188,Z3382⟩,⟨(R u74 Z685 74),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u63 Z2401 63),Z3753⟩,⟨Z859,Z1639,(R (R Z2619 u59 59) u179 179),(R Z3965 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3993,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z891,Z1724,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z304 7),Z4122,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1018,(R u101 Z1940 101),(R u121 Z2935 121)⟩,⟨Z500,Z1210,(R u60 Z2240 60),Z3505⟩,⟨(R u71 Z751 71),(R Z1443 u124 124),Z2479,Z3901⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4020,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z911,Z1791,(R (R Z2722 u61 61) u181 181)⟩,⟨(R u7 Z336 7),Z1076,(R Z2034 u56 56),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z551,(R u57 Z1239 57),(R u37 Z2281 37),Z3610⟩,⟨Z790,(R (R Z1521 u14 14) u29 29),(R u121 Z2523 121),Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4045,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z940,Z1868,(R u120 Z2791 120)⟩,⟨(R u71 Z369 71),(R Z1124 u94 94),(R u121 (R u106 Z2100 106) 121),Z3321⟩,⟨Z597,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u106 Z2362 106),Z3670⟩,⟨(R u1 Z821 1),(R u93 Z1591 93),(R Z2589 u122 122),Z3947⟩⟩,⟨⟨⟨Z183,Z4088,Z183,Z183⟩,Z973,(R u101 Z1901 101),(R u120 Z2898 120)⟩,⟨(R u106 (R u74 Z476 74) 106),(R u71 Z1171 71),(R (R Z2195 u59 59) u171 171),Z3388⟩,⟨(R u7 Z713 7),Z1378,Z2415,Z3810⟩,⟨Z868,(R Z1653 u94 94),Z2641,(R Z3969 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,(R u106 Z1749 106),(R u120 Z2679 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4147,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1022,(R u37 (R u7 Z1962 7) 37),(R u121 Z2939 121)⟩,⟨Z515,(R u120 Z1217 120),(R u106 Z2250 106),Z3547⟩,⟨Z765,(R u93 Z1485 93),Z2485,Z3905⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4026,(R u65 Z68 65),(R u65 Z68 65)⟩,Z915,Z1817,Z2748⟩,⟨(R u7 Z341 7),Z1090,(R u120 Z2053 120),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R (R Z571 u28 28) u140 140),(R u57 Z1251 57),(R u101 Z2313 101),Z3633⟩,⟨Z796,(R u63 Z1560 63),Z2541,Z3926⟩⟩,⟨⟨⟨Z156,Z4068,Z156,Z156⟩,Z947,(R u37 Z1875 37),(R Z2804 u126 126)⟩,⟨(R u1 Z401 1),(R u7 Z1135 7),(R u106 (R u74 Z2152 74) 106),Z3325⟩,⟨(R u93 Z631 93),(R (R Z1336 u94 94) u122 122),(R Z2379 u126 126),Z3701⟩,⟨(R u65 Z840 65),Z1609,Z2594,Z3952⟩⟩,⟨⟨⟨Z188,Z4092,Z188,Z188⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1907 37),(R u120 Z2903 120)⟩,⟨(R u74 Z480 74),Z1182,Z2218,Z3427⟩,⟨(R u7 Z723 7),Z1391,(R Z2434 u127 127),Z3823⟩,⟨Z875,Z1657,Z2645,(R Z3974 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,Z1754,(R u120 Z2686 120)⟩,⟨(R u71 Z322 71),(R u93 Z1051 93),(R u101 (R u71 Z1988 71) 101),(R u121 Z2943 121)⟩,⟨Z525,Z1222,Z2258,Z3599⟩,⟨Z777,(R (R u93 Z1495 93) u94 94),(R u57 Z2490 57),Z3911⟩⟩,⟨⟨⟨Z88,Z4035,Z88,Z88⟩,Z919,Z1822,(R u62 Z2762 62)⟩,⟨(R Z360 u136 136),(R Z1099 u150 150),Z2059,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u74 Z575 74),(R u121 (R u93 Z1274 93) 121),(R u101 Z2322 101),Z3644⟩,⟨Z801,(R u63 Z1572 63),Z2554,Z3930⟩⟩,⟨⟨⟨Z160,Z4073,Z160,Z160⟩,Z958,(R u101 Z1889 101),(R u63 Z2824 63)⟩,⟨(R u74 (R u65 Z421 65) 74),(R u7 Z1145 7),(R (R u106 Z2164 106) u122 122),Z3352⟩,⟨(R Z647 u69 69),Z1358,(R u63 Z2388 63),Z3745⟩,⟨(R u65 Z849 65),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2613,(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z285,Z4106,Z285,Z285⟩,Z1001,(R u37 Z1913 37),(R u120 Z2908 120)⟩,⟨(R u106 (R u74 Z484 74) 106),Z1193,Z2222,Z3473⟩,⟨(R u71 Z736 71),Z1422,Z2439,Z3866⟩,⟨Z879,(R u37 (R u1 Z1672 1) 37),Z2650,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3989,(R u1 Z7 1),(R u1 Z7 1)⟩,Z884,(R u101 (R u65 Z1703 65) 101),(R u60 Z2661 60)⟩,⟨⟨(R Z296 u69 69),Z4118,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1009,(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨Z496,(R Z1206 u56 56),(R u60 Z2231 60),Z3496⟩,⟨(R u71 Z746 71),Z1431,(R (R Z2460 u64 64) u176 176),(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,Z908,Z1773,(R u37 Z2706 37)⟩,⟨(R u71 Z332 71),(R u93 Z1064 93),Z2022,(R u121 Z3041 121)⟩,⟨Z540,(R u120 Z1227 120),(R Z2274 u124 124),Z3606⟩,⟨Z785,(R u62 Z1513 62),Z2511,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4040,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z932,(R Z1844 u164 164),(R u120 Z2780 120)⟩,⟨(R u71 Z366 71),Z1112,(R Z2086 u42 42),Z3317⟩,⟨(R u74 Z583 74),Z1288,(R (R Z2351 u14 14) u42 42),Z3665⟩,⟨Z811,Z1584,(R (R Z2566 u58 58) u178 178),Z3943⟩⟩,⟨⟨⟨Z179,Z4083,Z179,Z179⟩,Z969,(R u101 Z1896 101),(R Z2858 u127 127)⟩,⟨(R u106 (R u74 Z470 74) 106),(R u71 Z1163 71),(R (R Z2191 u59 59) u171 171),Z3384⟩,⟨(R u74 Z696 74),Z1372,Z2404,Z3754⟩,⟨Z864,Z1641,Z2630,(R Z3966 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,Z892,Z1728,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z311 7),Z4123,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1019,(R u101 Z1941 101),(R u121 Z2936 121)⟩,⟨Z503,(R u120 Z1212 120),Z2241,Z3506⟩,⟨Z754,(R Z1444 u124 124),Z2482,Z3902⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4021,(R u65 Z64 65),(R u65 Z64 65)⟩,Z912,Z1799,(R u101 Z2729 101)⟩,⟨(R u7 Z338 7),Z1081,(R Z2035 u56 56),(R u62 Z3178 62)⟩,⟨Z553,(R u57 Z1244 57),(R u101 Z2304 101),Z3612⟩,⟨Z791,Z1553,(R u121 Z2525 121),Z3923⟩⟩,⟨⟨⟨Z141,Z4065,Z141,Z141⟩,Z943,Z1869,(R u120 Z2792 120)⟩,⟨(R u71 Z370 71),(R Z1126 u94 94),(R u121 Z2102 121),Z3322⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u106 Z2366 106),Z3689⟩,⟨(R u1 Z823 1),(R Z1604 u127 127),(R Z2591 u122 122),Z3948⟩⟩,⟨⟨⟨Z184,Z4089,Z184,Z184⟩,(R (R Z991 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u120 Z2899 120)⟩,⟨(R u74 Z477 74),(R u71 Z1172 71),Z2202,Z3390⟩,⟨(R u7 Z714 7),Z1388,Z2421,Z3813⟩,⟨Z869,(R Z1654 u94 94),Z2642,(R Z3970 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,Z899,Z1750,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z319 71),Z4148,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1023,(R u37 (R u7 Z1971 7) 37),(R u121 Z2940 121)⟩,⟨Z519,Z1219,(R u106 Z2251 106),Z3550⟩,⟨Z768,(R u93 Z1487 93),Z2486,Z3906⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4027,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z916,Z1818,Z2753⟩,⟨(R u7 Z342 7),Z1091,(R u120 Z2054 120),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R u121 Z1265 121),(R u101 Z2316 101),Z3635⟩,⟨Z798,(R u63 Z1562 63),Z2545,Z3927⟩⟩,⟨⟨⟨Z157,Z4069,Z157,Z157⟩,Z948,(R u37 Z1882 37),Z2806⟩,⟨(R u1 Z402 1),(R u7 Z1137 7),(R u106 (R u74 Z2156 74) 106),Z3327⟩,⟨(R u93 Z635 93),Z1341,Z2382,Z3703⟩,⟨(R u65 Z843 65),Z1614,Z2600,Z3953⟩⟩,⟨⟨⟨Z189,Z4093,Z189,Z189⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1908 37),(R u120 Z2904 120)⟩,⟨(R u106 (R u74 Z481 74) 106),Z1183,Z2219,Z3430⟩,⟨(R u7 Z725 7),Z1392,Z2435,Z3824⟩,⟨Z876,(R Z1658 u94 94),Z2646,(R Z3975 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4007,(R u65 Z33 65),(R u65 Z33 65)⟩,Z904,(R u106 Z1755 106),Z2689⟩,⟨(R u71 Z327 71),(R u93 Z1054 93),(R u101 (R u71 Z1997 71) 101),(R u121 Z2944 121)⟩,⟨Z529,(R u120 Z1223 120),(R u106 Z2260 106),Z3601⟩,⟨Z778,(R (R u93 Z1496 93) u94 94),(R u57 Z2493 57),Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4036,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z921,Z1825,(R u62 Z2770 62)⟩,⟨(R u71 Z361 71),(R Z1102 u150 150),Z2064,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u74 Z576 74),(R u121 Z1276 121),Z2325,Z3645⟩,⟨Z802,(R Z1574 u29 29),Z2560,(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z161,Z4074,Z161,Z161⟩,Z961,(R u101 Z1890 101),(R Z2829 u56 56)⟩,⟨(R u65 Z424 65),(R u7 Z1146 7),Z2170,Z3353⟩,⟨(R u74 Z679 74),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2389,Z3746⟩,⟨(R u65 Z851 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),(R Z3961 u14 14)⟩⟩,⟨⟨⟨Z287,Z4108,Z287,Z287⟩,Z1002,(R Z1931 u166 166),(R u120 Z2909 120)⟩,⟨(R u106 (R u74 Z485 74) 106),Z1194,Z2223,Z3488⟩,⟨(R u71 Z739 71),Z1423,Z2444,Z3868⟩,⟨Z880,(R u37 (R u1 Z1677 1) 37),Z2651,Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
