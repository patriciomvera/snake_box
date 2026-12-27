import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2482749 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1572871) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11208532105) (lf 1679437) (lf 9076870068535266164902)) (node (node (lf 14026940553) (lf 139649520484396) (lf 14026940553) (lf 14026940553)) (lf 16040468655) (lf 121510599237829) (lf 110621361574202983892762670)) (node (node (lf 972865490711117960) (lf 15301640259) (lf 972865490711117960) (lf 972865490711117960)) (lf 450585) (lf 16846135515) (lf 16980599019)) (node (lf 88521223381137) (lf 581699) (lf 140202699612375) (lf 3260687))) (node (node (node (lf 1122439) (lf 16912539772) (lf 1122439) (lf 1122439)) (lf 32438747488291) (lf 14832738445) (lf 15638241481)) (node (node (lf 46731190542357) (lf 102266795671606) (lf 46731190542357) (lf 46731190542357)) (lf 11879686289) (lf 8191327264458147414166) (lf 974899)) (node (node (lf 1286173) (lf 14227767375) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 68725987057741) (lf 141304224768221)) (node (lf 11208532131) (lf 97926681079912863791333380) (lf 141302345474265) (lf 3211569))) (node (node (node (lf 24740957888517) (lf 125354526933016) (lf 24740957888517) (lf 24740957888517)) (lf 1417261) (lf 5436416017) (lf 9224444023324234498218)) (node (node (lf 47830433718291) (lf 13087752250) (lf 47830433718291) (lf 47830433718291)) (lf 12282388643) (lf 53332287332425) (lf 1859763)) (node (node (lf 990878240020267148) (lf 138552693194836) (lf 990878240020267148) (lf 990878240020267148)) (lf 69823216672799) (lf 139103322218709) (lf 572022031244836926)) (node (lf 55528357404677) (lf 8486430125394151096454) (lf 15772459235) (lf 3244363))) (node (node (node (lf 1433759) (lf 125354795368476) (lf 1433759) (lf 1433759)) (lf 1062944631225090188) (lf 14698602707) (lf 139104127639781)) (node (node (lf 2214797333) (lf 14228652116) (lf 2214797333) (lf 2214797333)) (lf 4228309015) (lf 123709622493337) (lf 17114783927)) (node (node (lf 12819095703) (lf 139654889193596) (lf 12819095703) (lf 12819095703)) (lf 140200551833775) (lf 53332690034775) (lf 141304157438144)) (node (lf 56628003266595) (lf 8560262138234951729288) (lf 130307497435301) (lf 3342703)))) (node (node (node (node (lf 1409359877) (lf 1597575) (lf 1409359877) (lf 1409359877)) (lf 11879620745) (lf 6241755205) (lf 7047274597)) (node (node (lf 7674638256168252833928) (lf 12080144436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 990910679573217428) (lf 140203773452463)) (node (node (lf 32437539397651) (lf 16912449603) (lf 32437539397651) (lf 32437539397651)) (lf 4501284810151336230938) (lf 16846119067) (lf 17114816731)) (node (lf 123705863938193) (lf 1630403) (lf 8265145767599913156766) (lf 3244315))) (node (node (node (lf 1122313) (lf 98966247473176) (lf 1122313) (lf 1122313)) (lf 129204361732267) (lf 778319) (lf 7315742763)) (node (node (lf 46732801187861) (lf 109963377180726) (lf 46732801187861) (lf 46732801187861)) (lf 1466419) (lf 9076798001593970114710) (lf 811091)) (node (node (lf 51131384602653) (lf 15301640271) (lf 51131384602653) (lf 51131384602653)) (lf 33538661785629) (lf 51132995575837) (lf 140754468946156)) (node (lf 11476983971) (lf 125908377215173) (lf 8302034753247350751392) (lf 3277119))) (node (node (node (lf 112711552868493) (lf 98966515908636) (lf 112711552868493) (lf 112711552868493)) (lf 26941055082509) (lf 123709085556881) (lf 7315742765)) (node (node (lf 47832446984211) (lf 116560715481146) (lf 47832446984211) (lf 47832446984211)) (lf 29140480991253) (lf 5973385241) (lf 1040503)) (node (node (lf 4228128799) (lf 126458199326806) (lf 4228128799) (lf 4228128799)) (lf 106115691405471) (lf 139103322218653) (lf 9445881521099734106302)) (node (lf 11611185315) (lf 3837319128084159971396) (lf 15772442787) (lf 3244369))) (node (node (node (lf 1187857) (lf 100067101294636) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 46734814781461) (lf 139104127590573)) (node (node (lf 88520954929301) (lf 15436611686) (lf 88520954929301) (lf 88520954929301)) (lf 105015642841255) (lf 1008925627905638552) (lf 860249)) (node (lf 1318945) (lf 9371806279240076607646) (lf 53332690001951) (lf 3227907)) (node (lf 10847144907794593103878) (lf 876621) (lf 1044961022799544484) (lf 10200743943)))) (node (node (node (node (lf 4630683653) (lf 14227767303) (lf 4630683653) (lf 4630683653)) (lf 127555161342116) (lf 14027432133) (lf 7047274569)) (node (node (lf 1220629) (lf 13893009460) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 1761367) (lf 1144045712428351662)) (node (node (lf 10404369013426501148690) (lf 13893173320) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015911211163) (lf 68725987057755) (lf 9372081034554964132026)) (node (lf 123708011454617) (lf 46734412161093) (lf 53332690051153) (lf 3309861))) (node (node (node (lf 9740205138888510980100) (lf 10201096216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 102816082649251) (lf 1827023) (lf 4501501009324950700074)) (node (node (lf 117110136316053) (lf 117659958689846) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 5973401685) (lf 2056439)) (node (node (lf 88521223397517) (lf 16912449615) (lf 88521223397517) (lf 88521223397517)) (lf 11658617006051033448476) (lf 105181121517887267174711324) (lf 2089087)) (node (lf 15235113123) (lf 1026937276964839618) (lf 9445746396616225063072) (lf 3227973))) (node (node (node (lf 112161730035853) (lf 10469531676) (lf 112161730035853) (lf 112161730035853)) (lf 97318390292645) (lf 1008921229322190992) (lf 7315693645)) (node (node (lf 118209782161559) (lf 126456320278586) (lf 118209782161559) (lf 118209782161559)) (lf 33538661720085) (lf 5973286937) (lf 8523800679)) (node (node (lf 6375858207) (lf 126458870415456) (lf 6375858207) (lf 6375858207)) (lf 140200686117047) (lf 139103053652125) (lf 9408965512754617893054)) (node (lf 125905692565667) (lf 110514274869385) (lf 59930162274341) (lf 3211615))) (node (node (node (lf 3288604689) (lf 109962706092076) (lf 3288604689) (lf 3288604689)) (lf 7449468971) (lf 396363501956268052) (lf 1067481769849749676)) (node (node (lf 119307817394327) (lf 13423370312) (lf 119307817394327) (lf 119307817394327)) (lf 135802505322663) (lf 6376104027) (lf 8389615707)) (node (lf 53328528777233) (lf 106115624206496) (lf 105784551419033653416149022) (lf 3326211)) (node (lf 12282355879) (lf 1794253) (lf 4353927054535982596166) (lf 11543085063)))) (node (node (node (node (lf 73735) (lf 15301927012) (lf 73735) (lf 73735)) (lf 1400875) (lf 14832738501) (lf 860233)) (node (node (lf 46731190509587) (lf 125356405981236) (lf 46731190509587) (lf 46731190509587)) (lf 11879702701) (lf 4353854988144777674774) (lf 60480119504944)) (node (node (lf 120409073901723) (lf 125357748158536) (lf 120409073901723) (lf 120409073901723)) (lf 1126004372998013082) (lf 68725718605853) (lf 68727664771132)) (node (lf 2617548835) (lf 55530236715013) (lf 436900847076180000) (lf 3309863))) (node (node (node (lf 13490135177) (lf 13892780056) (lf 13490135177) (lf 13490135177)) (lf 1053937981860438178) (lf 5436448841) (lf 16040943843)) (node (node (lf 954862087519273109) (lf 138550679928886) (lf 954862087519273109) (lf 954862087519273109)) (lf 12282405043) (lf 53332287348761) (lf 2056419)) (node (node (lf 121506572181645) (lf 117661971955796) (lf 121506572181645) (lf 121506572181645)) (lf 69823216705591) (lf 139103053766869) (lf 572024230805094494)) (node (lf 55528357404707) (lf 98531217785703672605851654) (lf 6778806307) (lf 3293511))) (node (node (node (lf 1302673) (lf 13892812828) (lf 1302673) (lf 1302673)) (lf 792728653582860428) (lf 5704933395) (lf 7315497005)) (node (node (lf 963870386419851398) (lf 1597632) (lf 963870386419851398) (lf 963870386419851398)) (lf 99517749035156) (lf 123709622509769) (lf 7986798647)) (node (node (lf 14966595743) (lf 138553766936676) (lf 14966595743) (lf 14966595743)) (lf 105015911309471) (lf 9298167940976811278492) (lf 141304224555201)) (node (lf 15369412773) (lf 128107668906121) (lf 486445941139210276) (lf 3342687))) (node (node (node (lf 10805715085) (lf 123156845821996) (lf 10805715085) (lf 10805715085)) (lf 4058562945784431853606) (lf 119311307530389) (lf 8523735147)) (node (node (lf 720660063086346376) (lf 14228676692) (lf 720660063086346376) (lf 720660063086346376)) (lf 1107989974220161174) (lf 6376087579) (lf 8523833403)) (node (lf 106113677910173) (lf 1153027620231053472) (lf 140202833862875) (lf 3227913)) (node (lf 127005875298467) (lf 1794243) (lf 9076870068535266394310) (lf 12214255623))))) (node (node (node (node (node (lf 1335431) (lf 1572999) (lf 1335431) (lf 1335431)) (lf 15637733541) (lf 5436448837) (lf 9076870067985174806694)) (node (node (lf 11879587985) (lf 100067638165556) (lf 11879587985) (lf 11879587985)) (lf 11745452199) (lf 121510599237781) (lf 140203773485287)) (node (node (lf 1269787) (lf 15302418532) (lf 1269787) (lf 1269787)) (lf 434201) (lf 14832853147) (lf 16980599003)) (node (lf 106113677893785) (lf 680003) (lf 122610245099679) (lf 3293455))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 15906480269) (lf 128108541542600)) (node (node (lf 46732801155093) (lf 12886392886) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766673) (lf 9076798002144061571222) (lf 1007715)) (node (node (lf 18143888236565) (lf 14228774996) (lf 18143888236565) (lf 18143888236565)) (lf 33539064438813) (lf 53332555702301) (lf 139105067180253)) (node (lf 11476967587) (lf 97926681115943859833552900) (lf 141302345474257) (lf 3326257))) (node (node (node (lf 42334217805837) (lf 126454038577176) (lf 42334217805837) (lf 42334217805837)) (lf 26941055131685) (lf 6510223377) (lf 1941613)) (node (node (lf 47830836387863) (lf 109963645616186) (lf 47830836387863) (lf 47830836387863)) (lf 12550824099) (lf 6510288981) (lf 1728691)) (node (node (lf 990879889489035404) (lf 139652204838996) (lf 990879889489035404) (lf 990879889489035404)) (lf 11732412989545260630046) (lf 123709890928797) (lf 141304358887615)) (node (lf 55528894275589) (lf 8486466157489704943750) (lf 15369789603) (lf 3260747))) (node (node (node (lf 1695903) (lf 126454307012636) (lf 1695903) (lf 1695903)) (lf 1062946280693858444) (lf 981902380739748034) (lf 130307900350637)) (node (node (lf 1677893641) (lf 14362869846) (lf 1677893641) (lf 1677893641)) (lf 34638307680279) (lf 119311307448473) (lf 16577781975)) (node (lf 14966579351) (lf 140200551833759) (lf 69825498701915) (lf 3162371)) (node (lf 56628540137507) (lf 8560262142083443769480) (lf 1062977070778040516) (lf 3252619)))) (node (node (node (node (lf 2483101701) (lf 13422878792) (lf 2483101701) (lf 2483101701)) (lf 15637815461) (lf 7315497029) (lf 57731273498697)) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 972894631594852500) (lf 1144045712696983758)) (node (node (lf 50031738724379) (lf 16913031292) (lf 50031738724379) (lf 50031738724379)) (lf 4501284810151336165402) (lf 9224371956933029675162) (lf 17114816699)) (node (lf 123708011454621) (lf 1728707) (lf 9371954918371161129118) (lf 3178785))) (node (node (node (lf 40133852209157) (lf 100065759117336) (lf 40133852209157) (lf 40133852209157)) (lf 102815948431523) (lf 909391) (lf 7449960547)) (node (node (lf 46732801122309) (lf 12214460470) (lf 46732801122309) (lf 46732801122309)) (lf 3691421747) (lf 1777753) (lf 811059)) (node (node (lf 2213753419977885646860) (lf 15302516836) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 68723570810925) (lf 68725718556701) (lf 140754468946140)) (node (lf 12013854883) (lf 125908377247941) (lf 9445746397716005191840) (lf 3350935))) (node (node (node (lf 112711552966797) (lf 100066027552796) (lf 112711552966797) (lf 112711552966797)) (lf 59927477755949) (lf 123709085524113) (lf 68726792478821)) (node (node (lf 47832447049751) (lf 117660227125306) (lf 47832447049751) (lf 47832447049751)) (lf 4094074917) (lf 6510288969) (lf 974951)) (node (node (lf 6375612447) (lf 138552827412566) (lf 6375612447) (lf 6375612447)) (lf 140200686117051) (lf 139103053717709) (lf 9445881521099733975230)) (node (lf 12148056227) (lf 3837319128084159971336) (lf 8634112179769926238370) (lf 3342673))) (node (node (node (lf 2214731785) (lf 102266124582956) (lf 2214731785) (lf 2214731785)) (lf 4228259887) (lf 51132995510293) (lf 130307497500845)) (node (node (lf 84122774184073) (lf 16913006716) (lf 84122774184073) (lf 84122774184073)) (lf 105015642841239) (lf 1008925627905540248) (lf 2056315)) (node (lf 53328528793629) (lf 141300197744817) (lf 69825498701855) (lf 3252619)) (node (lf 11745419427) (lf 12175328519692063703106) (lf 1062975421309026468) (lf 10201653272)))) (node (node (node (node (lf 4630814725) (lf 14228185172) (lf 4630814725) (lf 4630814725)) (lf 127554490237064) (lf 14832771277) (lf 860261)) (node (node (lf 15944596496403) (lf 116560312827956) (lf 15944596496403) (lf 15944596496403)) (lf 3288719405) (lf 4353854988144777773126) (lf 7449976913)) (node (node (lf 102815008792731) (lf 116561655005256) (lf 102815008792731) (lf 102815008792731)) (lf 855786745484361882) (lf 53332555816989) (lf 2072701)) (node (lf 123708011454609) (lf 55530505183301) (lf 53332689952801) (lf 3162407))) (node (node (node (lf 10268844169) (lf 13087473688) (lf 10268844169) (lf 10268844169)) (lf 129204361715875) (lf 1958095) (lf 16040960235)) (node (node (lf 117110136348821) (lf 123157516910646) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 48934106603545) (lf 2023651)) (node (node (lf 121506840682651) (lf 16913129596) (lf 121506840682651) (lf 121506840682651)) (lf 11658900734477227884572) (lf 123709890978005) (lf 69827243663455)) (node (lf 8338730055520019054755) (lf 1630279) (lf 1859683) (lf 3162439))) (node (node (node (lf 385041) (lf 13087506460) (lf 385041) (lf 385041)) (lf 97318390292621) (lf 1728595) (lf 7315693613)) (node (node (lf 118209782210711) (lf 138550948364346) (lf 118209782210711) (lf 118209782210711)) (lf 270245118056103956) (lf 123709622509781) (lf 8523800663)) (node (node (lf 10805829787) (lf 138553498501216) (lf 10805829787) (lf 10805829787)) (lf 140200686117039) (lf 9298167940976811344076) (lf 141304359002337)) (node (lf 125906229436579) (lf 128107668906183) (lf 486445941139456068) (lf 3244383))) (node (node (node (lf 5436088337) (lf 11543371820) (lf 5436088337) (lf 5436088337)) (lf 4228243495) (lf 414377900465750036) (lf 1135037413930401964)) (node (node (lf 119307280507017) (lf 1597519) (lf 119307280507017) (lf 119307280507017)) (lf 135802505322647) (lf 8255152219) (lf 8389615675)) (node (lf 53328528744465) (lf 140750441922736) (lf 105785658228184424664121374) (lf 3350935)) (node (lf 15503581351) (lf 1925325) (lf 4353927054535982596134) (lf 11543830572)))) (node (node (node (node (lf 188423) (lf 15435874311) (lf 188423) (lf 188423)) (lf 32438747504683) (lf 15906480325) (lf 128108608659657)) (node (node (lf 46732801122323) (lf 126455917625396) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783085) (lf 122610110881943) (lf 59380607877168)) (node (node (lf 102265185861787) (lf 126457259802696) (lf 102265185861787) (lf 102265185861787)) (lf 1126002723126591642) (lf 53332555767885) (lf 563017030879117372)) (node (lf 2885984291) (lf 55531042086981) (lf 436900846807679008) (lf 3309867))) (node (node (node (lf 900803498022609030) (lf 116558433779736) (lf 900803498022609030) (lf 900803498022609030)) (lf 1053944579064430763) (lf 6510223437) (lf 16846282987)) (node (node (lf 116560313385109) (lf 139650191573046) (lf 116560313385109) (lf 116560313385109)) (lf 12550840499) (lf 5973401673) (lf 2056403)) (node (node (lf 720662262378037388) (lf 123159530176596) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823216705583) (lf 121510733455517) (lf 572024230805094462)) (node (lf 55528894275619) (lf 98531217821735768159698950) (lf 7181492323) (lf 3342663))) (node (node (node (lf 1433745) (lf 116558702215196) (lf 1433745) (lf 1433745)) (lf 1062946280693907620) (lf 6107619411) (lf 68726792429613)) (node (node (lf 1253401) (lf 13423345736) (lf 1253401) (lf 1253401)) (lf 99517749035156) (lf 123709622509721) (lf 7986667575)) (node (node (lf 10671579287) (lf 139653278580836) (lf 10671579287) (lf 10671579287)) (lf 140200551866551) (lf 9298154428528259072156) (lf 141304291885280)) (node (lf 125906229502117) (lf 8560262142083443769540) (lf 130307497681093) (lf 3178861))) (node (node (node (lf 14026940557) (lf 125355869110316) (lf 14026940557) (lf 14026940557)) (lf 11879702699) (lf 121510330785989) (lf 8523735143)) (node (node (lf 972865490711134356) (lf 14362001475) (lf 972865490711134356) (lf 972865490711134356)) (lf 1107986125593821334) (lf 4501428942933745877018) (lf 8255266875)) (node (lf 106113677910169) (lf 140750441808032) (lf 140202833862871) (lf 3162383)) (node (lf 127005875364007) (lf 1925315) (lf 9076870068535266394278) (lf 12214919222))))) (node (node (node (node (node (lf 1597603) (lf 1597447) (lf 1597603) (lf 1597603)) (lf 11879637129) (lf 6241787981) (lf 1908841)) (node (node (lf 14027071633) (lf 102266661453876) (lf 14027071633) (lf 14027071633)) (lf 12819226795) (lf 121510330671253) (lf 131407411994799)) (node (node (lf 17044376608787) (lf 15435874371) (lf 17044376608787) (lf 17044376608787)) (lf 2287666513556575436826) (lf 14967070875) (lf 16980598971)) (node (lf 123705863938201) (lf 811075) (lf 140202699612319) (lf 3326223))) (node (node (node (lf 1368199) (lf 85772107743256) (lf 1368199) (lf 1368199)) (lf 96218878664867) (lf 663631) (lf 1925227)) (node (node (lf 29139004465157) (lf 12214362166) (lf 29139004465157) (lf 29139004465157)) (lf 12953460881) (lf 9076770979996205891734) (lf 1007699)) (node (node (lf 51129505521691) (lf 14362992726) (lf 51129505521691) (lf 51129505521691)) (lf 68723570860077) (lf 68725987057693) (lf 141304224653533)) (node (lf 12013838499) (lf 117111747322053) (lf 141302345474209) (lf 3326269))) (node (node (node (lf 95118293082253) (lf 138548666662936) (lf 95118293082253) (lf 95118293082253)) (lf 59926403964965) (lf 101553310987325458780586000) (lf 7315742821)) (node (node (lf 47832447000599) (lf 12482895930) (lf 47832447000599) (lf 47832447000599)) (lf 837769598330101922) (lf 53332287332377) (lf 1126035161941164210)) (node (node (lf 1302559) (lf 123159664394326) (lf 1302559) (lf 1302559)) (lf 106115691405495) (lf 139103322218701) (lf 140204578824383)) (node (lf 10773132750418740527108) (lf 1646665) (lf 15772475619) (lf 3293515))) (node (node (node (lf 1695919) (lf 139648446742556) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 1744981) (lf 139104127639725)) (node (node (lf 2214797321) (lf 15033958496) (lf 2214797321) (lf 2214797321)) (lf 34638307581975) (lf 123709622395033) (lf 16577781943)) (node (lf 14966841503) (lf 9371810785588751483038) (lf 53332690034719) (lf 3187075)) (node (lf 56628540203047) (lf 8560262142083443753096) (lf 1062977070778040484) (lf 3187075)))) (node (node (node (node (lf 4630585349) (lf 1105999) (lf 4630585349) (lf 4630585349)) (lf 15637717129) (lf 7315628109) (lf 860263)) (node (node (lf 1812111379) (lf 109963242962996) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 990909030104334484) (lf 1076488969238724782)) (node (node (lf 10404224882845128286226) (lf 17047249022) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4501275802401721630746) (lf 1810525) (lf 16846250171)) (node (lf 106113677861009) (lf 1859779) (lf 9371950412022486253726) (lf 3277089))) (node (node (node (lf 40133852274697) (lf 102264782405656) (lf 40133852274697) (lf 40133852274697)) (lf 129204227498147) (lf 1712335) (lf 7449960491)) (node (node (lf 99516339658901) (lf 13893025846) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 53332287348821) (lf 679987)) (node (node (lf 3394471141484863324172) (lf 15435874383) (lf 3394471141484863324172) (lf 3394471141484863324172)) (lf 68723570810909) (lf 68725718491165) (lf 139105000063196)) (node (lf 15235080355) (lf 954875284611965122) (lf 9445746397716005126304) (lf 3178821))) (node (node (node (lf 112160656195725) (lf 102265050841116) (lf 112160656195725) (lf 112160656195725)) (lf 3984766960640735870988) (lf 1008921229322191048) (lf 59930565189677)) (node (node (lf 100615985504407) (lf 123157785346106) (lf 100615985504407) (lf 100615985504407)) (lf 4094074901) (lf 53332287234073) (lf 974935)) (node (node (lf 4228112407) (lf 139652339056726) (lf 4228112407) (lf 4228112407)) (lf 106115691372719) (lf 121510330736797) (lf 9445881521099197104318)) (node (lf 15369281699) (lf 3837319128084159954952) (lf 1876069) (lf 3178845))) (node (node (node (lf 3288473609) (lf 12886310956) (lf 3288473609) (lf 3288473609)) (lf 7449485359) (lf 414379549934633028) (lf 139104127393965)) (node (node (lf 119307280507029) (lf 17047224446) (lf 119307280507029) (lf 119307280507029)) (lf 100617327796375) (lf 1008925627771322520) (lf 8523849851)) (node (lf 53328528793625) (lf 141300197744801) (lf 69825364451415) (lf 3285391)) (node (lf 12282290339) (lf 1695949) (lf 1892455) (lf 10469212167)))) (node (node (node (node (lf 2508919334607006007301) (lf 14362402902) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 127555161342088) (lf 15906513101) (lf 7047258185)) (node (node (lf 46730922074131) (lf 117659824472116) (lf 46730922074131) (lf 46730922074131)) (lf 3288702993) (lf 4353854988144777773078) (lf 60480388137040)) (node (node (lf 120407194837147) (lf 117661166649416) (lf 120407194837147) (lf 120407194837147)) (lf 1126004372998078634) (lf 68725718605909) (lf 68727664902236)) (node (lf 8264866511433774596240) (lf 55531042054213) (lf 53332555735073) (lf 3211559))) (node (node (node (lf 110511187435657) (lf 109961363914776) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022243) (lf 1712209) (lf 15906726115)) (node (node (lf 98966516727957) (lf 125356540198966) (lf 98966516727957) (lf 98966516727957)) (lf 3959840803) (lf 53332287348809) (lf 2023635)) (node (node (lf 121506572230797) (lf 17046683727) (lf 121506572230797) (lf 121506572230797)) (lf 1564735) (lf 139103322218715) (lf 69827243663423)) (node (lf 1351717) (lf 56630687899719) (lf 6913040483) (lf 3211591))) (node (node (node (lf 9961593105864873607174) (lf 109961632350236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739125901) (lf 5839167571) (lf 8389501005)) (node (node (lf 819742003801809030) (lf 139650460008506) (lf 819742003801809030) (lf 819742003801809030)) (lf 12148162724) (lf 119311441764553) (lf 8523800631)) (node (node (lf 10805829783) (lf 139653010145376) (lf 10805829783) (lf 10805829783)) (lf 140200686117023) (lf 8265136760400524181660) (lf 141304359002305)) (node (lf 12148121765) (lf 128106595147913) (lf 486445941139456036) (lf 3277151))) (node (node (node (lf 5436219409) (lf 13892943916) (lf 5436219409) (lf 5436219409)) (lf 7449468967) (lf 414379549934518292) (lf 1957999)) (node (node (lf 119307817394325) (lf 1695939) (lf 119307817394325) (lf 119307817394325)) (lf 855784546461073558) (lf 6241869851) (lf 8523833451)) (node (lf 10625473221738958618640) (lf 140750441922720) (lf 105785658223678075989245982) (lf 3178761)) (node (lf 15503646887) (lf 1794255) (lf 4353900032388126785574) (lf 12080021511)))) (node (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (lf 32438613270563) (lf 13758931085) (lf 15638257893)) (node (node (lf 15944596496389) (lf 138550545711156) (lf 15944596496389) (lf 15944596496389)) (lf 12953460911) (lf 122609976533143) (lf 1007735)) (node (node (lf 119857371906203) (lf 138551887888456) (lf 119857371906203) (lf 119857371906203)) (lf 33539064504365) (lf 68725987057749) (lf 68726725247036)) (node (lf 6644080675) (lf 55531042021381) (lf 436899747296051232) (lf 3326251))) (node (node (node (lf 1155085) (lf 117657945423896) (lf 1155085) (lf 1155085)) (lf 1053944578930204834) (lf 6510223433) (lf 16040943787)) (node (node (lf 116560313417877) (lf 12886425658) (lf 116560313417877) (lf 116560313417877)) (lf 12148170915) (lf 48934106505241) (lf 2056371)) (node (node (lf 990879889489084564) (lf 125358553464916) (lf 990879889489084564) (lf 990879889489084564)) (lf 69823216705567) (lf 139103053766813) (lf 572024230804963390)) (node (lf 29140078338053) (lf 127008023060679) (lf 6913024035) (lf 3162443))) (node (node (node (lf 1302663) (lf 117658213859356) (lf 1302663) (lf 1302663)) (lf 8707655931444491223180) (lf 14430150867) (lf 59930162339885)) (node (node (lf 2214797335) (lf 1572943) (lf 2214797335) (lf 2214797335)) (lf 12148048020) (lf 119311441666201) (lf 17114783975)) (node (node (lf 12819095707) (lf 138553901154406) (lf 12819095707) (lf 12819095707)) (lf 140200551866543) (lf 9298167940976408625308) (lf 141304291885248)) (node (lf 1026919682631049378) (lf 7969930299079227113608) (lf 130307766132933) (lf 3211631))) (node (node (node (lf 10805715081) (lf 126455380754476) (lf 10805715081) (lf 10805715081)) (lf 11879702695) (lf 121510330785941) (lf 7449927727)) (node (node (lf 972861642219094152) (lf 14362894422) (lf 972861642219094152) (lf 972861642219094152)) (lf 1107989974220062870) (lf 14967087323) (lf 8255135803)) (node (lf 123705863954585) (lf 1597507) (lf 123710025162911) (lf 3211535)) (node (lf 8486322024707295297670) (lf 1925339) (lf 8781695141208057757862) (lf 12482723847))))) (node (node (node (node (node (lf 13020446854) (lf 1105987) (lf 13020446854) (lf 13020446854)) (lf 15637815463) (lf 7315529805) (lf 7047274597)) (node (node (lf 14027202705) (lf 12886376500) (lf 14027202705) (lf 14027202705)) (lf 16040452267) (lf 990910679573217476) (lf 140203773485231)) (node (node (lf 32437673631771) (lf 15436636262) (lf 32437673631771) (lf 32437673631771)) (lf 4501284810151336230954) (lf 14698569883) (lf 17114816747)) (node (lf 106113677893777) (lf 1614019) (lf 140202699579551) (lf 3195163))) (node (node (node (lf 1630343) (lf 94568200896536) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 647239) (lf 7315742819)) (node (node (lf 46731190509573) (lf 13087719478) (lf 46731190509573) (lf 46731190509573)) (lf 864788446912544912) (lf 9076798002144061472918) (lf 1007667)) (node (node (lf 18143888187405) (lf 15034081376) (lf 18143888187405) (lf 18143888187405)) (lf 68723570860061) (lf 68725718556749) (lf 1153060609606910172)) (node (lf 15235063971) (lf 125907840344261) (lf 9445746397716005191888) (lf 3211583))) (node (node (node (lf 112710479126669) (lf 139648178307096) (lf 112710479126669) (lf 112710479126669)) (lf 33538393350181) (lf 123709085556937) (lf 8389501035)) (node (node (lf 47830836371475) (lf 13893058618) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 5973385289) (lf 2023543)) (node (node (lf 2214846487) (lf 125358687682646) (lf 2214846487) (lf 2214846487)) (lf 106115691405487) (lf 123709890863261) (lf 9445881521099734106334)) (node (lf 10773348923200854310916) (lf 44535120453701) (lf 15504007331) (lf 3342667))) (node (node (node (lf 927837191354318982) (lf 98967589650476) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719403) (lf 51132995624981) (lf 139104127590605)) (node (node (lf 3246771085906328846344) (lf 15302393956) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 4353710854812276670486) (lf 1008925627905638600) (lf 16577650871)) (node (lf 8191210140627843104918) (lf 9371810785588483047582) (lf 69825498701911) (lf 3195139)) (node (lf 10846928735012479320070) (lf 745549) (lf 8707908163813707907236) (lf 3219847)))) (node (node (node (node (lf 2483200005) (lf 1695879) (lf 2483200005) (lf 2483200005)) (lf 96768164659336) (lf 3984911095072614285324) (lf 7047274569)) (node (node (lf 1812127763) (lf 12080242740) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 990910679573102740) (lf 1144045712696787118)) (node (node (lf 10404368998033204142098) (lf 13422420040) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4501284809600976371738) (lf 53332555817045) (lf 16846119099)) (node (lf 123705863905425) (lf 1613893) (lf 1843297) (lf 3178789))) (node (node (node (lf 9739988966106397196292) (lf 12886147096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 129205167038635) (lf 1695943) (lf 7181459499)) (node (node (lf 117108525703317) (lf 116560447045686) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 48934106603593) (lf 549504032302579762)) (node (node (lf 88521223397525) (lf 15436734566) (lf 88521223397525) (lf 88521223397525)) (lf 68723570745373) (lf 105181121531399715726917660) (lf 140754468831452)) (node (lf 12013887651) (lf 1026932878649893058) (lf 9445746397715736690848) (lf 3195205))) (node (node (node (lf 112161729937549) (lf 12886179868) (lf 112161729937549) (lf 112161729937549)) (lf 3984766962290204639244) (lf 941365585509941392) (lf 8389501029)) (node (node (lf 118208171548823) (lf 125356808634426) (lf 118208171548823) (lf 118208171548823)) (lf 3557072917) (lf 6510288921) (lf 974903)) (node (node (lf 6375596055) (lf 125359358771296) (lf 6375596055) (lf 6375596055)) (lf 106115691372703) (lf 139103053717661) (lf 9445881518900173848766)) (node (lf 99517413499043) (lf 119310502125765) (lf 55531981545509) (lf 3277149))) (node (node (node (lf 5435957257) (lf 13087637548) (lf 5435957257) (lf 5435957257)) (lf 4228243499) (lf 414379549934632980) (lf 1135037413930598604)) (node (node (lf 88520954929289) (lf 13422362691) (lf 88520954929289) (lf 88520954929289)) (lf 105015642742935) (lf 1794139) (lf 8389615723)) (node (lf 53328528777241) (lf 141300197630113) (lf 69825364418591) (lf 3293443)) (node (lf 15503515811) (lf 1679555) (lf 61029808365639) (lf 10470088732)))) (node (node (node (node (lf 1105927) (lf 15033491552) (lf 1105927) (lf 1105927)) (lf 127555161325704) (lf 14027432077) (lf 7047258185)) (node (node (lf 29139004465171) (lf 123157382692916) (lf 29139004465171) (lf 29139004465171)) (lf 1369121227842879504) (lf 4353827965996922093590) (lf 60480388137008)) (node (node (lf 120409073885339) (lf 123158724870216) (lf 120409073885339) (lf 120409073885339)) (lf 1126004372998078618) (lf 51133398294557) (lf 68727664902204)) (node (lf 1335331) (lf 46734143692805) (lf 436900847076180048) (lf 3227943))) (node (node (node (lf 13490069641) (lf 10201194520) (lf 13490069641) (lf 13490069641)) (lf 837765199746654370) (lf 53331750395977) (lf 15906726059)) (node (node (lf 116558702772373) (lf 126456051843126) (lf 116558702772373) (lf 116558702772373)) (lf 3959840787) (lf 6510288983) (lf 2023603)) (node (node (lf 88521223348365) (lf 17047347326) (lf 88521223348365) (lf 88521223348365)) (lf 34638576148511) (lf 123709890977949) (lf 69826438225983)) (node (lf 29140078338083) (lf 98530627489893313900199942) (lf 7181475939) (lf 3227975))) (node (node (node (lf 1187975) (lf 10469629980) (lf 1187975) (lf 1187975)) (lf 130303739076749) (lf 6107603027) (lf 8389500973)) (node (node (lf 963857191877664902) (lf 1572931) (lf 963857191877664902) (lf 963857191877664902)) (lf 12148162708) (lf 119311441764505) (lf 7986798679)) (node (node (lf 12819112095) (lf 126459138850916) (lf 12819112095) (lf 12819112095)) (lf 105015911309487) (lf 9298167940976811344028) (lf 141304358772929)) (node (lf 15369347237) (lf 128107132035269) (lf 468429893160960036) (lf 3318163))) (node (node (node (lf 9731940489) (lf 116559775957036) (lf 9731940489) (lf 9731940489)) (lf 7449600047) (lf 121510599237843) (lf 7449960551)) (node (node (lf 119307280490633) (lf 14227767363) (lf 119307280490633) (lf 119307280490633)) (lf 1107989974220161190) (lf 8255168603) (lf 8523833435)) (node (lf 88521357631641) (lf 1153027620231053472) (lf 123710025195735) (lf 3211529)) (node (lf 100617059360931) (lf 1925327) (lf 4353927054535982366758) (lf 12080701492)))) (node (node (node (node (lf 581639) (lf 16912449543) (lf 581639) (lf 581639)) (lf 58827831877675) (lf 15906611405) (lf 15638257865)) (node (node (lf 29139004497941) (lf 139650057355316) (lf 29139004497941) (lf 29139004497941)) (lf 12953460909) (lf 9076798002144061571270) (lf 974931)) (node (node (lf 119859250970779) (lf 139651399532616) (lf 119859250970779) (lf 119859250970779)) (lf 33539064504349) (lf 53332555767837) (lf 141304224768237)) (node (lf 6644129827) (lf 97926090784102505085681668) (lf 123710025212065) (lf 3178801))) (node (node (node (lf 24740957921293) (lf 123155503644696) (lf 24740957921293) (lf 24740957921293)) (lf 1053944579064422562) (lf 53331750363153) (lf 15772442795)) (node (node (lf 1237015) (lf 12482797626) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 5973401625) (lf 1859795)) (node (node (lf 990879889489084556) (lf 126458065109076) (lf 990879889489084556) (lf 990879889489084556)) (lf 69823216672815) (lf 123709890928845) (lf 572024230268092478)) (node (lf 55528894341157) (lf 7896134315035445444742) (lf 15504023779) (lf 3195211))) (node (node (node (lf 1433735) (lf 123155772080156) (lf 1433735) (lf 1433735)) (lf 1062946280693907596) (lf 14698586323) (lf 110016824868412175078228012)) (node (node (lf 18143619751945) (lf 1695936) (lf 18143619751945) (lf 18143619751945)) (lf 1499191) (lf 123709622493385) (lf 17114783959)) (node (node (lf 14966579355) (lf 139653412798566) (lf 14966579355) (lf 14966579355)) (lf 140200551866527) (lf 1826911) (lf 141304291655872)) (node (lf 1368103) (lf 8560226109437932765320) (lf 130307766132901) (lf 3285391))) (node (node (node (lf 11879456905) (lf 138550008840236) (lf 11879456905) (lf 11879456905)) (lf 12819243183) (lf 117112149942421) (lf 8523735087)) (node (node (lf 972865490711134344) (lf 15033983072) (lf 972865490711134344) (lf 972865490711134344)) (lf 450613) (lf 14832853203) (lf 17114833147)) (node (lf 123708011454623) (lf 565315) (lf 140202833862815) (lf 3244303)) (node (lf 11879637157) (lf 1053962173398220994) (lf 9076843046387410583718) (lf 12483354682))))))
set_option maxRecDepth 524288 in
private def p2482749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bb2584cb0909192c360df8a1a961702cc16b4b0988362782583c15f023d25c63338970958b19b45624b0584f608ea581c1f505ed011e02386bd0dfe2434411897895c318245704b018a3e11ba57fc41508261cba57ec45508dd2bee35e8af983b20b5257bc41d0bd52bd621e859c8ed700043b4876b0f8219141f54af38d9e22ea578c7c107d52bbe35e82d495db08641834aeb8b6a174a574c0d109492b9e1ca86150bb12b960548ae38a3e2b1a570c5b50ca6175256fc5d70d5211c2563c4c1072a11d2023c6ff113e011c563894c95bb060c0a14adb8d96257a56cc0d105f12b5e30e85e4958f1bfc49b8823121a1c0c35e86bb0d620bfc18188bb108e23b406889f705f60be40fa834f00ce063401980ff09b613742c583c1095125c61d385e2808f1bfc258845512e2011c43280a9158e11bc28f8954808f25c439087050dfe243449b8a4b10461c0c35e86b105fe0c0c45d8847000e07b447682f705f6060c0b0834d1582019c023813e95ab0c0c4234ad3866a2b26148837092e31bfc486893714961c0456480910152028c432884712e223b40c1872f0846050a564c6ff0e021c1446a890d126e292c56582ad1592199c336895b11022b460df82d2959311542588ac908e12b3e077820e95931bfc38288d5055a1c04486893714962b2c22a86cd15912b362f581cd000d2b2e49b890d063e0c74432888112e219b43974ac9871e1bac35c86af05a606d42e785eb12b52b1e3ac88ec951f1bfc486893714961c0435d8a8e8f8707b417b476d87d61db43e14ac58096098a561c6bb074a1354243423f850606a411f4ac182b6047a55fc6a30ba92a562df861d152926660be8998957b034453082fa9577034417d4ab98b7e1b8c1de861b0bfd2ade30e8210956b1b4c3768a5495671754351871695630c54189870f02b6047254fc539153d2abe15f8345062d2ab6281811c95570634152837895530aec16a47a98f021f7c3d44aa78c9e1c5a552c08300cd2a8e0e8800695430eac2434a9f88be123254ec5bf0752186c2f44a9b88c2127a54cc0cd00cd2a5e22f8486952b07342f24a938b82178a547c983151d2a461a88748951f0e9424347bd81060a0403347658eca1ef41f54a8d81a20ef42524a8b8cf6159c39f4a898b6a1752543c4430d352a161e1861f077d2a0e376871695030ab419082d294ff115424a47418b6a1b442f9473f8e821a7439f4a7d8df20c1a350c6a10d4e1cf252fc29f14bd28660c88a1894f729b40338a7982260d6418b4a6d844e29b253bc29d06e229d6144821494e70ea42f14a718cf61a52537c6b90e5926c63aa89b08f7f1efc1f54a6d86ae0c52535c35900cd29a637082f894cf228418e886886bf0d741af806694cb1c14385875a94c715ec36f874a94c30b040034a5f8392083a52ec22b0635296e0578a598a9e117424447738ee61f1a52bc2ad063e0b4a1a4c347069129562b3873c94a7054c51cc3170636055c51c4a518532019a527c35b05f1293635f848893531fac41989a912f106160c1818511c9292e380870307fd29263aa8375148f0d4c1aa8066948b08540d08216948714742ce4a41868a0be251fc1ed05f528f60f8806694770b0c0034a39850a019a51bc1cd042528d62df85e29467073c16d4a318cd21792517c1cf05a928b635d872c9457106c20c8726945307d41094a278dfe1c9a512c3bd0dc61292511c6ed0cb61c5a510c1ed000d287e3798718943b1ac418b4a1b8ca6176250cc75906f5285e1d485e8942b27a44734a1383da0b0417d4a1185fe228a507c1ed041d28361a886e10e91282e1a783709413001c503c38707120f82502c2ff115d280e15c82d494030dec1b883510eb50d261a4806693ef07c44fb834d13ff1adc17e49fd800e27ee0f682c105e927e613f815700cd27de1a682f493eb0a740f8821493e71494197865b0e3927c614e806693df085c10a81a103b927b60e582d493d70cbc19188d293d316d430485d693cf0af416a49e588be12224f1c3e307c210441d849e18e521cbc380898293bf170c00349dd8dbe128a4edc3bd0bfd1e1e3f3878693b3194c4ebc6130bb1275614f81d5041d274e334872893a3147c261847491f323e400349cf9026248c03349cd88aa12c423849cb91821ffc00349c98ea623924e3c4e5138b064407f49c38c42076410949c18d8217a24dfc5c90d8926f605886b705ad26ee19c873c937319f433b89b780aa0fac3be87e70f7d26d617b82fb02c2035a4d9c54f0e5526c637f8728935f1174252497992f20b524d6c7050d8926ae2df861d0bf526a615e8006934f056c06a49a58abe1ce24d1c54f0e59151e2a3853707fd268625f8914933f117424f499d8c861c5a4cdc52b0e3126660c78066932f02cc16d49958a1a1c524c9c0b105b926463dd878580aa1dcc3c2498f835207f24c6c38f08e1262e131825f034608fa4c4c00100aa1d9c3f3877c930f00044c2c76b0ed1260e29c854b07fd260600083eb0ed21f8c3e0497f8a821c9a4bec3fd0ab525ee37987168f3f1dec3f2879e92f3072c00349779186233c4648975872a11b24b9c3fb000d25c629e855107fd07960f2867d0be525be21d85230b3925b628985610b3125ae4b584b7099624524b5c9450976245a4b4c4b7099e20f24b3c939096e24ea4b2c3a9090d258e309860d12ad) (ReplayFast.packedGroup 6 0xcb438c45578ab61c4c2328bd30aad2f5e5c0874b03e22f5635e82f697a70dc42d283729183008c01080bd01f1156e1a283510e2611942ad897d1182155a5e7c303105d2ebe09a8547175e213c196850d179e2ee22a9c6e10aa52f3e15f880311b22f3c3708bd194420bda5e7c50d0aa52f3625584b101fe03444714baf979a2ebc45e4bcd8a8e213c19681350a1a2ed61ad855396c623b22a3c1350aa6151c14f8bb4978f03442504b61918e2d825dac18b06e2062c286830306f6168c5918b99868a231c3ff882d17322e1a2a3c1350aa6237c46c8547176a237c2a98bc704fe23642a381350a1a2f340228bb910062364117835b11da2dac321864f04c22a8c4734bcd9006237c09a850d00ce0d645dc4bc7826a0c0c5e3882e979700e40804abd8d8e2af25e3c8df11b2200c2868bb916b32d645354bb5975e2e4445e4baf8a1a2c8a5c8c2bf0e1a08bc18a4b6b8dda1c522a9cbb5053e2ed409a84650e260c0c2a987eb172228022a9cbb50e2611942a98b6b026a2ebc1b88373030e05e43ad8bc700cd2f261a882fc978f1b840f88bc394c20bda5d7c71308ca154c1a88b87030e2eba5dac50d176a2ee659188bc976b200c38984650aa604d4181882f14d60a845da4a6b857e29ec3588a3d06ae29aa5dacb6b16b104d65bb8135177106b60d681ab0d892ec61968321109904e61a5874c826b2e845e181390a1a284417f88a9026a2ec22d0c29f06f504d645687fb0e2611945c882c7026a0a7c1b8837b0692168401980bd020104d645687fb114e2ed445688a70a8e1c343fd822f026a2f1c12c86430cc606d457388b4976b0a6c1518349176915be2b7856d136d2f1e2a3822f0e1a04d412f4bc588d211b25e1cb771772284438984650a1a0bfc5d08b9117620a7c1b8837b06961d6a5e0c5c30bd52efe33a8694975b20542af84a0938f131c26189168f1701540ba877b0fca1e2a09ccb7714222eb409c8ba0863319ec468413997721c4c23284e517220b1c17f89c7114e00e408080bd00720a7c09c8371000e0c641448a5e977b10c421685ae938f008c01089c6894f0c845b144a189421ad425348c18a1a2c8c46088d517770cb45b1455b87da0fd42ad4bad97422ddc5d68bb985fe21a25dbc61b0bc52eb6508829f17592ed6033811306262ece1158006975b28443898465175a1f7e5c883708f531ea402a47818fbe1e025d8cb2311412eb614f8bad17620bfc3fd4bb18e2611945c88553148e2ebe3ad837a975b1c4c232855716d6015c02d82a3006a011400383198392291452f82590c3e263a189c3190d7a0c4a579c6c915e52eae26184c9107d2ea626184b112892e9e2808503062d154e1f683f50aa52e9636686cf11612e8e46688d50ace232a5d0c2ff060620aa1d8c38707612e7e19a8376918323042a3884c94771154258846c826b04d451d831a88d31aa423485d6973b075c5cdc5bf0bd12e66022874e8bcf075c2df85e6972f03442514a3d85f20bdc0668a3c972b2e1c17b4b9383e20bda5c8c1830322155a5c7c0d10072271a5c6c60d0c32246a5c5c3350cea1cea27fc4ff09fa127a56dc6c915b52e2606884dd007203fa4d2c675134927c61ba837b02c227c25c3c34f069a019a5c2c6bb0e8d2e0e15289f097031b843a6874b08661af431d82f703ea1a325bfc36106c6019a5bec44b0b5d2dee01c8b7981a203fa55ec80311b21b3436588e311d207d455e4b778a1a2da25bac3b516d91d3e01980888e9b1d3c358874c92fb0fcc4be4b738e322dc6352846c96df0ecc5b6c455092d2dae1f783f90aa52da61958b6496cf10f434d455d83e61a242fd45578aba0fc42ab4b658cae1c725b1c6ed0e312d863ff806696bf273423888e308a62d7637386c496b718f411c4b59808a001c5abc1c9045609625aac22b03652d4e01b821496a3116c2b08492969f1bb439e47638fca1d8c00047b18fc61ec25a6c1690b392d2e0fa8b49807208525a3c0bf092d1de63f18778968b1c7438a82d1157d2d0e36e85c70d892d0625284a708c2162a59fc29f06e52cf6210804c96771bcc59cc5250e312cde3e383ea966b0aec16d4b338a1a2cc6321872c965f1ad42434b2d89aa2962595c54f09112ca622e84d509112c9e29c850a964b1c345574b238642287a590c6bf0c052c7e16c86c309152c7635882f68e371a9c38d4b1b80720f820f1c60f072e2c642fa85f103c619dc4c04b198b7616f44c04b138a3a11ba587c6a508dd2c261ca8aea95db10f41e649b583da26d2566c3b50be92b2e151829b00cd1e7e14b879f00a9292e0b7859c92f325e404886ff008e250c486870511aa208c44f8303108e02bc4328007063e2bb250dc9830e3e1bfc49b890d008e250c52588230d720eac56649e18606227a3bec77d00a9260e37f8983113e25e648688230d7a25e24c1c6ff15aa1bfc49b8701121a011c4a1898314961c1446a88230d762c2444f8acb13c2256c1d58b0e93c31bfc48689371496011c4a189e111022a3c48f87011306186438288d51612227c56581bf16260e3c50d4b17876a2c562da85f09627208c48686bb161f2c3c24649e18cda2782584c6ff126e1c0448680471286260c52586bb01622c22588c0b105ad2c3e0488aed000d2a3e37f80471286138c5474aed855a1bac35e86b90d620b4c17f81b5117607b417b81b3066a)) (q (ReplayFast.packedGroup 6 0x109c1db43bb87020eea1dcc38107710ede1c083b687ff20241ff4005800a0ffa003c8ff000d23c64858006906720cc00348a7914e001a46cc8d9000d222e445800690df23f40034853920e001a402c853000d1f9e48180068fcb243400347e390de001a3ebc8f1000d1efe47a80068f7323cc00347ab900a001a1fcc3f9000d0e261c4800686fb0df4003438b8716001a1f7c3ef000d0e1e1c38006871b0e3400347718f561dc23d2c7ab0f491e8e3d587a280ab1f5c02a40018fae00023dbc7d70f711e5e3f187968f671f8c3db47af8fce1efa3b3c7e70ecd1e4e3f387ae8ef71f943bd47838fca1e4a3bfc7e50f6501563c180548ef71dec02a476f8efe0152000c76f00011dc63b8800094db1d0c530c6330d1d078e1c881e293e3008c4f84a53857e29ea519c4b115f9281e0318a5293bf0e344ef49e3940e278a0f2c6d903c9157636e855c8bcf18742f34a2f88be2c9a510c6091511270e1c48a84934f0afc536498f857a28ca4bcc0391385079e00e81e683d300740f443a186fe0e82340c42b0d0115d621485748ae310a42b84573885215ca1d1c37f07450e7e1bf839e80630064018402f803200ba1ddc01f07750ee600f83b8876f007c1db4445884a11124b3c35b15451ef621987bc90c30af451743ad870e0eb201dc0210075113e216844e88a310b4228444d885a113206bc02301ad036601180d881ab008c06a48578506263a346c4330d1907f601281fc90a32ea44b3458b8862162a231c38b08c50ebe1c383ae8d1710cc345468f88661a3a348c4330d21172e1c685ca8b1b10c42c64589886216221e1c38907850efe1c483be87830e241e047ed850e2d6a3e2c6ff12f1189e01189a6833b10c42168a20817710d434c4083810602ec5bb8303033a189c4128b591059189e25884c3098e2ec431387c50a5612c426384ab0fda2ecc5b1894d16f6247a3f6c4ab17522dec4e347c590aa217c5c7885c8c4f0bfc4258b5911410fae33d85b50be506765d8819d0a5602a40e3cb0f0e31067618182ff17622134412884b16461bcc156885710a21fb442982410a3a1454293885f176621943648aa710c2075c5da81c710ba1154357819d0156026c58c886303ea2ada0cec6f3055a2a0422a86c90d5e2a0c0ce86270f220fac3eb87c4838f1b9c0688a6105f1067622a89cd0d5e004c0ce81c6976b1b2442c8335170e00cc10781f513fa218a5d9c351175f1d5c1bc4b9b80662e1a5ccc7570af616aa5bbc0bb01060bfc1b883450696212c45d8b5f865a14ac5b14abd8dc60ef42fc4781877a2c6a0bbc78100a902ee041813508ca0b1c0bb830317420dc441c80ba95471b84385875087d714541f54a6b88b21aba3d4c7a9068502ee05d8b8693f318745cd47df8d6617aa3b3c76700010c4632184f482ef020c09a80db05fe0dc419a8177085a22b45cc82ad0de60c845538311125505de1b8871302ee1f7c5c3834d069e011409f811f07e20ff41fc898b000e19bc5518259035227e23efc71302ee0dc419a82ff11420ab419086f3154e22d4188c1d7060e1c5c10c864304b505de1b882ff068a0d2445380450fbe05dc1884a218b52249a1f5c52707d527f633d873a93f300cc52f47c7870a1aba3e0c22d04b5154e2af875089eb147438a43fb8de60c8438b419b8b1e1d6a0bbc74f16ae075c20a800707f619ba041c19b1422200c46f84f501061d740bb884f065a14ac1818553105e0a6451e8999057e239445e879d8de618a20bbc19b09ea020c40188df060620bc0bb8a508ebb020c4fc44f589ea066c508880311be2364181882f05320a844fe46298a3a1c6227ac629109e14ac27a8bb88c53066c13f8a111006237c09a87130c522394181882f05422dfc033875d02ca05742d585ad09ca113c20b813e8ed3170c0d9462989ea1dcc45e44f5833609fc508880311be0d6415080668337066c5e744678d56175205dc0450176050a0cdca6b117a066c3b9818516ed066e508819b098e2f3401c88da833729ac45e8b7714d622f419086f3055a284440188dd11ae23644008abd0e321c5c293819b0a2a13d4055809b08ce1abc58c88e90dca07d45e144f594d622f4508880311b22a040da8a6109ea00cc510820e89eb06d4321880311be28f435986b116be0e3c2e885eb11cd066e37983210e32149c38b82ad11ba235c400833506120c1c27a862907d6066c3e080ab0136119c3f186af0ed2067c000419b866a0c8437982ad1006237c46e88d704820c1c38b8a810432190c31481b5033609741f580450f8e2dfc3d588ed0f3a1cec138822296ef213c5acc52b164529ae508880311be2d64535884f065a14ac2a988df100629ac427852b057e23645da8bd094d706045354b5994220afc40188df16b2213c196852b0152154c5da82f9147a034401988e3179a2bf25acca111006237c46c8b58930b08ac18a47df808a2ecc12f47898e1a0c523b9c51d1645043e0878547800226143c44311827e0c4412c44a784460fac3b9879c826b2ddc09a854710da2ebc3ef850d094e21d43f9886f054a0a744fec067019a27f23efc7df175d2f762af849e8fbf143425384650e261f7a5d7c303104d155e37786470e29129e1a883451102129c4354547826a151c5d7829f0aad2f6e25884c910792f6637380d305f12f4e35e874a8a03140427e874a8ab7) (ReplayFast.packedGroup 6 0x29c2689c743051a0d92688c1df0bed343e307867d0d31343630783b507952c5630386d10cf62c521f5c60707d52c5e369867b162d342e35187149a1302c458f4d07871e174a5e9cbd305f1341639686b90bc9340e21e859a81ab129424f816301a934064fe86a30be12d0625084a516821b0c0b28bd899ff075416a4cfd875a178a67ac6f519e933ee22a84928e83085410b81df03ea075c4688741119d30ce3228c3299f311742434cf78cf627f439f86f517fd33d637b89b699e7159c5ff899119e30e4c1e44cef815a0b5a676c6a90be133ae2e286c499d314e42444ce78dee1ce23cdc4430f35339638185390e55338e3528cae99c3061c66fc2a506f53376380867099b719b43328be692ef115423288c3095e25da665ccdb17d219946654cdb8e521cbc3808cca99b30af44da4ccb918e14e46654cd78396272a66ac1d112e5334e46386610cce2f9a668c2d9163e0af41c34ccf8b7e17fa666c6c30911332e2a58be69993076416e4cc7891a17843964cc589c6122a661c2db0d820af41c385ea99830a0c660498585862612660c1a9047132fe0ea8aa894830afc5204cbd876e1ecc5784cbb82aa035265cc3af090d2a6635b86c10c3e17e20fdcb8705ee0be40fd8a98996f0ae417d4cb585820e1a4c4c0c301822622659c39f0f261dda658c6bb093d32be36985670e713086369849318421ce2656c4c108ea30ac1c889b695fb174c354846c9383195c38b41db83b6270460944b389662bf24dcc69b0d2e110c21d89b899570ce460b4ca9864a2d8a653c0911399329622c847094d7051c0a78598856f0adc535499b8de60c9c4cd4ca38b6e174a650c6a90be9327e57885b9130d327628e8b6a99371b942e381f90bf5326616a8c97857a272a64ac321110d324e19c873a9923115c2364c8f85221a5a646c4d11225322e33c873a94d30d445344c898a4e195438a4c8787060dfc2364c85884a10ac34a4c8381222632640c6e10e9531fe14a8c0a98fb19dc2f84c7b8d4a1bec37e87cf166d30de6168c370ca21eba63cc7dd0d0131de499800511b131d62af873c9307260c3954c73940622ba5f1c92317c531c61c785ea98df1c043818bf498db1b3453f4c6b8e021c0c5fd4bf997f221b2634c8670cda19945fd4c678d9e220a632c341067e1df2631c6eb16612fae41c87010e062faa630c1710b39302e34d8c0b08861df2297cc4308de1f3c2974c5f8f8e0acc4524c5d85720b5a4e4c9c90eaa1d644aa49c9939223b262dc42508561a6262cc405080611d21d0c7b10741315e1c5838d0d89315659b87650ee21eb44e1c2b513860e82629c9350eaa2372628c43b0a36165a3e7c46f081211c2297c76d0f9e14ba627cc430ae1313619a89fc98970e0c1bf84709893227c3aa8886988f19a43964c45910e1d6444b4c4388ae13c423744fb88ae143c2b184fa98831dec3be87ad0ece1164237847108120e8261fc14902961cf261ec42b08521ce23e3c3830f8d30ee33c8738984f1be42b58c2698171a6c34b843b181530e637c833b0cfe1cea61bcc2d0bb20e6c3d74a6f94de17aa61ac7010e5930ce3288af098630cd41b84c2f8cf61b4439c4c2d8c8a16dc2ea4c2b88ae143c2374c298cf2191434b4c27867a1cf25dbc3a7176d0126024898a984b1c04330872c98470dec1ba834f159530861d986750bf1307e333866117f722445fd4c1d8c661a3260dc2f705f6058406b4c19915a00144534b01898a02845804c178df2301a60ac6f913f9304e0ed82d4982317e42ff828b0d1d303e140868c981b0e542eb4c0b8cf21eba604c3b30791301e3698a5493fb1b444fe4c058ede1ecc1dc4c038b6a17d2600c15d02ca142a5ffc5630ad626da590cb2109512ff622c846e97f700144374bf98e561c0c3978bf78cda19945fac8df000a222a5f4c8c717d12fce3298ae697e30af446c479b887626da111c0010f36088a5f7c0050fc52fb6321869a97d700144194be98e561cbc38087030cda2f9e00289ca97cb00143f74be3800a204a5f0c55f0b3113e63ea8570821f13e40874bdf843626224c8c42713220eea5e8c5e90bca106c1d64bcd8dba1a0c2fc4bc382b603625dcc6bb09112ed615f822b039207b40d986b305f60bdc066835700ce00cc150820e97630d145d4c29f06e12e3e115878900092dee49384cf10712c9e593892696ef20cc25f885296b7001c267883296b31c3c2854b27896e24924d0cb27134220d2593c4bb09a220f258cc4cf099620d257ac4a109461b8c1e04aa38b821b12544c2c307f10ac615782b1130d2a1620f841b091929ee15f835b14db1c2c18a4a2f85360a8c4864a1d8b6e1aba503c6b71439270e2dc86ae921b0d2403381130625242e38e87170a3214b43778af0920f0b0c18d49038d8612322fec5fd0d66180247fc6c3058623f61c3848c83c71b640f148f989962bd2478c05d140d001e40b800691b3208447848338fd620ca453c7fb114d222e40188d890df1fdc4454813902623e2429c81510dd201640e88528fdf1fbc40247e790321f9a3f2c8230fc91f8e3f987e28faf202c3eb48f58e0628ba479c42f13850ffe40783fe8f7320343dc47ab802e1eaa1c4c02707110df6403837c90af0a345364809804a215a1e1c42f07850efe21783be878310bc1e047bf901e1efa1ddc42707750ee621383b8876f))) (q (q (ReplayFast.packedGroup 6 0x36c62a8872e9b5f0c0c18088829b5b0dcc1ba829d1a7936ae307867b174536a60508ae29b4f171c0f785fa9807182c6014da5871e17a26d1c43f0b352b3630585b5159936861c983991301367e17d816105ed03860708ac69b3b02fc5b646318cee087c3184d8787e6361a36cc6d905cd366e32981bf144105963a4874702ca16226ccc1cb0715365e245848908320eba6cac023004a0bea6c9c16f0a4a1672153c21100fe0a9a6c8c1f106c20bda4dac2c113691f0e16087c29943328424b4d8f83ea0bea43fcd8f113a0c7443f4d8f86420c944334d8d8cae2a0a6c1c2a5170d35e66bc82f7042a00dc5c34b2597ca084a486c2bf068a0be417b81f103da360c14f82a500ce24340ad8b25047126961de8abd134a127a6c5c67b195d362637689fc8d2712b428e85670dda1c542cb8693195d27b615e89ec9b0f0ff42aa4bc98e0a2f226c2c2d50396229a6c1cd3d06e1360619a8a8a9aff0b044454d7d8d5a0b4a6bdc339182935e60108025042935de1a283729aeb193c5104d738c9e2daa1f5c6d107d535c632784f4835706ac4454d6f886610c43a34d6d85660ce41734d6b8b6a181c2f94d6987060dfc2394d67806e085a6afc15b01ad0f4e2fd83d30c05354605784e3091d353e16081f905f5119e23382d29a8f14ac2594cdb85820e2203fc21100fe084a665c3fd0c7a047418d4c9f8152027c41d4c81865a23aa5f4c6ed16712f962df81cd071217fa5e9c95b123e250c572889e97930aec18b49ff90b22f9217ac9ff05e92e8e1da86d30ace17c43518738954b054c55246018dc6187c1de860097371c143878c7685130a1414481b2970b19a44d84af7885e10c421986df170a12a2547c42315ed23160e989e68fff0c8c18447fd800a0ffc1628c568e8302a45194449961e1c5218cc6ef0c961c5a154c47102531aa42e9403d807a0446181882c807b22f401e832910d60a7c6b38b9b025200e415484490632187c46885b502210c6610a874103ea0c62088c1110cf617cc0ef8a5f1395112646988d5151e1d545e942a98c0a182410a81f511a104a645e8449119a2e6c6af803d1ace234c461812915ca2322094c8c3065221ac46687ff19961d5421e87fd0a1a04a446282a91a06157c5d180d115e91ff646687fd0b2e157c5d186e708ba2e5a5cdc2ff1141231646386bb08be336c39647fd919a12ac26b84e31746230c2a3c43d0b2d0aa646684ab09ae138c5d18d03118500f645e8303105a00f43678111114100f645e8303105a359c4698449119a00f428f88c90a1a0bfc45088c50ffa151c16982a90d4e1aac2ea85d70c860e3c5cd872d11a21aec35881f5091a121c07682fa973726c439688d50d7619ec2438caf09ae232a2a3c8bd1ace234c2e681b5037e21ac14f8be90eaa23545cd854711a12e6e46387ff03ea1b946a38b9b041d1ff622488cd0a3e232429185130a1a359c4698091012e029416787fc8b6f16dc64f48c58c2e18244618bc911a11ff63fe88bf118a184c6168af1130e16e42ea85d70c860e3c516848c85fb0a9414e8b8700ce033417e4bc983ea187c01c8d4f042926be06886e709ae26ba2a3c5b50cf617cc0ef8211041e04b601c8622807b22f417f8303114220b408886130079044636386cb0d9a1b2446888cb11aa07d40688bc8807b0bfc4508303105a00f46a888bd0892233417f88a1060620b46af803d1ace234c08881690b32157c5d187550dfe3202088c8bd0892233417f88a1060620b401e88c70ffe04440968291053e0a7443580670ca61a6c21e81bf019a230c2ea80390d5603e404882d2825b0dc445e4111917a00f4047c2a506e100f645e8449119a0bfc4508303105a357c46387ff0ffa22fc19a8b8706a20a940c6803311aa35a44658ba3180e166435085970d4a1bdc0b58435092a1d3c05f803d01f20244169812d0376070c0478547022135a606880f901fe024426e84d711862b1c4644d5f918e1ffc25584cb096e230c465803901a2357a6b3c449119a35962928d63865a3586327871c9abf354407f818d170d112645e82ff06062284416844911a60cb40c88d4f176623546a9c6ed154d112645e8303105a0bfc4508121058e17346a987590322231c3ff8d4f17660de45c3834f0891354e181882d09b6139427088cb1186350446444498066040407f80d1017a15042d885ab089611242c683af152d353e46387ff054a0a745c38067019a353a694c6dd1aa5146628c8d2894330a7c50c4d5d8a26158c2cb41fb8dca07ea665c329199621aa6adc7631ab31eb41cf4d57865a2a0a6aac65310d5354e34483530e9135460688d4f93f6272a6a6c0cd01fd352e080815501f9352613682690be5351e0fa82f70582272a6a2c2fb0d8627726a1c1bb130d35060548d3f872a273269ec18702f2019a64cc32b110a076464c406f80da01bc34d4d3b83060dea5e9c7ff15231b8454883510dc20dd41b98bd30f7934e600683a280d701bc035859a9a6f05a41bc4d358cf21e6a699c3b5093115ce3e885729a630e3c2434d2f815e123a696c6b5091534ae2888d298de21c62693c7190e2e10342888af09a4b0cd40b483709a4715a42b089b69a4302fc17d4d1f8a1a12225e9c15502b22f4a68ecd0b0ba515b62b686d30cf61ce268dc6470dde1c5a68cc67f0cf226da68bc45501462c4a68ac43d0c1e) (ReplayFast.packedGroup 6 0x18dc3c44dc18a1a2daa6dfc2bd05ad36f62cc859b0cf214443cd4dbb8a421c726dccd9f05ee06cc142836496ab0b0c2e381c916a936ce08b8b589b4300cc07c418980b60622297cc4b0a5d03761c080dc99b3000c66c4bb580062ed2546c6e71519364638587070e122f9a6b4c42f086617f2656c51d16c531561bf8c549883312c6204c5b9ad232b20c4c0270311269637189a49373316c4dc452f885214ba0f1c37f03c5360e1bf8da09a3310ac68c479b884a1e6a691c4291a45262600d89888adf10a42b74bff88522ffa3dbc6d70f6d037621480dc99971c346654d5b86fe356a2b6c6f70ad92e3e1618b8e951b13745464be58c3a2f924dac0031369345e1938b3a962f181c58b4c99864a3262584c4c51a2d1f0633187c085db1adc176460b8c162c226b6c6d51ad936063708d9095d31b9c57444fb8dee13ea5dbc5bf176d31b62588c6c9323007c4c848f180b223c26bcc0b3102535ae0568832979b17145e64bef90ea2fba5f3c8c717cd2e6e3868b9a992f0aec64b48f3804e23ca1e1c02707850f0601383c08f8307443e04c7d88ae11643b887bb166e0edc63e4c0d8b6a182c6064d678d662f426acc6fd0d5d34d66a580d899e70ea42454cbd8cca1ca2549c43d0c1e0f22530c0590066036407f497d911a36ac44a449d8822113a0c4c68d0782112c2d785a7031225f224dc49d09360f724edc3470636068c11c49958c1e0ed43dbcced092d00b6181802c8f3307d43728cce8b230a946b340e58cd2098a070c345057e0bda03fc6e71abd015630f86e503ea0ef42c885ff054a0a746dd402d9b5e223c44488910d92221c016888d132a015432180e1112601fc44c86530ca21914433829f01ca159c06e8895162a1b9c44d859183ea187c53089da81cb22443fb87390e7e1bac35286f9066a2c0444283711092269c69e40dd8ace158c65e407f8c86038444984cf01b6037444d807f03da21ba02ac88d132a1b2426787f51112223c06d80551132037444d860d01ca224c03f86950d2e077c21d84430be61a8c2dd87390e7609ac5ff407f8d9201fc37388950ace29fc05f8d8105e9039606d80e501c101fe31088910fee21bc3e181cd00fe2e1a06ec7f703ea1b9455c80dc80ab22344ca88910fea222444786130b22224c34b829100aa226c0fa86e50c3e35e4160886e80ab184c3648695088610ec34b82df0b6a35ac2f88a211a92077c0cc8cf703ce0cd43cc82f50f6e015405f83b70ad629fa530c6c10d6607d430f8d78932b22443fb867b1526226c35986c103ea187c4ca45918d92184c232888d1112223c34a843b0b221ce435186f50dee17542e98765002635622c8c5930b222982549c6750cf6226c0fa86e50c3e17ea072c6430c4233cc44e80e51525265617b8d831af1039637686bf01ca13544ca896499e7307c29c845f12ca135467986b301ca36cc37c888499e71884549ca2d142d05b60ff837081cb22542df8d8b11350386267858f01b60384424816f01ca1fdc549889914c214340b68b958dd61cb2549c62113be29ca0b6c16d0d921fd4444888f0b1e1434289872d14ca31ac4428ac3112a159c6578c27187234d42cd4a6f8c42178a530c5990abe159c44a86e709aa267c1d983bd162a226a4c5c65305261a5a2d0c3a909db1884549416d8e5e1ca42a58c6a81cb163c398889d0eb61bb42928719065e0c9c4338885053e35da070c8910fee1cc4070875b009103863fb854f0e5a1ac46358ac301bb26d4437402d910e133c44887f71b5e163c39880db078a0384449802d02d205b40b780e502e6037442484ed0bda36ac44a86e7121a345432185a10a9e298439688990c461c0463586531b72219c14f804b1315168644e875b0cae16844334a618a9e1cb463583ab14de28b60e6886e89db0f1444887f70fea22244478731113607d4372890d110a13b444c861d0b7e28b46dc8a610bf513b637c8619087a1b2461c83cd07960e4c4c88567195e125422d8d18805b10f426788910fee163c398802d113a1d6c2ce8525109201266d68ce1170d00b626784ed11361b940fa843d11221fdc2c7802d0c8628b444c865310ce0a7c2ce850d0e5a1cbc35e8a650e0231ac17b8b87069a0122516ca9510dd00b630c84cf0fea22244478a2d076610f41e583c90b3a166c34a802d0812158c2b58d18945b226c37281f50c3210f444887f70fea22244478ccf1132166c34a856b0cea19e433f860319e61b040348b9489db186421e8dab112a1b9c2ce8a710c86143451688490a4a227439686eb09da27f2516c8910fee24344428c1509db0cd4071c7c310dd038630c843d078a133c3fb8daf0b1e036c23284ed01c6225437380e10bda29c41e086431b7a290c2ce859b113a14342af8a2d093d36f621e84cf0c3236bc44380e3112a038433d869905221b9c44887f702d205bc424890d110a2c966188c1481c7133c364856714fe037468140e191361b940fa843d1112223c2488b2507660eec3da8ccf11320e5407083cd0a36143c07187af0c8a0aa2667c61d199d2c961e583c900520e5444c861d16491336330872881c31334070859c931b16cc354898d0bd10bb636182ed095136ee3608db69b670d143828db2877f009c1df4db980b600ec4fa4db7970e2f640334db580fe00ec1094357857e07c41ab82f69b670afc5578d5f05f1)) (q (ReplayFast.packedGroup 6 0x231c4b38791915a38045ab44e9860220e21fac4e9124e067449b88df10b21e4468b8839118e0fd418186b711222aa47068a6c901f04e4491880f0de6294c55387171256190c32b887503ae330c584c3031121294e1908e148f2313a4493819d126e237c21883ed0866216468b88c71b22259c4568cef16ad13a609c8923033a24dc46f875709d220e4349c4e1177913a60ce893711be381c18088ac8273067449b88df14a613a40ce893711be018c35886e10dbe249422a84b10f22231c09c8757124e2c4c048869310722c2442c80a919de2242584c18301b203ea349c19d126e1b7c49284b108aa237c3c888c702721d5c4938b1301220d2c5848e31112113a6232819d126e237c3498791118e0fd409c86df0eae13a2529c79107e910be21784331c951e46379899b10b21e4438a8b230c9e391c4484791833a24dc46f842d0862143428e89270eae37da349c19d126e237c349892b0c9e1e4449786dd07ea1bcc27a8715124e14343ab8e3e8f231a4c49584ab0c9e35d430581b512221394493851d0e3a112404882d105ba2242349c6930f222f1c4484791924e1474232819d126e237c21884331646231c1fa89670d661b7c456892509ce38f451d86211b491a4e0ce893711be1d5c5e38e3f026a22420cec8df0e2610b421887310d261d6c7248e450322380c448819d124604d42d484db09ca24944888791125e18746b48e3a833b380c44888df0e621c4c349875b1c8a06442c7842d08621384529819d10b214345dd4e039c8a392439887130d261d6c40781d91c9e248c2708e029c9f39145e38e489c8b39247228e4d860620e2725c5bf0c3a17e2722ce451121392639887130d261d6c46f880f085a10c4495864f1c0222445418b6b06560cb4190850d10ea2164463829f031616a4041892309a6137c49289110f2224bc5aa87be9c870a7c0414e09865a2a9a5e3c1d91552231c710899b10b11a4e34988911c122f1c4938e431c8f24ac722c8c50f7d390e3768d70978f237c5e3842d0862062c1bd85ad053e143443a8e418cae2daa5e3ce090d26224442c852b16c62dac193832f0c9e231c43a8e3912551a4e70488df085a10c409a8bc7124a1a4c49385ad1c7e062c41c88590146351a71fc42d086206442d64bc79c12237c17f8303115a20e43738bc701a2136c52089270ee6231a704ce09124538ee17f88ac9c2f135c7014e099c12385670088909c133824492845d058e0bfc45686e71c2a385c41c802d124d382637688df1c7624bc71f892b1c022a9c448832b065a21d442c829f1a7638245d04e3f885e10cc2df861d0bf235a435b88ad15f22d5a71ec1d916ad38ee3c889110cf61bb42168431195e249c26f85a70a1a150c5b1871510b2193c32b8327065a24ac43a88c7112238e60eb8aa88f2319ec30686c90dda12ec1da89950bee27f405f81df05ca0cd417a88ac800300043c881c49ad307d46b44e37876a124a71ac6550e39330e0598cc29c670e3c2ec452d8caa14b438e43f587ee0fd41f68be7086210cc6c8834b0ea138c615d86b105b60c54706c06507ee068c706823899df0aec1fa806307ee33bc554811d1c1a276e4ed8316964310bc21884331641385621784311c2938be3ac819106e938b60b8859a80ff0bdc03f82f49c57060c1b84e2982de16625e3c42f08622f1a713c6a5185d3896382872c9c470aec5854e21815a0b7270fc0bf093138762928e1b865e2d8a70cc2b905b12b663738ad896f708e418a4b27964e2dea70bc42f0862134c7024e1581a212a2709c32d17d138460ea82dc9c1f02cc62e4e0d839e1efa593c42f086212ac5934d6f815a317257bc42f086210cc36386c90d961b3c3668937125e22b4492874d1ade2bdc35c82ef0c05382e1ca85d89c0f10c42198e06964f2f1c5934bbd83222ef2704c3f507ee0fb41908be71aee237a703c3510e993816373899e9c0702c46684e0193da1efa6b7c6e11add37de0c585ac827310c4219813896431b8c5904dad8eb2062c2a485ac99c31d543a64b5785fe224252ec1cd039219c2528c5490e55241e146869086cf33841a48dac84af241c001822b04ae29445ab875d03920d9c13081131bed2946115825714a20c4a483c2570456000c52e800514a2241a6ffca05112537f61ca88a89bf70bfc4594df98da622526fbc41f027d2f7658a8c2f07662f726f9c4dd17852e3e508888684af000c52e804b04ae2e3a5aac1ef16a909fe115800314ba09fc5c7831300962946089836780062d5c1508a5084ff095c0018b5705421d7413f8df306cd37d617f88b69bdf1c144d94a538a8616a21b3c22b0006297409f89070a9a00121afc6631bdd095e115800314ba0b0c0258045000a0d241af85c9120e1c340ae8a5306ce0a2414682570c8137ce0ae80669be319b433280049bdf19ac0024ded93fa226a6f5c64f0bb137a61d2854d090d379e394841f0e55379615d82d69bc714e42a58c189bc319a4381872c94bb045c3878a8914b9377e3828c250e5a199c60c4ddd898614746edcd0b089217546ecc0911baf06d416e4dd5864a1c5a6c2cdc51b0929b61a58a6c9ba70d1c1894dd188aa159c36984929b9f114c2374225844a09626e6c235120d372e30b8dc9872a131c1544115809e045409f4dc783a60b6a6e2c2bd114d370e39e82770e71241e38689068f13) (ReplayFast.packedGroup 6 0x34434e89510af6136c25083c1125606243ab8922925715ec06884db09461aec25080270ea638ec531828d1256259a34ec55d1bee1b2c36788b70606210c0688adb0d3a1b1c49183511caa0be45bf88d10d7a0b04737893f13ee396c3aa8e6312b9248e2ae8b868c5303444d78cdb147e20122aec6cf06061b1c579855d0c522e94415857b09b62a6c491875703222e642d7841319be113a491c6cf114618a62ae8af30d8e07d4314857b1246034426d8d4492471b1c579855d0c5215ec5e7875717a918a62ae8af30d9a0c0c363883d17060d443ab8e5f15562dfc0668e4c8abb1b3c491855d116a34a445c869d0c9e37c438b455d8d9e2bcc4918303105634a445c8a8d0ff618742df855d1cae37a4459899d0c5222ba6f4c3211bd20d2c4504de986562ea4434499d8d9e248c5798ba5060620ac54687fb0c3a16fc2ae8e571a5222e434e84d71c9e02bc42588a7065a267454a4a8d8d9e228c491cde91a522bcc181869d0d8e07d4491835105ea2dfc0688e3d108a21047358aa6924707d46f48d290d8e2f3c06882fb0d860b046a08a8d1cde239447588e711b6248c4704de99a522bcc366869d0d8e252c0fa8b8306a2038417b8e0d1a822a9c4a34d298d9e37a43638af3174a0c0c41587fb0dfe228c3aa8d291cae396c1aa8acb06f5396e5558bcd9cb61d2a54dc4dd077a00e430f8781179a0f8c2088c190b022a6a6f4caf31c2a37a43638b8301a207d46bf82fa9cdf0e244d74de995e61b3418182c70d8e20f4417875506a22dfc59f8e3d00aa209c4208de9106a194c0df8ae7107539b62a58e688c531a743144e6b86420cac416882716aa20ca701c9d30e521cac33088691c060ca44254e1586a22dfc70a4e69800a20ca733c7070e120012579c6c90606211c366894d15e6034436381f505f6399616087e49cc70c843144e618eb228e272fc1f505e939760fa82fc9cb7161c0334e5983ea0bf410a4e57831a05ec0334e5581a22902729c035020128c60eb8a3094b7135c52d4e51874e17a2727c0fb0202033c01980669c9b07d472580670d8234be34488f296fb153c697418981a2136c2bd84a10946117435d8188925724ac5be4e4b9b2a259c4974a3783da28da491c4c11245392672484ad09822452724c939096a244a722c0351c89391e01a80669c8b06040804e3f8e021c0c6404e3d83ea015441c4bd583ea0d445ea874a9c771bfc3a98746991b132464648f38c0623cc2fd4e318c320f22717c091091d32561638c949c2b1d5437f8a909c1b252c19088ca992b23ac64a88bc9c0f000c4454e038a7a154460c490d921a00940704e018cc217aa6fbc6cb0d9a25226f8c321065622844348b55114d37a60fa835105ea008c0698acb05ee1af43e18755178e2cfc1bc819500fa07741074db78d8207d466d85fe9b6b1c1c55143cf89120f3c2464dad8b7e35043624da58a96330a6c8c50d11f135a630c8613123135060fa8cdb199d34f60f8806699df117426a8de899c300144294cc3800a001a640c3ab18c30ffc0028386984700144024bc78eaa26ca5dec5c30d89293e15f8a4e977707e460d4bb5800a1f5a5c3c6cb11d12e0e36688e296ff008c01282f496af18cc1ff4b419276152442d4b27817e2c860ef8b09866a0bd257bcd5f062d0626013857b14c61d1c0c4896689d3152c5fa436788ba13a2031c06306cd095e031825680ab018c02a4acb80c62e0a552c0631be10d7e031835e84ff018c13f4a5380c62a9217ec06305f91ff603187fc921b018c4864a4980c636da024c0630091291e0318b40947b018c69e41fb80c607ea51cc063184528be0318aca93e3018c5da499980c628ba002c063000925d60318b868ebb018c3ae496780c62dfa49bc063148d24ce03189f0925f018c51e492b80c62662493c063147124960318a488693018c1a4406780c6019a491c69f0a3a25d2488c64f0ba9237e475832b10d9231e640884e915b0e3c247489197ca2ada41cc61d107121d60318b8306d6034c17a48598c8a26da41ccbe51b69203e2df8c251821021e040808704291e461908aa68d270db417c44e989aa2592219c50d0e5910c61d4848e880b1664202859a885f153c29c854b13fd10b605f8139857e0bea031c063027224cc57b86c9126e1d5446f43f785722be2031c06311bd0fb61da8a92833b1be41844063833a018c49b83510f2101962218c6080c7067419a806500c61cc41fb89251c0222441f688c706d2305449781f51642034472643ed87da06721fbc19d066a0fdc21988ad068a231c60a892f0dca35a4217861f1256244470a8139126610c42168dad10b21d641818d4110721a4c491443387ee13a409c8933086210b46d688590eb238045de8e3f11221384286880e87ef067419a8927182e231c1f6c3450f21067609c8933033a10cc49b887510720fb43ac89271c0200b21f6c8390d621adc09c89330e522c241fb83ed15f233fc3384875886624dc0ce813912661e4437386e5124a24bc717867b0c1a249c5938567195e1a8c35285f3092a077c05f82f4886704e4499843108663382407c74112451efe3b887ba87eb060c5d4419d8f221f0c3df413987ea04e449188df033a1bcc4078a5310721c645538717015e060c286892b0c86195c43a829f03ae2ea412d813d066a0864081830a833b067449b84310866)))) (q (q (q (ReplayFast.packedGroup 6 0x3be2493c141027a012c02289269e0710741d64e6393da1fbc73180ad033135be44d83bd1129324628a8c9097932dfc6b78bc913da0fe474080cd02393c062438c61874a318277fc87d1dfb095c40246a18df2041c2b586a10ffd3bee4d683889df318dc18d4ee78d761c043818ee695471c345514ef78e1e320277ac5bb0be1007e0ef83ea8033007c00c83ca9de70e1c2434ef189e2116c2494eef85ba0b5415e8d789ddb18844ef8a169dd707dc17a4ee98cf6183c2f84ee79902121a552caa50e593b9601c8d969dc702cc2a784891dc31b0c16b4edf871e273276cc01f003a17d2745c94b01a221126c7c8bf0df2317a480c37f070a3a2c480463f8dca363a2e5c6e713da2dfc62b41b18c7e06c42e54e818e0a0aec18a8e8113da2dfc4b94e8199fe330417a4b3583aa2cd266bc00518ad066666b82dc800306640004129873619440944e799b0a220a72cc61d1db11a7e75a82d4813b115434f4015813a0052491c4c1124539563728e588c6319243184dd1895a3742725c6e11c952eee3728bba8f03187c3c04c7d8dce39525e3c6ff178d1a7e34f8c7c87333a0473c4015873200526dcc2c11b71291e3688a469a031b4468045b7870a16da6d6c6e51b59265636b89948c631bec3184d458006351272ec6e51cb92eee1608bba9b6f1adc6db478189ba1e02314c6e70c5112be36b84ae933b007c4ce4a79857e29e2566c6d71599350635b8d40973b18745ce4de18a7a37826d0c18d1b413b76011838c9db702b44374e978b1e3a5a6d2c5411b49293e3708a4e9b8b10741d74d6b857237126b4cd6b1bc92d2e3028963169635a276cc5bf14613b5e019820e9dab20a467f88269da7307c3964abb8dce2aea768c66b0cc62fea767c6350b953b363cb81e693ff1c0438189fe9d9719b460c4ec986fe0e142e94ec78fb215c2762c6a90be500ae51583b0802b01040e0802b002911ce0f68210825304a42394ec39cbe1d7407f4ec18066040275fc1b515c23ad275ec1cb11b138860ea8e209d770e041c285f0895f11542578e369d73145438c4eb7964218441da87370bed2ac61418ab096071b945814eb583aa072c3f14eab8aa23aaa759c2bb062933fe15c8cfe9ad727b46b54eb1839620ca757c139179d3ab613985f29d57199c3964ea98cd23412753c7050e553a963d8839e9d471994117825a9d430e6c23a4e9f8b82179274ec5511d3719b43964e998dee158c39e440d8812103274bc4cf175620ea735c6bb0e1e1c347354e9593da1f92680c67b1a0138062e08e0099d3117c6744df99bf22172749c8b11b5622a2748c3af19f13a3e4518e8d85fe3a12745c6130bad3a26261861712453a1e4f68812827304e4742c8871d0727b44454ca581363292740c42b08521cfa09cc2ff0272228a73fc1c9114d39f60e688a69cf7159c25a854684ff09fc1c54e75862a39d418d49ad8b8e0b0c4d64a478cf6291a73ccd1919ea1cea73bc73f0e7a1bdc68c4bfd81362ff273ac15d023939ce02c804e9b4b14e46d24e7181223792737c1691a0539ae640848c9cc702b46f247bf8f7e0ee272dc6ed19123462206c40d0bb12e6e0388b9a827304e447643d587aa0f025eac2b917aa37c601c802101620b640e581d90716365a5eac0b101fa0b6401181cb1b320e1c2454a478be61a8c617442d9426001a09cc8e50272291c6f888e3096e10b2523c8e9148e238c2b384b717aa02fc713ce2709292c8630883b51641291e09c86e7148d28a60fa86e50c3a2f945144e4d80720ea431083e09c8f008407e4b2b815e2caa71ec0390c4228dc5044a4781a2291c71dca130711387e6d587d69643387c5904e0d88a6124a6a7c0af1a9d37e64318dab10a9291e0688a4689d314e42744df18dca0344523892b071137a670988ea9b67053424a4da38ace12526a7c54f17721cb25cdc0750b35249e5cd8926827304e44764d458392083c14c82a100cd34f66cd88809a6707c41074d298df21cea675c1cb000d04e609c88e4996f1d9c3ca81e698eb072c4454c058396204a5e2c1cb10a504e609c8803178a157c2b388e30dce034426e8a1307820e2c2544bc5827223a42558bc5017e03444718c0511c2138c69988da980b31b44714b2189261a94354873d164217d25e2c13911d22f144718bd595160cd44fd888a978b1b9c5d2ca13111523f61c588fc830300cc0c080f897332dfc69e82f4970f31d42544b8387020e0c47d856709252bce28f874095b732bc2f786ae958f15a424c4aab8036007c24c4a8d8042391a09cc6e502720ae46ca81f5196e0bdc0688a8d11e60a343478aab039625ca555c6e503ea32dc0768e18951b171c1c64a638ace31b209cc4ab110e23b44728139109e2a34216c8e30ace07d43728a630d4a1be424a842d11792a360fa86e501a2135c26e82fb11c2236c6a0851f01522b1c473413991ca23b455588e3027222f437c8a62827323944768aab11c6159c0fa86e5057e04e417b80bf066a1d7c54684e318da2382555c0d11256222a54dc8db077e185c66788e6951b238c47284e71bde2ad44754a638ace07d43728c070e720cd433a82f70d8223ca51fc1711b4526762138c0492cf162c254492b8dca353a491c395178a2b1a363c7050e511a7622f8db28abb1c0467544a1831237e444f41898d8e0c0c36586cf0aba37dc56d8843116e) (ReplayFast.packedGroup 6 0xab40c4892d120a206c15b86af0ee2261c22984550f761dbc4a483bb01a21b9c1e584a90abe01aa5bdc5cd18560f143108c41052a302c3218d04822b21f4096893f1ece024444d881d0c0a23a44b18b8d16f6234418e879d06060bfc4ae8843116e00e408a89f510c6395c28f8f8c96f72e344b1812d127e23a4302806310fa163c5328f9912ba30942c78f671136207418182ff108622dc01c82bf068a3e4c4fa8b7a9f333d9c44d8f958a3a2da2638c51d16c9018e43e88e91ece226c096893f18e223442768f6711362074031886315e63e464a482ff18fa22da638c12d127e3d9c44d831d18e21e744ae8f7b0e553e365e48b7989ba2de2638cf67113604b449f831d18e21e744ae4ad19ece226c18e82ad15a2255a638cf6711360244156812d127e0c7416981b5037e255c3338db10e4e218c35c8c7113a11d1609787449ddb3d9c44d872b1d4e1cbc7bd88d10cda0c7443e49719ece25c444d42199dfa218a096cf6711363e4446882ad103a3e3442180af10c6201418f82ff11d222dc31481ed0582252425b812d039a1da410c8f0d1dda246c7ca8f971a2e25727cbc95f14361d545064f95887a0c7c37c85671cf60c34092859a825b3d9c44d809112ae0b4c0da81bf10fa0a7c52f812d04213e467c788050b1e3d9c44d881d1f2222dc7c9c2c3031207b47368139068a27ec06680e915960dc27c8cf6705fe226a7c7c8431f1b3d9c181889a979b1b7c49b8bcc9f170cd46038f8992923c7637380d11e3923be47788049f0f0d1471548ef83da23ba098ca3d0e8a089c098825e9f0b117426b8488861b0ab41864f838c9e11227c0c6f10a221c527bfc3f9184526ee37c89ba9efb21f44e0c325138136f639b8dbc9ef71c0c3808c229ef3193c1544f77865e2a9a7bac6f30dda23441a5895e9ee70aec57c4f718a5635ca7b7c32f15053db60b585989497147c5254bc994662522128c25104f608e22e5cbc90e0a172a7b5c37b06ea0d3c5654f698a5628ca7b3c9ed10091a8619e86a09e3b284c4024ed7858207b476b8e4a9d3b1d643974de183da01fa691c745027d25c6195832d064221f44318efd11a113b61818842822b181427688e9022a1ae438189711845331e1d4854f1aa104566638039103a060c7558c230a7a20140e68a450b22045456544ed8c0a207433085c109da17940e68386998f378474e8c228c2b331c0c483c5120a207440d8957075e18542478a9f1206123425584e109ae308c35f86bb071625444a486250e5a1cac552843d0c8618dc43e81bf1e3a175434d83930d460a44474829505261d54691895f1a06349439e4cc7984a308c22f8a9f0e0633a4663838f0e5a12ac27085dd12a210f430c8f670522085c01483cc9ecf1c0c39686430c321a6a7b2c0af02853d262438bc11c02117c7a44a79903a2a0c197832510c62344486818b068a1ac41b88a7915950d7e1af8bc09ec7193c30a85d28f7f125424980c10f7d265e15e81cb132d3d862a683a51aa13d7e64a88df04ae222a7aec0390c3e084a56bc5bf15ad38ee37380d11c7626ba583c505160d3d6e20e83b09eb3062415686f90d5d3d5e2928f3e9eab0dec1b9818d06912f7e37c830914fa041c0848bde924f045c54489269ea7004c7524cbb81d232ea7a8ceed1c9a07341c44f4f913a0c9c4244f1d8bb2174c0da81bf0b6a1f8c78e887c9e9b0624366889493af06fc4eb4f4b834223ca7a4c66707fd3d1e2da86070ba52fde5fb886c87ff0ffc00283870716121a7a2cce909123d0e35a8cd69c4f1b4c7134b478d86114c5a382fa99271be46494f418cd6198c5fa4ef78e1a3bda79fc6570ddf0cbc38e464b8dde192c38a47c98f621f226bccd7910b53cf612b88269e2b159c24c4ef599961caa736c6e11e29374e25584c71dce20ea665c5391cd92d0e38e852115e129ee33b8ef48f130d243c44745947a089c6e943658a9e1cba11ac235062909c619d830704e21cea0d3c1a70392222a0d3c1a7039a222a0d3c86d1e7a31d444381b503ba06840d181a7034a02d4473865301220bfc4518a2111d22c0c372892b1b3e0344479828d14f622f4689836515021d145a188eb08fa1caa53dca7b19961a3a79ecc75110e3cee0578bce9e730fc41fe8670819312c422a8c6d092603243df4f378a82121a79ac4950926032c4ce4cf58e721cfc1358cf49e6707b46a24923872a130430b8adf013602ac15a89229e633ad45014d358cb62aca07ecd3501f9391e0118e469a5f07cc6974f2f81663c8e48182d69ce704f40a18e731e453cb60e9838a9e5723ac436832511793ca60aa80d69e4f23ac43688bd11ce3c96192865b12f53c8e22f811e9e4302c42708100873310e422083989d3f198c74f4f1f8d7a1d42740c64f12792a4e0eb8e0091df0734108438187020dfc4778a931209357e57886f11a4d350e0e18d428b970afc18b85cb1abe3a0215ac51b0a1e11ac15a4f1d83de06ca685cd0b0ba9351e0508d469e371d7403e82149e3306fc5734ea18a363a8278bc2ab055a228278ac35b05ed3c4e515866714693c4630685f28a031d2439585011bce1ca43198cd69e1f3a7466b4f0d8c7a0a1c3464cd787fe335a785c45708dd33ee3668cfa9e131b843e14f078c7a330271ac5271c693ae63788eb89e0b30f43768930856b16dc2eb421d856a087453e4ef98e1a)) (q (ReplayFast.packedGroup 6 0x47a036cf671136062449689051036176465185d3037e070c0dd86a30d5221f4094843d079a1a6c34a806d04da2ffc6818c3f0f3d04a6398858f1ece226c0c489051036246c59689490ace301c3df833510860fd409c4103814624fc7b3889b031201ac4b180b910c6255c029892d103a206c200843b0ca21a6c34a826d02061484206840912ba06fc7bd887d13461994611892719d223444748bc712be309c3cf806d17360f342b3891b09aa2522081c06b12ae19444b1843b0d361a5413683e9014624fc05c886300a624b440d85970b3a052c03887850fc21a042b387331292264438a845d12ba296424684d5071e0f2448d40a380d6258c4ab80a30206146c09441039ece226c035895712c602e4431815b12ba099405181030376070c615892d120a206c15782a9194a1daa157c0b910c625747b3889b0312163c3988eaf036a01ac4ab81bf10fa0a7c5628053103a0e542e7891b055e1994611892711a23d641818455108606744a442af8172218c5628f7b0e5906760c1803909ba0402081cf6711360624615858f0e623abc496890515be30dc1ca87b5077216546e8894881473d9c44d806b12ae258c0ad895d0172218c13281890b1e1cc47578053125a241440d80a3013602ac4218183027a040c27d819d185a11a415a846d073626042db82af0baa318c357419d8206255c7b3889b05a206fc164887d07ea3bfc19a819d11a1056e28e864f168a056a132cb9512bd056e28e8f82817301ac4b189571ece226c02980b912ba056c49f84c30a3e02a44748bfd14662b94615846f0252252448d8453056e257c02384ed12ae258c05c895d0eaa3d9c44d84dd04ca16642af89dd01a237d2132c4dd12ae3d9c44d892d120a207440d816902d605c410c82651ca62f3210cc76f043226da15bc4c31ece226c054851f031211bc2298ae5123628cc4a4812918562c3c496890510360c0c42184dd061205ac0b882b71a32164c34c873b0d2a09ac42c43099ece226c2cc855f05fe22dc3738b9682b73d9c44d84ed1ece226c0c4806b12c6014c4ab80b912ba3e144a484b7125a241440d815b09c6246c21e88e905fe22dc137895f0dfe1d545988bbf141909be21e8d5d1cf6159c291859b147e05ac68c8cf50d31056e035896300a6255c05c895d091e2ee4674838f1ece226c59885d9037e21f439686650cda308a05ccf671aca226a035cf671136056c4ae806b10c60cb405c8b3b11a102e67b3889b02b625740358863065a23a405c893f00a62074735826f091a0eac47f8b391eae1bb47ba887d12be29b44c2822f1efd09be43186c308be3d5c43e8e7504562012035c0b9127e3d9c44d806b07523544276406b91d2056c4ae80b90b9a3d9c44d8053125a241440e881b12362e3421e84cb0e8a21f477e88d1055a2c8c19086f30a42144468d8d27166e1ebc3d887b30f46283c1e683c9077601ac1328a3d027a040c184826f061901ae3ee83211a3623bc34c8681156a0cf439b806b0ef9283e1d1801100260b4a477c06d052d1d1632b869b0d2a0a4c1958f811a362a0c38e85210f5e31e20adc8e9017224fc7b3889b00a6207418182ff108622dc31483c3129212dc08a891b171a10f40ad802900660f344ba838f1206123435a892e82b720740ad80f101f2033456588050c2b073450740f19cae03c44fb415b8c520f0c08a891b1ece226c24783ab0c2904562718e4c8173014c23280b9022a218a096c13d06e2056c56541158b1e3d9c44d881d06060bfc42188e9116e060c78e8115007200cc273897501f603345658e2a822b3c740c1881d01f2040406684e71596188447740b99ece226c28f80a906060bfc42188b71e3a2f22029cf67025a014c08a860511d2258c5c681d7053e1d1405c87738072085a3a2c11500a6258c0eb812d127e3d9c44d88e90c0a2074754895d1c861dcc3a288d08ee73d9c3b9889a822b04544af812d127e130c0488a6512921154589895d172b011c4748b898eaa1caa08ac1150ace29944a44b7b80da1e7a532cf6711360c0c17f88431e3a22da2cacf6711360bfc56f88b7072a246c181884303062e2210ccd431859045608a812d1ece226c0c4858f0e623abc49f84c3012230ac029892d120a206c628821902d20adc2ca817110c516567b3889b03123bf446886f90e7a0cd45d442b79a321ce467a8b0f0b2a1a6210cc12d127e130c7b3889b0312314408a8091185624b4482881b0b32166c28e844312ba310468c8643172a1ce208ac12d1ece226c0c4893f0986014c613856b11a20864031c51f1ed9014e096893f09863d9c048858f11360624496890510fa018c08a8c2b056e23444748a651f3225743aa895f16622dec181884300a615ac6288c7f0f5e1bd461d4c7f9ece226c3da83b91ba23e42029c81b120a24b47b3889b0606210c26181891856014c62085671f2131066288c4080a7014c63f4c419a3233d434b4b7b887a130c7b3889b185624b4482881b0d361a541488293052a2dec2b58d0302d20dc41a28df496f719e462d851b1a310ade096893f09863d9c048889b03120454615806310fa24b4482881b055a0c7456882d30f3a23a418182ff036a06dc0de895d108622dc3aa895f0df230e46138b7b0782246c15b85b30d5211bc238851f071e218c2f581831f16190c1b8829118150ade21e8f671136) (ReplayFast.packedGroup 6 0x1b3c4de82d70d7a325c68b88210b2a1f945c4853902c916562b389ba82cb2e243aa89b10a962d5c0b2404780061f940238b88802f203400b865312de16dc2ea45939f0226e2276c19f000610220b9c1730b39129e180819e848b067c001824508130c0441942458006091440980070042008c70380ff1c8e05a40c180910fde147c1868027004628cc5d68598848b09140cf83e985fe1fda186c4ab033e0084001802305fe0c0440187f70fd603fc12281911026130c00342718c262062122c0b11c8d067e1f487fb033e1b8441186f90dca014c0128023189a0bd20cfc7fb0006381c0cf87e506a22dfa0cfc3e90df2381c204819f0ff609143fb80250006008c17d82f50d821af4138836d081a0cd401380250042008c07c80ff09061cb44fe88570c062072138c023004a0bd417d86bd0fee0624013802106061fac4d7881504e203e407f84830e5509c619a800303222954003424588121fdc001840d0ff6008c0128e0708120fa417a82fb0d861af40cf83350fee09c44608191048909c6122875914a1091637c81890006001c1228c07102909160138023170d067e1f48821100610243fb830d0ff6009401182f5066a0d444118321102a1bcc0108003004613b42c980f901fe024455a881709c2204c22a8eb90e32149c19082ad03121bcc403880d1eb20c1c138819f0c5e2a0438b8245094d164e0018191156a001a276c003081b0c0c419430d9042000c44584090fee06243fd8027004a008c17d82f50d860cd41a8830d095110263fd8d6b1b290fa63fd805d00ae017c5b0800307d20d1444543e996fe1fea186c8230abe2d3a184c32712f50b462868a3280a7014c4a888e905a21d647c781911ece226c40e82ff1ed622da168c30d127e2574168805312a23e3c47481911ece226c1f4840905fe22dc31483c30612024440284ed06f227ec20680eb0b46028c522861507ba188a276c1ed11d23e3c7b3889b103a0d144ba88d10066083c0da8a80881b3e3c186893f100a07b44ae82d113f61f0c0758b2f041e291430a838f036a18146f5895686132574029895111d20fa42048f8f03223d9c44d82ff116e2ecc4af86ed061a24fc18482d1103a0404019880512ea1f0c35a8d1f0e310fa67b3889b1bea01647c788e9103a25d406689fb10090c364ae805312a23e3c47481911ece226c18688d107d221f45d88df487d3014c4a888e91f1e06441688f67113604d41f48409081a257c1848d8c881b1d5c2bf85aa881323a440e8aca87d3014c4a88f8f11d206447b3889b103a020c43e86570612014c4a88f8f11d2064438b8a831eea2ebc4af430d8de60c347be4365840a0bd2186cf671136014c4a88f8f11d2064440e8e4286130c24029895111d21d64776805312a223a47c78f67113620742a4886306520c7c43e88d1017237d2168cf8f00a625447b3889b09b613844a4893f05a20c344b8895d06ca14342a4874110c50d964b88eed12b90c36168805312a223a43ac830992e22572168cf67113623a402989511f1e138449f881d03220b444ae8e4310fa0bfc45b865714f21c5c4af86eb0eae2a42168c05312a23e3c7b3889b05fe22dc270893f11d2064440e875905922344156804910c602a4169805312a23e3c7b3889b05fe22dc40e88e90322398443e81bf12ae3d9c44d805312a23e3c17f88b7103a23a40c88e6110fa06dc0da84e1127e1d64024886301520b2446884db12921154272891b095627341c783971c020b441bc8acb181e03347cb82f51eb2081c4c642d19ece226c15688e9125a241440e881b066a0d444ba895f00d22f7a164cf5506ea0a941a442b78de62702157ccc100fd04e61958d8c80a73d9c44d84ed1ece226c6fa80530a1a3d9c44d892d120a23a409c895d026a24fc31483c3129212dc157811512362e3421e8b230b3a1d144688169176221f2157c0530a1a3d9c44d895712c6193c68582cb0e3904e647481391c2a257a09cc81d1ece226c4748139123609944a484b700a614340c489051036159c15780bf18da24fc2a7854b0a72218c6118625092a165c2cc86a508b605ac6e1879a855f20744748265129200e4029850d13ee395c07c80ff0122120c519893e84cb00e40688b7913ee395a09cc8e900a6143421e84cb0b2e157c096895f0ace3e22096c6e10dfe0d443aa874a825312dc6d140b98e0a2ec44d38e5681471204242810080db0ff473a86c10c82241c348831300c22ab2035c345057e0c52029c0530172218c03584cf096e132c421894912360674474406b8172218c035896312ae3d9c44d8053103a028c49f806d02722574094830305fe0b3c42188e9116e17642ea8183178e0e3c351895f120612347c586b5025a0be2094c13912ba028c49f80b910c6190c09486ff134504e603589631ece226c4ab806d0c9e0b341678ab280db3d9c44d806b12c602e443189570b1e01b438988e906060bfc42188b70306040c43e832b037e34d2081c29f140101b6051893f0172218c4ae806d12be2f1c474406d814624fc0818f671136062403589630172218c4ab80530b1e1cc4094806d071e2a7c481848d08a61ad435d845d1292159c24a80bf027221f456888d105fe37bc45b8a410ebd04e67878665134504a605c886300d6255c029858f0c86194c43e8e2506ca268c3af8f7b0e06012c0a1814102f2))) (q (q (ReplayFast.packedGroup 6 0xeba1ecc1ed041e08441ec804711e7171420b82c10d8908a647286650e02268c39682ff060622cc41f8229175214be483834f0066097e799800684530a7c4cc818d04522cf412f40b981722392187c349062d02e618180b91276254c41f830f12e20a7447988b300920c7c3fd834f019a0bd451a852f12a928d637f8a0d0786208c6c38a2691e70c3c4b8817b0592233415288f314690c3e1878dfa946b255451c8a34861f26c446682ad1a76217c187893b015229241bc833506a2255460a8a34949326644fb81f101de083c0da82d2863f214413289c6861f0c7c4d888cc844724143a5410f855a02ac054809b0446043c18740b981720bb6181883e817337ec4728953139228d449d818905da251442884551476245c01c852f147a0854310894f0b6a366c7ac88790172233251ec36b12e228c606682f48a5f062417689451476245c01c84550cf618344a981df03e20fac2f98a471332253c2d986a30b7618844fe8a31066a21e451e852f0652263251ec091015203e442f80cd12e238aa4c6c6ab05a606d44c64a3b8cf618341da8d1111210bb663e826501a2233401286f9182a30bc19a855f15b20bb417a4a398cf606246494a35946a37ec1608006946b239449d82ff116607ec20b81f5031a00cc17d873701a213b4253894509ce253c48b8101072a329a517c371062e044c4b84a2983ea20e2512c0cd00cd186e0fc861b141f2e2c17b4a09994a02ac2db4a0181623e124fcc183156226624efc2a50e9d277611582571ce9273e22e85950d89000e0018f6a8593000c16442658006099205cc003017103c600180f08263000c09849c58006348a4e0c0031e591e260018788937b000c7a849b180063d524d6c0031c8526ae0018f1a9037000c40d49a780063bca13fc00304fd26960018e3c91fb000c47e47fb80061fea4ccc0031cad25d60018e4e8e6f000c39b4875800621d24b9c0031c2d0156001805492e3000c56549678006294a17ec00305f9258e0018d9892bf000c5244049800601224aec0031479255e0018cb492a3000c66a41fb800607ea4a4c00319a124fe0018c56926f000c51c492f80062a22496c003145d0e1e0018386871b000c1c643f980060fe2495c0031411249e00189728717000c1c54925800626621f7c00307dd246e0018af48107000c0414907800625d23aec0030eb92416001893691ff000c49747bd80061ef2479c00312490d26001834891df000c4ef40678006019a474c51d0e3923461918bde918307bc1b448b78ad630fc2cc489b8dce2ba406884db12cd22461da86110cf6265405f8b091a0121f60018833070e0e2c25584c916b63cdc409471b8a5602a4196871b05a517b642c831480db17b403648638bda303a0d8c5ed036121662f68f0c80a734bc02948579e96014a421cad700a520e67ae8052904717b460e43818bda0e02410cf1300a5207677d805290373b0c02948199b4e014a40bc5ed1d9d18fe31f8052902b2c0c02947998f32014a407ce5900a520364fc8052901726b402948098bda37e2403ca9b00a50f562f683d4900b28a402948039256014a2aec55d00a51fee72e80528fef2eec02947f38bda37da3f5c9ab00a51f766a080528f7f36dc02947819cbe014a3b5cdad00a51d165ce80528e831e0402947379caa014a399c8f300a51b9644880528dc7203c02946dd9072014a02ac05500a51a462f68dec8d1b2d54029468b934a014a300c60100a50f4e1e980528d13333c029468597ca014a341cabd00a518be60880528c5328d402946239842014a30fca9900a507ee0fd80528c3b2edc029461b9936014a2f3c5e700a5185654a80528c072a7402945ff956e014a2fecab900a517ee512805283e707cc02941ef83de014a0fcc1f900a50ef61de80528bf31a2402945cf8d06014a2e3c68500a517162e3805283eb07d402945bf8dba014a2cac6e300a513b630e8052894f187c02944178dca014a204c61b00a50fa62f68808878717b434641fd8bda07f21e0c60300a50da62fe8052861b17ec02942718bfe014a122c5f900a5067e2f6868a82cb17b44b1405f8b8a014a02ec5bf00a5015e2f683c2808f17b431140258bda0f02011c5151e15000e0cf800307d10086381872a802f2c1c09e400380ae017c02e8023139e005c0cf80210006200c20481911e41008e4018017004a20540cf80030812008401184db1389009600180251115009e20b844e804b0b1c0cf8003004a1fbc2ca8408804b129c3f580170322008401180f901221154186819f05be017c02e846f1ed2143441080470eb21cc4753836906e9005e186819f0d9e009401080030046001c12284ed02ca204c2e7851f0c2a381c17f82710fee27543f98027102a139c519897901220264008881901f20b740b481b512da005a013c003000e048440984dd10160e5440c8af90d6e1b0c64b8d171042000c409819f004e008c254855f13761f9402389b10b02107c2aa46158006059440980070b9e147c276830d004e00840118a3b102a274423680910152114c3fb82d701f21adc0b4861484e3067c17f87f7004a0084302821303b209c22abc51d0aad18565f084a88b9f000c44580030fde13b40cf82ff0b2b060c010800300463b6c07c4165833e0fa4001888b000613b40588021004603e40c187ef048a135c40a8007033e) (ReplayFast.packedGroup 6 0x1a2d2c5ab000d168e2d380068b3f16c4003418f831e001a0c9c193000d05f60be800682ff05fc00345778aee001a29bc537000d14d629a80068aff169400345338a66001a0c8c191000d134e269800689b7136c00344d989b2001a272c4e5000d15f62d180068897112c003457b8b3e001a2bcc57d000d15262bf80068a8b15e400345438af6001a29fc53f000d15062a28006888f111c003452f8a86001a270c549000d137e270800688671504003442d8ea6001a215c757000d062e0c5800688531d64003442789be001a212c6670c39097e46e825f060620da12fc25f04fe243c25389c505fe22aa1d7c6bb0e021c0c17543198b2a0ef4138427f91ba09fc0038303106e10a44988a1910e60ebc49084c70c32097c21384250632190c329892909da0f241c786288853237413f8007060620dc0c883af12420c644d6865710e50ebe1d7864306310ebe46e861904fe001c12f8c85075e24a427682a10c5221cc32b89310eb238fc4bf43af8c9e24c42a08e9c8543075c421427f831209fc2658429084a0c643218f05187a165c375843284ff132c213842504fe0e3c718427f84be09fc150892886331864642427f926a132c214842b084a185c2cb86950a1a190c327827e854313b402e842b084a178c32186190d2909fe4988c53144d097e12f893505fe22ac46e86e106a21f0c3dc425f84be1a8c214842b03121ce212fc1890c1a109c21585f083530c645a1413784ae09fc4d34103871e37aa05cc9511d3d001e43c80b90e2606a442f825f107e0c0c1808897116623940ea82dd000e0a7c09b810284bf06a442f88791c42225c6fd88e50352217c43c825f030614bc1b8425f90f20a7c472422985420a6403341a98352097c43c80b90e26239414f8229129e075c18f83af085a083c01989070eb60de2216c1a903da001a1d7c25f0352239443c829f0452253c0eb8ed7000d0c7e4cc81f1159e27da114c25f017206a443c829f075e25541a88229154e1bcc46682bf149e0c7c5d84229835221e405c832d04510ebe05c87130e62354c3ad83271aee233218fc9f91cd906a612f81a910f202e445982ff112e384404880b112760ebc2958c131f06253a12fc83f04be0c04459425f907e21e4181822999fe225a0d4c87904be225c0d4883f060233fc45941a990f212ac05c871304520c7c45988e5053e27540ef83af000e07ac0d481ef13320dc41bd80ff066a1d6c05f8a6d119a0acc36c431f89562f5442886e70859097e255831f12760c0c17f883f11ca22cc71d896b0072097c0bd8d4c84bf00e412f8878885b0344216460f8b6a183c53d8c030be22bc413a8ecc863f119417f8bab11ca0c7c45942258b2a0ef406a413792ba04dc11247c9882e0382201c403073e1f24222487990f2001a485c6f31ba921e643c889719d6259a009c6130e2e1a8c2e985d50e3a14b448580130a563a924b3c87913ce225a41cc1ef107108a61d78228924b0634760468b894e1a2a43cc87912ce24924ecc32b1445271e25389c580721cda4b3c8e505fe22cc1a886e10f86001a4a9c2bf1cd9251620c841307c9249605c865706562a0c4aa491780ba1b12129c925125a094c08989c48bf70ce44fe43af857a001a176c6c1078108a62558df10072271c49d40f789aa17ea07ac24b0bb102e605c889713da001a05cc953031202e4472822910f203dc1f887030a72117c17f8303116620fc176894f037e184c3298e3301e90bb63b58e3b00ae045447280f512ae0ebc4728955139228346c088230e4d03de07b82ec89070e3c1b2447d8e0a35dc1a28aaf06ea0a744b342eb9b4a3c0207bc22912a602e443c80f7071e0bac6408365129d0bae07b838f11ca21e417582ff11661fec23d894f16962c3223dc41703ea1b921b2c1bf13b10bae07b88791bf60d9417543af928a245c4b58a3a86cb1c040c4836508f638ec02b89450b82045448b896b12ae1b143708a3b12a90d961c7894f037e27a2175cc350cc2366c4a740f791ca0bac07b42f38cc21682175c3af1bf611f424180f105d60dc44b880cd06ca03e2175c48308ee36944838da105e60bac36285c9000d11f623b8da50916001c2e482c10d8a11f41a6890705e626644dec03301fd11f64fd80cd01d211e64b8837088ef1b0c35a847708fa11e408080330e9f241c47f44798d6a1b0c4cc818d069a23fa07bc8e510f203dc17f88b301ea1ad423c84e3137a253c003874f1b36129a23cc0f50d6a113423c848f16fa001c52480e9142511e622686b508f203c4524890d1ce52926028800713be241c3e140f5890e123427180f5015e03b42268051000e27ec4ef890693df138c4de40f791ca21e407b86bf0d6a11741f783f3146a253c17f88b303da1f0c1a8834d0d1e366c399474f83da1f0c17e834d120e29144cc807701021d3a1ecc99901fd03de1638487091a138c07680f707de28d41ec89ef05fe25c4459834f13f528d633381cd17810f6602388031bf50ebe35d86b10e0236946618487091a03b41f78a131bf508a6472895301720a7c1148da505da0ebc35c86bb0e06330c33683d9091a121c07b84e307de297c52281c903de17ac02343d9853e107413181c9070d0ebe47282291b4a1cb43368cc3075e072400343af9bf6117c396866d0c86311c14f83af090e0f6400343af929e0e3c7a381f51072)) (q (ReplayFast.packedGroup 6 0x6dc276847b0fba367c14082290d0a0a9a4e2c9c5136d257e37389071726257a3b8c6131ef1145e2638617072a174c6e485d919461aa42dc800f013211b43b885170a521b8a51ac46d08ea115c22c80a708d206e442a474f9cca1d3a513c4330e4d1ede33d87b71a022c9c2fb4a1b819a03e250cc6570d2d282632b8f6e93ff050439544cd828213324fdc8c5102527e62a08726906f12ec2b3883693cf05144b848f185760dcc1ba897111e2054c3868313155227b412849df869626da4e2c9070326000a4ddcc051ddd0426084810b10a926de1b9837502fe25c24c4c1630b490a162a1849e82af098c12d807902ae0a124c0c301107519be1f883fd0cdd25fe18088ae8f9b05fc0c980668a6314c439187cc92d701740ec84ed12f22f42142c28500cd259e36f85430e9506de20b81b692ab196438f458f8b1e1caa4a8c5350a822fd24a7c0b11b2d24ee22f853312c924d615c84170d8901de03b820e915b22b42ec47b18f6215ba498c82b124736146d74031996600c2490c6ff0eaa1cac65e8de2845b08b4332825a921f1994765425f8cea09120d4c25f0351234612f8d5e8c1f097c307401384be004a466c25f141109be12f826e8433097c10c487984be30ca438c25f11a10ad612f82b490ab097c4c045b784be16da3d4c25f0f511e2e12f878a813b097c04e479f84be1e7a3f8c25f1b051f3e12f8cf68f5f097c62d478584be26223bec25f18f51dee12f8c0a8edf097c632476d84be26da3b2c25f18a91d6e12f8c368e47097c3b2472184be1db238fc25f0f5d1b8e12f8b368d27097c3c2417784be05da2fdc25f0ef9177e12f877a8adf097c57844c184be1dba0f1c25f03c50506260856f028106de0fa87ea828306dc0a08a1b0e061c0438286eb0d621af435c800517ce2fec1c385e309da080c4fe8a39066a0bdc73e456f828207341f744c183b20502238c42910f10e9e62584550f9e15ba19dc193120d06de0a08703036e076460f41b78282177c37f87230d621c0c3808667000a0e243718a1b11161c7c3828cd3036e28e473e414195de050438186b9183e17942768aef02821c0c3808bfb14361c1444286eb0d621a4419a833910aa220a0a0c25f0bf61c8450d86c90e0a1ae40a0833b0cce2a3c2f585e5071e0e9c20c86050e5e10a44878471063a21dc3f88871098210f46138c39079a13b433d8b7b0d3111c630288c310d613b421e867b1a2a092c34c433b8e061c0438286b9000a2f9c1c3831d0bd619a45f741418bf61c0c38086b9028200141c385eb0e3e06dc17f8c18836f0c0c5f58929031a000a0a0c5fb0e421c0c38286b10d7a1ae43338a8f0bd6104420c8303036e024419d8693193e0504412433b81220bfc5d08add124506de382833b1e2e06da19dc66714361bac35888cd108506de2fd86b9151e199c2f5841108320c0c17f83a7126224d449085e50c0a0e3c3908a1b0d921c1437588a1114a22bc434884313fa19ec19d82d3194a11c40de81b70eb63b1249ac721098e374c34988ae926322a441a86938d3a24a20a0cdb10282050c560869292531ac435e874e9247212c05488ae92431ae43338a8f0bf6243e14f82628bf7286c38187010e0a1bac3588bf50cce210c2fd88cd93fa0cd442ac7c307dd17ee45e85fb11451c8635e8721119a188442a8af9111921563908855119b1c8438087031902286c35d86b90bc617a43338a5d03b20e243eb811505d600b441947218e021c0c64086ff0d621aec35c87210bc617a4333872314ba07642468389183e1b8c48788cc91cb048405a47218e021c0c64086bb0d7213b439085eb0cce1c8c002848d121e2bec60f88cd816a0484466472189da1c040e6820b03b22394487854b18d61c8427448e594361c044728433005a332a472c7010e06320435d848d10de069c302830309da1c043818c810d7223942f581cd04161c8627688cd02421c043818c8114361aec1638721091a243c05a47218dd61c846268372921f286c77384df09ae36ac42948e594361c0c38086670e462fac33d8ee709be135c5d18ce0919b1c043818c81119a27fc51a87ee91bb0c0c41248cd8e021c0c64086bb085e123405786b9119a17ac333830317d5233605781cd0819215635c87010e0632041638855024223342f581cd0c421f5a466c7010e06320435d86670e460014773848d0fae138c05a48558e021c0c64086bb085e12343108855015e22ce18188348a13112c1ee45078a0e142436248ab90da218444547d38cfa0a4c34c47d184be1f4c3e887b30f5e0edc53d41c7898614740e348978896064c003488f8812017453940858b4a02142d148798a821cba439c6530d29217e36487388c5f017457c84ed13da1adc493862e90a3150c3a347b9875e1b6e219872a84bf097c44789ed0f71032636d80c8907f1b4475b40138c9e004a41bc6d116411e463688a3a8ec31b6c79a427f84fe248a3afc6f30f211d6e00e8cb685d7109c17547598dae38da3abc1831ec91b4e3698f148ea7194c78c46d98da23ba234ec18d13bd187636a8c928b631b544dd43af884e0eba2d7c53b0d39163e2198b4089cf163c27341958b1e06522acc58f0ab115562c7855489d7163c27545ad8b1e1d7a2d5c58f0ec111462c78450889b163c226458b8b1e162a2c4c58f0b11001e2d780068b5316a400345a78b5a) (ReplayFast.packedGroup 6 0x3ca31dc20503f607c44cc81ed041a18ec07f803312be214a31dc1fb03e211e64cc82ef819a0bbc23c44a19332249451280fa88ef00cc1b5c90706e107ee51e81fb041d0bc625b85671c4d0ba641b8428840b03c4255805305e2136c21584e5085208141b88335120e00cc10781ed08ee36243f24207929a3054465420585e210a426f84e50856136c07884ab041a014c4b882a5147a0dac06688ff03be081c10280f905d202446b3805309421d3c69f863b12b50bc610680530f6e0bc41528a3d1c96257c0f682fd09cd0bc602987b701e208341b8890706a200cc0cd820f042e07b41788047028224fa17ec025135e0bf23dbc265041a1efc1528a3d1c96077c0f6885300a618343db47bf84ca00e402980f106e21dcc10783510c0a18840ef81ed0e9e1ede39b87e48e9f1d3c4a647818e6e1d3e1f589468e6f159c523463b8f22014a250c91907d6247a17ec8530fae20dc3f242e995b212ac53482f50336077c26f89431282244c49c86ed107e27f2106c20d05fa083c18f82e906e111de4b0891d0f22252a17ec2c105721adc360805305fa081c4ab85e9053e21bc3f18d9b0fcd113e44f8d3d12b5083635b81fb040a0bf20fdc033120e0c7c1b840f3876a12ec3db4053938e105c0fa87fb041a083c2ff831f006607ec48386c10d860b043c087e7124e1f5c1fc83ef017e033406880eb01e6338422780671dca12ec02988130e9e16341ca845508da298c4bb420d88ee00cc10687bf03f511de0fa841710b6016c23b82b9102a072c55d8351113511de42d818d00b61cdc3028805036a07d420b887b102a2aec19a835114b207242e288570cea1a3c319863b122a11dc250455d9132256454088ce8943000c25087370c0a20143e4819b09be0404048885d14ba227c46a8a8112c111de20b855d08ee1cb248ac7c9138e12844e2891514bb1cec55f86f91aa929660fa887b157620541a8841710b6016c44d49c592b634a44674915923e250c5f98880922324444b08e8b1282227446986f908aa0ab4357489b924e0e34347873290f7216c02c86c3058221ec068878106a2336c1fc889a90f70b04360885b00b607d420b873310f60d44493868e90f7216c0c687fb06e1216e0da87fb082e07ec48386c10d860ae41608781070e0334068806700a6216c1b8485d91322564467887b0cae0fea42dc0d1017e1cdc3028805138e06440c180e901e2122c250890110b62f4c432485b9c922174408885b122609bc49c485d94c6225442e891515ca251a205c48f093a0204080428589a6117436f8284880f102c20383c882fb063c0be806688f71ad423d81ed076a2d1a4bbc50d0b5121360c7844b000d1cd62e281ef0631005e29784df015e005c2d2458f8e0a163a315c2ff0c3f21244f687ee8c0713945e545ef8bde0ee465787b50dea1c7a2f7c7350d5e17bc315451185fe07521e7c3b31c1a0f3a170c82d104a3cf441941d58c3e159c0ea82e118d907560ea81150c3e0ce4288830112ed1446288884d0c06216a288c5111192325c5854977907620b471188248c5718ac1dc886b8f6615ba0eac1d50229180e15d8b1083ab075430f833913da297430182bb1395180e16a8e1d1d6914467118e86822b075430f833f06820ce419a84b70e6222243fa889d110a221c3768115111a066c30c8e7b0a1a14942888521109232bc6de8d1902d227141bb877b04a6195c43342e3853a266208ac8890fea075444e83c505c6224c08a88990dda187c19f8341096e32bc6b985110a4234644e2864f0c261dea171c6ed0c3e0cfc1a08567096e1b3c22a851d05c6374456d84b719f601cc4ce41158b9a0f1423286030922015c18081148c0728b4301440589da23041fc41d5896e1b3c0ea830112ee187c19f834106720cd42b38731080a271403984430a1a166c34d81710c8629644358e25105929662d6872e90d7190c7128643109a0fd44358653119e0504396476183de0fe2317caa9093327b44e541d58c3e0cd419c897706020bfc36782e10c0a159c25b8c6d092a126431786a5076632bc33a836903aa1864309811483ab1c1415d8aa9062a07540e58927198101ce03985988d5b01742f244058ace2aac2488b830d5a26743b08b5119c619e468c879b080a165c291878a8d5b159c5558491170609bc52c42e38d5a0b8c24a45ef8ace1aa424986a30bde32ba4bbc61f0ace12dc713860d05ca291a317c885119220b40588198822b224c414888d022a226230fca8b05fe187c53c82ff0c3e12dc53288890ace0f1460386f70dea37441dc87b518a21c7a30fcc070df2124430f83bf14ca115418084b70e6218bc539851f08de39c44bb461f860229942b38dd119561cfc1d9867514e6147c30f82d7012228ca539ce63104a35a44164a6585fe0c0453288931052221c5398a79911a0bfc18087f51112159c25b86cf156a301c39f889d0dd61a9424a80cb1cf6186421e826f1a0619fc286878b0e5a27145f64a73894e00e443781ef14be084c4f78867036a22643298613157e301a536c03909c60402532c3011956066474380b1135106666f2819894bb3af455488d280e701cc2cb4a598f16340a4e2c56717351c8621489c489f31c8427c47d58e421f523e4c1f50f9129561cd885494a70bfc44f4a518072247a527c345155e38ac03f4a498c42285a23dc41703ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ede0b788f88e6b10a421987010e55162622e82248a4314140af85888353193c2da8d750e3a3e042e985211ea606a236dc4290f7118fe76e868a8c77117426984888c4f109c49d45f58c1a26e22eeca7b10a9176e33a8c8e8afb02c4536420b8072082a2b9c997070d15c62e182c30d891576313891a8ab30af43f140cb81962b1a12fc6430bba176c12f8694885b1a5c2168694897b1f442b844a985fe219a23bc7390e760d042b8423188ee08c475a88668943050448b447b8eb617ea0c7c45509ca016c01a818f1906040223cc06b057e0dbc4ae8283149d11de1188a0310cd08060fa84a7040110b603a879e87b30b045de43d788521b6a1d8c815003e0bda118c23110d908264b8820886d716d433d8b150ba60f1c34a434d89a633e213ac5f10bea09d40f3431f885a1b6a185c45d0d6a0ae44b182d9016226d449f4305894e1cd217ec5c3149108c6181823085e3153c4d340c3897a0ed477884970eb21c7c061857285df14e454b426588aa12b42b386228463014c4134041892236ac3fb403f808200fc15984788417188410b420988561f341bc420786e20dcc0cd87cc80ef075c03b80e4840b02d4244420380fe281a100c34f120e25c45a941fb81a2124472580330996254c10786e1100a1da43f98b0508f636d20eec3bf0781063e0338a8d031e142407f83b31b39031e2b480c718d9069636186b511fd068638f857281e3042c083876c81df0c14353830a81db0ae431f40e98066063c07f40d181d21b9c0688a1300a6222a074c05311c5038608080e10066019a070c1ed05820d5c11886b30d6a06cc0e68ee481470a64699405383f6014c104820101de11da029c05301c2080c051826501a21b9c55d802507b20bd450986c30952136c1a883f90b15028e070820312e2028c07683d9017e03c426180e9034202441fc885308aa298c58987e511b21d5442b41a181d2028c07880ed03f604040c181a103b221bc4298af30fdd0686076892501d20e1c078805300ae03841018971042a011c1ee83ef08a103a607880ed00a6015c070820312e2028c23281fb034606940e681dd01d21284492834d1b020a3c0cf83f3076211441ee40e981c2080c4b8821503f6072c0e681c9014603b41ec860508ca014c0da80e9017a0dc47c3833506a220fc42d81a083bb07ec0e680e1040625c43db821481e303b407881dd0322000a0eec0a301c2080c4b8821503f6064408083d908ca072c05e8f87039a024430280530d9606d406d8429085615742da891081e307ec076819107b2014c02b80e1040625c405181b5070e214c07887e7181a1f5c1ee844b06d503c605184b1017e03841018971042a014c365862116ea1f5a076c0ed03f6072c0e681c901e203841018971042a014c02384e506e20cd41a88345107e081c54581a19a7a227a076c85303420b1c07884ab01c2080c4b882150c0a028c02986cb03f6081405f80ed16da0ed43eb86210c0607743f3815b14c623643f28755126d081602982f5066a0d441a287e5182a272a0d0c05303f621bc0ec8ebf0fcd03860f681df00a6038419a83510fca05b6365831e81c307ec0f8899902d9028e05181a1102603840d0c1fb034229144b88203869e28c2070c20309be03840298e3b03f6249c4298205054a07fc4318929147a2834177420581c2080c26f89f5133208540ef8a0b00a638ec42983f9124e1f5c2c4863b017e0bf41a886e114d20f0c78f420381c2014c71d89f513320f646a680bf12e2291410a87d710a6077c31d40e193ea26642718d4d125625c452240a380a607ec302820b04060384132862100ae1efc27180a307ba10d41ec80bf040a0f5c2ac857d10a60bc43f2457d83f606d402981c90afa0cd41a287fb107e194c440885b8d9619ec52e483f92b6305446747fb944229c44ad457d831a0dc22acc90708a20fbc2098b2f0f850816029826500ae138c1ee81910896111c48382050afa2cbc3e1892707f20ffa1ebc3510dc20bd43e180cd124e0fe41f7838b10ae0ffc2458755015e1562051c4e30c4209940fd820304160e3c1c3895707ae0e940d181c901461fec1a88f088ff7099402981fb036a1fec0c689991252241c1478675062a27a44ad8947119e202637c8cae8ff729b405780510d3a0daa051c053032220246a680a3015e167c2d480510856163434e83fd120e019c0cf828e8f7f014c0fd80e10c42301440981c9127a224c6cd887681c303840fd8053107e204a070c053004a07ec101820b135e1fec3df83f90fca0d44370804705ea03840eb80cd13961f8c42b8755056e236242bc6e106a22f5c1bc858903211fee0298025135e1fec0fd8857107e214a42bc05303f6080c25d8890907f073402348098322137c08047fb8fae1efe0fd81cd0f6f011c02943d993ee0f62100c1fb040200cc48382f48be72024432431f8c1a0c7a23cc21d10e10c7e33d89fd0d4617ca106c03909ca03fa0fdc1fb041a000a177ce1f0fc90836171831e840b0de46a6897083f7083410281fb03e226643df847905de1edc4a647bf81a226f44af47b79c960d4404742ef88f208140fd81f1133208343db82ef14d2294407f47b788f2014c0fd81ed03be083431d80bf14d21f9231dc4bb076a18443658ca088f307ec0f88479040a07ec0f8899903da03fc01c87d70c76014c079c6cb0c22) (ReplayFast.packedGroup 6 0x134444684cf0956081c44c862712ca14bc29f884917f60cbc386823101723b44117806d0811081e44e86ed110e132444984bf112a1174268888d099e12ac06d8207065e212411a8055044908d60c5852f0d9219ec39c89fd0abe0cd42d785a9088e2fec11a886e840f227425f88950992224c268888d0c2612ac11885070cf608c4443829f113a193c37686c90e621ce44fe8151066a16843738357040d16863fa87e51105141e37686c908ba03dc346863e89ef370c03985fa895b24dc118447d83ea1b72104c5490411088e44b8222889f12b4236442f870e17a2141c8af015e005c6a78ce9121d08de3f6823705060c3204ec5b5072a0e6c04e42e986060bfc4128053109505960b2862b109507563958cbd085d059630f805311b9054e3d9887880ff014c70a88471d2a2782035c7211c2a014c15f847d068a1f2438285cb00d62abc0ea807f02ca054c66083f307fa198461285c10a1a155428385a10be60ba442387b7123d0ba64be88b305d206c6181883c82cb014c1a282bf0e0a2abc03f81df00d638543e485cb0e4206c40b285070e9e13dc39b844e89ef014c1a282bf0e0a2abc03f81df1c2a1f240b2872100d606c4283878109ed141e1a282bf0e0a2abc23e81d50dce2f64283811c89ef33fc0298ad5113d054e623829f13a60afc1a28aaf03aa2e9c1b8815302390e8e1bf87b10745116e22d86af09ee1d622e1c4d3133d11e623c859c89e713dc27985968ae7158c673447989e2166a125c24b048e2882229c50f08d910ee236845908ae215213bc2771d590f4e13981e6879f19743268617072a321c51a421d86461be43ff821d0211067e037802e8303024423340178302005c0cf88db0a9e0f3c2b9888c879f0c0c18fc2ff106a0abe02988a8833f06042a7819f055e26cc4ff8cdd0e5d0abe0c0854f04620abc36d8427075e268c18f88e71dc6184c3218427110e06fc79d88ac863f0ebc36d854f0c4e1fca157c181055e0c7c44385ad087606040cf8c6f134608c433886350c660bfc47389a30c86228c37083d3015e1e44445431f855e067c0c0854f002e08c418f85c308f21f144d186710a9e1f144d186370c6618d43218bc70fde1b0c22986b5079e01ac3c489231056138c72243cf8a9e2ca47a68bc70ff60f4c4ad88b5119e251c37c84b70ace0f3c61781f507810f4e2a789d71b360e3c6a8848f126207d41e947fb9e9a312444c8885112a1be430984b70ace124c6138c39185e26743fbc295150d1fbe3e28b29091a12241c784e3126201ac4ab86c5082e05943f78aeb11311fbe4eb895b119e0da44a347c58d761c043818c61091911e62e180af0ff611e45f5802d0f8911e611880af134619c4319892708f21e461608303108207b46cd86010eaf105c60d45c3998e10ec23cc829005a312221dccc708470c0c419836f839a0bf218fc181055e153c16f831f198e0d9c21d431f8462060415782df063e0b7c2a784d514b633e42c4838f02ca0dbc1d2c2ff11310dbe3298aea863f0bfc18f42af8302153c2b9419f83023d840cf882f055e0db618088a2855f383c11ec303110d067e1d28f6119de153c36d8f2f033e26cc11e828f974236bc414419f8a9e3cbc1f982af08762f1c1f8854f047a268c211819f06da0d3c08f813e847b1af43588c1b03da0fba0cfc3f307de0b0411e87f7033e0a3c6f0813e851f25741b781f7051d08f6582823b047a0dc47948eea855f1c14711843b155e01ac15f8345055d10ee5d0831e86d319ec404431f912a312408ac11511050376319836880eb19ec1db87bb0f660374538869700ea10ec34983410f9d0376324865901ba339c2b7431d8cb21a520fdc9390a2222ba00bc0170301075623c8345057e28ba0c0c8e1030220ec18189bb1125060602980e19d0e37fa020c2ff1125005e0708017030206245e3854f078a08c40ea84cb174201241818847087a1864020845d0dce2434416831d055a1be461381fb091a20cc04881ed0f860b4c43a8335036a06fc10889fd09da21020fdc189178e211c373890d105a30e4248838f079207ec4ab895e83f701a40c382a5164a2642020c83d008220ca0eac54f14b61d5c0c180af00a604f45e18da1009e10743f7848d0d76268a0c0c017178e153c2b9889f005a20a40298a5b0253220c0ea889481c303844438c751ddd03862a783c5046206240708bcf14b602bc5be88e3077e123448184ab09be1afc22986b5087a186417f88a3025223b47258181017e125c1da879903ea1ccc473867510e504a63c8812903ea3482070c88b179e0f1452d83bf11c602bc1c7854f0462216c17f88a312ae215c0a083ab0b8607343cc81fb030a137c18f80e11e8a268c0898ef883f707346d581fb11d90c7e26f831f16561ad46dc485b83da284242bc8e70c2e2c3241fc40117e915ce2b98f2e904f1b9c1ec47ef8a9e106c2118a85091e1d5c3f747fb9b5e20aa3f9ceab184a2fd22c7c4410d35005e2a781210852062c1eb858f002e1c0438187f3000a23f40598e69060621ba3f9c54f0e5e2bfc21185a7160e04fa3f7c45d09d508d638682c3046903262b080c885c73ad416e42c993620b8c16447e5867e10b22acc971169112a6225803707c508c611888690ab212a23f1c1f316911f4626c854312ce225c48247bf8d7a1caa3dcc96305a9156675a855905a9)) (q (ReplayFast.packedGroup 6 0x214231fc9b111e20a941a445cb9dc2253a2e4c1d91291171e26d85a48a270a341e1420988560d446c08209170113ee4b88c3089ef26b411843af875e08c2119c5c903d608cc0d9442380c205ec4ba43e789ae0f9a113c22704610f9e1c38cf885d3083c1088039008d096612c8230850700e4174408d896e132c25582ff0506034445888a900720234174c4a7060a24aa0d4c65b1441023625584c3099612dc14182ff033a034445888a90072023437482e9019e25c44538a450c4222d41f388bb1b36067406888a9007225c45228621116a22944578231124206a445c43e7915225c44538a450c4222d46cd8231003e3512174c03901fe26640bd88a7053a07ac5228d450c4208c46cd88b48507133c4b484cb106a130c41d82ff10561b9c0248845105e0154141823105d2108c42042e9837e35d2141c10d1065048e1c3848a821b1b9c16087c303da257c1a780371a89023617f84b7099e132c26184ab011a0434422896910561b9c024410d85fe067406888b1115e22e414188a9109600e4194823112420a7c45d81d7116a39fc453820f003e0c12046c2ff096e132c190832d011a0434091819d81a2228a091c2ff01a20ba445888a9015e0672086c32d06420bfc267882f12d220ac41688250dce2432046c4b7098623244708e97127231f4457407388ae158c37b83e70d921ce433f84fb116e13dc61584530a2601cc2cc84c10f261e1c0088123011a261c4e1810c8a27132c2a345018e461f6c32f447b8dea322a09bc137046101b60368828888b27ec4628387076104de29781368887110c4fd8892888713941d486270bd60ec476843f79d0e224a1afc35f04610ec60588b1f1382122a176c4450d261f2a0dbc2bd1b8d0656758862e82ef105c02440758b6a19ec36a8b1503ca15cc1db80750f761ecc3d188790d2a1a5c221829682a7054c1dd412d809226a409641759d620b72096cba1105101be65e8ef48093187c3f488310b8e20bc037883b00d620b4096819502ea012442386f91872309c0db884102ee0cd44838e9900d211ea024c06f107620bc096806b105a1d541a8850100920bb20cac82f032a01fa176c2ed10510656417806b032a20b2176c8250152295a096c82f00d620b430f806f10763a5c096807f032b305419a81778f8620ca096c1b5140620a4035882d0c3e04b470a8846825b05d437c812c82eb18643098835044a2102096c1f5036a171c0db8841037e08c414f8211041e129c0148835072a2bb2037c06f02ea11f430f882f00de0fdc4148175106a1864265814100d620b409688470c7e11741ec8832825b187c21e81410fd220c43aa8a0d025a2f1c5c286750abe209411886951a0628fc2cb87d3045e19640b585130ed905d6417814100d620b4232861f044a0bcc6658c4706ce005c41e8369108e1d5450683510786218c1bc805b00c20652037c82f00d620b430f88410b96211c037883502ee1be448381750b8e07d402a8815107a1b042b387330cea1ce20bbc06f106a20bc152803702ee07d4253821482ef20bc2e5806f106a01ac41688470df2187c42081758cf6171c4fe8739066a159c1d8883d0d8613545ee406f8b8e172c423861f105e01ac41688410c2e132c61384650fd220c461c8685046201bc32186510c8a05d403482ed03be0fac0fa4175887a05dc5ff876d0f1a340c6ae817485db0a7c48383b105ea0dc435e815513460652037c43d1a2a10b434d81f50cea1e7c034806f120e0f2c1d883b305d91a1630f843d0fd220c41208653002e345434a869b104a19e414a826f1aba26443498cf10dc5140615c86ff0a01193648383728c3f26a430f88288c57194c315461f8c3e20ba112c201044918fe41e8835077e1e64318c1891475163e14a858e8c5706fc233461f8e422e822f9c1d91ca117be42385cb9c2a20ba2e3c6c9108e171c1a8882e8b8f062441482b90d9620522e2c42712c916ee43082308b5f311c11842fd88ba0e2c1df868505f916864ff84cd19950b5e16a81a705ad09b6219872c84a71a6c136869483af18840eb8772826304d427a82530c8604c40414507879634e41e441d183a208c2238c0050711088e21587090a8a088a204c5c507190ebe0a089d285e3075c11842eb948a07f211ac79b0d2908be2dd8630844b1f7440a41b7836e105c0fa87dd141d081e30c8b66840b15a46d941f98ace32bc2b9873f0d4e1a942f7849281ef134c23886db08663a42011c0230faa313a06ac2b3067229f205cc5cd09a611745ee8c2f0dce2cbc2af863b1d22246c2088cbb0b5101b6267806d188a12ac26784bf112a132444984d1111a01b421983671132184c67c838f075e036c393864301aa02e4575859481ab0ebc21987270c8622541b388990c2633e41c78aeb1add02e62198cf9075e117424f80d50aee08144ab82eb137e0bc2036c4d1111a132444984bf112a133c443806d113e10ac3e887070e122fec29f8ac280db22742648893097e225422e84d1111a12ac03680b9113225942868b62817301b46a9889c80db227437688870992224c25f889508ba134444684cf0956036c03688851e9e21fc297818b06ce226405c859501ee0ef424f85790aee2b0409f8045009621bc112806717f617140fc85c7078102e6449845d0cf62f7430e86e7110501b6398889d0992224c25f889508ba) (ReplayFast.packedGroup 6 0xf8e22f84df0a6612220a1c14302c904f609e816480b30164225803507c603fc1de80d8869b383c0b2431f8ace12e431142619296144445c42578a7a0592111c41b1012122a104c45f0e0624d20e7c53b02c902d6339829f047e0962059ca270cce198413d4017911a005c18f408585fe0aba00bc8db010a227c2678c8d016a14bc0b280b30a662ed42868017123a036c4d08209002e247446d8c8d01b60c0c1a6806c81ef15dc2ae850a816b1f5c06d89a101663234255830300da23147484017899e323406d89a1095602cc2198e91002e21f4219863b01b627b405a4017991a132400b84b48167236c2558c8d01b6268422e84cf050a246429f83f307e2021444f80f7123a088c03689a70c7602cc0e78a23191a036c25584cf1342021444f80f7123a088c036853f08ba16ec4d341cf82ca0af448e832f064e073c46182610839088e22e828504460cb4190832b02ca230c12b83ee84471bb411140f78956323406d89a108ba133c142823101ed0a1629f8aa084472a9c48c420980be2d8c43d82090e1a230a104c32d064e01b446182bb139d021626884cf095610ac104854304463234142802507ee0214299853f1769021621580850b4a24143e685f90e990fde38385cf0c89088e26782090a861b7c4a1842b099212ac3e882230d761bfc383849f088e1434238853f12820fdc59188c8888f168c22383ff17c5082606d8209060601b21a6c2c7097a0d3444f44bd858e12f437684cf095627f419a89b7097e269c36187b8897f14342bf8e410eb112f606d806d097e134426782bd097a251c5858164928f0cbc2dd434d81b601b426484cf09560fdc4a386df050a00943e882230e0e31841a6853f1cce0e224a3c60d097e133c25580db1286232c15b8949128e193c51085b50ba60c240da838f02ca02cc58f4209897e133c1808209116125264d0835f16ed250e267842b13bd12f630686cb0dda27f433d8a83185e2d8c75d865509e2054425e47d188561f422e3c5770b8d027e050809f11251d5e0fa8756879f131c1e748c1903223042ca83be927f05f426d8974927b14a42074765872a0e6c1ce876481e30c1c3ff821b01e124ee1488d3684f710cc26f83fe847309ec11c4939853a0dc2496c699143224b249bc6ed123d24c645c82ff113924b621e891c9253062463349239b36239a490c0b302c9247e32b84f48f3b0c943ce491b876a328248bc45d09aa33ca1afc3a90c4e0d7a48ac52b1e7d0f3e1e78516922302440568a330a3e0592487c28d07811c6e0df871a921b1d0445848f997f2150429a8c6f17ee1ca20c2c18502c923ce5e1831302c20362478c29f06f523b613b8151085904de64a8137118d02be057816491bf19546dd48dd8716269a2d7c1410b5d227e44f8e9514a5235626e82828ed70ca400b816488fb1e641df849101a211f217ec79903ea105c17e876a9177139401c8d4d031d227e74a889f15aa22ec02988ec829f2db471a8eb9029d233e2978164915b13944d2489b82fa040407d80331449225e6a68228896b05042a785ae87db12d41f64891898602a4615488188721a6243fc8670851062e0c58164820706d4081487b864e287a12fc38f1812097a43bc3351b1121d615e8bbc87630ea427183b090e302c462e420985720822436c4e31a1121a62ea85d3038206e46ad4867887a132c1e641d7853e075a432c1b515512186048846b05ba06d46f5484f8c262b9c6ec8dc88193032442a45d78df628720d0c6a30dfa29542eb416582ca213a0c7c18f00cd053e0a781a086630cc43d286e283371cc40cd435f83a20d7a42ec04910891c6e32d871a90b7034445842eb85d6085242bc7e90ff2014c40044598e56379c266853517e910ee20b82b9061623cc49f409988b202642374311862217aa04ec39d01390ad661685d915be175c32882b50b7210ea419c66509d120260e7838a8e2302c4419448787161222221c701101110761158e748837073c1c342618d76121c4d383ff0e22106c20e822b04c108c620d841f090d043608682308483110c118406f80de08c20ebc1d7046104c60988230846f090411b407780ee08c2428ced10461212e1208f38802f090400b40a3814608c2072c0e5046107560ea823090932cd41184847848221fa412ce9b046108b6116823082af055c118480f93ba08c2114c22904610a8615082308e8b1d1411845e78bce08c2346c68d0461202665e82308ff73d0411847f39e6608c23f7caa504610fd61fa82308fdb090479547e584823c9a3eeca9304611f6e1208f068f97203c11847c19c7208c23ddce7f04611ede75182308f67351411847938482237a12bc25704611e463e082308f1b261411847898482276a3c3cb3f04610a9e12082a68f0332fc11841db83b608c23accba904611d3e49682308e7f27c41184083810608c239cc2410fd91ba65c882308dbb297c11846a7931e08c2342c24114cd19ce4ea8230808b0114118425584aa08c214dc29b04610a6614c823080a309040284671848219ca332c6650461198e33182308cdb0904338422b845608c214fc29f0461013e120804e8473090411c423b848208ea130c2610461097612e82308097012c118466b8cd608c2334c66d0461096e12d823084c7098c118465f8cd208c20e4c1c90461073e0e7823085470a8c11846458dbe))) (q (q (ReplayFast.packedGroup 6 0x1d3646784df015e250a334c74906ee15243a7463589c227244c143a5874a239a1e1c3c31029171e31a86330d050c6e161831a84ab19a43a6413f822e246409f834904aa0c4a256c34b0e85107629a81910b8d0e961d288b5083a12b444c43a5883a0e92256c30300a6210219dc4e10e550a6e256833b0535216636a870b062a1d2442c85be80971534025814288ef1bb43498e5b0fb211da4adc60d0cf628624acc20100f50c3e187811300cd21ce4908de4901f195c19787168c9b12b40bc81870e9e19323edc18700cd0a6e1b9837505361f322a9c19319bd126e15285228843212c09042f98dae0d6c17c43e186c20bda1aec6d506b6203c18a87db05ed090636a835d0aa5082e2a18bce83a323bc12081d110dd07f61a886d70e8503764a584b103220374029895709ca00e410680bf01b22db40b183b30b5216941f084350856129c33d8873041507ae26d81910072083418280cf03fa25c417481eb00ce112c34e80511eb6108424d85a892af1b3436780d11171254e05682dc886f1ce43a54043886e010a4a7c54912e11ab6161886e8c0b01742df86ad0ce2173c370824512460efa1e8c89d07a224c22a9c22706290f46475805304fb0c0c422420b92b223ac029893103fb014c105897904fa23140fe42138602211206ec60d042621144a780dc8427186448e861312b21834109897903de2362109c619123a184c4ac860d0072201449840dd8c1a184c4ac86050c322474422894d00ba07642a985e90d5a23ac1088213053e0f4406e8670929f07d417d494d860622723f1c7e31331080e15f81f104060d5a4a4c9ed11b1250e4a188328fdf02bc67487ee8ccb16b433240f5848e03d24a3c8a10a22232a332c705097e1b1c672866517e9162626a82830b11250e6e2814288e7072c2394923896a1b7c3a3484d896a1b7c2e148038dae21323b4c2b916b90f062388005071a0f0231ec5bf0e8518ae29984df016200141c581228b9700cc291c35506a6019a23fc0b10b950f6642282fb860222e2144c36d105d03a60748b9884771b5c1a887488087197429180430726103a0d9c18306f5069e0d385bb110d069e5e780eb834e0b7c058819d1116221c6bf81ed01d60bd449a88db05f6200c25d86310dad03ae075892311b503ae44581ed1afe0b7c0ce84910162221c0d383c5077e03ac4a18417102a10241e081b3051218f434740eb815e02c44438329111607b46bf81a701221b5c17b8a1306b60d8407588bd0426181415b88eb0c3608ec31588e684770f643b4847f1c0208ea491c0b1110e222c0d3836f124628a24a1c2df033a12ec3184935819a03ac3f942f583da138c01c87b3041e03346a6875d05e90b5e15c82d68ee3239c1ca84c70c9e185c3b885d9059e213c443491b89ba015a48cc045027d004626f80af119e1222004c01100121912482c0af1f092346321865705e21792463c53313c9227e268851290fb073c4f2486787da238a426c35b0e8520ce05788cf091d17b61ad85ed101d0f6e1f083db006e114218dc22b0aba045c18d48258a420c5a407c6d506b61d2a404c45d04623a423f3c7ef07151f4633a855f0e8d162e5fc88330e51129625281630b1515562a88554889f115422747c7806e112c02280888d0f1a1c3a347558392222a3a8c44b01111d360258262892f11544ce84968e63048439345138e8e144c3a4455584ae2fd20b2c6530c15030e1da8a7b018504860908554816f048405b40bd824202f2028c12100a10136090804c823b048408e411b8242046a09dc13b02c904fe09f816489c313840b245378a6e05920bcc17902c901160228164825f04bc0b24187830e05920c1c18302c9153e2a78164815b02b40b2404b809605922a6c54d02c915462a88164822f045c0b2413382660592089c11302c916b639885ac8b171cc42c5468f8e621a3a2c6c7310b191d2e3a8889e8e8f1d1c44f47498e96227a3a1c749113d1c2e3a6889e8a93152444f442b8856227a2e7c5cf113d16162c2889e8d0f1a1c44f435d86ba227a1aac355113d0d4e1a9889e86c30d8444f436386c6227a2c0c581113d161e2c3889e8bf317e444f434b8696227a1a8c351113d1c263a1889e86b70d6c44f47078eaa227a2dfc5bf113d1bfe384889e8dc31c1c44f46df8dbe227a36bc6e1113d1b56385889e8c371bfc44f40f1864603c20c7c17d031d008e625802281871b5c06142c18582186a01fc323007d11de36a847688b71b5c22d47b98d6a2d1a22cc14108b11e6636b891a826f1e4c09b4077853e01da0adc4c302b51c0e7af88c68ce71b2c78840b3828202ca322c61910cd114e22b84528063003401846238dda1cea262c4c5149517ce0a08ed28b47050470143f79d6a0fda2aec2c3101d082e0ec820a8617139442641578eba055a010c5350041094635d830a80f70ae440a402780f6009a0d1c1a304a1154e31085f28a8b1af416b4543910e0bfc0ce453d8d6e0b6229dc0d10f3212441df452f8cea154c44f44d18a8a227a069c6e701a615e425144bf8a962092010c429004112f641d8303112512e60b180fe8313062437982ad0f8d12d62a1889e874314745b98d1b11be234400883a08507138c141441d93da1f9a1fac06906920fd40b2851f00c9106e35e8b1c82631bb4709813080e7143c0394131826205921fbc29f04b1) (ReplayFast.packedGroup 6 0x4c44381bf06b6153c057890511c612dc223865314221b5c6cd83650baa07d41c785b30e66123c246867509c61ee434a83c711b50d6e1d280c7110e06fc47084470ca62fcc46d80391b3617542df84a70b660bfc45181f5042a176c18642cb818e0e944758e85055b184c3298793037e2aca13ac1df05cd068654f89031e8612320cbc4910e65003e261839508a62bf428d800e826713ac65c40c78342031c470813300260e944178e83110e09d424882cb1d1a228c075835b117a0ab40cb88db09c600e46a5845b8fe6222a0cbc3a50b6a12dc36688d708b60fb41da83930c1e065c445435b8dae186c15f835b104a17b2165c491105e3a0c44388e10c26186c2df82ff114607d425a88db087a102439986750b9e1a5427486430e4e1c246bf881484f325bc6ad4275905e07867418542818f031c0d0c303110e3cc41b640c184ea03041db40c78026130c1d2861311ae2004099861b105e1b34741888705fe228c0ce86d708aa2bcc0cf88db007212d42da8463117a0ab42eb86af0dfa1424165822104f2031c0dd81e114422854169865108d60d8c0d04279873a070c4f442219afe09720f0c2770cfa07841108d4904f10d8e535856914fd06863b6879b00d2167403381691435031e22a84c30c2616d415686af0dfa175c36b81a1036a0b3c0518ea1139a1df442a85d10f46031c2fa8d49052e10b40348b9b0cea019c2af83630e95068615682d301360682165c61b059a0b2c5198b33144114264458935142512d63aa8a28833f34fc055819e84ff0e6c57e419f8986184c1ca827f194a114c32281bb1a861d8c43c8775033d125621e8d0308e71f4434a41339d06004c09983a487873ad44c9413391d616ac327888714221b5c1fd88bd0f320d5c1ad8133057e0f0a210cde70e52108439544638c96222a0eec6bf08ba0772225c5f90c790b464b885490e91094621582d1129e0942223c61307490d866f387fc8027004c2158361136d106e14f8250846308c465c4415807a22121f0c5530a450f5615b882c8327064c26f8a6086c3004c291842b0aa50d7615b888485f30bfc15b88a085af2c1c48c42d188561b543a486b710b109460c58376847b242c44242298b7e1b842e7874283db10ac0c88840831f1b54759417d885606441a88374823f047c337826282cb036410640e982fa22ec068402b9d6a254a009c3a5002600ac0f6825102ca2724475865b065e034c47080e90c26196c5538abf037e218c443416583da1b5c015801302ca1194114861b0866289c425823d096a134c491818f101108f641786cf047903a624882d701d1059612881ed0dae00ac4178013074a238417c88eb0c36059425a89230e920a341b180670606221c16887270c66208c33681f5082a169c63a807d0eba083a168c1ed074a004c015825111c20be4475882f0c360594181888712460284264850d12a218e46e7876882cb0e94009802b03da094447082f911d6186c41780a10dae08f447182b904ba0b44393884b02ca236c1ae87490e8e0d8c4118067094e07d422589ab0b4d0d7615c86d719b2157c1ae881708c61b121aec0ed017e31b20b2c2b902ca07d460d42d185a2238a17cc82f0e36200c44342518c6a00ac41781ed0dae004c1d288eb05f212d418188870572094217cc2f90fc90c2e5e7888685f30afc1ad86d515ee0be212ec6d704b908a6475802b105e07b436b8013074a0c0c44382b9045212d4128c35d1e4a22f2114c2b90dae26d43f286d506b61e6439c831483db00ac144418f8c66111a015c02b09be3a3c36b80eb1136016c0f88361083623fc0d28ee5199a04042bd857f0e9103f60c2874c81d3082c443402b81fa23ac30d89c9031e139401c8e8f0dae034424880e9110e0ae463a888b005628a40f687c300ae367c28440e991c23a3c06884b108aa063c1d280fd11d6004c4e4861b0d9a03a46cd830a81d30344272855f0a92125405f820d01d20d840be41c5836a28820c7c3a50026238446d87531d0903f647086cd00260e94389877111b603f4451819d0dae12c43f282bf06ae0be4066818e81fb236c32d82ff110e187c069c52b0ddd004e0e2801307c23ad407e828904a2218c2a2884d09a6034c3b4888b0452102423983d50fe503f626f80b117aa14f477082d91dca122435e80fd020214fc25a893f0afe1a1a431c6d70d9f336444543e1910e2f3c443801309be284436b80eb113607c41b08d7f05ed09760f883e0847f08fc12e46cd8d9a1b3c0ce48038c26193c29584c91bb5004e74288e110060cb446b83a50ee2004a401c8e111561e3e4438a11179e06143b888db0106139401c88968c570e5430b8afd1922149c007461f830a02b4301453f8a7e18aa185c6d70e8e1d2418585f906c6019a284c3610a12019a2ecc61f108904be097806686630cc438e41c591d6272447c400f898e0e5430b8dcb0bb2174c651800f0b722334391878f03891e6636a88028c971b5418d43319a3a1c54325839b0de21bcc198478d80a60d143ac82030f9905fe00183510856014c0bf87cd03e227dc20d823b096a035a047c2bf06ae0c3c0c3808e8e171b5c15f835b05f20bdc05f81df0f311ba636b842b03160d441bc89710a921d2438586bd0dc2218c40a413386b61ba2097c6d50f1a089c1208313026604bc1c3890290830dec1ba83550e9d)) (q (ReplayFast.packedGroup 6 0x378a018c0930062227404e827c8063029401880c98212224a018c031014a004c74b80930c361c1c28f828f0bde08ec2af8e28818313f428940a5802a024c04bc70711e21e1c0c68522806300c444e827d012600c404e4063853e06ca018c01501261c1c18682a300c61d3a00ac097014a024c00a8031002603047ab80c907b103060528093002a00c41d280970026111c7ab80c0838b135c6cb40c181823a1c0c7c0b1024905d62538a6d13320a743f140c192ae242440f86530b7e147c26183cf15fa026448e838f073a0e6c3a0894b122228cc06086d50696063c15d831705ba14840e584368183247401c881f13d6375c06040a58126005401880c9074a025c1638013088e194c0528e7902ea084a092cebd05b903261a8807a814b0e940188653088e004c4a981b5014a37745598325192e2c4460240a58062254c75e809784ba00c60528097074a004c06480a5012e00542df809300260e942238031051e038e1a880e28063194c30d87070fea16fc02982c9038a220c20a82b300621fdc21e84950d2a094c0b586750d261d0c3a387e1066a157c34085970df604943ff40c993e62272018c1c50e0e0b2420a80531252220c329888d0192224c27180308193223401c8323056622243fa851f01322bf41c7839d07361d0444a84551466175c06081b90191071625584c30996224c018888c814b025c052889d074a196c0498127051e023c11e41278306049a0acc1790fb5049e15b88850daa0d2c49c8371054a1ab418740a58126031c0ac4097812e0e940df80a50606211432d832b088e2aca052c097074a06fc04984470ca62afc04e832b154d02760298930812f042404e80930c361c1c06d8329088e0e940df80150b7e004c329808d05fe215c23380a9014a025c48083650baa1fdc2dc8767038a05ac09385fb0526093a0e2c49504f106a602988ae813b0274084c30301df17bc147409d818e024a031c52302f20272018c61b0e0e16fc01c82830492148c2258749133212e40334015874a09340e28063002606a44f986530c12207c4228909099e05bc0188a21087a00540da81b900862aa468184790fee1a5434d825313d6234c33b824302121db40a880ee8353004c1d2809300c6071412686530c1225240d48f25036a0dcc16382dd1bba39e4490808f11910dce1d28609002605d61808ddd107624840ba4363861a0a944b8852302f20dd2186c373061a0dea126c61b01260714383824c861b061c29141c580c6024c00983a5038a366c44e89f31e4a2214147808f86961b5436b808e8597366c1d241c58126018c0acc07f051d04ae36a834b095a1d241ba837302b21ef2031c3a50c120b2c0e280630026194c095843d144206d4305869b05220ba40ef8acd12a627cc4a0830d129504ae00983a50ca60b2c0e28063123a27cc09583a4861b135c23f42cb838a024c383861b0e52190c00983a50256108451080b11bad0716031809300260e940e286531b36223444e8207056e27cc15ec291110a060c13341c5874a1824031809300261c1c30d86531b36011c446843d144206d434d82910422085c0ef8033159a148c0e2889484cf0d2c1b840e785aa0af41fc409d8e0e0dd2031c3c5074a16d4049801300a6039c3298607013a09740318ae1036a27cc4a08d0710d9079605f827480c71b2c30386530b6a147c2618a2113e606e40e0881f121222e457e81e501320e6c03287670f6a17ec03183630aca0edc2ee425d81261c1c30d824d8e521cac4f6841f124e19b204ec3a50026366c04980e7013a3d5c44e41c58dbe024c1d285b50e861d2433a85870ce625c40ef82e8813b024c02983a50026366c44186070ca6039c01c85b50e0e186c16484150566027444984e3032e06d40e280570ba60e3c1ee84350d2a19d4124852308a21d0c2a58b2e8493014c0c68a60838b186c04986df08ba06ac17481ad10dd06ae36f861b0e0e0a944b8852307bd065e57083a4813b366c44487f50d96181c32985b50a3e130c51081b903822bf4117809d01320e6c6ac885481cf060c32980c7020a039c095c1c512a5039e6cd889d01ce224a082c0af14d9039e6cd88890fea194c28e8d7114423c946b086f1110a091c1a585f513ce0dc2063c1830e0e0dd424d81b28127004c1d280c70596039c46d809304ba186c0828bcf110e20bc6d4824d11c104162df843d0ca6185c34a86751d0a06fc17f85d5114606742d981f5032d024e46d843d074a194c265861711ae20042da8d9b144206d40dc80430ba6182c3fb86950d36094c47086770522092c12481ab105e05bc23c87f10eda024c082812a8357221c05882e903560b62073c2cb018e004c07383a484bb3d5c475424d88760a22073c0e7105e09342538303110e0a2415c81f504ba31d415340e7849a16fc309865301ce2384742817189c600e425386130ca606fc19482ff08ce175445180910b6607d45368d4b061a1ef410a40e78a3e130c57e838f0e82238c5798e848183024428f83630baa05c44b685b680631b2c2da86130ca6133c0b78a21037207042e9896f0fee099c434839f0062024c3d680e70efe1e0c18080c084cf0274580424d9b363a120b8c16902e2049c07c824f049a02fc133849687cb0e3c22743df8b0e1d221e3c3e512360f7a1adca7505d50b2e7428bcf1d061b341d282cb018e) (ReplayFast.packedGroup 6 0x24446c8ebd03d6252c25882a914660e3c28680dc8327016404a804302e205d6214855313da0644499820d0fad017e25383190c02017c146868e82e30c042ec40ff800a111c36483a50ca6175455f85b301fd025604a8055808601641d2865313da059402a8d850572280c0da8a210ead01564f683a50ca6361450181b5144201543eb416580a6229a04ac059012a24741098043000a14444a5819b11aa18fc12788d2826719fc4c54095812a0014288816502660c0441e416586021fa2099c3a50ca6111c0028ec9012a144403a8595060204b204ac043000a14444f687d710a623540cb81b5049e18ba02cce83008701640b28887113a010c0b8805902ca227444382df051e1fd44448043004e224c2198429000a064426f82c90b4a22142af85b0804f10a41e28005088e1b241d28653098e0e5457e850d0552145c2e9809103161a8c0a1813d004e169c2af815f0e7a25c45cf404391121fd41e28005088e1b241d28653099610f468a87f704a61a6c34a82910cea19e404a889302ea220c02981f5082e1f240ee8885184e064c20080430726153c1e48133092226420c9cbff1cee34942cd4175800a0b7c2888895051e1fd44448095112611741d28653000a34542ca843d088e1a543fb84cb078a0714057886f1aba010c4058d190d42221204ac005088e10f41d286530d2a19e43fb84cb1c1601cc0ea83951b9606e40e0856f10aa0f343bc8095005d05960b2818105fe05941d281bf17e605d4029816505fe0e940df8bf302ea06a426f8191078a111c32988b908521dac219859f03ce064c24e8e2f08cd079e67c84111d2105d61e28005074a23ac47088a301d6067421984df1136124458b8ccd149a07c41df8417121e20520b2c3a5000a1b240df84470ca6132c21e8abf1d920d9461687f704a60e4c17f8303087a215c5ff8d03187e1e2c6ae876c821700141d284470ca619ec2da8a210d2e097434a405982ca221c44e810b00b205c6390888280b3059444e810b05be016414740ff89b20c141c5868a80b30b7c4438429111a00e42728191059203fc442824f094e0164499416582160bfc0b8816511b6079c4544165874a05940ba81e780a6060618185d882eb0e9447588e10866109c5e780eb0906123a0b2c8a3117222bc2148433084e366c0b28ba082e3042c17f83030bb205c415788da82e30c0c2ec81710596014c5e784a703ea119400286c9033a139401c84b113c608541d98d9d103505c61d284470ca6228c45c8ba1085206fc0c882c90c061a140c0410b82160e94329817102ea223448e88a9037e2884029826482eb05c40858005088e1b241d2865302ea1fd4444889d110601ac0298885105201b437c8c2718721fdc2608797040a06e40e081e707d601544ce88950f0a1b4a102c00500a620a422383a50ca628842ea84a700aa105c2d986a9063e22520bac447074a194c0df8a21043608140ba821f04ca01544a54265860605da10fc8af0b1222c20bac0d102e908161d28653000a06fc51084470d92159c25b8abf10be19fc60385d50fee1aa42498205133905d60d481bf144222e43b5818102e9086e1d28653037e288410d8ba1082e0c0c42e421b874a111c0df8653000a130c1b2838f1d92288406d885700e61d6c3da83b91ba20344486417182e20bfc4464171800a144416f8447074a194c76482ff0fea225403a88d5051d042e44388db074a194c00281bf144223ac22386c9094e0bfc451841703ea042c4708bcf157e138c07581710a9e0b04243410b800a111c1d28653157e17542d982650632238a083c5290872103a078c6f906460c1c10f821b0ffe041c08583990d360a5449e80f0849f001419c824e84bb174c0e08295080505960c88283041a26240b2424f982a0012126c2870d1d090e34185c706320a2c34741058306041210ec32f17d2001206ac32301a905564f689a90e220e2c0aa838705ba144424584d717890356159833901aa087430e4241815a248441d421d8c5a08720f2c20302b1075628d865d04fd038e22a8f5880971c7c3b74015839e141409e40138dbe1bfc2c08748800b00540258005074a004c32785bb1d6a2aa418489ca8027004c002804b002a0e94223864f1bba038c0adc5bb102505560d48d6b16210476015883b01c72484171409386a21b5c14f86d514820afc3e48aaf06e205542f685050239012e049804b02b636bc36b80e282b70c0c0254157840e148c564404b800a004c1d2804b0a4a055c6b1882882af001400a809300260e946b28157082a0d2c3ac89990d5a09020abc0051a2e004a097c379066a148c019820f03ca03fa025c005002a024c00983a502ae012c41d8829053e04bc3af882c825f0d2c09783708097056c3af818303aa060c02541d59192072e1a5875882b7060c449804b8eb202bc082852300961134022869c825f0d2c0bc8187025d055e1d28005002a004c28e844702b6193c4448330816b16ec46c40978a460dd203ecf31117101e675a829f0f0e0dec1a5852302ae01e403e83f70c6e02d2002c005129200540498097060235ac34f4097812e029609686b70d3d00c62538772800b00c4002889d04fa024c0188005013901be17f88b8800b005404980130e0e186c221872b03aa12fc672850d17f600141c58387014a01bc472848b095638a42af823b05fe)))) (q (q (q (ReplayFast.packedGroup 6 0x40e06e893081c3008400b802b002e3cc407040fd802e0a7c75a8759120e0d3c022811f123103861638e79060226a2068c005074a077c1f581ee80430084068801f01c2224c18182ff035220ea070c0050042007c07089410dda005c1d28aa7064e1e0446440e181a2007c010872101c1008607e802080fb00146b983a48043034400b8113021e1764180807d08520084081829b0886150460c407d802e01f2081c4290205044e07e80d1021e17641818daf0e422272087c005021e03441d28f71002e02d40c880dc821f03f406880170226005c068805305fe043a089c19101ba2272087c19101ba22e2018c29f00610416295855b110d0346741800501a2007c47086c9074a005c4438a110a8602a42588d3f11b600e4074806108b503f60028f710749034618580171e620a22040c0b104460b7202dc82918ba16ec388401f80b6007c04040b98e7e222a00fc01f002e3a1444581c905ea284200fc039032e041400b8005074a043c05c886f004e007c36e40b9800a1bb470483a480b7020426f80b908fe221c1d2805b000a1bb438984df058e236c5c780d101d62c5c44d8417154e0d5c64a405b9d0a284400288eb0866137c07e8e2511b60e9406880eb162e226c2448bb9082e07d402d8061034a289c68981dc81fb005c5fb845f046102e604083a501fa137c23f810f0c9e005c0028a83065a0c9c05c88850d1a21ba087c0170322042e04e80dd885223c204ac42908663a9a040c08101ba042c04a8886821702045e780dd802e060406e8949085210cc081c7bf0d3d037644e842908663394634872e810303740404095812a0a2206ec017000a1bb41d28aa71d6a0b8c4908aa913da0c9c4e54081874a193c00b828f01022f3c181878d07f620b2040c3a5000a193c3768017110e1e345b58aa7110a1434193818b0eb20cd448389fd05ae07d406e84d310de16a404086dc81ff0e9400286c90c26193c37680170b6a19ec6c488ed185d037641483011106105c4da886e817322341d2864f000a2dac28686ed162e02e444a4095802e3ad470c81a71115022e27f807b894a127a02fc59112bd016603382270625010e65280050df2005c1d2810f1d422b7c0e18854804f07bc36e40178086001401386ed074a194c00b8b6b154e143419789ed124223f200bc043002e009c1d28653056e213c4648c051551010e00b8043000a009c37683a500b20adc553809506560cbc44287c9051e005c1e28043004e1c4c00283a50ca6060c3a6819b040e0a444d84059802e010c00280270dda111c36483a50ca60adc5b58aa7012a0cac3fa8889112622145738dcb191203741ca85150f9206e40e082471ec6328c44188550d361aac38f808b08821e543b781e905cd005e02c8017000a009c37683a5154e0cbc19288730931005e02c8017008601ec489883b00be25644bf405f80f600141d28653004e017c085407b800a0e94329802700be1bb403d883501a62a9c0c583250206230c3e48301115101ee163802700f60cbc0c5810312b239e418083a5004e0014364844700f60cbc192818b020604cc3298b6b10c2037437687e9105a0aec07f883d02aa0dc41528971053a044c18783130e1a068c16a4155866a0d2423d873d00d20e9a07fc86501fd04ce253818b095613245ed882d0b2a0ef415d813306e212a41a44133854a25c414e857919620c3a081c005004e03d637689fd066a0dc4148895a81db22cc4464059800a009c37683a5154e009c00b804306560c9444280590f920a3a00bc027002e01ec19783251cc501ee1d280051aa6009a02fc6ed09ea3a1a00bc04300f6017c00b407b810a223202fc005004e1bb41d28f770209005e021805500860e9432980050d92009c376805f0322005c553832b111a01642728039041a129c46a80bf13c62dbc44a40178086014c0028027002e0e9432986ed00be0644258820d00f6129c01c84ab13c623546b782ff116101ee00280270dda0e944ec8895019e13ec348405f89ea015644982ff0351010e00280270dda111c1d286530086015415b8b6b154e22f4286832b065e221c49082bb1e46040c16d4055804e1dc4470404380aa010c00280270dda1c4c1d288db154e1fb402c828900f603b40fa835900be035a02cc005004e1bb41d28aa70496256a021c0550086001401386ed074a236c7bb861e80ab009c00283a513b2221a021c005004e1bb43898447074a194c27a82ad110e23840218207043a2dac55389210a1a3c8c1c780f48087009c1d28713055a221c32980050dda13d4470821d11b624845b5850d1652317447185111145009e021802700aa084c45c8ebd1405015602c81330852010c02a83a50ca627b44278e870e6a10cc39783ef0cd904ce02c83a50ca601540028043109e27b4223843d0d2a19d404a813302aa0c042048d85041207d420b843b07de1c041e04133874a194c02a8043109e3a1a013c055078a010c22383a50ca604cc013881f121205c44a084df08fd05c67058517036a254a013c0590266010c010805513da0fbc493837d0f5609ec0138e8682670e94329800500aa0164021884f01b6055474340dd800a111c09983a4812b001422383a50ca60daa02ac05500b202540218193123a03744a08171032f06442be40dd8326247402c80950086111c1d2817108ca194c0c8861f0c06) (ReplayFast.packedGroup 6 0xf0c002801f0a22007444e889508ba1b2400583a501a21654265843d10de202c01384150052357419c847b0171021e11581c904b501061d286170c12007c002811501a100f6181883a804300840208bcf074a002c00f8005060601f4422806b02ee012401e86e7011101f600f80051c26002a02dcd910e59008600080170082008479888928043010400f8017000a008402d40418002005c1478d8500822602021c97f1075010675a85bb05aa0b7438883011ad5007600f800b0a4a01f2005c001003a238400f8017000a010c0438005003a23ac376804105be007c0058bcf1b160672005c01d003e001447586ed00820b7c00088e1002e105c0fa809b015e067425a84910ace236c42f86750e6607742d9800a813700745e780878082000400e88e1002e221c75a89211c31010e2a785ad17f1010600e8041105e284400e80170056221a020c36d003b000400e88f7070a0dfc1c18005074a1b24020854f088e174c3218e251b1e22fc1a68f591111010600e8909003a005c00088f700820d3444480530086062445f4041800a1bb41d2801d008218240708ec88083229400286c9000223dc1c28383002e1abc6c782ab0d1a22240238848803b0104002801d003e005c0104047924221ba021c34503ca1d62020c043008239e2021c30300390106180801d802e007c00280410086007402380490dce20f41b482e0808f0b7c00080fd0351007600b801d0087010400b8001000a010c415811d05c228e4414404380820e940218609003e001400b8001030603f440888af016a144444983eb0eb228e403a81df11920f141a48047008a021c34e40438082010c3f480ff1089010602084170136014c024409b8082005c00e4041803e0014052804101fa20ac288809a81fb153c00b8183015e050c07e8dc5153e123435d87e681fb02bc2a784e30f8a1fbc2434041800222bc05a80408173007c21e84cb074a0f2c32283bb072621aa05ac001002e09043538812814b005c000811d051e010e00f8017000a066c031400b874a193c00286ed0e2a1434246838f1ec5000600f8005002e000400580219e6200b200ec01f000a066c326400b8016000400dc3011cf1002e1818001802e010c0008ed500863a1402980018086008400b8001108a029441440018086001400b80010036007442b87f51ada003a000c0050d920e9400f84c30c26002c28f8065190e005c03980011872309c3cf85fb18521dec328871e8003005c0218005003e130c005851f190e39e4288800101fa003e64b869e8003007c2618005074a002c28f8c8700e6010c04c8017087a2b8c0078e89014e16d433d80010ce5010e00286c9074a007c26186130016147c0328c87013222440548af31d4211bc58786a9116e010c16f88571a32086439d8c3904ee00f43e4819d105d010e1d286130016007c00286c90986147c0548b0f116e11d41c7846f0d523a845798ae511220194643809901ba346410c873b04ee0cfc415890d1151002e00580431d09002e00582df000a0e9400f801710ae010c46b882f033a067c46d80b9117a0da425a40438016007c0108005008621140bb804900d61b9c055c82d01130da441e404380a6002e0218e85000a007c0218e790a2202d4364800b0df230e46138c5f0c3a16c419c89fd0cf2158c044809b813604b2044c005003e144400b802b0fea03f43cd800f874a007c2618613002e0e5400781530791002e021800b14e620a2005c0431cc61fd400b80431cc60a7c0c188850eb20d240198045011210d400286c9074a007c2618613066a11ec1fa8e790156312c7508c2b0e3e1ddc07e8395079a2b7c005802e81fb001400f8511074a184c03a80d1912a235444640ab808602d4048801703322214382831b10de02b46f2409b8b2a20f2021ca11000a1b241d2801f0986184c06e801701a21be461c8c2718be01cc04d81b503760bfc41581830eb20cd460a847b0e7a00c46fe80428137001436483a5003e130c30980dd01a21be462f809b002e0bfc56f882b071e0e540c18759010a0cd460a8c171219026e00f84c3074a184c00280730df21b2404d80ab059e30b423487650569034606e8017016a034407e81b505fe228414f87b704aa306412b81171056060c3ac8919069103f61d2801f0986184c6158ea11896008400b8c2d15be15bc371839d05621e9419982d281a3037416780d11741037617f885681a3060c1d2801f0986184c48080ab0136024400b82b505fe0e543ac88a911420d2402289251b4237cc09d40b5804222e417f80b480ab1cac12b83608043007c00286ed1ae20e9200fc01f01a22384010801701ba20ec08e805481bb007c06888e1002e00840c580dd12823a0400283030602224c45781031b8203f2081c0170f01038632783a4816b005c05a889c81a3008400b80e101a21e3c070800501a2221c01086c9074a005c47584e1179e284410581850206124422a88bd0df23d642d985b503ea105c2848733028619d4022873b1afe0cd447f41038e0a0c6c44540d181c200840c5810301a20014376801700a61d6427b833511121fd44fe810f040203b2068c1030042062c00b80e1051e1d6427b88890fea043c068888c821f0e943278017098e18aa068c017007208340b0886f01a21eca081c0210316005c070810300a60a6c2ec84291299)) (q (ReplayFast.packedGroup 6 0x8240d080970c86054c08982ff0ff22294458808d114222a42b386f9087a186442f8c170cfe0cf42cd87f704de1e2a089c201045a01740a084090b2a273c162813302250686100822d00ba04a426b8595012e054c0b0853905de0f9c0878113903207bc00dc68f0502084200ac00102820f5c00d807b045a082416483bf012e04540a98725089a0054028869d0692044c0d2851119c1044e0008141125e08641268314802b05040578183034200540dd40978812080403ec1e7070e040a00dc59508ba00c400d407b84fe000200dc22d09ae165440e807a80030b6c0008a11003501d60f981f4800301f4000822d00df06442158553012d0006000807d00de23ac00d80750cae0b9a03ac6d50b7e102410080750226173c099838b0d8a24bc0dd83ef0ce2040a03ac409048a20641c4406f80de000403a82f9003501d6000807d0b7e0d2c7ab8201045a0824204818300ea0dc41df81df048a07fc0894089823a055463b4001800201be037801a8063117c04483f88003006c01882410812080400082e787f622f2120c2410d1a0e1a171c4d10a661692170c42b0daa0d2c33442db85b608b203ec22d00fa0b6e16082d3841208b215dc50d1c5108b616982bb04590b5e0a0854f0e590aee0a082ba845b0b4c1168021105d08b6181801a844b1c1c13d421d8402102411642058866089410e8427040a054c1ff417182e206ea169c2d301360a3a169c28f03b60b3e4f68386858f153c127407d803601f4508425f91b610f430c825e80fb006c163807d1261044e100840903d6050c31981130ce101f6167801b08120bfc1008209000222a41698d5700f90b4e0cd820716d60a4429281b2859f2e8400d422d83d6097c0a1401588be045c00a8b5881131c3c116401b80360294044400191a200020e8c1d100010a161428000816702cc00042cb904e0002002c00507410b0629d800084bf097c00042bf9ee6000215dc2fd00010ad622c800085630c4400042af915a0002156c91700010aae1d8800085530d7c00042a390ea0002150c7dd00010a762e4800085370bc4000428d85e600020ebc1d700010a1e47780008507197c000427f8f96000213dc3af000109e6002850684cb179c000425d8542000212ac0050a0109462e28000849f16bc000424b99e60002123c5a1000109063a2800084632144000407780ee0002116c571000108ae1b7800081cb0394000422789420002112c88f0001088e00283a2843f133400041418282000210ec6270001086e5248000843310140004215900a0002109c96b000108364c68000841327bc0004205884a0002100c4ed000107d63f5800083d7210c00041e98c5200020f3c61500010796410800083bf1a2400041dd8bfa00020edc80d000107667a4800083ab1fec00041d39dee00020e6ccfd000107262f98000838b39f400041c397a200020e0ce01000106fe51b80008377320400041b98b4600020dbc3670001069e3728000834b377c00041a38f2200020cfcd67000106665378000832f285c0004193993200020c4c1db000105de664800082e330940004161983e00020afc7df0001056e57c800082ab198c00041538cc200020a1c5e9000104ce0e68000823f074c000411d8cd6000208ac6670001044e1d58000821f178400041038bc6000207fc5e5000103f62f5800081c3170400040b98752000205ac62100010296501809b83b20002044c887003600860008417044a11f200dc01b0042211402e889c8043008400d89a901620b8c58886571216325a040c0010162119422281b709ae214a02ec0010162017427681d91b7e10ba010c01b1052221c01880810112000421584ed13de28b401040899eae049a040c03111060204504800109be02bc46780111066231c482838b07562fec00084df0862231c0c8840b056e16a4442858d02be3732040ce1d0002144444a84d708ba1654057890510fa14342a68bfb195222143568aa280fb00044f7801100ea1ad41c583bf03de1a2203ac0010b2a135c0578183084625d44b881f30dc9010600084ed05e20a7c10b85cb06f100c600082f1053e1d142ff802983de0e1a010c00100ba0082013c2b7117900862f483ab0c09007e7ab80010f82231468b89ca803b221400bc34b04a1002e0008921199100162e680018016235c000800500a620c2002c00b002e00141818888800b16ec1be40018016229400b801d1062000447b8005003e144447d84d701020bfc444401d80160c04452400b8002008400588e10352002c17f8001002e056c449400b8042007c002801d05be009c4388887001600c401488bd06d20672005c0270042007440082df003e0014364800b002e105c0ce81f5096a124425b88db100e09ba018c005001637a400f4027803a014c010401d803a009c5084029803e005c3328004804f0074010801f000a0e9400b808d05fe0a7c03e88b900820014364801f002e111c3fc829f001600c4454826f1162117426b87bb114e009c11680291bc634c4322404187d6077c3dd82e880631eec018401d8042007c0028017003a221c45180b10a22238c22e84d71402122c20c804118de16b42c540418162002c00f88eb1a2e066200ec021002e0f0c4418041053e0074002867b003e14443fa800b002e0e9403a861d1a2a1054043c643010e21ba00ec0170042) (ReplayFast.packedGroup 6 0x148c4b88037039a054c3fe85350e5500de02880370ea102f64e485bf02821d2411484d10ff900fe4e4814106960b441bb401d971e004c00d8059085209fc00089290282102410081e5051e064416480bd039a054c00e88af110606e44548c19114202a4263841d041a038c458401d8c86016400082ff112622243fa888d110a18641598339007e00741cb80f0817b000404bc0bd0c05019e21486c71d4e14d40b040598852050419d4041885209ea014c65713da242c4e5401d8672035401f83910cb2041a00dc0cf0052006c00e89310002004c1478a1105fe064421588af122a0102014c931003600745af80011409006e00e8013113a006c443842b0b7e0004449852b1336221436a834b1e7e112c3e682e08037007444e8001112614ac70d8001110e224c295802916d6190c00d40299106075c1808828803b2e3c00980290856005c1478063003a0be4498403192f6232200ec89d056e0072014cb8f00b200a41478031126204e4100800108120a6c0e14031913a221415b82010002019c14f829b0462067c04b4029802601640148031027224c2044c347127100c60148201125200044498883113a223432b861916d61454293858f00620efc437813303de067c0ef40318002224c3fa88890402124401883410c4619d4460886e8063346423b833f0c4500a60c58001053e006c08e8155005208c4018808880f710ac14f841b0f8e148a02cc013051e08042728039125604cc41c403181062f8a014c53700b1004e03d803101a2004c13f820101360174153802903b501ee06880310402026c00088e1081201ec47540d180622e3a040c0ad024901ee0a180ff071e190c261851d16e213d2018c0cf0061015648588e9119100c6009803100f61c1c44181b9011a000445785bf010222a430c843d043a01540da851f015235f423740818102042203dc2ff00f5020604080558e0e05042df821f0256015203dc01300621c1c0a080010b7e102444984c300ea147c147820103ca01ec040c05d133216fc00088d50072020405e80f881031c1c0a080d906aa058c3a440758282379c03a407b911a073430c843d0c8611cc2cb40758282087c395825717f500c6000801300ba00c445788b911061474147899916d213da018c03100260174147899905fe24c4100800100f6195c03a84e7111a09240ab4075840201744cc80011126130c204803900f6195c44a851d0892113c38e84f501220e3c0c986eb01f20d2c5e188f306e2040c03a831680630bfc147801311aa0004449805d13320804018807b853e0a6c3ac85cb042d01d631b81af047101762df85f900e900c626185bf113a223428e879d110a1b541a586570c3210f434a852f0b2d004e009807b0002238426184090402026c018814311461444471859500ba097a03dc013171d01ce395821f0aa9004e0678013028200046d7828f04fe034445787f9114a220c08988b100e6021473d850d0a1e147c3968643010101ce000828f01a222bc3fc88a51106023408988b100e60f142b386c91ba2314403d4113811a165446a80850c3210f40e2821c81a3144417f889501a216542658619087a0874099886e81bf11d406f887e819f27b404d838703b5020626186c90ace37445318c5100f6186421e8d030fee094c0a3878a80f707e41dc867910d5004e0098289114614440f04013802601ec10080010812084c04d81ef070e050a03dc0310c8600040218c9d07b100c604d81ea802724c4009800100620bfc1958080806324c400986ed0002247c449401380260004018825c80cf0004100829b053e099403382111e060fcc11f40318c8604740aa808916d614745f1401b80020a6c14f801b04c9004e1f883fd002619c40098643000200c40fd8c9d04c1004e000807b002604a40fd8261065632b2009c3fd00260fc4000840904020732059c70f08c230040bd80cf0b0604640b340978ec2069a03dc00100f604a40fd8261195a0c84098894680cf075c033407b851e0fc403d4081995a22ba033c00100cd01ee00088d500cf0eb41324059822e04fc0c381790692016202ec409094e090a018c0010812080414d82430385006e781826280271024253868303ba0a2c20484a70d1e1a0a000c2db045a0174009801b00020b4c01883bf0b7e0504204820103be09140f785cf0716089c03d81bb03d2045403387fc80f7006c2df803105a60efc3b081de8063006c2df8001028208b426b845d006202c41518122806308b40008409003616fc01884d70282273c009807b00ce02042a587fd02a6173c32084090402079c11b408182e233e203ec54f1209019e161888a8063117426b85390b0200c4482809711e9006e00980010102081405983bf0812080400d806700f9006e10083fd07f208640f78133003502ce116800109be10cc0a084090b2a11744e7890507ce0b0c13680670aee142c04bc4a3019e046a040c013000205042d68ce50e52019e08a801582a62fd2009c001045a0054383801309be064417180b28027005400980010e0e16fc03d8141045a102402e820904020b2406383bf03ca09c40288245089a0a2c34e85cf0a46019c3fe85850e91004e00a822d0002124404087070b7e01ec0a0820904020b2406381e5089a014434e8523002608a43fe4015800205041eb80150d92000403d822d01b6))) (q (q (ReplayFast.packedGroup 6 0x40058883111a184433d843d0062066c34c8885052226c4147400b80160f1400b805502ea00b2003c0010c1a1be433d8c2f0abe02ec003402d80aa00b400b81910016025c02c405f80ce220c018888480ab034400b8053002e0154005805f018e1c1c05a82c900c202f405482ff1142295c57981b5116206ac3b940618002002c02f8707059200e405a80c70c1a089436581411126220c44284c30a3e08bc03980610e4e01ec03581211456104c1e3407b8d661b7c0cc83e5112901ce1598145066e29ac13a80d480d700041fe80c080c300043fa88890c86058427789b905220a4c1ad879b169a0de202fc00100be075c33d860d0d9602d405e84c300c20bfc1948af30152216c4e8820d09ba0e3c2f883b3008d01860008039016a19ec306800b028204a444184dd0c3a22141648061128a1c9409083fd0a061ab4143878901fd0186000800b007202d40a081c90e5a2cc40598a7112e210d43b9810f078d017e00081830016075c33d860d0d9605041e280b5007229dc1758291017a130c75d85730d2e1a6432186490cb210d4396871f078e14343da838f089e11b41db8cec80ab082400bc00b002e01640168055016e05da02ac00b002e1c84147404398b20c72016c6db0015005e0688016805304b4010c6b702b5005e005801701de00a4005801700421c1c0a0816f051e08ec2af8e970b32147c06440298016005c38382470016005c0108707028200a4248828f03fa08ec2af8001099e0504714850d0e4e208c03080d713ed00a6005801700421c1c0a0828f0476157c0148109112900a626782bb036d0086383810900e9005e000802d0042005c3688e97051e0b7c01485670c1a0da461786a30dea1bdc7138ed917062a2c0a682770f521e6c716402d8042005c147800105be1b4474b867b0c1a2e0c2b980730052159c1b4873715562a2c6578e2704e605341a186f5046a25543d3402983622252010c28f00161b9c0168048802f00040058017051e01ac01680aa802f0a3405a80b9036e135429c854b08e20f6a005c0171292002c03d82090017005c010800b0052026c5f880b705b100a602a80178052010c02f801703da0aac32b800b01a63a1a02fc0290dda002c40781d6808700a402180170322002c02f809680f7005c0c880970015017e00b846502fa02f2021c0430051011e05a8b1a8087005c0c8800b012e119400b800b14120744154832d16c614341c58250805300840148e87001614ac79f80ce8047000429586ed13fa30bc5b581510c8e195405084c91a8e008a014c017005200fe215817f051d00a601486ed0042002c01f80290042005c005849100021bb46c48b6b0c8e19546178b6302a20cb4414806d1126027c011403f8e320cb441488951a8e224a014c021001614ac25e40218042005c213800b04560e2c472824a802f005c0148949013900a600b800b0a4a3cfc0eb4017801600fc4228017129600a404d8bf105b2008404889410a3e12ca01fc02900420afc005803f1076266c416403f8016008404d82bf1406010a014c0550016005c01f84bd008e00a441440478a4a0c0c04f84b3112900fe00585251e7e00fa00bc017108a015402f82fa802f005c023805f857202d404d805e808f011c00b82bf00161494021887b1059010e02183010142228419381c6808f005c010c2870136086a00bc017051e002c25e802100530cb464f81c6804320a40508021065e071a010c10d10dd005e00588e50559002e010800b005602b40408de50051002e005809d0041002e005802100a6075c32b84e5031602f400b8e79065604d405a81c50ee625c454185490856169200bc1d7008e005c17f835c808f075c0c5803581ea0002010c0d1004100c66bd8000804301540058021051e023c1958d8d0dd10086000800b11121fd40188021112600d416f86e90dda195c4ad8c2f13fa2dac14a829302a21ea428a8527045e1db201ac0010016008444980310fea0f14441860d0cae08f400b86ed1b1219ec4ad8c890d2a0cfc1a0829505d9008646780210456011a018c0010fea062c039807b053e220c6c4867b0c1a0cfc19c8341110a021c216400b801600c405681768063002c029800b006200d4498851d0cae1c745b5832b024d00d60eb800a806300c410489408063075c0c1803105be06a405c84e3015e331469680fb02021b0c1c580cd006a2a340fb890705ed00c60c18657011208240c98030817b08246ff40898002183432b8209016a00e404488f710220bac1488971028a02f206ac0b50ab1002e00580d1816a026c167815b0d82050a005c00b00ab2534422400b8016023c02a851d01a20cac1818a1f10590346005851d011e01544428847143d023e1478073816a0a7c14d82110b2207c448381590eb101561478003868a023c10181590336000a028c29104cd002e005894100a201cc06788c9064a195c02a40cf816a0b3c0c44073907601cc08f830118e502f62c9800080e735e46f24051897a002e005805080bb1ae436080e119ad0146115840d045621ba01fc22b016a0a6c1c68196804308ac05c801d87161232009c14100e5000600080a50002004c16080390429006e32b864c80270c2c0108001819e2e3c009801b003a000201bc141022a27e2000c059044a27242df814100021024100805d03ca1f3401f80bd06aa) (ReplayFast.packedGroup 6 0x3aec0168429059200bc1da856d132a1b646808a7b0bee16f419a82e507a60de43ca829111021c7a017c001115228e4461402d800219ec48e88b9076a265468082e50bed008e000889d1106019c6bd88848037000c0048023032200d2004c00700120a3c000800b0922268431888b28013000433d800b092226844468829132a03140798882800f000c004801b000e0bfc42d40078046000426d81390322014c49882ff08520b2445086f9000e2b4c4fe401780021bb433d86cb0c4630bc28c8d1b0a5a005a011c1910216064400088770eb1006e00481b10012000c00d802314120602011c0590059006e00d800300820024011827d0dda0cb438c852b0079008e00d80030082002413e8003065a1bb438c850d11ca18ea00dc00300120104005829f003609f414f818b010600f200dc001004a134c22e88cf050a23740d183ff0aee170c70286b101ed005e0a884f88013000c00b80090046014c02f801a8047000433d800b111a184444a8889000601b4414801b00ce221437c80231126027c4fe885f02a208bc6278c4300861f52011c4d308661174472848880371fd400d889c801300040018017112a010444e86ed004606440048690804700040018041113a1bb40058025105230bc011855f1126134c702828e802f1fd402c889d002e006e00086570dda256c4fe8c2f16d60a4c14a815109e21a4c763401780b22274376818b000227f4004c3350eb1000e004801700fe002400b8053005e000c1e88f570126345c0884003805e002402980170006006c18183d51089006e02983510016006a017c00b0012014c58c801706a222744468829087a364c0018885056e006e14d829f06e2061c0ac803b0145002600080170036089438381410c1a013402880db018e0b2402584cb087a03743e982ff114208bc01883550a4601a401980090a3e02a42ce816b0f5d0026000804b114200244b886cb045e183421e87d301b6037426581a9009e22c41da83ed005e3432027c6df08ba071402788a6801300240de8a5680630004265800b0d960e04383803111622bcc1da805b00922d443d8405b800210f426587070c1a00c445883b5009209e2028c0170212006a027c1ad041d0136000801700361c1c005888d00ea0a3c164888501b610f426588830fea089430686cb045e1f4c02683550a460d4c034818d009e225453084e707da34341da8465001a00be5a8802f04461dd44b7816b0bbd013e00088830e0e0b2444282b300ea050436f804f1126147c2cb855f0e8e144c41183f307fa1cc2027c9711106135c4378133025d0136000800b111a10f4265870700ea1fd43658031112a0fb468683b5001a2d4402482230a3e02640f14049800210f4265860d080e25bc49d869a80631c1c0a086df03561d241bc855f1cdd006e00b8031051e036c005804b01ba01140c1801b12620bfc32b82b71142014410340458002132c3658381087a18341e8832d0a4a237c68d8d2b167201942ce86a302d61db46a48d0e8063005c44e828f0016223421e84cb0062195c15b8f57057a081a018c01b0a4a21ec2ce888502d2072a00dc001053e0a6c0c187590a4600cc022820f07d2096200bc0010036005c36884c30cf6183475d804900620134025801980021b4433d8573087a345400c86990fa6196432482950f9e1db45ff81491a050136127850d00960004261860d0cf610f42a380190d3216742b580710f3e0004134826b02d9012e00580848063005c00d8049001600c4147404980021b4433d84c30ae6183475d800b0fea223421e8d150d320124414804d0096014c441404d800219ec306800b111a10f434c824f0a1a151c2ce856b02d201c400087f50eb21e7c19a826902d9012600086430016223421e87f50c1a130c0a08713098a01d4396850d0aa2095c2a3859d009a2fec2b580df0c4a0e443b6829304a900c600080ed060620dc024401b8002005c368800b003619ec3068ebb006224dc40f891d00a6012c45c403180021b4433d860d002e3aec0cd801b009e00c4031404f80021b4433d85730c1a130c005889d111a1bb464486230aae10f438f869914861e841358071052d006e00b828f0336006c0278f9504f9013e00b828f0336006c018864c8037130c00d404d887e05ca00bc01705be01340d484bd009b005c029804d009e005a024c0490dce20f2027c0010282013c03088371a2a190c16b81b10dce01240b7805a80c3002c076404f80020504005897d08ba0b2c437404d8002002c00b805316321b4433d860d03363aec2b9801b00621934076892d087a345414982950032195c32c864917fe14c42a3401b8002002c44e888d105210f468a8d930035005e00b828f009e281400086d1001619ec306804d00c20bfc454808d114a1fe421e857300e50186000800b00fa0bfc749404d8002050414182c7097e0a7c14d80e504b601341f48076809f002c4498883111a04a4030804e80e7345434c87d30cb2192414a8bff0eda05ac6814061800218443fa888900970004368867b0ae610f468a86990fa61964324829500961f3a027c00108ba135c03e814100160094141824f097e0a7c14d808b01ca057c02684851249005e6ff801700620a3c0cd8063030602bc0d9837512e20a940ae813d027615340274055876a09e2018ce1307a100b609c827c802f)) (q (ReplayFast.packedGroup 5 0x222c09981d907c605c2004c00f0006221c0108003001e003426f8887026e23ac00d88d700222e3c44d8009044100460078003001a0f8c26f8887002220cc36181bb070e04cc119889b142100360018e83001e0004001860d0d96007423288d7110e006c47584cb087a050400b801904160bfc5c783b51a1a0fb400f80eb0dae2d4453d838f001a088c0998a9f08020e2c6bf805d0d89005e007800100060824012801d11d6050400d843d0996093c2c5850d09d216b42cb82a10abe0e3c240801710cd007e00780010006006c21e801d11d61194451819d01d60ed468683ed16a229ec1c7800d04462a7c0e0883e803b007400f801d001e000c0588de5004e00aa00ec01d001e000c011c88700430bfc07588a2803b0074265801a803b003c000860d003a00841958f5716ca346c46f8d2b0a1a2414001846511ae006c47187230f5a000421e8054803b000c00787131002221c00d8209008a000c000801b087a0a6c44388d70c1a1c4c232801d1a36237c695872304161eb402a401d8002000c64a802311c636ac1f6864b071e00742a681cf03aa2fd407080fc8047003c001845d09ae3e14245887d0a9a074c5fa855d124d008600188868037000c007820911b5005e36f899e801f000c4178bcf06da0294443400793920ad2001c003014a001a005c00107fa227a003c0070016000c4f68164801700b400d80070006026c4a9802d001e008400581410e56379c16e80e701620482005c001000601e404d8953057e1834365800b123a207c48488d3099610f4159801712960ed411780cb00463a1c273851f0492165c2918561009201943e9876c8047063c0014021801e000c01687071291005e000843d0996026c30686cb092225cc743851f045e026403285970b3a1f4c0a587af0d26130405387d9130e15d42de845709e61aba007c0070006026c4a982bf0a4a003c0c98b64800f00b40018007002e22e40a087070e56087c6f38c19004201aa00dc42b07c226da00bc00700060c040148844800f00b400180070856006c0038003032a000421580230c1a1b2c001800b004a00bc45f836300f2064c79f86570e2e14b429586a51d0e030c00b402f857e000a011c0030046006e15b8078800f006c3798d17000d006e00d8002805b00b40008003013635ec317402d800635ac0ad40238006002c15f88c28037325c0ad400f80060f0c007899b1d0d001e00189ed01360b7416a89210d8235e41c382b08007000c003806f0006001c01f4017909a232a004c00101e6005a003c003000e002400d800b00a6008c01684bb096224740178095122500b600080530c1a19ec0c886cb0016) (q (ReplayFast.packedGroup 3 0x2e92008c00f016a00e40df80031115003600185ad0006004a002c009001e000c00088870c1a23ac0028793001a04e41058b8f09620abc46d870b004d00366388008800b003c0018001001223ac44388d70d960014006801104162e3c25882af11b60ed42578d1b029d00460008003001e002400288eb110e1b2c376820b171e04142588631030a236c041829901d1001600188eb0022000c0008009110e14742618b23117a235c306820b171e28cc38582cd00090046004800311d61474443870316c5003600187028013002400188e08013002400780b1001a137c14e4009801e000c0048023001e000c00684df0866) (ReplayFast.packedGroup 2 0x40018e82800300240018887000a00341058b8f001602a400380010006003c004849100ae12c431888db09ca3b7c023400b8012000400184b10282138400888db0c62272436b80370e4e002c00a400d800200240018005110e1b2c261820b171e2bcc00686d70022236c1da8b6d017e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482749 : (runProg 6 (evenMask 217) (s2482749,get4 s2482749 0) p2482749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h28 h32 h56 h58 h60 h64 h66 h73 h84 h94 h122 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482749 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3909 u32 32),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z999 84),Z1905,Z2645⟩,⟨⟨(R u71 Z367 71),Z4016,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1165 71),Z2154,Z2832⟩,⟨⟨(R Z598 u92 92),Z4091,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u60 (R u28 Z1404 28) 60),(R u101 Z2310 101),(R u121 Z3136 121)⟩,⟨Z795,(R u37 (R u1 Z1672 1) 37),Z2420,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3936,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1034,(R u101 Z1940 101),(R u84 Z2689 84)⟩,⟨⟨Z453,Z4034,Z453,Z453⟩,(R u84 Z1220 84),Z2218,(R u57 Z2922 57)⟩,⟨⟨Z652,Z4114,Z652,Z652⟩,Z1507,Z2343,Z3187⟩,⟨(R u65 Z840 65),Z1735,Z2473,Z3546⟩⟩,⟨⟨⟨Z264,Z3954,Z264,Z264⟩,Z1076,(R u56 Z2030 56),Z2748⟩,⟨⟨Z497,Z4052,Z497,Z497⟩,(R u121 Z1276 121),Z2234,(R u121 Z2943 121)⟩,⟨⟨(R Z703 u94 94),Z4138,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1572,Z2367,(R (R Z3236 u64 64) u191 191)⟩,⟨Z883,Z1814,(R u121 Z2519 121),Z3665⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3974,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1127 u94 94),(R u121 Z2102 121),Z2784⟩,⟨⟨(R u28 Z558 28),(R Z4070 u32 32),(R u28 Z558 28),(R u28 Z558 28)⟩,(R u28 Z1347 28),Z2262,(R u121 Z3038 121)⟩,⟨⟨(R u71 Z748 71),Z4167,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1597,Z2383,(R (R Z3316 u120 120) u124 124)⟩,⟨Z930,Z1868,Z2586,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3914,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1008 84),(R u37 Z1910 37),(R u60 Z2649 60)⟩,⟨⟨Z386,Z4020,Z386,Z386⟩,(R u71 Z1172 71),(R Z2166 u122 122),Z2850⟩,⟨⟨Z605,Z4099,Z605,Z605⟩,(R Z1470 u157 157),(R u101 Z2322 101),(R u121 Z3143 121)⟩,⟨Z799,(R u101 (R u65 Z1698 65) 101),Z2430,Z3445⟩⟩,⟨⟨⟨Z141,Z3942,Z141,Z141⟩,Z1053,(R u37 (R u7 Z1973 7) 37),(R u37 Z2710 37)⟩,⟨⟨Z459,Z4038,Z459,Z459⟩,Z1235,Z2222,(R u57 Z2926 57)⟩,⟨⟨Z668,Z4120,Z668,Z668⟩,Z1517,Z2347,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u65 Z849 65),Z1752,Z2483,Z3610⟩⟩,⟨⟨⟨Z289,Z3962,Z289,Z289⟩,Z1088,Z2052,(R u56 Z2757 56)⟩,⟨⟨Z509,Z4056,Z509,Z509⟩,Z1296,(R u60 Z2239 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u7 Z713 7),Z4142,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1582,Z2371,Z3259⟩,⟨(R u84 Z891 84),(R Z1839 u164 164),(R u121 Z2532 121),Z3691⟩⟩,⟨⟨⟨Z334,Z4000,Z334,Z334⟩,(R u7 Z1135 7),Z2126,Z2797⟩,⟨⟨Z573,(R Z4074 u32 32),Z573,Z573⟩,Z1378,(R Z2272 u124 124),(R u60 (R u28 Z3072 28) 60)⟩,⟨Z758,Z1605,Z2389,Z3321⟩,⟨(R Z940 u20 20),(R u37 Z1876 37),(R Z2591 u122 122),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3921,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1932 101),(R u60 Z2655 60)⟩,⟨⟨Z440,Z4024,Z440,Z440⟩,Z1182,Z2170,(R Z2857 u120 120)⟩,⟨⟨(R Z625 u5 5),Z4104,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1487,Z2332,Z3155⟩,⟨Z803,Z1723,Z2437,Z3495⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3946,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1060,(R u101 (R u71 Z1999 71) 101),(R Z2722 u181 181)⟩,⟨⟨Z482,Z4042,Z482,Z482⟩,(R u57 Z1245 57),(R u60 Z2226 60),(R u121 Z2935 121)⟩,⟨⟨Z680,Z4128,Z680,Z680⟩,(R Z1521 u32 32),Z2354,Z3211⟩,⟨(R u65 Z856 65),(R Z1763 u66 66),Z2487,Z3635⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3966,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1103,(R Z2061 u120 120),(R u56 Z2765 56)⟩,⟨⟨Z529,Z4060,Z529,Z529⟩,Z1305,(R u60 Z2243 60),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z725 7),Z4148,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1586,Z2375,Z3263⟩,⟨Z897,Z1848,Z2560,Z3752⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4005,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1145 7),(R (R Z2141 u58 58) u170 170),(R Z2802 u120 120)⟩,⟨⟨Z579,Z4080,Z579,Z579⟩,Z1385,(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨Z773,(R (R Z1653 u92 92) u94 94),Z2404,Z3327⟩,⟨(R u84 Z948 84),(R u101 Z1891 101),(R Z2615 u179 179),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3928,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1023,(R u101 Z1936 101),(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨Z447,Z4028,Z447,Z447⟩,(R u84 Z1209 84),(R Z2195 u171 171),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z641,Z4108,Z641,Z641⟩,(R Z1497 u94 94),Z2339,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z814 1),Z1728,(R (R Z2458 u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3950,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1072 u69 69),(R u56 Z2023 56),(R u101 Z2738 101)⟩,⟨⟨(R Z489 u73 73),Z4048,(R Z489 u73 73),(R Z489 u73 73)⟩,(R u121 Z1265 121),Z2230,(R u121 Z2939 121)⟩,⟨⟨Z696,Z4132,Z696,Z696⟩,Z1566,Z2361,(R (R Z3232 u64 64) u191 191)⟩,⟨Z871,Z1788,(R u57 Z2497 57),Z3649⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3970,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1123 u94 94),(R u57 Z2074 57),(R u56 Z2769 56)⟩,⟨⟨(R Z545 u73 73),(R Z4066 u32 32),(R Z545 u73 73),(R Z545 u73 73)⟩,(R (R Z1338 u92 92) u122 122),Z2254,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z740 71),Z4156,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1591,Z2379,Z3306⟩,⟨(R u84 Z905 84),Z1864,(R (R Z2567 u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4010,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1151 u151 151),Z2147,(R u56 Z2808 56)⟩,⟨⟨(R Z593 u92 92),Z4086,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1390 u92 92),(R u37 Z2291 37),(R u57 Z3118 57)⟩,⟨Z787,(R Z1657 u92 92),Z2411,Z3353⟩,⟨Z958,(R u101 Z1898 101),Z2641,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3910 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1000 84),(R u37 Z1906 37),Z2646⟩,⟨⟨(R u71 Z368 71),Z4017,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1167 71),Z2156,Z2843⟩,⟨⟨Z599,Z4092,Z599,Z599⟩,(R u60 (R u28 Z1410 28) 60),(R u101 Z2311 101),(R u121 Z3137 121)⟩,⟨Z796,(R u37 (R u1 Z1677 1) 37),Z2421,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3938,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1046 u5 5),(R u101 Z1941 101),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z456,(R Z4035 u32 32),Z456,Z456⟩,Z1222,Z2219,(R u57 Z2923 57)⟩,⟨⟨Z653,Z4115,Z653,Z653⟩,Z1508,Z2344,Z3192⟩,⟨(R u65 Z843 65),Z1737,Z2475,Z3551⟩⟩,⟨⟨⟨Z267,Z3955,Z267,Z267⟩,Z1077,(R u56 Z2031 56),Z2753⟩,⟨⟨Z500,Z4053,Z500,Z500⟩,(R u121 Z1279 121),(R u60 Z2235 60),(R u121 Z2944 121)⟩,⟨⟨(R Z704 u94 94),Z4139,(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1574 u32 32),Z2368,Z3246⟩,⟨Z884,Z1817,(R u121 Z2523 121),Z3666⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3975,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1128 u94 94),(R Z2112 u73 73),Z2786⟩,⟨⟨(R u28 Z560 28),(R Z4071 u32 32),(R u28 Z560 28),(R u28 Z560 28)⟩,Z1353,Z2264,(R u121 Z3039 121)⟩,⟨(R u71 Z749 71),Z1598,Z2385,Z3317⟩,⟨Z932,Z1869,(R Z2588 u122 122),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3916,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1009 84),(R u37 Z1911 37),Z2650⟩,⟨⟨(R u1 Z389 1),Z4021,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1174 71),(R Z2167 u122 122),(R Z2853 u120 120)⟩,⟨⟨Z609,Z4100,Z609,Z609⟩,(R Z1471 u157 157),Z2325,(R u121 Z3144 121)⟩,⟨Z800,(R u101 (R u65 Z1703 65) 101),Z2432,Z3469⟩⟩,⟨⟨⟨Z156,Z3943,Z156,Z156⟩,Z1054,(R u37 (R u7 Z1974 7) 37),(R u37 Z2712 37)⟩,⟨⟨Z460,Z4039,Z460,Z460⟩,(R u57 Z1239 57),Z2223,(R u57 Z2927 57)⟩,⟨⟨(R Z673 u142 142),Z4121,(R Z673 u142 142),(R Z673 u142 142)⟩,Z1518,Z2348,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u65 Z851 65),Z1755,Z2484,Z3613⟩⟩,⟨⟨⟨Z293,Z3963,Z293,Z293⟩,Z1091,Z2055,Z2758⟩,⟨⟨Z512,Z4057,Z512,Z512⟩,(R u28 Z1299 28),(R u60 Z2240 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z714 7),Z4145,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1583,Z2372,Z3260⟩,⟨(R u84 Z892 84),(R Z1843 u164 164),Z2537,Z3696⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4001,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1137 7),Z2135,Z2798⟩,⟨⟨Z574,(R Z4077 u32 32),Z574,Z574⟩,Z1379,(R Z2274 u124 124),Z3105⟩,⟨Z762,Z1641,Z2392,Z3322⟩,⟨(R u84 Z944 84),(R u37 (R Z1888 u5 5) 37),(R Z2592 u122 122),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3922,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1933 101),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨Z441,Z4025,Z441,Z441⟩,(R u56 Z1186 56),(R Z2191 u171 171),(R u56 Z2862 56)⟩,⟨⟨Z628,Z4105,Z628,Z628⟩,(R Z1494 u94 94),Z2333,Z3158⟩,⟨Z804,Z1724,Z2444,Z3498⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3947,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1062,(R u101 (R u71 Z2000 71) 101),(R u101 Z2729 101)⟩,⟨⟨Z485,Z4043,Z485,Z485⟩,(R u57 Z1248 57),Z2227,(R u121 Z2936 121)⟩,⟨⟨Z682,Z4129,Z682,Z682⟩,(R Z1524 u32 32),Z2356,Z3225⟩,⟨Z859,Z1765,Z2488,Z3642⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3967,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1105,Z2064,(R u56 Z2766 56)⟩,⟨⟨Z538,Z4063,Z538,Z538⟩,(R (R Z1313 u58 58) u154 154),Z2250,(R u57 Z3011 57)⟩,⟨⟨(R u71 Z733 71),Z4151,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1588,Z2376,Z3293⟩,⟨Z899,Z1852,(R (R Z2562 u58 58) u178 178),Z3753⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4006,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1146 7),(R (R Z2142 u58 58) u170 170),(R Z2803 u120 120)⟩,⟨⟨Z581,Z4083,Z581,Z581⟩,Z1386,(R u37 Z2284 37),(R u57 Z3112 57)⟩,⟨Z776,(R (R Z1654 u92 92) u94 94),Z2406,Z3328⟩,⟨(R u84 Z950 84),(R u101 Z1892 101),(R Z2616 u179 179),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3929,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1025,(R u101 Z1937 101),Z2676⟩,⟨⟨Z450,Z4029,Z450,Z450⟩,Z1210,Z2203,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4109,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R Z1498 u94 94),Z2340,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u1 Z817 1),Z1729,(R (R Z2460 u64 64) u176 176),Z3524⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3951,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1073 u69 69),(R u56 Z2025 56),(R u101 Z2740 101)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4049,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u121 Z1268 121),(R u60 Z2231 60),(R u121 Z2940 121)⟩,⟨⟨(R Z699 u94 94),Z4133,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1568,Z2362,(R (R Z3233 u64 64) u191 191)⟩,⟨Z873,Z1791,(R u57 Z2499 57),Z3651⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3971,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1124 u94 94),(R u57 Z2076 57),Z2771⟩,⟨⟨Z546,(R Z4067 u32 32),Z546,Z546⟩,(R (R Z1339 u94 94) u122 122),Z2256,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z742 71),Z4157,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1592,Z2380,(R (R Z3311 u120 120) u124 124)⟩,⟨Z908,Z1865,Z2573,Z3810⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4011,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1158 71),Z2148,(R u56 Z2811 56)⟩,⟨⟨(R Z595 u92 92),Z4087,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1391 u92 92),(R Z2299 u173 173),(R u57 Z3123 57)⟩,⟨Z790,(R (R Z1658 u92 92) u94 94),Z2414,Z3382⟩,⟨Z961,(R u101 Z1899 101),Z2642,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3912,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1002 84),(R u37 Z1907 37),Z2647⟩,⟨⟨(R u71 Z369 71),Z4018,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1169 71),Z2161,Z2845⟩,⟨⟨Z600,Z4093,Z600,Z600⟩,(R Z1468 u157 157),(R u101 Z2317 101),(R u121 Z3138 121)⟩,⟨Z797,(R u37 (R u1 Z1678 1) 37),Z2424,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3939,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1050,(R u37 (R u7 Z1962 7) 37),Z2700⟩,⟨⟨Z457,Z4036,Z457,Z457⟩,(R u84 Z1225 84),Z2220,(R u57 Z2924 57)⟩,⟨⟨Z656,Z4117,Z656,Z656⟩,Z1509,Z2345,Z3198⟩,⟨(R u65 Z845 65),Z1749,Z2477,Z3604⟩⟩,⟨⟨⟨Z287,Z3958,Z287,Z287⟩,Z1083,Z2033,(R u56 Z2754 56)⟩,⟨⟨Z503,Z4054,Z503,Z503⟩,(R Z1282 u73 73),Z2236,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z705,Z4140,Z705,Z705⟩,Z1580,Z2369,Z3252⟩,⟨(R Z885 u20 20),Z1818,(R u121 Z2525 121),Z3668⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3979,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1129,Z2117,Z2788⟩,⟨⟨(R u28 Z563 28),(R Z4072 u32 32),(R u28 Z563 28),(R u28 Z563 28)⟩,Z1358,Z2267,(R u121 Z3040 121)⟩,⟨(R u71 Z751 71),Z1603,Z2386,Z3318⟩,⟨Z935,Z1870,(R Z2589 u122 122),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3919,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1012 84),(R u37 Z1913 37),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨(R u1 Z392 1),Z4022,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1175 71),(R Z2168 u122 122),(R Z2855 u120 120)⟩,⟨⟨(R Z620 u5 5),Z4102,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1472 u157 157),Z2329,(R u121 Z3149 121)⟩,⟨Z801,(R u101 (R u65 Z1704 65) 101),Z2434,Z3472⟩⟩,⟨⟨⟨Z159,Z3944,Z159,Z159⟩,Z1056,(R u101 (R u71 Z1988 71) 101),(R u37 Z2716 37)⟩,⟨⟨Z478,Z4040,Z478,Z478⟩,(R u57 Z1242 57),Z2224,(R u57 Z2928 57)⟩,⟨⟨(R Z677 u142 142),Z4122,(R Z677 u142 142),(R Z677 u142 142)⟩,Z1519,Z2349,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u65 Z853 65),(R Z1760 u66 66),Z2485,Z3632⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3964,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R Z1101 u150 150),(R Z2058 u120 120),Z2760⟩,⟨⟨Z525,Z4058,Z525,Z525⟩,(R u28 Z1300 28),Z2241,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z722 7),Z4146,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1584,Z2373,Z3261⟩,⟨(R u84 Z894 84),(R Z1844 u164 164),Z2541,Z3742⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4002 u32 32),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1139 7),(R (R Z2138 u58 58) u170 170),Z2799⟩,⟨⟨Z576,(R Z4078 u32 32),Z576,Z576⟩,Z1381,(R Z2275 u124 124),(R u57 Z3106 57)⟩,⟨Z765,Z1642,Z2394,Z3324⟩,⟨(R u84 Z945 84),(R u101 Z1889 101),Z2594,Z3897⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3924,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1934 101),(R u56 Z2659 56)⟩,⟨⟨Z444,Z4026,Z444,Z444⟩,(R u56 Z1198 56),(R Z2193 u171 171),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z629,Z4106,Z629,Z629⟩,(R Z1495 u94 94),Z2335,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z806,Z1726,Z2450,Z3500⟩⟩,⟨⟨⟨Z185,Z3948,Z185,Z185⟩,Z1067,Z2011,(R u101 Z2732 101)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4044,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u57 Z1253 57),Z2228,(R u121 Z2937 121)⟩,⟨⟨Z687,Z4130,Z687,Z687⟩,Z1553,Z2358,Z3226⟩,⟨Z864,Z1773,(R u57 Z2490 57),Z3644⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3968,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1112,(R u57 Z2067 57),(R u56 Z2767 56)⟩,⟨⟨(R Z540 u73 73),Z4064,(R Z540 u73 73),(R Z540 u73 73)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2251,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z736 71),Z4152,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1589,Z2377,Z3294⟩,⟨(R u84 Z901 84),Z1854,(R (R Z2563 u58 58) u178 178),Z3754⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4007,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1148 7),(R (R Z2143 u58 58) u170 170),Z2806⟩,⟨⟨Z585,Z4084,Z585,Z585⟩,(R Z1388 u92 92),(R u37 Z2285 37),(R u57 Z3116 57)⟩,⟨(R Z779 u32 32),(R (R Z1655 u92 92) u94 94),Z2408,Z3351⟩,⟨(R u84 Z952 84),(R u101 Z1895 101),(R Z2618 u179 179),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3930,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1028,(R u101 Z1938 101),(R u84 Z2677 84)⟩,⟨⟨Z451,Z4032,Z451,Z451⟩,(R u84 Z1213 84),Z2214,(R u57 Z2919 57)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4112,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1505,Z2341,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z821 1),Z1732,(R (R Z2461 u64 64) u176 176),Z3525⟩⟩,⟨⟨⟨Z247,Z3952,Z247,Z247⟩,(R Z1074 u69 69),(R u56 Z2028 56),(R u101 Z2742 101)⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R Z4050 u32 32),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R u121 Z1270 121),Z2232,(R u121 Z2941 121)⟩,⟨⟨(R Z701 u94 94),Z4134,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1569,Z2365,(R (R Z3234 u64 64) u191 191)⟩,⟨Z881,Z1799,(R u57 Z2503 57),Z3661⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3972,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1125,(R u121 Z2093 121),Z2772⟩,⟨⟨(R u28 Z552 28),(R Z4068 u32 32),(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2258,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z745 71),Z4160,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1594,Z2381,(R (R Z3312 u120 120) u124 124)⟩,⟨(R Z915 u66 66),Z1866,Z2579,Z3820⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4012,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1161 71),Z2150,(R u56 Z2813 56)⟩,⟨⟨(R Z596 u92 92),Z4088,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1392 u92 92),(R u101 Z2304 101),(R u57 Z3124 57)⟩,⟨Z791,Z1659,Z2415,Z3384⟩,⟨Z969,(R u101 Z1901 101),Z2643,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z3913,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,(R u84 Z1003 84),(R u37 Z1908 37),(R u56 Z2648 56)⟩,⟨⟨(R u71 Z370 71),(R Z4019 u32 32),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1171 71),(R Z2164 u122 122),Z2847⟩,⟨⟨Z602,Z4094,Z602,Z602⟩,(R Z1469 u157 157),(R u101 Z2320 101),(R u121 Z3142 121)⟩,⟨Z798,(R u101 (R u65 Z1692 65) 101),Z2427,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3941,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,(R u37 (R u7 Z1971 7) 37),(R u37 Z2706 37)⟩,⟨⟨Z458,Z4037,Z458,Z458⟩,(R Z1232 u120 120),Z2221,(R u57 Z2925 57)⟩,⟨⟨Z663,Z4119,Z663,Z663⟩,Z1510,Z2346,(R Z3205 u122 122)⟩,⟨(R u65 Z847 65),Z1750,Z2482,Z3608⟩⟩,⟨⟨⟨Z288,Z3959,Z288,Z288⟩,Z1087,Z2048,(R u56 Z2755 56)⟩,⟨⟨Z506,Z4055,Z506,Z506⟩,Z1288,(R u60 Z2237 60),Z2999⟩,⟨⟨(R u7 Z710 7),Z4141,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1581,Z2370,Z3258⟩,⟨(R Z887 u20 20),Z1819,(R u121 Z2529 121),Z3670⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3999,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1132 7),Z2124,Z2796⟩,⟨⟨(R Z568 u140 140),(R Z4073 u32 32),(R Z568 u140 140),(R Z568 u140 140)⟩,(R Z1367 u155 155),(R Z2270 u124 124),(R u121 Z3041 121)⟩,⟨Z754,Z1604,Z2388,Z3319⟩,⟨(R Z938 u20 20),(R u37 Z1875 37),Z2590,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3920,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u84 Z1017 84) u92 92),(R Z1931 u166 166),(R u56 Z2653 56)⟩,⟨⟨(R u1 Z398 1),Z4023,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1177,(R Z2169 u122 122),(R Z2856 u120 120)⟩,⟨⟨(R Z621 u5 5),Z4103,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1473 u157 157),Z2330,(R u121 Z3150 121)⟩,⟨Z802,Z1712,Z2435,Z3488⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3945 u32 32),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1058,(R u101 (R u71 Z1997 71) 101),(R u37 Z2719 37)⟩,⟨⟨Z479,Z4041,Z479,Z479⟩,(R u57 Z1244 57),Z2225,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z679,Z4123,Z679,Z679⟩,Z1520,Z2353,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u65 Z854 65),(R Z1761 u66 66),Z2486,Z3633⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z3965 u32 32),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1102 u150 150),(R Z2060 u120 120),(R u56 Z2764 56)⟩,⟨⟨Z526,Z4059,Z526,Z526⟩,(R u28 Z1302 28),(R u60 Z2242 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u7 Z723 7),Z4147,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1585,Z2374,Z3262⟩,⟨Z895,Z1846,Z2551,Z3746⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4004,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1143 7),(R (R Z2140 u58 58) u170 170),(R Z2800 u120 120)⟩,⟨⟨Z577,Z4079,Z577,Z577⟩,Z1384,Z2276,(R u57 Z3110 57)⟩,⟨Z771,Z1652,Z2401,Z3325⟩,⟨(R u84 Z947 84),(R u101 Z1890 101),Z2606,Z3898⟩⟩⟩,⟨⟨⟨⟨Z88,Z3926,Z88,Z88⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1935 101),(R u60 Z2661 60)⟩,⟨⟨Z446,Z4027,Z446,Z446⟩,(R (R Z1203 u20 20) u32 32),(R Z2194 u171 171),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z635,Z4107,Z635,Z635⟩,(R Z1496 u94 94),Z2336,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z811,Z1727,(R (R Z2456 u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3949,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1070 u69 69),Z2022,(R u101 Z2736 101)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4045,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u57 Z1254 57),(R u60 Z2229 60),(R u121 Z2938 121)⟩,⟨⟨Z689,Z4131,Z689,Z689⟩,Z1565,Z2359,Z3231⟩,⟨Z869,Z1787,(R u57 Z2493 57),Z3645⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3969,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1121,(R u57 Z2070 57),(R u56 Z2768 56)⟩,⟨⟨(R Z541 u73 73),(R Z4065 u32 32),(R Z541 u73 73),(R Z541 u73 73)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2253,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z739 71),Z4153,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1590,Z2378,Z3300⟩,⟨(R u84 Z903 84),Z1856,(R (R Z2565 u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4008,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1149 7),Z2144,(R u56 Z2807 56)⟩,⟨⟨Z587,Z4085,Z587,Z587⟩,(R Z1389 u92 92),(R u37 Z2290 37),(R u57 Z3117 57)⟩,⟨Z785,(R Z1656 u94 94),Z2409,Z3352⟩,⟨Z954,(R u101 Z1896 101),(R Z2619 u179 179),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3935,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1032,(R u101 Z1939 101),(R u84 Z2683 84)⟩,⟨⟨Z452,Z4033,Z452,Z452⟩,(R u84 Z1219 84),Z2217,(R u57 Z2921 57)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4113,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1506,Z2342,Z3186⟩,⟨(R u1 Z830 1),Z1734,Z2465,Z3545⟩⟩,⟨⟨⟨Z261,Z3953,Z261,Z261⟩,(R Z1075 u69 69),Z2029,(R u101 Z2745 101)⟩,⟨⟨Z493,Z4051,Z493,Z493⟩,(R u121 Z1274 121),(R u60 Z2233 60),(R u121 Z2942 121)⟩,⟨⟨(R Z702 u94 94),Z4135,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1571,Z2366,(R (R Z3235 u64 64) u191 191)⟩,⟨Z882,Z1813,(R u121 Z2516 121),Z3663⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3973,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1126 u94 94),(R u121 Z2096 121),Z2778⟩,⟨⟨Z557,(R Z4069 u32 32),Z557,Z557⟩,Z1341,Z2260,(R u121 Z3037 121)⟩,⟨⟨(R u71 Z746 71),Z4161,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1595,Z2382,(R (R Z3315 u120 120) u124 124)⟩,⟨Z917,Z1867,Z2580,Z3823⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4015,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1163 71),Z2152,(R u56 Z2815 56)⟩,⟨⟨(R Z597 u92 92),Z4090,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u60 (R u28 Z1398 28) 60),(R u101 Z2307 101),(R u121 Z3132 121)⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),Z2418,Z3385⟩,⟨(R u84 Z997 84),(R u101 (R Z1904 u69 69) 101),Z2644,Z3908⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482749 ok2482749)
