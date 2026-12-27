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
private def s2482749 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 139649520484396) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 26941055131685) (lf 123709085524113) (lf 68726792429645)) (node (node (lf 14027071633) (lf 125357748158536) (lf 14027071633) (lf 14027071633)) (lf 1482805) (lf 5973286937) (lf 7986798647)) (node (lf 10404369013426501148690) (lf 11732412989545260630046) (lf 9298167940976811344076) (lf 141304157438144)) (node (lf 123705863905425) (lf 3837319128084159971336) (lf 486445941139456036) (lf 3285391))) (node (node (node (lf 1122313) (lf 12886392886) (lf 1122313) (lf 1122313)) (lf 1062946280693907620) (lf 414379549934633028) (lf 8523735147)) (node (node (lf 10537345173) (lf 17046683727) (lf 10537345173) (lf 10537345173)) (lf 4353710854812276670486) (lf 1794139) (lf 8255266875)) (node (lf 121506840682651) (lf 140200551833759) (lf 123710025195735) (lf 3244303)) (node (lf 1417381) (lf 876635) (lf 4353900032388126785574) (lf 15435874311))) (node (node (node (lf 42334217805837) (lf 13893058618) (lf 42334217805837) (lf 42334217805837)) (lf 12819243183) (lf 52232641372183) (lf 60480119504944)) (node (node (lf 47832446984211) (lf 139653010145376) (lf 47832446984211) (lf 47832446984211)) (lf 2287666513556575436826) (lf 53332555816989) (lf 68726725247036)) (node (lf 6375858207) (lf 1613893) (lf 436900847076180048) (lf 3178801)) (node (lf 15503581351) (lf 3984911095072614285324) (lf 7047258185) (lf 126454038577176))) (node (node (node (lf 1695903) (lf 15436611686) (lf 1695903) (lf 1695903)) (lf 12953460909) (lf 5973401685) (lf 2056419)) (node (lf 88520954929301) (lf 33539064438813) (lf 123709890978005) (lf 572024230268092478)) (node (lf 53328528777233) (lf 15369674949) (lf 9445746397715736690848) (lf 3195211)) (node (lf 32438747504683) (lf 909391) (lf 16040943843) (lf 126454307012636)))) (node (node (node (node (lf 1613961) (lf 12080144436) (lf 1613961) (lf 1613961)) (lf 33538393350181) (lf 1728595) (lf 139104127639781)) (node (node (lf 1812111379) (lf 14227767375) (lf 1812111379) (lf 1812111379)) (lf 33538661720085) (lf 123709622509769) (lf 17114783927)) (node (lf 119857371906203) (lf 140200686117051) (lf 9298154428528259072156) (lf 3227907)) (node (lf 8265006124671624773776) (lf 128107668971721) (lf 130307766132933) (lf 3219847))) (node (node (node (lf 10268844169) (lf 13893025846) (lf 10268844169) (lf 10268844169)) (lf 1062946280693858444) (lf 414379549934518292) (lf 69826438324327)) (node (node (lf 14295441557) (lf 125358553464916) (lf 14295441557) (lf 14295441557)) (lf 105015642742935) (lf 14967087323) (lf 16980599003)) (node (lf 720662262378037388) (lf 141300197744801) (lf 140202833862815) (lf 3195163)) (node (lf 1876133) (lf 1925325) (lf 8781695141208057757862) (lf 98966247473176))) (node (node (node (lf 95118293082253) (lf 125356808634426) (lf 95118293082253) (lf 95118293082253)) (lf 16040452267) (lf 4353854988144777674774) (lf 974899)) (node (node (lf 118209782161559) (lf 138553901154406) (lf 118209782161559) (lf 118209782161559)) (lf 4501275802401721630746) (lf 53332555767885) (lf 1153060609606910172)) (node (lf 14966595743) (lf 55531042086981) (lf 123710025212113) (lf 3211583)) (node (lf 11879637157) (lf 14027432077) (lf 15638257893) (lf 98966515908636))) (node (node (node (lf 2214731785) (lf 1695811) (lf 2214731785) (lf 2214731785)) (lf 864788446912544912) (lf 53332287348761) (lf 1859763)) (node (lf 720660063086346376) (lf 68723570810925) (lf 121510733455517) (lf 9445881521099734106302)) (node (lf 106113677910173) (lf 98530627489893313900199942) (lf 7181475939) (lf 3342667)) (node (lf 58827831877675) (lf 1958095) (lf 9224444023324234498218) (lf 100067101294636)))) (node (node (node (node (lf 1351829) (lf 116560312827956) (lf 1351829) (lf 1351829)) (lf 33538124849165) (lf 6107619411) (lf 139104127590573)) (node (node (lf 46730922074131) (lf 15033172047) (lf 46730922074131) (lf 46730922074131)) (lf 99517749035156) (lf 123709622493337) (lf 2056315)) (node (lf 51129505521691) (lf 140200686117039) (lf 69825498701915) (lf 3326211)) (node (lf 1351717) (lf 8560262138234951729288) (lf 8707908163813707907236) (lf 12214255623))) (node (node (node (lf 13490135177) (lf 125356540198966) (lf 13490135177) (lf 13490135177)) (lf 4228259887) (lf 121510330785941) (lf 140203773452463)) (node (node (lf 117110136348821) (lf 123159664394326) (lf 117110136348821) (lf 117110136348821)) (lf 1107989974220161174) (lf 16846151899) (lf 17114816699)) (node (lf 990878240020267148) (lf 140750441922720) (lf 8265145767599913156766) (lf 3178789)) (node (lf 15369412773) (lf 128657491869900) (lf 1908841) (lf 10201096216))) (node (node (node (lf 385041) (lf 1572931) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 8191327264458147414166) (lf 811091)) (node (lf 117659959279767) (lf 855786745484361882) (lf 53332555702301) (lf 140754468831452)) (node (lf 12819095703) (lf 117111747322053) (lf 141302345474257) (lf 3195205)) (node (lf 11879620745) (lf 15906611405) (lf 1925227) (lf 10469531676))) (node (node (node (lf 5436088337) (lf 15301640259) (lf 5436088337) (lf 5436088337)) (lf 3557187619) (lf 53332287332425) (lf 1040503)) (node (lf 972865490711117960) (lf 11658900734477227884572) (lf 123709890928797) (lf 9408965512754617893054)) (node (lf 123708011454623) (lf 117661570236615) (lf 15504023779) (lf 3178845)) (node (lf 102816082665643) (lf 6510223437) (lf 7315742765) (lf 11543371820)))) (node (node (node (node (lf 73735) (lf 126455917625396) (lf 73735) (lf 73735)) (lf 97318390292621) (lf 119861130461395) (lf 1067481769849749676)) (node (node (lf 29139004497941) (lf 15435874383) (lf 29139004497941) (lf 29139004497941)) (lf 4228309043) (lf 1008925627905638552) (lf 8389615675)) (node (lf 3394471141484863324172) (lf 140200551866551) (lf 69825364451415) (lf 3227913)) (node (lf 55528894341157) (lf 745549) (lf 1892455) (lf 14227767303))) (node (node (node (lf 13490069641) (lf 12886425658) (lf 13490069641) (lf 13490069641)) (lf 7449600047) (lf 972894631594852500) (lf 1144045712428351662)) (node (node (lf 47830433718291) (lf 139652339056726) (lf 47830433718291) (lf 47830433718291)) (lf 450585) (lf 9224371956933029675162) (lf 68727664902236)) (node (lf 4228128799) (lf 565315) (lf 53332690051153) (lf 3227943)) (node (lf 56628540203047) (lf 7315529805) (lf 860263) (lf 116558433779736))) (node (node (node (lf 9961593105864873607174) (lf 14228652116) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1369121227842879504) (lf 9076798001593970114710) (lf 2056439)) (node (lf 2214797333) (lf 1126002723126591642) (lf 68725718556701) (lf 69826438225983)) (node (lf 1318945) (lf 15369576645) (lf 9445746397716005191888) (lf 3227975)) (node (lf 127554490237064) (lf 1695823) (lf 4501501009324950700074) (lf 116558702215196))) (node (node (node (lf 10805715081) (lf 13893173320) (lf 10805715081) (lf 10805715081)) (lf 3959840787) (lf 5973385241) (lf 8523800679)) (node (lf 32437539397651) (lf 69823216705583) (lf 139103053717709) (lf 141304224555201)) (node (lf 106113677893777) (lf 44535120453701) (lf 1876069) (lf 3318163)) (node (lf 128654538801323) (lf 6510223377) (lf 7315693613) (lf 123156845821996))))) (node (node (node (node (node (lf 1155209) (lf 100067638165556) (lf 1155209) (lf 1155209)) (lf 33538393350187) (lf 1008921229322191048) (lf 68726792429613)) (node (node (lf 14027202705) (lf 126457259802696) (lf 14027202705) (lf 14027202705)) (lf 4094074917) (lf 123709622509781) (lf 7986667575)) (node (lf 102815008792731) (lf 106115691405495) (lf 8265136760400524181660) (lf 3162371)) (node (lf 123708011454617) (lf 3837319128084159954952) (lf 468429893160960036) (lf 3342703))) (node (node (node (lf 40133852274697) (lf 12214362166) (lf 40133852274697) (lf 40133852274697)) (lf 8707655931444491223180) (lf 414379549934632980) (lf 8523735143)) (node (node (lf 99516339658901) (lf 17047347326) (lf 99516339658901) (lf 99516339658901)) (lf 105015642841255) (lf 6376104027) (lf 8255135803)) (node (lf 86322065875085) (lf 9371810785588751483038) (lf 140202833862875) (lf 3260687)) (node (lf 15369347237) (lf 12175328519692063703106) (lf 4353927054535982366758) (lf 16912449543))) (node (node (node (lf 10537279629) (lf 116560715481146) (lf 10537279629) (lf 10537279629)) (lf 16040468655) (lf 4353854988144777773126) (lf 59380607877168)) (node (node (lf 47832447049751) (lf 126459138850916) (lf 47832447049751) (lf 47832447049751)) (lf 4501284810151336230954) (lf 68725718605909) (lf 141304224768237)) (node (lf 10805829787) (lf 46734412161093) (lf 436900847076180000) (lf 3211569)) (node (lf 15503646887) (lf 14027432133) (lf 7047258185) (lf 138548666662936))) (node (node (node (lf 1695919) (lf 16913006716) (lf 1695919) (lf 1695919)) (lf 11879686289) (lf 48934106603545) (lf 2056403)) (node (lf 119307280507029) (lf 68723570860077) (lf 139103322218715) (lf 572022031244836926)) (node (lf 53328528744465) (lf 1026937276964864197) (lf 9445746396616225063072) (lf 3244363)) (node (lf 58827026571307) (lf 1712335) (lf 16846282987) (lf 138548935098396)))) (node (node (node (node (lf 1220749) (lf 109963242962996) (lf 1220749) (lf 1220749)) (lf 26941055082509) (lf 5839167571) (lf 130307900350637)) (node (node (lf 1812127763) (lf 14228774996) (lf 1812127763) (lf 1812127763)) (lf 270245118056103956) (lf 123709622509721) (lf 16577781975)) (node (lf 119859250970779) (lf 106115691372719) (lf 9298167940976408625308) (lf 3252619)) (node (lf 2617548835) (lf 8560262142083443769540) (lf 130307497435301) (lf 10200743943))) (node (node (node (lf 1187977) (lf 116560447045686) (lf 1187977) (lf 1187977)) (lf 1433647) (lf 121510599237843) (lf 110621361574202983892762670)) (node (node (lf 117110136316053) (lf 126458065109076) (lf 117110136316053) (lf 117110136316053)) (lf 135801968320663) (lf 14832853203) (lf 16980598971)) (node (lf 8117288054694580748428) (lf 141300197630113) (lf 140202699612375) (lf 3244315)) (node (lf 12148121765) (lf 1794255) (lf 9076843046387410583718) (lf 100065759117336))) (node (node (node (lf 112711552868493) (lf 126456320278586) (lf 112711552868493) (lf 112711552868493)) (lf 12819226791) (lf 119311441748167) (lf 1007715)) (node (node (lf 118209782210711) (lf 139653412798566) (lf 118209782210711) (lf 118209782210711)) (lf 4501284809600976371738) (lf 68725987057749) (lf 140754468946156)) (node (lf 10671579287) (lf 11953868503918762827842) (lf 123710025212065) (lf 3277119)) (node (lf 11208532105) (lf 14832738501) (lf 15638257865) (lf 100066027552796))) (node (node (node (lf 3288473609) (lf 14227767363) (lf 3288473609) (lf 3288473609)) (lf 1466419) (lf 5973401673) (lf 1728691)) (node (lf 972865490711134356) (lf 68723570810909) (lf 139103053766813) (lf 9445881521099733975230)) (node (lf 123705863954589) (lf 98531217785703672605851654) (lf 6778806307) (lf 3244369)) (node (lf 32438747488291) (lf 1712209) (lf 1941613) (lf 102266124582956)))) (node (node (node (node (lf 1613973) (lf 117659824472116) (lf 1613973) (lf 1613973)) (lf 3984766960640735870988) (lf 14430150867) (lf 130307497500845)) (node (node (lf 29139004465171) (lf 15034081376) (lf 29139004465171) (lf 29139004465171)) (lf 99517749035156) (lf 119311307448473) (lf 8523849851)) (node (lf 18143888187405) (lf 140200686117023) (lf 69825498701911) (lf 3350935)) (node (lf 29140078338083) (lf 8560262142083443769480) (lf 1044961022799544484) (lf 12482723847))) (node (node (node (lf 1646729) (lf 126456051843126) (lf 1646729) (lf 1646729)) (lf 7449485359) (lf 121510599237781) (lf 1144045712696983758)) (node (node (lf 14295670933) (lf 125358687682646) (lf 14295670933) (lf 14295670933)) (lf 1107986125593821334) (lf 14967070875) (lf 16846250171)) (node (lf 990879889489035404) (lf 1153027620231053472) (lf 9371954918371161129118) (lf 3309861)) (node (lf 1368103) (lf 1679437) (lf 7047274597) (lf 109961363914776))) (node (node (node (lf 647185) (lf 13423345736) (lf 647185) (lf 647185)) (lf 1450033) (lf 9076798002144061571222) (lf 811059)) (node (lf 1253401) (lf 1126004372998078634) (lf 68725987057693) (lf 2089087)) (node (lf 14966579351) (lf 13758963909) (lf 141302345474209) (lf 3227973)) (node (lf 15637717129) (lf 14832738445) (lf 7315742819) (lf 109961632350236))) (node (node (node (lf 5436219409) (lf 15435874371) (lf 5436219409) (lf 5436219409)) (lf 3557187603) (lf 6510288981) (lf 974951)) (node (lf 1269787) (lf 1564735) (lf 139103322218701) (lf 141304359002337)) (node (lf 88521223381137) (lf 126457663258823) (lf 15772459235) (lf 3277149)) (node (lf 129204361732267) (lf 6510223433) (lf 68726792478821) (lf 13892943916)))) (node (node (node (node (lf 188423) (lf 138550545711156) (lf 188423) (lf 188423)) (lf 130303739125901) (lf 1744981) (lf 1135037413930401964)) (node (node (lf 46731190542357) (lf 15436734566) (lf 46731190542357) (lf 46731190542357)) (lf 4228309015) (lf 977398781112287384) (lf 8523833451)) (node (lf 3394471143134332092428) (lf 140200551866543) (lf 69825364418591) (lf 3326217)) (node (lf 1315079681447600162) (lf 876621) (lf 61029808365639) (lf 14362001415))) (node (node (node (lf 13490135177) (lf 12482797626) (lf 13490135177) (lf 13490135177)) (lf 4058562945784431853606) (lf 990909030104334484) (lf 7449976913)) (node (node (lf 47830836387863) (lf 125359358771296) (lf 47830836387863) (lf 47830836387863)) (lf 434201) (lf 1810525) (lf 68727664902204)) (node (lf 6375612447) (lf 581699) (lf 53332690051105) (lf 3309863)) (node (lf 10846928735012479320070) (lf 6241755205) (lf 7047274569) (lf 117657945423896))) (node (node (node (lf 1302673) (lf 14362869846) (lf 1302673) (lf 1302673)) (lf 11879702701) (lf 1777753) (lf 2023651)) (node (lf 1677893641) (lf 33539064504365) (lf 68725718491165) (lf 572024230805094494)) (node (lf 53328528793629) (lf 125908377247941) (lf 8302034753247350751392) (lf 3293511)) (node (lf 127555161342088) (lf 663631) (lf 16040960235) (lf 117658213859356))) (node (node (node (lf 11879456905) (lf 116561655005256) (lf 11879456905) (lf 11879456905)) (lf 12282405043) (lf 6510288969) (lf 8523800663)) (node (lf 50031738724379) (lf 69823216705567) (lf 121510330736797) (lf 141304291885280)) (node (lf 123705863938193) (lf 40136939708425) (lf 55531981545509) (lf 3342687)) (node (lf 128655344107691) (lf 101553310987325458780586000) (lf 8389501005) (lf 125355869110316))))) (node (node (node (node (node (lf 1220745) (lf 102266661453876) (lf 1220745) (lf 1220745)) (lf 24741897609229) (lf 941365585509941392) (lf 59930162339885)) (node (node (lf 7674638256168252833928) (lf 138551887888456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094074901) (lf 119311441764553) (lf 17114783975)) (node (lf 120409073885339) (lf 106115691405487) (lf 9298167940976811344028) (lf 3187075)) (node (lf 123708011454609) (lf 119310502125765) (lf 486445941139210276) (lf 3252619))) (node (node (node (lf 1188963496839159814) (lf 109963377180726) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 1062946280693907596) (lf 396363501956268052) (lf 7449927727)) (node (node (lf 117108525703317) (lf 117661971955796) (lf 117108525703317) (lf 117108525703317)) (lf 105015642841239) (lf 6376087579) (lf 17114833147)) (node (lf 121506572230805) (lf 9371806279240076607646) (lf 140202833862871) (lf 3293455)) (node (lf 1482917) (lf 1695949) (lf 9076870068535266394310) (lf 85772107743256))) (node (node (node (lf 11611021453) (lf 117660227125306) (lf 11611021453) (lf 11611021453)) (lf 11745452199) (lf 4353854988144777773078) (lf 1007735)) (node (node (lf 100615985504407) (lf 138553766936676) (lf 100615985504407) (lf 100615985504407)) (lf 4501284810151336230938) (lf 51133398294557) (lf 141304224768221)) (node (lf 10805829783) (lf 55530505183301) (lf 436900846807679008) (lf 3326257)) (node (lf 127005875364007) (lf 14832771277) (lf 860233) (lf 139648178307096))) (node (node (node (lf 113261375897744) (lf 17047224446) (lf 113261375897744) (lf 113261375897744)) (lf 106114751766673) (lf 53332287348809) (lf 2056371)) (node (lf 88520954929289) (lf 68723570860061) (lf 123709890977949) (lf 141304358887615)) (node (lf 10625473221738958618640) (lf 1630279) (lf 1859683) (lf 3260747)) (node (lf 32438613270563) (lf 1695943) (lf 16040943787) (lf 139648446742556)))) (node (node (node (node (lf 1351821) (lf 12080242740) (lf 1351821) (lf 1351821)) (lf 59926672416805) (lf 6107603027) (lf 139104127639725)) (node (node (lf 1220629) (lf 14362001487) (lf 1220629) (lf 1220629)) (lf 12148162724) (lf 119311441666201) (lf 16577781943)) (node (lf 1286173) (lf 106115691372703) (lf 1826911) (lf 3285391)) (node (lf 6644080675) (lf 7969930299079227113608) (lf 1062977070778040516) (lf 10469212167))) (node (node (node (lf 13490069641) (lf 117659958689846) (lf 13490069641) (lf 13490069641)) (lf 3288719403) (lf 119311307530437) (lf 140203773485287)) (node (node (lf 12147990677) (lf 138552693194836) (lf 12147990677) (lf 12147990677)) (lf 855784546461073558) (lf 16846135515) (lf 17114816747)) (node (lf 990879889489084564) (lf 106115624206496) (lf 122610245099679) (lf 3178785)) (node (lf 125906229502117) (lf 1925327) (lf 9076870068535266164902) (lf 102264782405656))) (node (node (node (lf 11611119757) (lf 138550948364346) (lf 11611119757) (lf 11611119757)) (lf 16040452263) (lf 122610110881943) (lf 1007699)) (node (node (lf 100066162573463) (lf 139654889193596) (lf 100066162573463) (lf 100066162573463)) (lf 105015911211163) (lf 53332555767837) (lf 140754468946140)) (node (lf 12819095707) (lf 11953940561512800755778) (lf 123709890961617) (lf 3350935)) (node (lf 11879637129) (lf 15906480325) (lf 15638241481) (lf 102265050841116))) (node (node (node (lf 5435957257) (lf 14362001475) (lf 5435957257) (lf 5435957257)) (lf 3691421747) (lf 48934106505241) (lf 1126035161941164210)) (node (lf 972861642219094152) (lf 68723570745373) (lf 123709890928845) (lf 9445881521099197104318)) (node (lf 106113677910169) (lf 98531217821735768159698950) (lf 7181492323) (lf 3293521)) (node (lf 10994520702001000833058) (lf 53331750395977) (lf 7315742821) (lf 12886310956)))) (node (node (node (node (lf 1613989) (lf 123157382692916) (lf 1613989) (lf 1613989)) (lf 3984766962290204639244) (lf 14698586323) (lf 139104127393965)) (node (node (lf 46731190509587) (lf 15301640271) (lf 46731190509587) (lf 46731190509587)) (lf 12148048020) (lf 123709622395033) (lf 8389615723)) (node (lf 51131384602653) (lf 105015911309487) (lf 53332690001951) (lf 3178761)) (node (lf 55528357404707) (lf 8560262142083443753096) (lf 1062975421309026468) (lf 1572871))) (node (node (node (lf 10268844169) (lf 138550679928886) (lf 10268844169) (lf 10268844169)) (lf 4228243495) (lf 990910679573217476) (lf 1076488969238724782)) (node (node (lf 954862087519273109) (lf 126458199326806) (lf 954862087519273109) (lf 954862087519273109)) (lf 1107989974220062870) (lf 14698569883) (lf 16846119099)) (node (lf 1302559) (lf 1153027620231053472) (lf 9371950412022486253726) (lf 3162407)) (node (lf 56628003266595) (lf 5436448837) (lf 7047274597) (lf 10201194520))) (node (node (node (lf 647199) (lf 1572943) (lf 647199) (lf 647199)) (lf 3288719405) (lf 9076770979996205891734) (lf 679987)) (node (lf 2214797335) (lf 1126004372998078618) (lf 68725718556749) (lf 69827243663455)) (node (lf 14966841503) (lf 125908377215173) (lf 141302345441489) (lf 3162439)) (node (lf 96768164659336) (lf 15906480269) (lf 7449960547) (lf 10469629980))) (node (node (node (lf 10805715085) (lf 16912449603) (lf 10805715085) (lf 10805715085)) (lf 3959873587) (lf 53332287332377) (lf 974935)) (node (lf 17044376608787) (lf 34638576148511) (lf 123709890863261) (lf 141304359002305)) (node (lf 106113677893785) (lf 126458200178887) (lf 15772475619) (lf 3211615)) (node (lf 129205167038635) (lf 53331750363153) (lf 8389501029) (lf 116559775957036)))) (node (node (node (node (lf 319495) (lf 139650057355316) (lf 319495) (lf 319495)) (lf 130304007577765) (lf 46734814781461) (lf 1957999)) (node (node (lf 46732801155093) (lf 16912449615) (lf 46732801155093) (lf 46732801155093)) (lf 34638307680279) (lf 1008925627905540248) (lf 8523833435)) (node (lf 88521223397525) (lf 140200551866527) (lf 105784551419033653416149022) (lf 3162383)) (node (lf 1315106069726666786) (lf 745551) (lf 4353927054535982596166) (lf 15033171975))) (node (node (node (lf 1155085) (lf 109963645616186) (lf 1155085) (lf 1155085)) (lf 11879702699) (lf 990910679573102740) (lf 60480388137040)) (node (node (lf 47832447000599) (lf 126458870415456) (lf 47832447000599) (lf 47832447000599)) (lf 1531963) (lf 53332555817045) (lf 68727664771132)) (node (lf 4228112407) (lf 680003) (lf 53332689952801) (lf 3195179)) (node (lf 10847144907794593103878) (lf 7315497029) (lf 7047274569) (lf 123155503644696))) (node (node (node (lf 1433745) (lf 15033958496) (lf 1433745) (lf 1433745)) (lf 106114751783085) (lf 53332287348821) (lf 2023635)) (node (lf 2214797321) (lf 33539064504349) (lf 105181121531399715726917660) (lf 572024230805094462)) (node (lf 53328528793625) (lf 14295867589) (lf 9445746397716005191840) (lf 3342663)) (node (lf 127555161325704) (lf 647239) (lf 15906726115) (lf 123155772080156))) (node (node (node (lf 14026940553) (lf 117661166649416) (lf 14026940553) (lf 14026940553)) (lf 12550840499) (lf 53332287234073) (lf 8523800631)) (node (lf 10404224882845128286226) (lf 69823216672815) (lf 139103053717661) (lf 141304291885248)) (node (lf 123708011454621) (lf 3837319128084159971396) (lf 59930162274341) (lf 3178861)) (node (lf 128655344124075) (lf 123709085556937) (lf 8389500973) (lf 126455380754476))))) (node (node (node (node (node (lf 1351817) (lf 12886376500) (lf 1351817) (lf 1351817)) (lf 59926403964965) (lf 1008921229322190992) (lf 110016824868412175078228012)) (node (node (lf 1543675923) (lf 139651399532616) (lf 1543675923) (lf 1543675923)) (lf 3557072917) (lf 119311441764505) (lf 17114783959)) (node (lf 120409073901723) (lf 106115691405471) (lf 9298167940976811278492) (lf 3195139)) (node (lf 8264866511433774596240) (lf 128107668906183) (lf 130307497681093) (lf 3187075))) (node (node (node (lf 1188989885118226438) (lf 12214460470) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 1062944631225090188) (lf 414377900465750036) (lf 8523735087)) (node (node (lf 12147957909) (lf 123159530176596) (lf 12147957909) (lf 12147957909)) (lf 100617327796375) (lf 4501428942933745877018) (lf 16980599019)) (node (lf 121506840682637) (lf 141300197744817) (lf 123710025162911) (lf 3326223)) (node (lf 15369412773) (lf 1794253) (lf 9076870068535266394278) (lf 94568200896536))) (node (node (node (lf 13758505101) (lf 123157785346106) (lf 13758505101) (lf 13758505101)) (lf 12819226795) (lf 4353827965996922093590) (lf 974931)) (node (node (lf 118208171548823) (lf 139653278580836) (lf 118208171548823) (lf 118208171548823)) (lf 4501284810151336165402) (lf 68725718605853) (lf 141304224653533)) (node (lf 12819112095) (lf 55531042054213) (lf 436899747296051232) (lf 3326269)) (node (lf 126456052433063) (lf 15906513101) (lf 128108608659657) (lf 94568469331996))) (node (node (node (lf 1187857) (lf 13422362691) (lf 1187857) (lf 1187857)) (lf 12953460881) (lf 6510288983) (lf 1859795)) (node (lf 119307817394327) (lf 33538661785629) (lf 139103053766869) (lf 9445881521099734106334)) (node (lf 88521357631641) (lf 56630687899719) (lf 6913040483) (lf 3293515)) (node (lf 58826892337187) (lf 1827023) (lf 15772442795) (lf 98967589650476)))) (node (node (node (node (lf 1613965) (lf 13893009460) (lf 1613965) (lf 1613965)) (lf 59927477755949) (lf 5704933395) (lf 139104127590605)) (node (node (lf 15944596496403) (lf 14362992726) (lf 15944596496403) (lf 15944596496403)) (lf 12148162708) (lf 123709622493385) (lf 16577650871)) (node (lf 18143888236565) (lf 140200686117047) (lf 53332690034775) (lf 3293443)) (node (lf 2886000675) (lf 8560226109437932765320) (lf 1062977070778040484) (lf 12080021511))) (node (node (node (lf 1253513) (lf 123157516910646) (lf 1253513) (lf 1253513)) (lf 3288719399) (lf 119311307530389) (lf 140203773485231)) (node (node (lf 14295474325) (lf 139652204838996) (lf 14295474325) (lf 14295474325)) (lf 1107989974220161190) (lf 14832853147) (lf 17114816731)) (node (lf 990879889489084556) (lf 140750441922736) (lf 140202699579551) (lf 3277089)) (node (lf 15369347237) (lf 1925339) (lf 9076870067985174806694) (lf 12886147096))) (node (node (node (lf 112711552966797) (lf 139650460008506) (lf 112711552966797) (lf 112711552966797)) (lf 16040583343) (lf 9076798002144061571270) (lf 1007667)) (node (lf 117658348617879) (lf 138001260044443) (lf 68725987057741) (lf 139105000063196)) (node (lf 14966579355) (lf 11953940565911115702338) (lf 141302345474265) (lf 3178821)) (node (lf 15637815463) (lf 13758931085) (lf 128108541542600) (lf 12886179868))) (node (node (node (lf 3288604689) (lf 15033172035) (lf 3288604689) (lf 3288604689)) (lf 3959857203) (lf 5973401625) (lf 2023543)) (node (lf 972865490711134344) (lf 11658617006051033448476) (lf 139103322218709) (lf 9445881518900173848766)) (node (lf 123705863954585) (lf 127008023060679) (lf 6913024035) (lf 3342673)) (node (lf 10994736874783114616866) (lf 5436448841) (lf 8389501035) (lf 109962706092076)))) (node (node (node (node (lf 882795696851353736) (lf 125356405981236) (lf 882795696851353736) (lf 882795696851353736)) (lf 97318390292645) (lf 14698602707) (lf 1135037413930598604)) (node (node (lf 46732801122323) (lf 15302516836) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 1008925627905638600) (lf 8389615707)) (node (lf 2213753419977885646860) (lf 105015911309471) (lf 69825498701855) (lf 3211529)) (node (lf 55528894275619) (lf 647245) (lf 1062977070777794724) (lf 13422362631))) (node (node (node (lf 110511187435657) (lf 139650191573046) (lf 110511187435657) (lf 110511187435657)) (lf 7449468967) (lf 990910679573217428) (lf 1144045712696787118)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 450613) (lf 16846119067) (lf 2072701)) (node (lf 2214846487) (lf 140750441808032) (lf 1843297) (lf 3211559)) (node (lf 56628540137507) (lf 6241787981) (lf 57731273498697) (lf 13892780056))) (node (node (node (lf 647215) (lf 1695936) (lf 647215) (lf 647215)) (lf 3288702993) (lf 9076798002144061472918) (lf 549504032302579762)) (node (lf 18143619751945) (lf 1126004372998013082) (lf 51132995575837) (lf 69827243663423)) (node (lf 8191210140627843104918) (lf 14295834821) (lf 141302345441441) (lf 3211591)) (node (lf 127555161342116) (lf 8707854109071898083468) (lf 7449960491) (lf 13892812828))) (node (node (node (lf 14026940557) (lf 13422420040) (lf 14026940557) (lf 14026940557)) (lf 3959840803) (lf 5973385289) (lf 974903)) (node (lf 32437673631771) (lf 69823216705591) (lf 139103322218653) (lf 141304358772929)) (node (lf 123705863938201) (lf 1646665) (lf 128658297356515) (lf 3277151)) (node (lf 129205167055019) (lf 5436416017) (lf 7315693645) (lf 117659287601196)))) (node (node (node (node (lf 581639) (lf 102266795671606) (lf 581639) (lf 581639)) (lf 792728653582860428) (lf 51132995510293) (lf 7449960551)) (node (node (lf 46732801187861) (lf 16913129596) (lf 46732801187861) (lf 46732801187861)) (lf 34638307581975) (lf 1008925627771322520) (lf 8523833403)) (node (lf 88521223397517) (lf 140200551833775) (lf 105785658228184424664121374) (lf 3211535)) (node (lf 12148121765) (lf 876623) (lf 4353927054535982596134) (lf 15301640199))) (node (node (node (lf 24740957921293) (lf 12482895930) (lf 24740957921293) (lf 24740957921293)) (lf 11879702695) (lf 1761367) (lf 60480388137008)) (node (node (lf 47830836371475) (lf 138553498501216) (lf 47830836371475) (lf 47830836371475)) (lf 34638710399019) (lf 68725987057755) (lf 563017030879117372)) (node (lf 6375596055) (lf 811075) (lf 53332555735073) (lf 3309867)) (node (lf 12282355879) (lf 7315628109) (lf 860261) (lf 125354526933016))) (node (node (node (lf 1433759) (lf 15302393956) (lf 1433759) (lf 1433759)) (lf 12953460911) (lf 48934106603593) (lf 2023603)) (node (lf 3246771085906328846344) (lf 68723570860085) (lf 105181121517887267174711324) (lf 572024230804963390)) (node (lf 53328528777241) (lf 15369609413) (lf 9445746397716005126304) (lf 3162443)) (node (lf 1400875) (lf 778319) (lf 15906726059) (lf 125354795368476))) (node (node (node (lf 11879587985) (lf 123158724870216) (lf 11879587985) (lf 11879587985)) (lf 12550856883) (lf 6510288921) (lf 7986798679)) (node (lf 10404368998033204142098) (lf 69823216672799) (lf 139103053652125) (lf 141304291655872)) (node (lf 106113677861009) (lf 3837319124235667931144) (lf 486445941139456068) (lf 3211631)) (node (lf 1417261) (lf 123709085556881) (lf 7315497005) (lf 138550008840236))))))
set_option maxRecDepth 524288 in
private def p2482749 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1445788a30d4e23ac15d8a450f891b0e49986c30d4a228c35386c5115e23ac4bf86630cc20d6c2ca80110875256e15d881c8e3f1c7c02c49338d4a24cc518881c92671a9450786a511461a9c36288af11d625fc3318933118e0d6c52149338d4a228c4bf86c5115e24cc4008765110e1a9c47585c5147620740cc8a450682256a524c367148f159c2ce4a458cc6290e054843a926718544994a3b8d4a228c35386c5115e23ac4bf8663015628ea520c0ab051d1d9635286c5115e124c3b24a3b947610ea51fc19912b528f6058828e94770f344994a39829e042a51bc615140128d60e182ae94671f1415c88368d8b1b14518c665121928be2668422945b0f1c1e286d09457102c2114a29834e0a323b1c3cf0b291c2e1f985468e130004384870b0ec617b41d14a278cee20da512c7630745288e332828c9443159c2bf4a1f8192115250ec3470b82161250dc09f1433133450a4a178b0619442124a1588e20d1c21448df868210a2362c6a5103a1b1446f88b8942719cc4654a1181920ac2503c5c90b1d270604e842491bf1a9445186a90cca198c32c82b7057620dc3e288650192252415982b103860c34032817f006a03bc245848d0a660dcc22c46c58d4a118420588df0d8a1f9404f89c10846133446046c58d4a1b1415d80a10f891b1646f86c50d561a9442788a312fe281c16d88651002013c0998175141f0aec3e24a0791be1b1436186ab0d4a213c4518a0712fd283607981df0591281e137869110ca0aec3e28175026604b401e83cf009e03cc5038801118e06642fc82c5042a28161798a0384a60cb246fc6a5114625fc3538a03011a027c04e87e50f8a237c43281750da20f540994a038d4a1a9c355884f114625fc502826f1406183c30a88c71002282e0cc828a9407102c2308a030849282607281d494071a94355884f04de1a9c451897f140a102c33a8a02940f19840d48594940b228c16e82db0fca200446f86150da1280e1a086910cc2195c14581910af6165446349c18df221923b2c6a5114625fc353866313811c361d1870d0ec92806027822893ff198c1a88485086927f612281fc93f7052c08549f986b2164a4fbc64b0b0127d60d481d90012164a47dc16f11f527ce06489f181d6001407749ef81920aca4f6c5c903ad27ae33d8693131527a62c0864b0d75279e16982d10d6a052c08449d389ce274a4f2c27f06060b524f1c3d10bbe0ec24f0c4af0211277e0bf82670669277613e828c8e971c8c3c0874a93b717d435d49d9835207624ebc14913ab01fc03249d3882a10ea4e8c57106aa171c2c949cf83520d842c949cd882e113a4e5c0c500c927262b9858c938f02a421c49c580620d5c1c849c191d627024e1c30f0dd127061a884348ebf01fc12180648e0b1c143af83a2937f03241b78454937b188c28986e09377159c2c049b987f2190a4dbc3750b960dc24dac6930d7526ce13782df051526c620584448dc7159c33c859e8dc31b8c32286e0935f1a7c16146498c92193c36f4959830625624d6c99f00ca26ae081831705a9267e0f8899e9353097c19689a78496076a4d2c3550b19268e311863c9343198436749118dea24423b0c7610745267e18a82d2933b0c5c032499b834e0a424ccc6890561265e40f82db0fd1265635586b10df5264e29286870dd52646052898f89fa104c21b495f84fe040c18b895e931b09bc16e828a92970c144a5498b8a261b7a4b9c14305aa0b640a389729313096c032498786320ac24c2c1bf062a0ab24c1c667086d26060ba817710b925fe35386a9076125f637a833112f70c44189806492f3132c2a3497786060ac24bac1bf00c925ce123806492e315c42c6496f8c22163a4b6c6630d9d25ae1e683cb0d9125a60e181d892cf1a94364496586de1a2c22a49638d26180c35d49618d321af24afc2b112bb196416a495b8bf216124acc6f9066d255e1aa8592926b24d442f4955856e20824a9c30f0d121ba24a8c2b71055253e13d828c929b0cdc196830f0df5252e1838064929306fc4a0c9410616251e32f82b4928b09044a1c14700c9250618582ac927f097c0df81da927b134c17686030d8124ee12f806492730c2416a493785da0b8442649358ace16d42c149338d961b4435388ea92631a1c229492f86de16aa394c7890e5124b62fc892b8b7e1612494c261033e0752493c6110d952496266847308511cf63c4873c9247102c230842492431bcc42e491f892a060c077491d8d0e1b9a48dc14f0211246617b86de922f189430f891580b20e8c38f87890ec110b6333842d0b25244e27e86cc92231a94365490f88261152486c1a50519242e2b885c90b4d24262898542920f143436d490589fa1b3a481c5eb0d9513d627a84e507612406237887c91ff104c22748fd89b21af247dc18100c923e60b680648e4f1d74389c0590e261c9a47bc16d02fe019247ac341084923ce0fe822491e3000402c87070f121c7a477c00111db1c2c38448eb89ce13e41d848e980020e8c38487850ec5239e1d7850891cb1a6435d47418e3a1e1c3a048e3907a212442188e1868e108246fc4eb09fe0ec20dcc1b90c4a167a46ec3f109a2151a46dc4c10a1e150a46cc8d908ce11ec43e48d9916211ac43f48d788ce11fc3dd48d5914a119c45348d386aa10d2468c5bf0b72230a467c5bf1061) (q (ReplayFast.packedGroup 6 0xf240974a0d933a152441c499d825609044aa8857062e098c032412b8256278a27ac6530b01115e0248457002204ca095c4f5107204ac2a48981133904ae27a8839133a13d441c82df0d3209bc09386bb0bd6068402680a102562834111499d8f9e23b626c8a6289eb255413f885711da26743e782eb09b205dc27a818111f60c544ba44f590ae26743e784d904fe217423984f512ea0ac403a807901c206845508016933b05cc4ce48ed92aa09fc42b88ed0f9e0bac26c809f02ee13d41588975019200d442d8ad3145523b64aa8857024e26743e3c0a115091cae35982d28a93132c53140ff81fe141600088ed0e55115e09782cd859a087a093c41b0d6e12ec5518adf024e1fb422b87c70a0a0bac15d87a70a9212ec5518adf024e2aec3f645498dee2a44400445796122b2422b832b0fe602842a4445788ae2c223c0c50d089d115e25d845708361adc3c04ac995922c2615d87a6960f1a542f786b8959312ec55dc45708361adc55d83308a93099c12f8065018a2b8222bc30f0606200422b87ea824f2b7c093854904c22b22582c46108f21eea581c68f01960ac2580c6650dd512b625684a90dd52bf617586bc95932b2435b841b15fa14122f1c5e30dd606fc57fc665055d2bf61968553065d2b26181830f0d6e106c28488e7159214122a4c54913c70aec3d745498a9212ec56f81270f9e0bac0bb89e30d6e106c2848afb84c625d413f8af68a9312ec56f81270f9e0bac0bb89e30d6e106c284850505761ebc2a488fb037e0ad40728551834207522a4c4bb15be049c3e782eb02ee278c35b841b0a12239c2a4897504fe068401781d5037e0a9c0fe80e90016087a2a4cadf0d6e106c093850513c61f3c17584bb0a922bda0bbc68902ed152657d86890d62011437785510a921baa57dc4bb02ed2b4e22d846101de032442d49e395a6278c41c4ad3824e1f3c1758adf097613d618c817795222192093cadf024e05dc13084f4958b032422844f582fa0cb40be84bb05760cdc2a88a63044f0c0c42087ad158a2ac20bbcadf024e215c27a8ad310ae049c0bb824109ea2b7c25d8afb00922bdc0fa831910ca0b5c2f585f5044e06bc42f4afb90ae2b7c25d8065062e2bda0bbc12715be0aec0bb87ae951700ec078417790ae139425d8af702ee2a2c4ce4ad393c6140441c49e38976298a280c27f0d6607d416942d78d261ae2093c2d704c20b5c35b841b15a62b7c280832d065e049c0bc81690df6278c0324af9861e0ad24f1c689037e0abc33281a10452087c4f1824909521bc2280c6b708362b4c1878ab102f2140216bc4bb05ae2bde531883895eb0284570c02f01d10b5e35b841b15a62b7c15d87af133a098c16b499d84fe26b432c8975062a267216bc04902e60b5c3774adf95462b7c5704af185d60b7c3e64aed86121bb256fcacd15da12ec4aa82b715e22b7a579c261066d2bc641486b708362aec130832d066e252c2a880450ddd146e28d851912292bbe20e842095db2a8c57089550d6e106c25d82b7159a2aec56f8261065a0cdc18486fa95d7187431e4ae988ee11cc43f472d80b2059438e87870e592b9e311884a95cb0f9c1f1856088af0b7c548445188a2197422b4ac98976298c564884f15c70bac5484509874a0eac2844ae1856e1fa23c0cabb06591d2e3a580588e471e043914adf94c6207a56ec3c5080d140637d833685af0f1428084af014204a2168c2d70cca0b42513c671144d2b6e23984790f792b660c8822895af11cc23088b095ab12b425782d495a70e941d5850095a319d433b882c959f211c427851310892b3615b82bb0f552b2e1798332959313d43e64ac788161184210441d8ca210742c14ac580921bba2c8c1a30ae21642561c0c908a52b0604680ea92eb0ac415780c512e92afe55882ae957b06fc1574abb82ea060c282491f819200ec48f4ab98b7217144414ab785e6187436e4ab5895612a42274a138ce2284a559c0c9091a00ec07749078c3a241a49dc331066e054449d4ab1861a0c2c0324aaf8cc61b9a556c2671275178e34486ed0dd60fa433285e3055e070c31a4aab863e0c840324aa988021582553c03b154b03240774aa389762a62377c03501091bb637786590dd9239e1d488e695430d0454fc6bd153b19342104a9b8816111a54cc2e915252a5e1f986428a17070431885a68a0b142c1d38504952b00cc4ec4a938bfa1b02548c6930d792a3e347866c951b06a42c74a8b809200ac0d08085043e0ffc0fa83b0951300e40ed4a878822143c2214a85809205cc09947038f0e1c0c00047538f0a1d4a541c1590a8d2a0601d81da94ff02dc22347198f0a1c6253ec6c10d720a244fb453388aa115c20b853294f709841974a7989fa29de21d843d0826127253ac69914e7134c35e47698ed20e8a538c27d052529be25d8a6d8bd61b3a535c65d086929a6242898e94cf13f421b49438826121421b424b85660ac4125894294cb1acc4f24a6385be2582530c6670b5d297e148866b0871297632c82ae94b7193c35f4a5980760e420dbc5bb14ae16842ce81b70c3e23a252bc56d0ade23a252ac4cb0845294e326842294a30d1c5104a4f87e60e0a526c3410bd61652525c3670b412916132825d00c91d0612c874100b128ee0af8546946311f4385497f94621a9436288af114625fc40e835d0d4a) (ReplayFast.packedGroup 6 0x1a9c3548b3c962f2c5c3f64b8d8fce18543068b3c971719dc4014b8985fe0bf438f4b878d2229b25c2c191129d2e0e0b085469653190c59483f90e3d13765b4842316e613725c0cabb04ea208a5bfc27b051d248649086f50df22302490c92110c92df61ed83e10c812dee1db83b508510d363a9834c96f31da438287110e9e1e1613b878506992dde45086f510a92dd61f884c90a812dce21183bb08491376386877309b91106220859c894f103407d84c516d2129a5b8cb690a392dbe19e833908492db640e86f5100d2dae30886ce96d31034251842296cf103425e8511094d2d9638e871f0e9e1c1c2078423084a0eec1a64b63827204ec36f4b6187c20f7c36d4abb867a2aea5afc6210db50bee34f851705f52ca6321863f07e22ca25aec69f05f22d6e31386dc96b32d3c2c283490ea126864d085948237046c214803d0682005a5abc1ab05292d562fb8a2496a70bcc1964b518c4619e436d475b87f61d6c39d4b4f8bda15a42c04b4d881a12f42114b4b8c4217b431f42fb85f61b7a5a4c04b11e52d1e35386090d9d2d1619b8331061a29125a1c85707612d061b2861d0b492cfe3078609167b203c1d84b3b8bb618d259cc2af056605440674b3790520ec259ac475013628ba599c69f13152cc60d889f8965f1a7c5644b2d835a0a32595c5a50b56093431b4243848618d2594c6210ea12c9e1b2837c931719ec4c54ac98cf22b22592c70f0eaa0daa591c5670b4112e60a6815509712c862888517122929865308458963f13342a14b1d881e108a58bc857162d2c6e4208b16963317e450e473f87e224520f7c0010e7e07ba58bc6cd0da21a9c354861507612c562f58642894b1ddc28e40ff894a03fa0f0c1e111e11c9e1ee872706d92c4e342862d0b492c460a580d09613198c21b4af786062bc6130832c95bb224c23f87b695a72b4c4494ad78d6a12e2569c467111d2a9e41284810f55240655389010f652a9e23584810f75295e23f847b0f6527ce22884530d160dca4f6c1050d6a2792139c27104e623ba4ebc6b105a526de015808492731ac449c495d84ba09943bc47898ad2195a3c3c65f12b91e162b586568ef3252c032810305a11db636086bb098e136c34a8a248ec303c4074848701a11a06335843a8b5316a432d85ac836f1a040db470b88f61c2a3a6c3e5136d0dd61f2837486e30f941b8437387ca0dca1b6c3dd06d90dae1ee836a86d30f741b4436d86760db21b5c33b06d50da619d83688e231d3438847478e9a1d1a3a2c74d0e891c6e3a6871a80b31de402c40018ef200023adc7790ed91d663bc875a8e731e1439c47558f0a1d623a8c7890ec11c1e3c487068e6b1e243a8471d8f0e1c72392c7870e691c863c3875480b31c9402c471d8e3a0162387c72100b1000638780008e231c4400041b7868606da4d6c27f135927162308a2a92e701844b941b98d0206e2285c6850a1516462e485909377124c4e249b38b6a26ea4cfc27f133d261613f8984837700740dd41bd803a06f21a6c339069918ae1f0862a8a3b0f7c28e451f87be147a1a7c339069d0d2e19c834a804f00640134025803200921b6c01f06d90dae00f836a86d3007c1b443fb87b60fea48fc3e315b923b618c8af68ebf0fa43af48d587ce275a202c3e30809101e1f1840688070f8c2014767848a071a31ac3e90c6918e656b88d48c670fa4319463787d218da2e9c3e90c7114d61f385348a630f9c2984125824a2782113c3e707c62b4a0c6c3eb0c8104ae095822716120aec0c685d30f4a23b43d645d388c211cc23b8af10ba61d9c26c846108ee116c48f8b0f152222e45538886923f116c56b8aa715d11d9e3e987dd123e1f6a2e9c2b70f9623b440f43a38c46159c2cf418d95e2063426c809f033b294c35e418d85760adc57887cd0f4a1f2c531869904de1f543e8878d03fe132c26184d50fba2c3c3f2867113b61f7c0d1819d0fb6102c32b818d012e295c3f081c313d9063634c826f1366102c3388657136a06342e9873307461de43b3419d891627ca0c6c40b0cae06340ce4b0f861e2c3637b833496171bdc292855c9613089c09582b7065a0c0c18487cb106e2bee17584d915212b7e345836f0b491c8e1b78a5885871c8c02c42278256049c11382bb159a0cb43db82c315bd2bde34486b10de10e8e26183a295eb103c32b474b8e960c0256fc30b061a2ac4024812f0266042c00883af15bd1c1e383800095bf07f410f47c78056075222bc5eb13110b0e22b894a844f04ac09380d3056e0cb417987c707c620a4113826f0d320b7c4ed82c3112d1f1e1968adf0f8e2ac256fcadf065a0bcc15b881f04de0b7c34c89db10620b0e0d182c30d76077c2f5822095bf0cb43e3894a95a7156c44943a389aa0e8a564c6230db92aee19f865695471bf44234aa18a1a1bc24c4c4cb0d711bf634c82df0d7505de29b86fa825704ac4aa88570dfa01fc4a289890f9e0bac26c82bb02ee1ebc12d897511f609fc42e8839141b1a644ce498982561bf403f885705761ebc0b38988928b01fc4a246fd8256255442b86fd141a1f3c17584d9057605dc57d87ae941b04ac4aa885705761ebc12d826300ca031457a499d89961af237ec6fd0f9e13644ce8af68dfb04ac120895510ae049c35b8a0d10ba0aec3d782631556019437e8155029a15742af8495080a))) (q (q (ReplayFast.packedGroup 6 0x1434567868f08262b0a487c2b7103d23e64208663082a30143674793908e116c2438493159e20f4324c3f30a810466423845b090e124c5678c2f107900f641c82bb0f5a00f433b8101103d00f641c82bb0f5a32844268c97108e00f4266884309760adc40f86490f260464145826b0c9e194c2c085830bd60d0447c86cf1096198c32c81c3087610d407182b291f32444367884f0cc6188c21a8be3090e211208cc839194221342bc819103321fac1308b1b0dea213c63f811910951e4e64b8847099a210c26884c109763284426808d01260a1c3c947d18ad21f42324c5c30b6a20f4324884a91ef198c21d47938f2620ec41f85bf169e2894477856b0b02160c2f5834112da10ea15ac26704be2ac403280c5056919260e188410b9600ec249893f03b6099c47c8c928a0b03243478487121d04662b386230b3e06cc0eb81d50076173a01ec839056e0aec40f87ad020216fc01e41018cde19cc33a86711096211442781c301922be201ec839192e211c15b881f05761eb4420803d0192252401788f7194900f641c8c97108e0adc40f82bb0f5a328c01e8ca1109a04040ac85430a1a2b3c37a86a51759040641c8c97108e0adc40f82bb0f5a00f442081010232094c130825f0fd601942fc864307e60664062883d0b0200ec32980e9011a0a2a08cc32d1071040641c803d0117099c196403d9072325c42382b7103e0aec3d68ca310821e4c41d82f315620c3c133817f006a213c6528845159e262c2a186490a82193434e815b07d6111437780b7007a03a4046828b0232065c04585050201329606480e901de02342468487107a28544214ca388f611cc233883d108632244224ca1992e211c64fc4d3193b0bac64cc5f50d81325e41c82b70576207c3d68c97109a0bac0c18c9919262c3c4278c9b8d26276a64cc45b092a124441e8843068e136454f4c9790720aec3d682b7103e326437c81831082324c19a8c971561326615d87ad091612542488845107a31dc4214c97806a03c407782a9192b00440ea4c939082099c12f8065005e3212645c6851915316e2638c5a92b309844ac4c91898214442a049cb8d1a272a600c2e718021faa647c703191b1d3c1a54c8b8c620c443744c898076124c0648c87815203b2642c0c501dd320e078814501d93206119822f0b3d31fe0e18c7d805e075263dc2b30cd624c263cc19711dd31de04f8c75868e248a639c17902d20192638c2e905da20143e68c6f834e2f1a036c06b00da190a636c175066d270e34489c3061e1a24198832f16021d7a607c4a9095a303c3734c6b80da01a42a24c699796110a633c15906693196310873e98c71fac301884898c30d9c224451f8eea147a62fc0a50879317625f8c5b8d2e1af262cc6bd0d760efc25f8a2498af0bcc0ac832c98ab054c0684c53816e0aca580c14502922c02619c17902d22ac46194c51987215fa627c0810719146628c867b0c461b6a626c5ef0d2a1aea625c6270c422452624c40b013a2952623c00500220762622c3f30b76268a621c6e5049e0c8a620c1b30b4530fe2dd86250c8130f62dd83670701291e2d986790c46291a1d1c5b30745292633d8623149130ee25d86bc9873192c35c4c378156297a61ac3410afd2c0658082b0986729141974c318d9e19842c74c2f87e6151222ac455089e054c0664c2d9592192c2ce453388a21154299866b02aa2c0a615c19f0519308e34d8c229853102c22146e383b607740d981c30346212c371884896ab17b45aa4c27882610d2612c62315921b8434d8b2098471a7448a4c218a262c843938c1f868a0df260ec0a3051d306e328859c983302a421c800901d9305e2738436982b1a7436d4c1386ae271a39fc3f90e7d304635484e70d99303e1888634981b19345f14c0b82f230261338336980f1a9c30c4c058c2a18341d848e38816106c41e845f11c5300e1b080110b2d30066018b1b0c1a3002601c6cb0da21a9c600c84111d52ffe1b08a5e97fb15c42d54bfb8cd610da5fcc2930cd20d842ca4bf7848a07e25fac19f13b925de13f897697e70da43aa8a2497e310d45f7c013086d2fb632f86690b9616924e5cab1055e0ac40e289ca97d709ec15948f1817602e44784be986961cd438b4be786aa164c333843897cb198c2274be38cf6144c36d4b418cf6110c5a086da97c311c42148b4d068624525efc57f0ca210825eec5fd0d752f6e0d8829497b302b43e54bd7815a1f4a231c4631455245e321863f07f20fc448b4bd585ee2cca5e9c08d12452f462078424979f0cc419b826512f52bd609b813f0a8509e613c8af491fb1a6417288fc979b15a42bf4bcb8ca216825d1c3e107ba15942b88ba311311f46512856b11dd1e363c687d112292d6e3a88b8916b624525e4c4cb05ad2f1e0568294978b0b7c4034bc385ee1b725e0c40d08412efe129863e977b188436e4999861e26625ddc0ad0fb92ee626a85fb0d712ede1ed83df0a812ed619e833908412ece1ed83e10c792ec604688f4975f2254438879f12292eb634486ea9757095c5944ba98c3e16725d3c30f06612e9632686a10d462dcc3b44ba38ce616725accb4f16b217dc3a8477f8efe18aa5d0c89f07612e7e28686de973b24cc3664b9b91160ec25ccc6a90d4e1edc1d84b97868216525cac6a70d522d0a5c9c1b30b3d2e4633a89b0971f) (ReplayFast.packedGroup 6 0x203c36d86e10d22193434f82f3166a201419687c9133e31ca532c5130a222fca3acc5eb01ba19c436985cd0eb220642dc89c90366167c2b28a8c80b3202c06e867108fe1e3c404880d0da6016440b8759103216e44e4863d0c7e06cc1f883f90b3e192c2b686db0dba08c459049c98b9a2a523acc5cd03861a342b885a70e76097c31b85db15191cee2e68cc080b3202c06e878f101220342df89c9102218fc12980591032070c2e58cce80b316fc338863d07f20fc431f82970ace324c2ce89b3190206cc0c58c2503760bcc39d82ad0eb2016405b83690a2e26c21adc6690cb6070c2e58a6481bb203c311835b1032196c33481c30b9603724e4c6710b7e106c4058809101a18f41f889c90db6192c34d869d0afe1c1464649c98a7a14e44e4435b8c3a188c40c81c30d1a172c2d340dd855e32d453240d588fe14dc06a87c902be037455f8817139212ec1ad8af38d221b3a55fc5cd06aa06a42cb435b86b619c43c78809101a14dc25d84c10d9e26545c7880513fe204c2898be305f62d74632854494f317342c649c98a86143428988130d1e121447f836506de291c40c496d8bf2095431f48f386aa17344e4435b8da21b2c27c8b8e81bb14dc369881b0df61a4c26986bd05da0b943f3880501b3098465640d5901e1b4c06a86fb008d035627e86cf0cc62e3c1a88023815e10ea003c80708fe203c67385370da6034c1bb80d91022008c0ac815d02be03740b180d50f9225b42cc89d510261a3c3bc8c450bd629e427e835b0d9e205c2e786a7171e17e400387e704c2013c4794a7990361bec2fe8af30fcd0d6e27e86cf171e0d6c0578a7892db203c3c78809101a20643468779100a25b4475881692db1a7c2e283f30ce22d741c18381068a1c9c2898be3088a1044625402387e611fc40785370da6008c40d86fb0a8e134c3e4804799ca302c558402381a611fc02388190d1a070c1f9880f0a6e008c2f588eb102e17e43f382610a8e12ec36786d10cca26543538b8f055e2ac41858b4891d7070c1ebc5c90ae227d2011c5c508fe1e3c404880d07ae0d941f9838106fa151c2a2863d00460eec288851718950f5e40c868d038617141f9880f0f1e20244068bfd102e151431e85170c3a188431385af184219a40338abe808f17141f9837713aa011c40940db86c216544d0857311d5011e209868f0b320dcc31185470a8a268c320850d0bd6094c22c80cb097614dc06d87c909a6206c3678691171e2b24179832d030e0d74023808107ad036e2cc880f0da61de44028b2f05e60cb41978c730df602bc0038a7906c2173a06cc5c507e60ddc23f8ce70a6e034c20d849f01b6204c34780d90b32268c1b985eb16a625e42a38545103612ec286896d089d2d4e1f9847f0b8a339c40380db10260364311864104a61a3c407815902be1f243bc880513b32d4c59740db88fe19c428989b101aa30ba06cc8190d1a070c1f98809101a10fc4ec836506da1d5c5fe8817068e03641c184c9097a036c3a885ed0aa12ff62e48bfc93b30e041be8021068e205c2e489d888fb182436540d988fa03642a348f58aca194447a8592854f19ac153845899e319a46774007927e06fc12f800703ad33be5588b0300c933b613f81bf062a0aba5c9cb93055d33ae27f86d099d3099c01581dc99cf0aec15c880299cb0cbc198825f18e527562dd862313a9338e0028c47002607742c9823f0ae2071a50cc09b14312c8e2db8b2299c30d042c94cdf87ea1512525c5b70ace292a66ec34511d1336e1598151055d036606c8a1499b31a4c36d4cd7816e2a6a66ac61f03d2176265bc3a9196d334e00481d499a317e40cc89b2986b30d421c426982be134c2a3407b83ae01ec1344ccf83ae001c0ed4ccd834207725e5cbcb088d332e0198359071d33260e182b2998f331c40d82db0ffd331e16f82e30fcd33162fe89b4996b099c5584a65855e076c01c8ab08ef309fc18182b1055e06fc65a826104ce01943bc814b14ca07e2483c36f15be241c2274cc38c462f8a660c033197f06a40ee4cbd878e101a65dc693159132e622e84cb0a261a4c35c85410c762f8a65bc3af0a0527ce35589f2996b31cc1964cb386de0e42658c655051532be17b8b2e995b0c0c1974cab8bea26ca654c67b0a2626c414d898a994f17d416b4ca58cf20e8a651c5f5131132861f483e70dcd325e13a82f70541324e2b385b30b3d31fe19e8339084d301601c81dc9803052c06743878b4e0e1c2d74bad814a124c21e44f589ea0a2a58dc4d908c501ee0eb807b03b12be604f80990f712b9e1758862959f1a4c5394aaf918e221c4578a1b103927ce13e82d4928f1f5c1d842ad928e0ab24eac3670cf6144c2ce864b0db5243e0a189d48b5b1a2c2e5836f0b5923e63088910909f0f941f383e90d0e2abc22c476387aa1d8a3c9c2e105891d9604f89c48dc7294c35c4551884a0466328857e807b00f408ac2bb0f59040626085110a8500f641c803d05ce1fac1308ca1121e045401d81190eca15442e5884b0ace04022a8c1db0dc6070c573410182020984311859f036615423b2c84d109e1d9437a89c2823316c42da81db0386212a08ac839192e211c4878ca3007a3284426883d022a286c4214115907a0b9c3f5884718021bd41f987930976045447c8119185e143456780c913e51e4e42387930a82)) (q (ReplayFast.packedGroup 6 0x222c6d686d30d6e2b1437d8537044e14240938c6f101d0dee31186710f6e0e2c44584790b8a1b4c35b8ac50df6215c0ac817d0fae026c26c84290846037c328837b0b390e2e6d686d30d6e2b1437d83e500c20f9c6d2838b10f2368c44d8733111e35d4066845087170f941f185cd071536966d686d30d6e2b1437d8483091e223c43c87331b4936b636986b7158a1bec42b88970bea36b440789b505ae0ba417584bb0fe61f5c130817d0256222c6abc04d1aad36be130812a9b5b225c2fa86931ada1ae444584d90fae36760d28bc69ac7069c4ee88411afa23f43eb4ac5958a203c6b18d9d1b5a224c6d78db198de225a6d7c693194536b642b8d9d07c60f9c0be83370abe098425d87f30bfa0b5a6cecd63158a203c3eb84d915220b5c17282ed0bea21043f98d9d112d2b166b1885707c60f9c0938ac5111e32e4449855f1b5605f43db87d7013a2c6a6d5c3e307ce060c2af4ac59ac6215c15b82bb10521edc3478ac50192122c4bb88930a9221026d4c5ef16b5358e6b1888a9b4f0adc4144da59b46226a6b9c4871ab9358e6b18d6d101d358e6b1888f08260a0415b88290d1e35cc6ba8d9f8f6e001c4494d638d26215c6cf889b1b46225c6b689db101e0ba417587f30fae09846368d631599368e1f283e90ae217242d285a90cbe20a45148d509b43069c6a84d9f8e6621e4311869307c60f9c5f18893091e156425d84f115221ae43eb85f50bfa0b9417588970fe621044078d9d83462772399c6230b7219c4349846b06ce2e3c2d18ac9016e06cc14f82f3055a20a2000c0010e66066a2d4c1c30b5101a603483829b370d9c2214d998bf61b025fcc0b117f1365e1a0858499f717ec26d86c087570eb41d583a519f60f9c1f48c7f06121bc26cac27d0cb20a4c1698d9380c60eb40d581f8983b09f41d58061075a30744ee810903562fce5f982d494c30f941f383e914c135ce1f283e71ae5364637c81830661363e0b0854481ab0abc06a82ac9b1b05d41964d8b82be150a562c3e507ce2b126c4c3e707d21a9434486f09b0f104c05584389b0b19345a84d838d561b3a6c0c27d147935fe05382949afb028c14a4d7b816e11226bcc2ed152135de13d829099431a3c5084add99422b726bac3e507ce120c6af4d7381921162689c1a11a2535c61758ace9adf068400582289adb02cc6b5c1a5052935a624388fe9acb02c45bf4ca187ca0f9c22d8d64909f0f941f383e90cde19c433986770cea228c44d8829111e1bb4650884f0cc20aa42d74d67868e16126b0c3e707d235826b2cac515a52b960c18ae49ac70eac1d683a505be33ec65688569ac30c3c3764d5f8d1e23fa6aec0ab17fd0e2e1aa838a9ab709ec4864ca18d1232826acc17d0abd2bb61f383e915d9355e057813294c31a2c5304d558df205f427b855e9aa71bd43764d51856e203a6a7c24f0ba53396605894b19c935361f9863c9a97049c42c4d4992a220426a3c3471049351615b882e9a8719ec4094781948e2d441b287809a8312345884d3f92aa201a112c225043e17ac0c885809a7b0adc4194d3b8d56244a69cc4f10ab534de56488189a6b17d42c2443586a213ec21a4d3386ae02bc21c4d318d960f443664d2f84fa0a3a696c4e709f22cda695c091163934a634e85110db618ec2a04d2788e6132c692cc390dc61604691c08d1a43064414a4d1f85c61aea4ebc30913ad347618282d09a37102c289867b08853466204842297b306945ec82949a2f170c68ac34708ee1542689c04d0451344636f82390db507de18281f705a5343e27d84e9166d34360f8821e8e57177c3954d0b82f2010c0994d0989760b5a683c5430a8a188425f873e9a0b133c36045098a12089a38dc71b0eb9340e309859495af041456b4d01806a03a25adc67d16b5239e02e88e689bb2dbc26e4c0f8d5e303a532c33b14c926fe34789be96031a245804c7f8d621ab43578cfa8b530f941f485a897c3132c5484b7986722de25b2cb6f16c92d6e5b08b5a96fb31fc5f049078d16241a48bcb7d122d13761ef84dc836f0ce40db4cdd86723372654c45d1951303e1d78c0e98970f84625473f87b61cfa478c01b11e1146e1ef851a894f1a8c2534b2187be2c825a9c67f16a52d260d48b4894cb0f7c5324cff8cce2fc2647c339191d146634e85188f1b1f543c649bf891a26fa67ec2e514e929262d98a4898e30b8c6384b0186422c02624c4751891037613180dc854f197c1534a518b6e2942665c5cd1995325e33e8c96943f1a3c50f4b678d3a2d9a5c8c46117211c9e00f872692e7016c4b94b138aea2c4a67dc84107612ea6206840f0e221d743b48369175133e6351865699ef029c67ac1a5052133ce60c8cf199060342660c355087132d630686ca991b0fcc2dd837c98cb016c01a80d101dd308640589d5102530161e1840491cf18d41b984010ac215640bd88e697e70c140fc82d8971f16ec1b38b539836111a003c2bb000d2d262e68359199632f42cb4abf83861a345fe4a9584ce30123e3c2670f8d24be1a384248eb30c0c13f82ae86b7094c32140dd83421f1a06ac68f180101662e5868d03860dbc1ad85ab04ce097c678400799ce2034404880f0ce2201c003880b01ba01642f580d510221d6440b85f90bee17b43f38261152a144c5328813148e1a3c40c835b8386172c1ad892e952b) (ReplayFast.packedGroup 6 0x254a4d6c6f51225142627d8508930f09fc4c3497d86ae10f24bdc67310c125d633a885a92bb19c4432494b914e13dc3ec4947816e25160d9893b85e60ab2487cc0105a9239e29289930dce239c42748fb89f22d0a1f2c41307c901860308ce480b3018402c48ed80c22ab2470c061121d036e03080da856b018415a477980c21de2451c06119dd011e0308046913f0184619453380c214ca44dc06118e5225e0308bce912701844e5488f80c22d121d8c0610761222e0308a4490f301844ae486980c22ac242bc0611289213e0308aaa908301844bd482980c224ea407c06112e9092e030824a8fe7018447d47d780c225f23dbc06113591dd6030894a80cb0184032473d8c8e132c470435380660d4c6594733825204cc257810a8b5317d42c0455790c60ba43f64509815e0d761ae843c89372b9c3e74499868210f21f4c5ed122901f603e808303b50f9e16f89da87cb121446943e389761b3a1dbc3af09ce0e2a1d6c835105613f43e543ab8a860edc2a2438b915a1f8c27d84e917410c9627e84e709f2251a15fc0b7031f09fc159406180c2063c44f884f0ce2228c37a8856844f09ec514406180c2215a112c367191907b6347827f1421077e31085d880c3077c03088a3061e089a031c3f9170501860ef82f300c601843698225111e0afc407838b10820c94597889b0386298406481ec8717077c36982bf101e0c0c6d342bf80c601846ad8325051306944ee422583be0bcc112838b10520c0c4208b2f11361a342d482890b96225c43c82bf1ab6203a15fc18f113e0f9c1f18d550fae1be415d8c770f6e0afc44543a5813e108a1c5c2250716063c44f83e707c635543eb86f904062b946d5880f092212ec1f24225887e077c179889315a62ccc4c58513108219341818445105202f411287b683bf063c44f81df0cbe0fa445183ab0f6e0e9437c8893121a001a1d2c7b70cb2197c0c7889f0d9612641d683a5145230ac30c43ab87d2228c0ef818f113e0eac347868d111e226c6c886230b72224c56e851317c6192c326859f088a06cc05b82ac87d3063c44f83e707d2354a1f2c76511150f66388875c87570894414437b82ea2bc20efc1df044f20a41d58225856e203c101c1a51afd077e0c7889f1b12228c0ef889b0b72188c10186650d220abc5a881b31926168c44b8225145212643db4203831e227c6c488a303be226c31185b907ca0f9c10181b31926167c2d188970c962d4411287b7044e0a9c5148498844f0f941f1888f06ce332c43c422583be226c0c7889f1b12228c112888f0a260d9c44988790df21254572422587ca0f9c06482a70561080e0c7889f1b12228c0ef889b0c4616e41f28063075a0f8c3ac82af03fa09ec4078203112e332c0d48879031e227c11282530c7e19042f583f30d961be44494225831e227c6c488a303aa0cbc01786f91b3d080e2b38cd10fe609840d08225000607520efc3e507d2070c15786690b5d063e11382031116215c0c7869909360f643db86bd13b61aec05281750976225c2f585fd0fe609840d18af1044204b417981df01e60b1a0c7c227031e228c1f383e9108223b4414837b1aa10eae414838b85721eda1bdc2030716222a113c2271126063c45188570fae0dec67e87b710820eac15d865f101e27746c989d68937080c445869907b2276c35d88970bd617f43f981a317f2126615d880e87b3080c44582df101e0e2e0588d6a86f7089c449818f1146215c1f383a507d21f5c67e884118fe23b44148c1d1aa1089e101888b031e228c42b86f7044e1edc15fc49115c9089e0c788a310ae358415c88288407063c4518857057e080c0c788a310ae018432c86890d0e223c2058461044e210457686f711262954046837b0f6e0e2c3eb809f183a203a1c5c17501a203aa1bdc18f11461a1c44784610816215c113884115da1bdc4498a55011a0c246248d95101d080e20d818f1146215c101822710820eac57686870dee126215fc22707550a261f283e91ae9089e34c88fd0fae089c35c8a630bea36c44074227831e228c42b83e307ce12ec26588930dee3562101c18f1146215c10188970bea089c44d868507561a644c486b9112612ec37b8daa844f080c44b845b0bea32ac528819110f2125444984cb0d821b8c0468289052a203a101c203044e358c40742279126132c20d818f1146215c1f383e914c621041d588ed0cb61a1c414888f092e368456385cd19c1080e0c788a310ae1bdc6b18dab024e203a0c7c8570d6e0f8c1f386d3158a1bec6d6818f0306080c40782271116049c2ad848b092a223c43c8733113617242d48da6844f080c40788570da61adc56286fb031e060c29b83e307ce124469c82270fae12ec5714203831e36b436986b7158a1bec0d38203111612446ae4203831e358c6d641ed85761eda0c7c3e51b5a0f8c665838b111636b436986b7158a1bec29b86710d2621a41ec88790b8a2ee41bd8557093610fc28484c31b46226c3118ac916a2050428e87750e7a1d4462685ef0ada18fc2ec859f04620afc101818f03d9368e1f283e91b4514266d6869310ae1ae42f585fd0fe60984095880f1ade2f6a1bdc7b70716222c36986b7158a1bec42b850902fa1f5c04d84d906f6118c447437b871614246d683e507ce0fa422880b706f6226c6d1c68b1aeb15c42e485a48a13)))) (q (q (q (ReplayFast.packedGroup 6 0x116c40382f90a1a144c42d868f0192121c246885906e61164335840915a20e9217cc97510c2116c17c80b70192216c31488590926318442946299722216a17cc80712ea218422d86290f9e0be442d895f10b2124c42985bd06ce2516221864d0ca21b7c4a285a092bf216c22d88ea85f3121c17c88588c5325d4430845b0c522164243849312be216c42988390b7a0d9c59982f3055a06cc6344629900e25d443082f910b626f417982ad037e2b7217cc97510c21e5442a845b091a214c4c282f303da0ab441c81bf0d3e0bec17c86db0c522b743e784cd013e239c5be4add805e028456b80e902ce01924c2c975091a0dcc347845b0dbe2ac434f8839130a0e963e784cd0749261613f8ad092bf029456b898512be0c5c032495f95ae257c508437f86ce0dfa56bc03502e603a2568c0a10e35284650882ac958b188c3704ab1881219345cf84588e370324347871b15c1289e0468d1908b1285619d833d10da144c2214a13899a1d924facbe30b36195a4ebc3670fa526fe00d801f08910c5618a82ad048a0b4a399c733029a04a24bac975034a1a340e18beb01c635da4cec513172125d622d880710ca21744ba87cf133a0afa475c4cd013e28aa15fc85b0a26070c34688eb0c9a1a7c22282bf107126760e1868d0192121c24682b310b2214c4f68993899a027c50a885e92eb2174432899310b625d441c869f11d525d642e88651326216c28981c30d1a09fc0c782af016e0bcc37f897509262e4442c499383861a340648487091a3584159885910a627b4050802f10be03a442b81d50322068458c87ec92f7214c1b885c317fa217a4bac85b10ba125c69d89eb10c523ae28981c30d1a262c36d82f30c3a0abc334874c91cf058466f484f87ba2c923f9c34715de28523dbc6ab0d951c6e073871a8e7b105456b471b82e6092a228c1c51a8620720e2c66f057619cc33b81c5158a284c3e0883301921cf445e8525091611441b987b711ce1bdc38d47b78a4a032424584530cc61bcc6008993049e1fcc427473d838a2b14339867710660aec3e080c914261914337871b061e343c158884b0cca19ac4fa88ab1292273437a8d7511911c6e0e2897a8a170324243850506e60f0e01d8c86838b19dc15d866f038a142c38d8ad10f56149424583c30e7a1bdc0c18b0b0ac20f1460484048e7b19dc410871b8a16071433781c30e36149439e80c9091631ea39ec66f038a142c38d852513c61bdc57f471b8a16071433a82bb0cde1eec4ba830f0dee35844ef80c519c1142e33b873d0cde071456882bb0f560f0c28588310f6e20bc38d88350c8a34e42fa86bb15623072285c677038a1cf415d87ab0e3620d43db85c90ae2142c6a689bf105e23ac4ce882a937f0b7c4df8309103d26fe1748af10fd123ae33b873d15a20aec3d58487082635723dbc67710421cf64eb871b038a0aec32281c30e7a0c3c15680c911d61f0c3df87b713b51cf60e189d70e3619bc4f180c9056619ac4f689bf13ea2174431885f10a61cf442c49d78e36071433a86450cde22dc0e18975061e1d641578b4513da276c459471b8cee1c6c33781c515a20aec3d586a510421bd46458d4d139a0c4c4768336939b277c4e5cd550dd50f0e246836f0076172c3918b1307260f0c59b852b13991c6e0e28b831396071433a8673057619bc4ba80c913ae070c159866b137e27b44fa838b10b22174429885f08e60d1c427806707e61c6a4fac0c9090e30624f6c669038627d24ebc9cb12ea03246b049cb838a19d415d866f0f761ebc37a830f14f623ac02c87a70f7e272c3d985f9033228743dc471b86fa0e0c1b6871b00492676322899c8f6f0c3c16f82eb05d21eb43d287a70d6227b44f28501133e0ec408187b71136222c09589d70f71257600985929283249c36586cd0c121fa456e82e70f95071633a86710576289c3e288b9019225744328d4d038a25024aec67105761f1433a88b9144e0324337895d038635646b08869006a32546804d7585be26726b1c6f9111d35860e182ac9abb0d844e34d5983860ad26aac52f00c9354e0e182b503b535461b081af0b2935360bf816d00c934e641888250e7a20aa687c0c912ed33be01b80f092df068c4b74991890e2642672c0eb01e2031c01a806499c3070c65980650cd2317e318874c955313f462f48e78192122c292845108a6104c33188e68fe71fcc5544ccf8c221652659c84f101d32ae0d48043002d062602e81888e7b11c439e4c9399261174238887c99272294232887a805300a40784c77806e31da63fc03700c931de0b980f098e71f1433e87aa989300bc0e182ad155a311c42b80e893eb17244fa4c33805e27c407688571929307617587ca95ff070c1878aff0dd5300635286f30dcd1d362d7874d0b4d2fe62e2837c979f023421e4ae585022b925c1c6f50d4a270a5a2c8b705be2112576c5c51a992b964318bc510712b7627584ff166d2b4e41c82dd0f9d2b1e3048594958b19cc33a88b495630b7c174881f0fd202bc13081a1009a087c0fa81f11a1e226c09949cb83860c3c15682af0cca104c37a89cb0dd614ac2268a5517e12ab60e18cce870b10dc1c2843a95571724530c571139d295627c83b0948b12ec385438b8b8a16fc440432588360c941c54a11837e019221ac413090a10d24ebc0af09f6342a4e5c6ad0c5a) (ReplayFast.packedGroup 6 0x1dae3a9876a9c33144c2244a7786c229da6f6c6891bd9385e0c6838e841b08343204ddb8c3e376a395c7750e55010e02187329a3b226c0f88d1c9c2b183c1d84e1389fa1b42708c0a513c5383e2f58d829c1b0e9c1d78618818311842058b91088603041ec4e0b888a110c061884e98471b6c370823118451fce1a384710b86285c04b82770fe5382630189e899e333c40764c5f8382317a703c0b11c0b1a041474e038d32276a700c8630fda0b8c41c4c638d7a1b0434c8c629bff05140674dfd90c61fb441c885f1bf70b8c30188e49bf306046a680e29bef19d41b385bd0b4135de13d82ae991b182c6bb48678bea22a219dc33b0672219c646887298b3289434b8c5884ef132425e841f04ed30e661c85809beb12c429a4b1b81362c6a6f9c85700f2076a6f8c7f910fe22ec6f7c199143936162648d849bdb0c641574deb92d6183c4b84de98b72167a6f3c6e90d9a12b46a1cd310d96176c1d845e59a860ec2124c5e5049218d26f2c40d08451e6e446879a923719d4614486d8966246a3cdc86d0f3624526f1c5e517ed366626a8d989b631a5c6d84de196c21a4c44e42778fa2160a0f2c27703ca26ba6eec6b31bb9377e6ef80a31ad5377e14487cc9783130c5e0490988d224226eec5df05b1376e2b6859c9bb306cc6524019803e00641c04dd7894610442214dd58b9a02a45f34dd3815225f26e8c3611b9f02a421e4dcd8c4616ec2ce4dcb815200a26e4c0b109fa10dc6e2c66b051d266e053899a9ab30d044914d53803e00742d04cc9916e03243e14c7b90761a7c5c04a7186720cfc63d88708bcf1a3466445778bce15da0c5c19f14e100060c5800082330d242fb8118980330044014d1b8b9237124f7c1c30d1a198433289ef0e99191e20586468fe711c43f94d0f8d1a354a66ac5f119a932ce22e8d1a983b1a2465947238b961c8a5d4c68f1a1d26b635289ac8c8f191c5d44b9f983a2e7a4e6c6871399062633c8188985b19e461647d1867e1f42624c5c918912e3e33f8b8e99ab1a8466a4ce38352338a18ac27f062932ae3468d58805700ac6554723891a1c8a1a9c5cb06a5117e33f845e909f007c42749ab84fe26aa609c4931825292e33f8a4a9a0305fc6804cf58a6e33d24c3c689130d0ede20d83b69b8f02b46974dc58ae225ba6e1c7a91b4e1e9a6e0cb3f0d9d180626a86010d7136fe34789ee9b7b184c3058b3c9b7717742bb4db986720cfc2bf44278ef6147208cc119084d36de6b0885701dd36d60cf8d7c9b670cec19f859c88bf102c22f8d9a9b63130c35e4dad928a16f41b386d90b45279e12289e6946b1a3451a4dab815a1f8a6cfc4ff1b3d369e13d8c2a9b4b038c4f14da3846a167a6d0c6151685367e30786ce9b2b18446184d938d561b326c8c7530695362630681f5044136161a484289af713241f885469aef15cc2c74d559846245462585690bb1350e27f8d398c2a1b3a686c69d0a221b7a4e0c33d067221ac4e087b0877f0eec1df4cf588fe2b6c3dc4cf38cc623aa670c0a717b5337e0178cf2985b188c6164ac78ae62b1a034c0690a89305e20a8c168fa71f4c3ed49d5905a27544124bef97de309a64ac821190f0adc6304c7b8b7e160a634c4730b861fca071c0e318c3080c4034bd1812e2f4260ec3e107be1b82071c2b701c6208260cc25b1a19300613e8cf697fb144c23286488a1319ac331841505a614240fa83b0829b0b4c0a682d88b2f0d642cb41898c4606225f5c34706f92e7e6258c230db92d1637086df0d3a312a58ec097163905360a68108963f029c5ab4aef86ca168252ac015072128be2738a54930b0234697495f82b230ba475c36108750f661ec836a8e371a4c5dc8c4a877f0efc2c2453380de1c6a071c0e310c90f0e00a843881c7038c15fc27b19ed06262cf864b16a1038e42e80e303120afc4318807078626143e743c390c21a4c0718a2f12bd06260718189057f2d1442d8467057d062640380e310c2062442d85330f9e144c233894510a623ac42c83c3016e299e6c284448a67144c233894510a600ec29980b71722111442c840914cd25162de8367128914ce05080ec83132184071868f0a6628bc1b9868f0192038c01d80ef031206cc299836515de2c7c42f49698b9206a44b44b45838603246198d60964b00ec591c3550b9a0e42533c0a514cd2c7e2b38b0b8b6a16820c4c18f03120ab257fc03b0b9a0d641c84aef807603240778aff15de062257fc03b019203bc15882ad0cd606fc22988d50e752bbe01d80c901de07b442b873a945f028451749459af62512568c40908851f4e3f089d50fa514ce064853291f7139c47d4ac59ae2218a558c13d088928be34780c90a6603b40188372930b126c56749758a2611124afccc310b51c6e039854481c7038c432432399a220020c4c14703120c8a314c02f15ba096c0d083a5837e075217cc69f0db9038e42e82f904f60e940718cf4874b25d443082f908b60e9442d85130c52124c42c840b0e3602340518a2f0f9d1c6e24988590076144c22d80e902b21c6c58f87ce8e3700ec0748ad702ce28441798ac48c53216c13d845b10a6125c1b380ab0522069c42f8443164619340d9893b0dbd0e964ba827b08b61a3c243848d056221641b9885305e60e943e784cd1562108c210808d068e266c42f43a584f6028c38d42f992ea)) (q (ReplayFast.packedGroup 6 0x206401582bb056e1f04419850b06ea22d423382cd11062ae41f98549004200d41c1886906821a0421d87638cba203a2a4c3610352005c4e98ac708760ec4333876281cf35340738948859b124c59240b58056106c05a82cd0fc1052e096832d029623b2166c5371c9a206415d82b70f822184419817500a20b3401d8035092e21a4075853b818a23b46c642cd80a205d407480f1018a125c47685cd197d02d672688190056133404f886105760adc3e088331c82014606489491a9a2b82015ce4d1cce00ac02885b110c2234455c81a304c20b3405a853980760772166c051005623440d18e671156393440c88610b6236544648daf059a347442542cd9c9a152440c405180a2232c72688191cce22ac16687e1016a284c43088b50a7233ac42545399c9a206467e88c9170634f2212c6c510c20b3e37a86cc80a3399c45584730a7601442a384cd0fc20b3672682cd1031048e7268819056e285c419834711060aec3e08175156501467338e4d1032071429b86d31b4a00ac455847300a214ec09188c9084a144c45a808d169a226443987a107f214e42148b1d06820b3c4258b5d0e7e1c3c4ca88c30c22068c4d0499598f22d3a167ce4d10320adc4198ba91979048e45584731af6393440c81c50a6e1b4c6d2808d169a21cc3d086b7099606743718a6312f21bec73682cf109636a409189e5106514ee726881905761f047358e67115611cc0468e4d10320714212853b0852294c0ac80510a6e1b4c6d28b4d005605847268819038a07fc44c88730f422bc417986dd0c4e312c3a083bd165110960288e671c9a20640e288ab08e602345a6889910e61e845ba84250a7e058c3e080a102c21f8229fcc4b0db6308c529853f0c81109673388ab08e6393440c81c516ea01440468b4d113221cc3d085430a8a132c1fc88c9172e312c2f58af30db501467338e4d103222ac239851700a21f84166c0a1197901462668e428057399c45584731c9a023429b8819038a226443987fd059a00ac5a68425109621844ca8e7911921bd44658a6d16ca0aec3e080510a2e2dd45d587510d362d7a5d5ce4d10321d5c1b58cb31ce501463d088731132393440c82bb0f8211cc0e28b4d00a22e5c2898e72972f2dd45cb405180a22eaa5cbcc4b184618fa5b2c3f308e6393440c8b4d113221cc3d086430c7a094c12a825716ca145c6178159065a0c0c69e4b658c422df42648c4a884b399c45584731c9a023440c81c500562d3416687fd113221cc3d0826f05b6282c1458a0d10c20aec15b8191032623243e088330dea232c34f8b5d05f62d941b98883172e15943288423084a13341a087e10b2a05d473185eb065a094c5944b9787e6393440c826f038a226443987a104f2195c38888ef0812102c3ae870f116a0db4064868f070211642868c6a96cb15e45a683770b9a2d9412b8b290bd630c2015ce671156393404688190b6221844688ab905760adc3e08833007600ac49f87e11a9a13345cb4e799c9a206473bc4cb153139d62658a92859b1ff44308e4d1032399c45582cd109632f4726881900c21f845098e73916a33ae15b8ba910650b3673388ab1c9a206416d82cd141a232418386cc972f3904552c48d15490b3672688191cce22ac16d82cd141a2322505ce4d10320b6c1378a0b11850b367268819011a09bc73388ab05b60a2c0c881991186183c67586c90fc219845cb8924824702d468e81030246222c00882cd0665347608e8d1c9ce30cdc19882650ee939be72688190d9a364c36883071096185416d87fc9cdb393440c82eb1cd702843f04e6989263752361c8cb0d861bd44a94e67815239963e08e4d057620624e5c6871082272a731c2f30616262c45a80c915b939861818d8c9cbf00bc65f4e5d8826121c21b42c984de0b2272dc5f50dc5396639f85469caf1a5c25f86b892331a7c48c4e558ffa2f761718bdc9a0f1b646834da98d260fe46d44ddd852a0a34334895c860f1aa435383b0824b09f46978307024a37745f94e538bea1542726cd5b10660ae47264e5185da276a727c6990d26212c18488ca9c9b080c3e04e4b84fa28a2724c4d9194d391e17689b49c8b1a1c3744e4382b6150a51dc4cd147539064e288b4842f085c11e81f89c7f0cdc198830d11d938f626c89c49c77232417482eb10c21ff43f0817d09e2355a60cc6f90da1280668e812e859f0ba417582df10c21ff43f0884b1c76068402782611402306410f83d111360b3c0974e3b8d6a1acc1d84cbd85761f02015c5b10a6e00aa5a4c35509fa2eb2015c03b06b202840d4802b0b2e32f45a48395091a0dd271ccb4706c2274c1d84e37936a0bb417187e110961de40be83030cb226ae19689ab11d917062fa85c10afd0f66222844301720f6271ac4fb06a22eb2719c50d0c9138c6230891a9c5f155c716c0a1009a04ca715c03b0b960762503c571140d165e2e6859683bf1a7c0f481de947312cc51c4e29838a09bc34f865699d306a46744e2789a6386a0f0c337065e05fc3ba40f78d3e0b144d780f701f20782712c105009a04c2711c81b05ca1f22710c1c50cea204a495c1991255387e2b385b30afd36866d087ec94cf19ec5334a7f8cd6102453f82b297871a7c5e14e1d8c26182c5a1444b88960dc2689c5eb1a2536863068da09c3717f434ac2ed0d8117ce34a85f30d71) (ReplayFast.packedGroup 6 0xd767268819024e0ba417587fd06ba1f8204ec3bf1cca00ac45e88610df2153c4648e6d01390efe726881910c200ac45e8e65092222ac0c183bf119236bc3fe82b7106617f471b86bb11961a4437b89c2877f00ac45e8e651c9a206415b8833092222ac43081830df20eec425826f008e1f8404f828b005622f47328e4d10320adc41988610306358c3fe81991186393440c802b117a399415b883310c2060c6b187fd0326064424888ab0df2011c3f0809f0776212c24588b50816116c4918341158e0efc19a88ed0486031436182ad1c52073c47a43bf9c9a20641378861113221cc3d082f3061e21a4465806701ed0eee0f083310737099c3ba435d805622f47328861030638b2183c0a906b909c634c8bdc84572fdc06a405185d23312015ce4d103232f472688191a7a00ac25d8e4d10322264439886100a2232409388ab0a160dd445a846704560b344418ab907e6298c2a3877f1096056457b87fc845700ac25d8e4d1032230c46885f518720a0c360405190c201445c188ca80a3393440c886100a2220c0a688b508ce00ac25d81c510e61e84289822b016e2e4445584fd09f2139c3f083b10ba211142a085430c9a10440ad8d110e7d08ae430814d116a00ec01584bb1292353407480ef011a10cc4e288aa829b00ec0648aa512923532028c861005612ec1bb83f308f60dcc2a0850d0296232c28988b50a0a0324028868f144e22aa0a5c6890d4a0c3c37a86ea8277119c4ba40f38d562bdc4cf8d4c81c70ebc0a686690bd2353c2e982d100be278205ac30304fe0b4a04ece4d10320bac16f82e90fc2212c3fe8175150a04b43ba810311160cb2015c02b04561f8404e847f08ce11ec3e088b51106048c430409d84561f8405a88d11186393440c802b013a22ac07180f3119204ec15d82b7050e1f0443088330b0a16040ba89ad0682192c46586810876398c32e814b056104ee07988c9013a22ac11587e10bd604ec352890481e702d44688e4d1032230c07185f5050a0a1c4f440e39c9a206405a88d104561f84461853701c61adc43082bb056e1f04419817501e61ff417481991c1103ce130894c81c70274455822b0fc2232407188cb135a2182071c09d115603cc7268819038a02d4468822b0fc2230c01585370da604ec071834113a610ec204865d0cc6104c45a8513088a02dc13887fd1416212c15b8d3b106625dc37f42718bca1834482413b84561f8405a88c3005614dc2f585f90ffa360c70989050dfe0c1c354804f026604c40b4810a81c7393440c81c5113221cc3d08585179a15fc0cc81970c9619443fe80e307e60e0c321863d00d608cc5908c2f16c61d02071c6d30a6e393440c81c510e61e844418a69116a144c4c583d905e61f041bd80e281e702744558e4d1032071405a88d104561f84461802b11321e841d983f10bee190c31e823301e6133c1df83bb1192066418387fd120a18341d88e25182e212c43089ad11960bec3a0806b0a660e0c2898883090a22d2079c0b5118617dc46883f10c8618f4119839b013a22ac11587e1005622643d085410a8e04ec03787130f0618ac28986d5116a1c9c35c84131192263c21d848506820df4441409d816a2344461809d01e6132408c40f39c9a206405a88c311a208ac3f083e91192109404e80f3032e2d3444c88730f4209c42a88bd10e1109c611587e11192393440c81c50a6e1b4c6d28191016a230c0cc87fd04c228dc01583470af6220c138860d076238944258e290576102c3e08123116909c611587e1146e0c1c367412382ea00ec24680f081e7393440c81c5169a14dc3698da5113221cc50b8b59068e1d5c1b58123196622d204ece4d103202d446188d107d2232411587e1084a071429b86d31b4a00ac44c88730f42027404b87c102ea04b409980f316ce14fc5a7841d04ee10841a488e90fa209c42c08b870cad14fe4618e4d1032066402687fc87d3132c2fa8a7d07d1109621288ca87d3132c72d422b816a23444618e4d103200ac2a488c911d622ac23984cd013e218458e89c514362d342118119116a220c20483e911961b1465e88c311a2152446486f51c9a2064246822b0a86143449880c91a7908ae24688c31c9a206444c88730f4205640ad81610a7a08ac67789ca8a7b1c3c4ca891487d311cc7268819013e13340e284230812286c44189c5116a04645a68a53113221cc3d082bb0f82123453b815b02c214fc625853d0c821b7431e823107d129de72688190a86143415b88330d1e2b0a475ce4d103232f47268819038a02d4468802b118615244648e5d116a119c44c88730f4223ac249888307e6218415b883314ea232c35286f514da2bac4a94a7587e632445fe851309a21514473815b1896308c32042cf8d4a0b3a475c0b511a200ac4618549119210f45848c170682393440c8a6d0b0a06643fe86cf0c1a18541d845499c9a327c40c40b59c9a20642a488c914ee1f8417580b514ea212a05ac549119229dc05a88ab005633cc47587e10cce19ac20a8e270ffa05340fa83b106c206bc6814a77816a22ac726881914ee0d545d68cbc94ef21842a488c9016a22ac7268819005614dc44c887311062ae41f9877f14ee1ff23bfc5fd0c8618f412a82e91cae31344da86c1099e1d443bf4a779aae05d453b45498a922182559c1a3199d152605a88ab1c9a))) (q (q (ReplayFast.packedGroup 6 0x211c45f8df6925b03cc5d48aa291c3239442348bf836609fc6f6489f8352375243cc0f30bfa0ba44da88c0885b0d545f3842d0875086643c888b0432040c500415582aa0cc23ebc6690b5d1b0e13d899a860f121436141f3841e1612079c30703e603cc053881483e707cc41782b90f790c1e0798d6b102907ce0798d5b102903ce45f80f303e61fe418384e7082a0aec3de87d7117606642df85f91b2e290a3ebc36114850c1e18382a68f3b0d0421845058d5632b418189e50662097c4704433945e2fc2183c1f3117e03cc3fc830706820d8445d8431833224b21e7c8b110fe236449d43078ff221741e7830687b3182447943cf9a8a0f3c21980e708620cb447680c507b203a2218c4fd0fba0b9c3ce886f11220bcc187830310d22304423806704de079407b43cf879e271a215c8ed06590f3e335865d085610c41e780f1006a112e434880e879f19743358d4d02fe0c2c407430790ba071418382b7105e0f3c217c4931ba50f3e5218dcf08262364201887f0cd610bc07388b1005e03a406288ed0a62052c460893b0eca070c4db800d0f8d0c1e42e81c50752290c333866b0cba104c18380a9005e124c43f844b1a8a116c45880e701d20314298814b118224ec3b281c300ba18dc2d741f390ba22fc079826103e628bc15385050cc61aa41d88615079e35bc21d43cf84c20f3c00a82288a0b21740f98a2f0d9e18541d881a11a8a1b3c2f58b6b04c2141405489d28a0b22ec1a08e1f038631f20f9c85d0c1a098415b82bb105e1ef40f98af110d20684022822883e709846a681f30342088226ecc8906e61412079c0f310b903360668151028a0cca165c77505a903ce15d80f3114e22fc3de82cb11da097c3eb882f008e18e445e830d018a0ab444f84dd1181227e35289530c66253465b89668faf0b2c476816d0776211c13387d7113d0b2e1658d44913f23044f689e685970784423826f18da1f7416588a7013e227c19a82f3061e230459789e6913f35344a481bf01ca07540c8828a8c7318e40a68ae885970b740f0884683df227c44740ff84de027c04b81ef01fe0b2a079c0f3054f0aec3de40f39a8a217445f892113ce229c0e282a7116218e4205893b10fe00ec26e896f03b6173445d856719a238a43fc80f3108d25be19388ed0a77031415644dd838a0a9c458893b10fe00ec20586230b7222fc0d981bf194a167c0c48d4d11761594325856d0b9a2b244b782f30ff214ec26e82e713dd14ee046809f01d214ec3ee49ef8ca60a2c0c888f49277188c2dc8367188224ea153cba9029a032442383730d3e2cbc5a882f30a1a328415382ac93db188c0e28bc293cf217445389ed1a8a22ac0e188bd113200bc2e581d50342279a4f6c85d114e0adc41787650d1a070c0bf8035056621cc06485c90b9622c424b88bb10fe03c41a38bd293cf22ec3fc85f91be125960e1896493c3031403249d1956e0aba4e5cbd10fa1270e0558e5c933f05d44f38d4c932b39c40f0816d11151bbe13386ee81ef0b8407b498f8a2e2d8c2a1497b890a113a49dc3670b7a188c5c780b7127630b24bac4d9013e0bac52d828a8d7f294c35f459984920b4a071c59901c5090e2cc82428aef16642bb42498b320922015ca61005525c662f802a92d3281c01549659c5600aa4a6c59916750cee2cc833a927337ac01549319b6e00aa485c9ef0055241e2cc8dba8bcf179c01548eb946a00aa468cabf0055232e68d802a8fa716643e948c992f600aa461c969005522f6655802a916b242c01548ab93da00aa44ccaad0055224e6b0802a91072aac01547238e4600aa439cd0f00552186624802a8e9b1d34015435386a600aa1ebc3d70055016602c802a9097166469b4833920e00aa2d6c5ad00550e1e1c3802a9033322c01547fd8b32303a3f0cadf00551f06595802a8f4325c4015477f968200aa3b3cbed00551d96449802a8e132c4c01545918b2200aa362c9d100551b0e4b2802a83830704015436f86de00aa318c631005518b6316802a8387070c01546858d0a00aa345c68b005517262e4802a8b97172c015468d8d1a00aa2e3c5c7005518d62cc87668c67166431a41c78b32071a2d7c5af0055169e2d3802a8b5716ac01545a58b4a00aa2f4c5990c6517962cc88d08aeb15d401545718ae200aa1bac59906e9173e2cc85ce86e716641b945d384fa24e22bdc4c31bc9153e35486cc880b1bb4342824887930f24202454989962c1a29fce57122d142e2df8640884b058c2a3435d8bea18f204ec4bb138900ae01588bd10c2027437c8e650306393440c82b71c7e20ca04ec35d11563994054802b117a21847328183013a0efe01780f086bb232401588bd1cca21840c18e4d10320efc425835d0ffa2bdc69e435d805622f44308e65030602747268819024e1094285853f11960d74662453f8dee14a42ae450b91da2182212c02b117a399443081831c9a206409587fd0bfa0d7401588bd1cca21840c186bb136a393c58688ca877f1a641df8e5487b3073415643bf9c9a206401588bd1cca21840c18dae86bb00ac45e8e4d10320efc4648e3b06ba22aa1dfc02b117a218437c8e6f005622f44308e651c9a206427b87e105ce0b743fe884b01e634f204ece65005622f472688190916124445a88ab077e02741ae88c907b212ec27b87650fc10f661ae8e6f1191) (ReplayFast.packedGroup 6 0x15c02a805307be0f8422d8919128a222423c84610f6a1e6c0c1868b06620bcc25884f309c60ec435386cb0bb61b8445085250dcd12c636685630aba12c43538a2d07612516219891f89de1b3248cc45b073e0e741cb805700aa014c48c48c18e6620341cf839d072e015c02a80530df2230422d891988fe119c23987b50f362224055841307860a52460c733101a1be431d88c091c31ccc406839f073a0e5c02b805500a616fc5d788d9834e15c443c48c196ee19c434185eb105e1b3a341c671073e0e741cb805700aa014c1ef83e10db62ecc34f85bf107e392c5d740c18d06030245fc6791b591db62fa876c917719e44a248b18cf224ea453c6831c151fce26d87f287cf1a641f3489f8926227a448c67f1b3519ee33d8e1890ff17e46f7486f8cf23732377c17f0ddd217633e8bc2908f19f448c4433891e10ca39ec4e90e791c0602e8df88a6f13bc4a544978a6e125a24fc537093d061e29b81868a0f14dc28345038a6e140a24ec53709391bfe29b86fe8ac314dc38044078a6e101a201c537080514c629b853081e71584079455b8ab603ca2afc55f01e515762ae80f28ab3156407945638ac603ca0c0c18101e506160c280f282d705ac079416f82de03ca0b8c17101e5148629080f289cb139407944e389c603ca2a9c55301e5138627080f28307060c0794483890603ca245c48b01e5122624480f2892b1254079454d8a9a03ca1ffc3ff01e515562aa80f288031004079454b8a9603ca293c52701e514a629480f28a47148c07945258a4a03ca276c4ed01e513ce27980f287fb0ff407944f189e203ca0bdc17b01e513de27b80f28923124407944ef89de03ca379c6f301e51bde37b80f282fb05f407946f98df203ca247c48f01e520be1ef83e10d221a9436d88a0902b11cc5db47f998522222399c8550e661ef615d87b48f4316fc31e4733898e136c43b85cb117e0adc41344338cc61a9c21945ab8d160dbc2d544db90aa136c07982bb0f6a1fe444e89590fe21ef444484770b8a131c1ee83db0e6617ac2fc88950b920df41a087a08ff3215426d80f305761ed40c187bd11121ccc6d785fd0fe11ef63de87dd8bd61cca3dec8550b8a136c07984c717661ef444a85c906c21e823dec5f5113a13bc60c46fb834625a226dc1c509b60f8e23d83df07b61ccc2f58de116c2150434883e289b711ec1ee83db09b60d045fc44db898e136c37d88948e6717145d944db914211ec1ef83e107b6170c2a0863d097617ac2fa84da8df717242b883e107b616342f585c50c791b0e2658bb68c7712ec5db463987be0f8466c45b787ba0f6c2db8bea8a13110c32883ce89b722745bb8966898f136c45084c70ace22543288565038a0aec15b87b5104e2154344830f0a12178c0d4887910ee18e407981830a5223b458746398b720f7c1f083dd08f6366c2d1888d03660324156450990aa0aec3da84db11420adc413830f098e194432581c50dee1bd4079889d0a1222340f684dd107e35d4444450987be0f74233844289b7131c32583df07c2071436d44c7838a16e41e7c3dd07c216721bfc50917e10a9e1a08d34835f06bc64640f381e60a9c3de82bb11c22052153c0f30fba0a9c6da88151a8a217407987dd054e0dfc0ba8e610e660cb21bfc2a704c22172131c26304b60192079c82f123e0a9c07986b710ba098450088bb0346281c1bf83cf03aa00d443486fb06690f3e079837f118220bc48f82a710ba098450088bb0346281c3fc81c30d8620546d788a71cd213741e7437f923e20bc42e82a704c2280445d81a3140e1fe40798639112221bc46c86c3102a267c42386991b5e229c734887f0b8a1af426d84c70d7631342f58a2512d21d4c26e834f11620dfc1b3802106fa075431d8c40940f35340df8a091291267e187899e9403247c079882f054e098450088c1061e23644ed8699108e267e13f8987133e2bda46cc82f054e03cc17588d8940303cc35b86d319361bec1728cad108d267e4cf8dec905f247c153882f056e2c7c40a491f8f7a247c15c882e923f1ef415382bb11b3369c40a4639854e18e440a88d90f7a0ae46d3882e91b32c7c153463988b618e445382bb056e1ef442e882f1402137446c8375007602a41ab8dd30052247c1c64a0188b6280449688d89403070c0648c33055918e620d82b715b6217431c882e93371a2c1b7845491c30a9c5dd8b568e670284026873286ff21fc2de88b111b20dfa3fcc1c50ce619d433b8815116220bc13d80c90bcd088e4fe82228eb31a343ac46bf8c060bb426c86be8ed70ed41a5876b07f50a9e1538815034a1fe4079899b05da238415388151c36136445389e781660a4a470c0f3054e20543fc85fd04fa23824cdc0f3054e20543fc85fd1776266c13e8847138f1a6468f499b854e0a4c40a476d8b7e1aec325857f0d8233ec3b684d91b2121e62e689f8805305fc01448338b9620ca153c7f9054e21e24b1c2e912c524b62e588bf807621ca153c2a7056e20bc3fc88bf125a271c45d88d11336230a4e3c0f303861a24174885d0eb2380c423499b80760dc2496c0c911260c3c42e48bf90ba0adc41782a7117e1fe407982e90bfa0c3c34480f30d821bf4423827f130e37b43bc8c1d133e1f7426c88a70926372a45fc2a7056e20bc07987f905d221fc42e85fd125a22c435d86fd0c96)) (q (ReplayFast.packedGroup 6 0x364421869903de1f6417286ba83df21640f787d0843b22a442c80d910861f7417287d903de20ac10e87f185721ee210ecd7d02ea087419b47dd993622ba3eac3a7075e185a06cc859132a1ee442c80d90fa30ae441544058d621bac20282d28f7b05c40c280648ee3137c28d87708f6b091c03247a18d0e149437543db8d1a0f6a3c6c5ff09b514de29b86cc8edb138c2798b42801302ac1e180f10012297a3a8c41509c2234a1f1c27b0d1a19b21d6c3e30f961e841f183ad052a339a1f1c7b50f7a057c41881ff0ea2233c23f89b30b0a0d043c684bb0eda1c2c2a1882d104a1434345841307c51ef641881991a42200a3dac0b319cd0eb641881ff0ea2233c0c886b708361f2c1d6858506821e343d0c0b119cd1e36069843b087a104c3c6849c893312642c2479b86961d4e3a983de8f1b124c3d58d6d19cd1db620d86b7097634b41d686a702be20842a189090a1a20dc37a86850c5a1b9a013cbe9004d1da65ec88028ea31fa42fc88308e9723bc1ee45a58c3a1692029c05318b11d06029876c8e67014c4e5472d80a629d229ec0530a791c7e0298b5481ef014c07b427780a609da38ec05311d11c4e0298d548e1f014c3e8470d80a61d2a384c0530e59191e02986468e0b014c3a046f380a63372361c05318491a0e0298b7c8cdf014c478464580a62e9231dc053165118e60298b888b6f014c48a455980a62de229ac05316b1146e02987048a13014c38644db80a61d42263c0530ed112de02987128587014c16144b580a61c7a225c0530e390f7e0298a2487bb014c38741b780a606da1edc1c311690d7e0d4835e879f2dbc2058b730a350e7e0c2886886bf1aa435383b10cc20d7a1cec6590cca112a1afc60f06be16521cbc2bb0f490d7615d87b286a710041c6419d896a12dc33641558c4a0954320405788e6132c0ce40558996318a029c35d111218ec1ee83df06a619cc1ae888900a619bc446405386a619cc0aa8639079e21dc1cf805300ae0e5c1ce805506ba22241a984770b6e2ebc263853510190f3e42a848906a619cc1ed815507c20f3c4208508879f0f6c24483cf104e055444e8a7b0fe21b0c45086870dd61a4435686af0d620ec441f83fd05c630ec2ac43e18802061407943cf879e0d4c263894f10190f3e1a984c7101a19cc0d883cf11290d4e1f0835310ee136c406835d111211dc29ac1a70a690d4e42a85c7073e0e741cb805700aa014c341879b0d160dbc02c88270c8a122436188a10e121494227841706a60ec2361c6770de51a0e1ae8733111119be2308c288c8b0d74444863b82aa2274265881487b721541ae888907b611cc31d81550cdd0f6e0aa864507b62154337c6f70a1119160aa889d06ba2224361863b8ce2228437b88548a6b17143ee43db82aa22741ae86c311110d761ae8155113a0e7c1ce839700ae015402983db0cde19140e286710ce619d433b880d11421e6c41384131aca1e34269853510ee0dbc4bd886d0d7a215417285d3107d14d60aa889d09a611ec5db43db87b60f861f08894879f16d41e743db87b6203426d887706aa131c1ae839f073a0e5c02b805500a614d4233847f0f361c8c3da453587b6203426d887706aa055444e835d0a6a12ec26987d5175a1ef229acbb706b90f6e29a83db06ba0e7c1ce839700ae0154029845b08ce11fc3cd8d870f690f6e0aa889d06ba0f7c1ee83db0a8212ec26987d5016210ec20484130886223229ac35d07ba0f6c1a0835510ee11ec1be83550d050f860aa889d07c20f6c2fa87a086bb18ec1ae43cf8ace0f3a1aec155113a14d41ae88948a6b14d431d880d0ff221dc247882f0fe206b40598bfe905f055444e83e107b617f431e4639913a149431c88a08ff314d4406839f073a0e5c02b805500a6069c3ee846b09021e6c6b987b48fbb0f841ee83db17460df4526863c8de705546f046c588262fba31dc63b0b7e225231dc5b90a6a203431d86838b8a21da31dc1a70d8914d61cf839d072e015c02a8053098e14d45d985bf11062eba29ac4db10ee131c0aa889d073e0e741cb805700aa014c2f585f5175e171c2b889a48a133784450435d87c20f6c1ae44b1816610e21f1c36f12f5055642a84b107c6131c40686f90d0612c437c8155114224cc48885251232176c48e44b187c6131c406839f073a0e5c02b805500a6069414a80b3015a22243c684cd10290556446815508ce0f8c379850882ab0f8c446867f07be0f740aa885509621ed423787f90df214d2258c3e30962116c24a88770b7a1422258c8550df2060c1988337048212c407984bb09de020c444806508c205445608a2a82ab055437c885482ab055442a453589de0f8c33f882f0d99055631d85350d9a37d40a481548a6b138c2a581550a6918ee44686f30c75142633f83df07ba142231dc3e30cfe18ea379c5b907c518ee1f1839f073a0e5c02b805500a60f3c2b38baf10aa1bcc35289110c1224621f1c3e316ee18ec43b83e311421a943ee86ca87c718ec1f18876929717e431e43e390aa19c426d880d07c61be4341c6710d0617ac41786ca91c319c436d48c197b617241138ce28c7718ec42a473387be0f74718463b91821ccc470894b0c761b32470c8c111c224644a5c9330ce220ba48cc6cd1a62138c1d848e191821a9c36585eb11c22eca399c8c10e6620341cf839d072e) (ReplayFast.packedGroup 6 0x22f419640e1832222f4346876510d219a4335827b1126005406280c900ca25c419680c9016e21cc2d888c3125a060c0ba80e101ce10e42288a71085a2abc3f2442d992610b43cc87d910f61cb4452442d933a204c3ed887d143622ca1dec5cd08590ee61de83b906f91f360c0816f00c91b5e1ba88c28bab060420080f28a6f1aac29b459b8b360ae43d2459b856e080c3e444cf892a2a2a1c2c38506d62f8c3ab869b09b50e1636b86570b36133a14dc2b701850a661b28ad10709086605787a48187030c289821905362e4210cc2990056086422480c305ee1b4c3e682b90ba91f3643687cd059a1f62436c86d108620f451e84930cd634ca436cd81111917563dc87ad1b021e92267c5d506d610463aa83de85330a6401542cd84fa290214cc44901860bdc17986d30532225c431884d02ee0f8a14cc2b901860a6c14c844905fa0bfc33b82cd1ada22b2166c4d30d26144c2338071157626fc2228cd908220eaa10cc219059a13345fe42cd88921b4c6b6888c84331b4c224817717fa119c2898c2f02b2030c17b82f304320cc441c421981860bcc10c83e30f9d08662338513185e056422480c305e6086419888628433132c6c080468057112406182fd05fe0bdc17984670da620243c7881b100a201c349802b101605dc2e28bfd0976134c25f84cf0f922f8c6838c4b02b221b4199863b043217f43f3429d84be3532015c8090f1e112440d8377053a204401588170d26030c17e82ff08ce2f8c65384bf099e312c43685f50b7e18ea14ec69301860bf417f851308ce19dc20584cb053a32cc4fa8467123601c4427402b8af20ddc20d802b087e0dd415c82cc8057171c0154655816638e2224c4670cee112415c88a301860bf417f82f705e6144c369865510da01c41fc84bb0a8a190c0b085eb114e21e46c187ac914f1bfc36848798bd6360c2f587cd06f61fac2fc884906be1b3a3b3c9dd1afe1eb2224c0c305ee0ae415b86770536144c2338b9108921d9c1b282890b8a16fc1664877835221e2038c0710a85195628989bf087e285432a884f114e2a1c60683ab8c42312c39f83ab0a82134438446558a2626fc21f8a150e5a21da26fc5410a8a058426f429d8caa0a74222459b8a261944221864b0b362f8a451c0c30a26119c53385b9053e06223b3c80510861eb4348c0ab1ad50b3640887a910160b3440b40c3937a0adc3b380c3056e1d9c23386911012144c1bb898b0d3a1a6c659836b0eae2dd426d476793161a7c3b3869108160ae423388c111421334211898511c51d9e15c86910a2632cc5ea86e106ca187445084cd0ece0a3c04689c49143377c3d28dc70f59227610187ae912f1a4c654488d82ee011a348c2b705720a5c44688110f52225c061c80b056e0ae43c788090a26119c33b89eb13161b8440d86910c9a11140618bfd0b8a0fcc3968c2f0c4e12ec38486cf10da2c5244bc43f0076124c0548cf0912b00ec24980f0911b0ae46b580b31113080c3dc407180e2150243bc709185d21b6289853281f71be407d44a58a1212923bbc5090eed1d660e1875890ab0d2438e483f856e2072406c30313ca363406a47f98b9a255a388cd5b0e2103ee07d81e88fbb1a3c4348abd114508fe11f81c68e23080c51944c58b7e394a202c4770b860d1c2bf8d15179a19442b5809508421c4426284d7098d089e27786c88203188c5a98c2d128e168a06cc0c501d1011e42c804701b222b41af86cd1a621b2c3048b9b095e12a441f810113e60cbc42182430dda22bc34f822715920bdc4154101808e0364456835f0d9a1b2c30487dd1a622e6c3fc8ce10f7220fc2028101066e051c0c3805d0c6620344a987d0901b210c179880c82030364202884305e620fc080880d965e22ba06cc04701b21fd40d389dd101920fe4608046905f17f431f417b82f60192413c5fd1c8d20561af86cc88fb0d7c23e480d84e2210a3fcc4eb0d991f7627184f317351ed6271849f15691c4e27986c8843b11ac28988ba80c304d44764047915203643fa85f9008e210c10e88af10b203643fa80610fb20f8c723840581b222b435587b7024a1b321f1c27d065e0cc4476897302861acc168821713b9087613e88590ba60c24202832f029e23b2023c047043a21621e9c313108223b40c28336843b07a407d882b04061fc207dc869030a38fa07cc0f901f61c720f4c32f066205c447640478406011a080c31311d9011e08087d90f72216415c80471055040667a87b9021a057c42c81010ce219dc457882b174e0c3c580832f00fe061a080c10d115216fc06c87f50f3221ac13888ad020222bc49982cf122234c430c83af0a05040646e85f905f62d74080863b04ae1c4c0f485b6833f054c2ae40d990b203642f5819f14f609840d6833681b3036442c41ad8452088403a83d281b3087445680d910861a640d686bb05ca1f640cf8a7b04c2302c110833707a7051c3da421d835a1b2c1af88a90b7e06b436589330da21a9c3548b9b09e613fc3ec83d306be22a425d80d910861e644358b1f0f7219c423f815f05f62d742a381010e7e18ec5a7825315b106b60d688ad0c2a18345cd86a90d9a12ac30888a9043a20ac58f87f0843b16fc0f7cb850b0226cc2b283e2835b07bc0d680d910861a6435d82e5178e1f620f7c859043a07bc3dc88971a9a0c4412e832e83df))))) (q (q (q (ReplayFast.packedGroup 6 0x20442f873b0b9a165c42b807f072a28441e3840702dd02060178aa5002e004c391848d001a0afc4038011038a03242b3808119420ab433581b3143e0d945854081805e30cc42b8147036606fc0ee80650b620204577838c802f003415f88070f2a039c34780c9005e03a4076845b09161234243885310b2005c02e805f037e092c508826b048207540ed8191035216c442f834718d20a2c0a4cbd104ed005e00680c9005e03b42438859091a214c15f848b100e2b743e78017009721844c94017801a032456e87cf009609fc335802f01da121c42c82bf100e027c246848b01d2039c347837308b2052446a806500ea053400b82ac829b00bc1518df308a20752025c00d019200bc076848710b20afc403809f091a122c07481c501ce1a3c6df8ca10496215c3808075130e005e02581a9002e0d04492404b907209bc42f828b0322066400b87ed00960d8a073c2030d1e0324006880701ce20e40f68987031e0bcc43281b30326070a073c0c9001a0af416d8ad30c521fb2072c00d10b5012e1d483cd0096088a041c73b0106332a070c25b074901560178ccc801b015400681d103960394152400d80aa003406480110855003602a801100aa06a40068029073a03c40ba8159056a015400a814d01ce11cc0708375039214ec47681db0b9e0e341f58407074e0ea408481a1039e167c37a8547099a132c3f141cf861617a412881fb04fe0b2a073c055001a060c00880f0801b039c0e4853b11da076c070805503a606a400683890b9d072602a81bf0392353419381ce801b00344db41cf8856004402a41938ce60e8a0a6c14d032624fc6a6805501c206a4008800d08560ad406280c911da01940ed89b70552277c2aa85a9092d064e49f8d4d00aa038426e854d002a06940d48011001a0684215842d016e0314476806503b626dc0d982a90556277c0c98403074e0ea41e285310c6623dc37841938326204c2dd88b28327073c40587ef1102221c4b181928a770c3429d454d81c213741ba89ba829b038402a854d029a17342d445e38d3e2f8a2ddccd10fed16a61ba81a5002a00440d085a9092610bc2168029071a0f1420345a99152204466887f48b3f1a2418785e3066a14c40c1454d81c20154228c1a90b9d10b60c1849101e110ae4a48d4d01d1072e02a81cb006a21a415643ff8fa61f921d1c5b9074503de0f280f68747188c564864b0b3d0b2601d849501dd015602a8e3f053a281a0e7c46b06ce16f43398bca80ab073c0df82c900a90c9e154832c80ab01540e781bf1a9a27c2080c6730b7a0402164cd4d018a0aa421542b59a9a00a44f080ea854b00d40e9c8690659073e4b781d303a9064e0c988850df2119c2898a66832711ac0c981cd843a1be202ac0e708b603841d1848b0dee125424886f900aa0cb41798869060600d40ea81dd055216c4074808d0326073c05081cd10f622c445741cd9c7a073461687e4839f22e45978844839b38f44eb405587461be424a86f70916039c22d805501c223b4133896f064e031440781b3039e073407482a50cb602344ae80e1056a0be463a82c9118d0e8e073805507460ffc476826712de03143ee81cd01d202a424b43ff81c20e8c073832d10d20c3c01a817703aa077415485cf01d2004c00589b708060f1c1e289a0874703840a68375092600ec073845b00aa0ffc12988ed04ce25bc0628c1d0366073c074808d074622e445280a10b72188c3ed8e17099a237a1d1c94f01c216e41d1817687ff124c0a6803b01c2039c196853903aa21a418782a90b6217340d98d0102ee253c17c83a383122db445780a107450be617c88b88747284c3f2432383120be665288b28313144c0c442c99162038215ac881194a221a159c4a90a610a96650845b13320ab40bb81b3092222bc456887b114a1a4c45f8ac880ab0a9402a81d5140e0a8c1964193919a221445888b680ab0a9413f827b0cca197c33480e111da0ad40b6830d018a073c64280e90326004c2c980a10152023422d825f11da0984129801300aa205c3f388110f920b2435f86f51035015612f88ed04c2094c15988490ff622a416d82c90dee1bd402a88c4859316e416442b399a216cc22d87f505660b264e686eb0dd20dd4294861d1c2e125a159c6f70dea0fa43ff419391da05b415280c501d20234642865f056a073c130827b0cd2038405480a10026164c10386790325081e40e8323118d064e13d865f056a06cc0708193194a205a0c9c65f056a06cc1308253056622a43ef827f10921fec16d869f0f3e21c4070862304d60a2c0c982f9110216ec31f85ff0be2081c07c82c885f3053424a8a1311650ace1d180e0854b197c0e981cd0569074e01a8869140e0cb2080c36708d60402070c1c3117a31f445e80e103a62262070c1a503860a946df88eb061e114434682b305e603840bf805d10e616c44618191117a1d644968015002200340d089b701e20fac1ff861d0c6e0ea420184910c7a10b446382f9109110b6228842d0bf21b7434f87ea885b221c4578b1910010ffe0bf80f11186070c346892d12161d342b2857507fe186420184910aaa1534364845110e616c4461875901a610b4462884904e21fea216c5a9119a3324456881b109a1a7c205826f0cad0ffe33383c507fe10ec24b42a581c205fc21682a5002203a2216c0e102fe) (q (ReplayFast.packedGroup 6 0xe5a0cec0f70546098468941438eaa1c7a06ac00d17061f14388895a816b03ec5c1800d04fe141418187590d560a2405a89e5048a0354103814317ee0ea41d78609168e15cc25d8503033a23cc1ff81cd0f8a0d8c44341cd98420d740e682f985761eea103c00d060609fc35589e501aa06cc05a8b830eb20a2407d85770bca067417c83230312081a191c00d060609fc35589e501aa06cc5c187590bca03ec05a8577033a0c8c228419d860609fc35589e50a0a09143478b03033a0422228cda7001a283c40e414396d60984493827f060627941228ad5065a050c084444186721d4c1a74435890623fa219c7ab1802207a1d6c3ad0a8d0f562888c14875b128c2a2420f841e08244d94387897a10821abc421081e103438e42398472368a193c235037505ee170869f0f26079407c416b82d605ea15ec06d004904ee04684f48047114409d802310a613f419382bd10150c9e15d82b70f660a6600688248047114427e80230532244c40a8c070da10a6622884fd01ee0a64193848f086624141ab885f1b9216fc2f5848f100e0664708849886af10cc19384fd05b6110214cc02308a20f5414c88070dfe11642288023172a241407b86190bba176c15b885f120a17ac4108689015e0e1a14cc3d50046114427e813b01ee10d422c80af0a3a241430c84fd0a3a24142ef85db0bba17ac1ab866b0812197414c80b50e560eb43d5849318ed0a6627e89431c4226b429d8387118e20c442488b30d3e119c289829916a2070c2d7438789fa24ac6688341175a10f429881c3070d14ee7108b6d102e2014409869f0b7e119c289844305f62d745a8884f0a6f095c4dc4531875a1eaa28ec66306af0d5c21d44dd8d1a2ce222cc0af08b110d622883d509fa0a5c21a8b4907ca147221ac0f708a20f5414b8435052e13f42428991184e0d4c1a085e509ba147e15b881689bb17e45104435856e13721eac45109fa0af2194c7c505361eea011c4511c6a008c3d7832906a30ae441043299aca074615d880680470d4471a843509fa0c9c0e88023122508ae5668ce70f51074627e8e07075208ac28e83a709fa008c48283d503a20ca4186810b025d008e331802283a302bc21d81d1026508ae3558d810a3a279405a827f060608aa28ecacd09b9143e31185e289bb204c5b6802b8056200a039c62306d21d743aa84dd134618fc03983f1096e0bfc36144dd8be217fc5328c1507bd12c62ff863c827704ec2284245848a0c0c4d5445190b211443dc82bb1b3a2042228c00d04063522135c2b7102104ee09d826b096207144d684fd01ee137423d8acd05761f141f985c50a1e104c34787790f5a0bec01181c5135a1f1434787790f5a2d7421f834106fa14743ee8665120a0d842f584510f7d1476033817904ce2764393450f86ee12743dd821d015e070c3468bfb1671137627e899102ea0294006812d16222b82258c26b135a13f415e881d000e1ea400689910187200c0618812827704ec6ce8806827713f41bb80f7038a12c44f18991014a2aa442d837108761a0422d84910cce102432e83f30b8a0adc410813b10ca307456b80b7088e0d9c46881c30e9a217c30e894a827722c409d81c318a512c607b834106c2217c2e18a3e88e30ecc5a143bb88760eec21e42bd857a381a236c1c103a9116627e8e3888a306642c244419b3e2d1c5a1442d87ee190a135c10d0df205f413585370d4e1aa41d884fd0da228b41ea855f147204ba1ddc413093907de35984f102fa02bc09681331a16040c00780650d0207da060c50f01810a760f0829d077510ae17e82a2873b23b454042ab880200e41c940f781ee1fa41ce82aa879b070454043a5891214943d083e110810e7607b87e905720e721d1c6650d990e7610187a686c7057c38543538826266a195c35709610ace02f83111c8a0acc37643278df22512185ccff10650b6e2478750858f16e448b42c58c3a2efa160c63d04661c1215ec0b1002a0a5215ac5eb0b12161c2d2863c854718fc151863c85570adc3f342a58db61b7417f851c81ef0a9407b81a50fcd0aa629a84b4829b102c24a805d006e05345d880f0848b02d413f832b1136091440642a581ee253c3f3418f8386172c0c742a380e61c12135c6f9123d09464758dd9055d03de07b87ec8497159c3118a470afe0de431e42378b3a168411b81ba844709ec0d289e683f71b74370864b088103de15d80f6817711b41b38dd7088e224426d80bb0a3d07b6205845d0a261dfa07bc00d0f4d00fe01f827501ed074e1ca848506e90746335865d082637fc15841cf865a0cbc0bb87bc839703543c341c9802a334a0c7c30d10d223b4544418189260d5c6278dca82df0dc42d7414d80ca31fc0c0835301de0d9466b40bf8a2a02fc5c840e78cd61d8a072c4db0a3d0326329864b05890206160864f058d01fe13d85e6809700d40c080ee802f0394064800d057e201c00b80a101521f3c42c807f10a6020424580e7001a012a073c00d01ca005c34780c901421f3c05488590102122c266845b00fe214c1b980e71c661162073c00d0916005c04687cf099a116c68c4081801a0394064807f10a6005c054885901421f3c017808d01de02046198147037e070c03283730302287c23884cd1a3102060648ca1112619ac1b98a1e80ff005c0098011005e03240068aa5091a) (ReplayFast.packedGroup 6 0xe02035c63d0c821c7c3aa871906da0e04035802482371eac33e81191a1a11ec1f985bf08921ec436f86dd0a2e189c08d837d07060db4393814300d9046e1a3811b0f71052e0c3814b01ee000c3d582f70d3e046436983290cfa1e2c3d887b919ea16fc564884716ba0bec36e8d0d0a1a1874310873f159a1ea4102820d033a19a4615420d8f721ecc24f8347164e113a102c67d05ee1a7c36e861d15921b4c1948667081206743d9892f011a2d5a0cec5cb0fc1052e00187ab02321e2c3d881870f720bdc33e85f90b7e052c0ce84c906920fc41e082110b09067617b867d0bf216fc0a584c906920fc41e081cf040a16120c3c003023735b408d414986be1efc0a480f700061eac35587ad0d4a1f1417b8b99076631cc08c878b0f62052e2fc85bf16ba0bec6868b9f04ae18ea0a4c0030cca30ac08dcacd0f51000e08c878b0f6214c43d7814b0f7233d405a87ad0006046c12881870f8a1a7c5ae82fb07b61efc0a482f310d2343403382a8829314c41ed87bf03861e2c6bb855b0f521ecc1a38c690292285a0c3c7af0dea0c3c1e9411b8f5e035408c814b0f7216e400187af016a1eb4298878b0f621a7c5ae82fb0c462d441ea811b08561cfc22e86410bfe095c590411b816a1eb43c580f71b4e1ea40ce87a5013e2632001c7af016a1eb408c814b0f7233d4298878b0f6206444a787a9030e16e406a8b5d05f6188c59783d505e6083407b82a304c217ac0ce832d1ade08a43d281590006133404f82dd023508362dc842b0e7e083422e41878322253c3d480b50f5a04640c38b830f89061e128869f030d09462e285bf0f660ff43df41878386064429883db0f7e066407b826103ae07542e580210f660d1c527414b84a20ffc08c87af04a2061c3d985310b8a11ec05a87ad02961f1434f86231592311417985eb06c206a42ca85650cd22e4a0a5c11907e60d7c3c587b10dea254c0a589ad11f2187428687a501ee18f461788e70a82055421585ff02b613042db41878f5e0d7c05a87ad083604641fe83d9145e2dac1f280230f76143c3e286f512a60c3c3198243066a017402f818684a31ebc05a87ad02321efc29d87c505861ecc2aa869f10d209442adc5310386016447587bb0cd2144c3a6861d0db5155616187b30f5e099c01c85550386172c0ed45558f5e14ec16187b3016a1eb43e2869f02321efc128c6230a622b2436d82f30a2609443dd866b090a1e02161c5310a761f1408c87af016a1eb43df85c308f60bec20d878b0f622d742aa80f70ab617ac2fb85ed02ca019c2b681b3194a070a0b2c3f305862c842db872f185e32440b2456d84c221a412882ad065a19940a28905030d156e1f98c450546190c0e1861d0e0a019c0368869070209441b287d68aab04641f9878b0f6207fc2fc8023188a18f432187a50c42095c3968c910e4e12dc60f84c687a71a946f341198af604643e287af07a607a208cc7af01f60462147c869065d04662bd855b0f5e15b43df87ab03d20bcc14784f309ee13bc2aa8b990f4a1ee42e88cb50d96240c07b81250f5a046413a85bf0f161ec42c2834902f50a3e3d7857b0ab607a4179856d0f7e16fc3c587b10d9a364c2c4866517321eb4615828f076609d407b80ad0f4a2d3c0bd41198af6156c2b687bf0b7e1e2c3d881910b0e02342c484bb09e613dc2aa811917321e942e88cb501ee06543b380f90d3e0bdc13a87928b1306442bd855b14461b322c3cd210ab515ee37c87ae8ab71ea42ad87ae87fb063c1fe4577838a24ea216c257085915b640a847d0aa9156e07d8acc8aab138c27983b08a9b1f1429dcb830f5d14c633887c50a620c3c3d74531838a1ea413d867311d514760d885c713f1142e1a48a9d0c0114165b580f6897f205423e8a2e893327743d642338c8608cc31e41a38b9a068c29c40098916060c2098008869f0d3c1be448186be249a237c1a301ed117639f863c885715b466a43fd915623aa1edc3db0d1a070c45589d0874b171454b43858a2a2ac2185c3f90a66142a183c51317c60f54370864f0c9a0e1422141af890606ba0fbc4bf1a52395a0fac57b0eee2dc20e7c27505ee26ba071c45b08fe11bc40984791022038c0d7c4ef0d89038e240880b08f22044237881308fe201c071881d0dee0e9435686af167a13b44ff40e3903611e4408846f1026104c240880b08b6038c0d7881711a612ec54841af81c6326c40d40e390361a4c4038479102211bc40984130902202c23f845b01c6201471184f102fa0f9440b81af0d160c1c1b7844f0a4227ec057812c835f204420986230f022174347880281c71b4c40d8479102211bc40984130902202c23f845b039e205c16d88d309e213b43e48b3d05da1acc07b81af1b7a07d407185c6839f206c349880708f22044237881308261204405847f08b6034c0e782ed0f9207dc02c899a83ef05f427886710c461b6c286873d0ab60ff40fb8b3c839f206c237881308f22044240880b0b7e116c185862301ee201c130881b0bea1a4c33886d30db62b240a082f308561a3c67681ce88571e3c2158802861717d4349867108260b5c25d830a88b3344403884b488a3223c07b43ff83860f5a1cbc6b106121ba21b1c0af0f910c8e22e8420848b159c1a383490c8d081e15d82b70f4a00343e541cd839a166c3e541cd839a356c3e441cd801a))) (q (q (ReplayFast.packedGroup 6 0x54406843e384c20cda120c23902820a8a036cae500da126a052c0a5029905ae2fd8d0480db13c403680af009a0f8c21e816b002a0902282c35f0a09160e2c18711107d0d661ac872280470b9c011814c8b0f125401d8c85027d160e388881d141e20dc006886481cb2a6c6cc8db101c915ee278814c8adb005c21f849500761b5c57f40eb8f9a03c4075803513c111966428262844b1194112455b88e6027c5a6455787de19022aac5010df105f60be814c854f0644153453b85ca258215ac341164e0ad2298c2f3197514760558b7e8a1316042bf8195191d14061f9847b070503de13080f689cf06444ee44df811a107c14a81911a6913062df8a1d1a4634521dfc0a7077d0306060871c895f1a843c441cd8c961a8c42a8582829b07343e7413f829a0192072c13f01c90bbe1778747098d05de3698176895b000c3e144ab8c0625d2240c0171059071e0e381da88af1e2c3c8800d0f290fe63668d3108fa138c5a14095881e0254211435788ae165213bcb4f0b0a285c2c185f704ee15ac1ab424783560a4a120c247048205920d1c6a707f103de0d180f680ab015407b44599b7a03da0ffc1ff1c19008e0ff802281c3038407b418b831603da22ac1ff198d114e69c80f68893354407b41ad835a03da204cb1f01ed098e13180f687fb1bec07b43fb8b2203da092c1ff02490fe665a80f687c7355c07b43db956603da1e9ce2501ed0ece70e80f686f70dec07b43ab83fe38021d0c1ff1bf90e6e0ff8de28733232c07b43979b1203da1bfc1ff0aad037606e80f686db29ec07b407b83fe01ea1adcbf501ed0ca657880f68617222c07b412b825603da16fc50101ed0b760ff899685b324a407b4049809203da10dc21b01ed097612e80f684b7096c07b42cf83fe186a161c60d01ed0ace30580f6855307fc30c404d809a03da130c26101ed07e60ff81f8809f013c07b42658c2603da128c61501ed088611080f6845308a407b421f8c2203da0d0c1a101ed06ae0d580f68423099407b420d83c20e6c1f1420789161572102c24f0c6507f66d780f683f71dd419641f1890203da0dcc05f02da33920d8c1f101ed06760ea81d70076173a0b2c21f01ed043e1b785cb13750226239847b08ce043c04440cb8c0626ca044c089056e11fc23d87b30f5e235c3d5868f00061f0c0b287ad0ef225dc3d280cb09a623b439d8c990f7d059623f82b70f56235c34780030f8611ec3d984730f72116c0b28cfd0f4905962098d3281130adc233847f08f611cc044810f0f86235c3d5868f0005043e15b8017105a20ac41280fd8826304a044c2b708ce11ec16f82eb011203f40878123802e2082087c2b7002e081c4168825014a048a07ec2eb05be0adc23f87af11ae1eac3d687a50d1e1de2044c46708e6210c42c8cf5114a2ea44154071881a144434e83990ce21b6c3138b67131e11645a6838702ca01c42a183dd0e6a1ca4087808911de1e1407e416588f61922071c51b0efa181a066c69b177901b603680f680e7038c3d4406d89e20dfa034c047102101161fd84b70edd010e0228069008601b430783cb00e619a4514407383621652036c04500d2010c1d8860900da06c406d406d808a01a4021811918de140a034c04502921b3c03987bf0c123852022c149008a0b3c03987bf00d2392c3d640698232000c3d5832918e61f141d7869f05ee01a456485710b8e0dbc3e0406980061eac20b86cf0bd60e9c08c878b0f621ecc2e283f308f619543dc849f08aa0d9442e8b5d05f60df41c08621068601b40b2404580061eac03487ad008a1bd4363819d0f8a1efc34f82f7159206c44b4404580d21eb427383af02921b2c06687bf0372052c3e284ad10323834420826503fa06ac022821e80d312bc1d78003029209f456a85d305b20c143e281f904fa2cb403487be80e7000c0a482cf0d9a1f140ce80690f59010e3df8003008607ec37a807283f7000c0a48d43072e01ce3e2806980e601a2021c7bf0f5a010c0cec6f502961f12021c1491a620ec436585db0f5a04640a587c50dd20acc42080431ada0672021c89b015a010a0dcc7bf02921b3427380030f5604643fe87c5065201cc1b987b4819b000c3d581491a621b3423e8481076212bc0dc87c5019a188c42e87ad04fa2fca066c11900061eac0dc832902921b34698847d076212ac25486cb0bd615c428e87b3093e17141f9845306b603320dcc1490d9a34c423e83b10952046436585eb0ffa1b9c2b8861d0a3a2bb43d941498cb205220cec6cd1a62140a039c3770b7e04643c58671033a188c2b38073052e000c34787bb11ae144c2878a6703f604f418582390e190676369811902361eac194868b02962b343d48187834a1d9a08dc68d000501ce2df81190f5611243c587b100d7159c311867d148e06e41ea836900e61d743aa87450e3e18f431f83f904b101a62df81190f5619f43d887b307e611ec03486230ace31141ea8641037217ac2f685f90bee136c3a1825900de151c25d8d8280d31ecc08c87ab08f60fcc2df84490d6e1e2c3d8811b05fe0bf40348399074214440b285410a6612ec707864280d30fcc03586210db2061c03483aa823704643d5867d08f60fcc2df84490d6e1ec4686811b0c961a6c03586d5030e0df42bf814382860db20c3c345068e136c28487570e2e1dcc1b684df004a) (ReplayFast.packedGroup 6 0xa52232c80712aa278c2c484c510a604ac24a803b08c91b561a385c317be2f0426a819a8147162405184ce8bab193c35386a50baa18c419080648d63026c23c8e5a8d0f0b9441c411982321f0a08ec11d00c90bbe17786c08b23218c4908590833711dc1a385c30b0a15fc5e6856b0e66146c398819a8cb30edc36b45a985aa0c6c3be813285df314435c85f306921a5c34c82ee88730034181832903961ef216fce3f02e30c3c342800d02e21ef40df8949072613441a680ce811709fc67682cb02f2022a157c64f04fe0c6415882af016e06cc2d442438c9e1a140be830f066a23b429486a50d0e199432c824311d504860e48438823f0c6416f411d83620c6c1688121023e0474340801502c918ce2bd8491014a1b522eec6a5066614a4185451f89ee24845ce42d385a6217a228c63311d509462ee85db0fc1086e12886b0825f0414370812f0eea086c168420789c6060c10342d38a3e20c41698451102d147e169851e88a30aec00687be873f13dc36641258d56364c09287b684bb11441cf825c8e370b0c30342d384061efc15c8d5b106109261db868705a61a941248662809f13ec0278132854b1a4c25b871b0ef60a923c3c5b90c4620ba3c2c18f07910b2e165810300c90a3e228816902f20c2c147478182f2019212ec32f066209743de477f830a30223aac2670ded1b4e0ff810c8563193c18c82b087370c7c157431d876e0c6436982d307360aba16ac3b7063a0b5218dc3b706361d5216ac10305a91df602480648ef318544f147738cb21a923b7c66916610fb6051829480830fb402047658a5223b23b1c30f0d0a0cd23aec04d014204ca3a8c81b0ea2179a3aac1b105a51d46431800d0e7b0aec3e14325877a1fe42b98324847f311c11f8e5e8e6b0ae43e1472b8576206a1e6c3cd1a99072e13f81bf039633b236ac72b0da90ed61da83868e5f1aa439741f3841207ca397c6ab07a61edc60882c316850d4e242810f06a5074e058857b03a51cae00781328e530d3432a86a6886b0d3432a84348daf193c36b471184f62a3a380c6630d111bfe01a86f68df702ac6e283c3186d1bde189831100c91bd63e186f1857220d2376c3510f5d012e0258a1089a3193c18786a4808318142688041068a0f02375c175066d1ba66ad86e786a22272262c85f068e11dc2fa85c3098a161414384c1100d1b9624683748dc3012409746db809204ca36cc0a51cb9163e2f585fd08de163a229c45304091b5e18c86888dab02942bd843c8b330c642cc86d3876e0c642c146bf8c3a143435346ad89fe1ab2191c40b064500c601880a101e100e601c840100920212317c62f0d4d1ac60278228888f102c42784468d5f043436442058d4e081435246ad89d62d0a283c5f914a102ee1b38ddb0175140e0818156821b0434281414d821a141a084c10d021104a6094814c825f04bc0a641318262053227bc4f702991396272814c82cf059c0a6416982d20532024c04902990136026814c814302840a640af815e0532056c0ad0299047608e814c82f305e40a6417382e605320bac175029913f627e814c8147028c0a6404f809e053227dc4fb029913fe27f814c820b04140a6412182420532081c1030299047e08f814c8d531b4c37f46378da618da2c1c6f10b051a9e37385828d4b1bac2c146898dd2160a343c6ed0b0514a629485828d0b1bdc2c1462d8c5a160a317c62f0b050c6e18d8582863b0c742c143138626160a188c3110b050c7e18f858286430c842c1452b8a56160a297c52f0b0518c6318858286130c242c1430f861e160a33fc6e50b050c6618c85828cfb1bd42c146638d0a160a32cc6ad0b05195634385828c9f1a242c143b78d62160a09fc7cd027d07d65b781f4817719fc05d403f85c200fa152c67d054908661db82188c8f197453f43f986be0fe22d4c67f0b5101b61bf806c8a17135428543e988e60fa224dce2f093514063398de8881b1714280438786721e6a0c0c40d070d00b601681808c531a4c36e447588ea28ea0efc5f103bd186e1af8dc08c330d7c4a04247834a091a2eac4950ba906b642b81ac8c1715cc305454f89c6153a2cbc1a90b2d0f2613d88ea80ef01dc1e44615900e0adc09146138cbe0a42291c61d1542160a229c5230b050f4e27c8452843305343d6821907a5153e37c854e8c231ee415d88108a4b054c07741c5838a1a641378aba869b14942c1405389962a7c626816b069a014a1bdc0670eea0dec0a684cd00c50e4e3328a5c80e312f4038424784c205920e9cbfb048d04ce099814c825b04b40a6405b83a60e3a01bc05b080200dc1c980ef06de0342306cd65029911a628984690efd182e159844889d713ac0a644e989d20532303c1ab1ad6001400582d985b209844fe81648a430adc14c44ed89da2fc2270c4e109da0ec2103c521040d026604d8099102113760e184dc8c031f342458ce48ab30d1c1a48558847b094c63341f9847a07e22f6c25f06591796320882f0bc917a634985b08bcf20d415b881a8bcb0fcc44245e3805e03c4074844d18a9174e4038d4b10c5171e13181a102c916ee0e28b8a816302c40a645b18bfa26222d7c2e3141916a61b38bca8b4b104c2428cc08b43136470d459f849e16ba255c1990955166e391882c8b232c5c27984e3172a3684365458993020532278cb1105a2)) (q (ReplayFast.packedGroup 6 0x18f430e8c6103320adc2c08821024615940e1811e811f214c1f982d30bf211ec2e188510f2a159c2e789b303220654020857f0a6e18f432182330c3e094c107820b01721ebc0af83ad0de616dc04780f5022d02e601781dc80f704fc016804b05a605843d780b90b960aec40386ed04f6070c1c981a500f5058605c86630b7e17e40b0885918c20736249803b0b9616fc2fc819905ce0adc27a8581104202342b281c3112a320c2d3875f03b50586266847317be0d04391885b1426318206fc08d099a07342c0816111b61c3a05cc37710a21e5401382130f5d009e33985670b7e17e423f815f136606542bf88dd0a6e08b4284834b004e023c3a780df0e421c9415c80b8845b091459a421399a231820b0c15902c2044c0748215042602dc116844684770d0419141518a5e1a920a3c151028e03a20ecc3950dca0e3a0cdc9a7038d04fe0cd8807027e036606c87ae836b356c410419b93c604fe101867505a604fc016804b100e06640cd84fd014a1b6442d8467080217e44aa864f19a210c42c081c3068215943a6843d0876187424986470c7a0de4429419b85a600b4403819910b210042fc8b1910a600ec66885810cc6172c2b282b71042070c0ed82c50b4d04fe0cd82d3009600b443187af0302201c09f80b11a5e0e8209fc8510f2a0b4c2df8859099604fa0cdc02d05a6218c63081818b7e17e41bf819913d104860d982a0823f10fc3a640dd88e60d1c0c08bdf0992066a05fc49d17e100b609080bf10b2047c02582d30f5e06d421f80dd06ea321c41080a903b2214c249803b190607ac016806483b30b4c2b3846706ee0fcc6fb8c3d0b9e06cc01081a103b1037621f87af0406201c42c85bf12fe198c15b88210152070c1c3885307e603743a6861d0c5a190431e88fb04a617ac364867f11d6072434040dd8386198c334839319b60374032423791ba323a0dac7af02e7080c30a40bf817e048615d880701b3356c1a840b9846e02e41b440bf809611cc16985bf10a21e5408f897f0f5e19d41018807056e2084091840b14260af4429803b070e159c090883904de12bc32b86a3014205cc0f580bf032e06d44d98935051617dc20f81cd01b107ae0d080e0836b08e431281b503d6320411d41cd95ea14544d840d98b6e1cfc033854700ca056406c40bf881611cc2df856704de195c35184af0c9e07340c8828701c2361449186450e3a15f43a280bf058e320412c82a300ce14cc30e80650a1a0c842c141cd84de0a2c04b81cc82e725fc1428283138a29bc4d9416782e6059c03243878342259218cc34917bd0af623985bf068e1fcc5e88181081a065c63c87030e3e1c5415e42c187e630bc0b1c6bf0c79047e374804b023e0b4a0aec5f51cae16fc23f8c510be60e1c1da83f102c605741608642823f218c2b085f5100e255432786fd107219646768319023e09fc22844ab9a621b2c36986cc824309fc08f80a10d5a04842d443b59cae151c2f983b518a105be333841302dd04860b98120888b1a1426887650ec5106606782ac855318c438042498d0a09243b282a8880316fc169431b9a620ec2025c04b0d0a0c6c0f443c784c20aa2199c03d10090c7613887ac830b06142488c648637012c37b86850efd0b561388804857f0adc138881e84931a141db86a50cbe0922158c09b1cb50aa60be833283ff271c402410b82161f5411440d181a20b220e8c7cd0b0e005a090c2d50636019204ec1a507d9012e1698121057e0ac4025892110c6180c17684e110b216fc30189db13ee0664111880680970afc025809d0f5e088c0e8409d85620afc327804b0f5e04841698859063a218c4bf809d069a1ca4352824f0642019415d880703fe1b242ed894d0552070c1e3855f034a01e442b81d483ff0afc169812100960ac442c831d10c61ebc4bf809d0576201c394809b08f212ec3b685e11a321c4204ec2d30242012c15f82b110b20c74431897f0f5e026c32781d110b609ec1c9809d0d9207fc222885308321a943538321129a01942e581c3080237cc2af441984f6193c28684ab120e106433644ab80fe02dc5c8444584f6141c0e18b38813b027442d431d8f5e12ac36b88068563147c02587af057e193c09082d310c60ac41a682bb100e09ec18e42b185620e821cdc9e3100d0ac613f8319076e243c15843938c9e0e6a18ec31d1bf620e215fc04b0dd904fe23c850b0c0634ac61c85f30d72065434b871c8097012c2488c950c9e02a4075805d037e0c7c1c9880f005e2fec078854b0aa61a92062c5890c65012e64a804b057e201a025c859192a005c230840b027e0b4c0628863024224844bf8675009633442ea404b802e12542868529088a02dc164804b063e1f322c8c191136504fe169812110b2214c43f8c60818b216433a812105a61adc26288530b222084091864f08c20e8413f8ced0562031409f459190a6180c15b88070146138626c8694824316443588121034a1384300c2230dd9138624880ab057e184c6e28291005e10dc3328cf101e213841a686010aa618ba090c80713c6201c358849112aa02a4075805d04b606fc18f80e702410e6e0df839a8ceb19d433b812284431f5411046d78b7e17d426c84791a491ac6398880710b21b5c26c82d304061ac43d7473190b21b5c175885105a613143a046d790b21194056c1a5015a) (ReplayFast.packedGroup 6 0x9d417b81cf10ba175c0bd406183960852025c4c90c0a0c62016c40b1c51004626d86388017002c114400582120044002806100960b4c0988d6d0dae11fc3cc802c826302b4002410980c2012c08484d3002200141698409034a326417284988213012c030800505a610042fa8d27009f0274162400580c2012c00281b9009e034c039878f002200b416940e1861e193c13083b712ee09fc3ac89e5065a05142cc84b3021100b60af84d30e160ac40ae4005805a0044030804f0d6e0984673830f01160ca40b4817900ca284402681a10b8e08a407085df0faa001430b89fb07a204c20dcc2bb009d04761d286f71405013e030804b05a6013c269811d193a1ea208ec0610d6e004401682d304c204741998309065235340b681b105a206841108108823b018467e804a809f0184008802d00960b4c0dc804f0f721ea4130811d07ce1eb208ec309023a0cb2027c20b07ce05d41098175009d084e421821186120ca2105c1751022013e19480a5011e1bdc027840300921bba08ec30902d205e408e41b985a60184008804b099610041f485f510120bba0d6c6f70661018603081b904161f0c15c80799ab620d203ac1a504c20db419b83090dee06b403a8079048e177c16c420b8022102403041b9802200b433e81a306b6181a0a9c04301eb197c48640938b9614e2030c0610126206c39e802d00c2044c049c011005a19f44bf81a307a630441d84061805a018440d81130e790186049806101830c84408406180c2024c0258cf5005a25fc33e84cd04561534268850d1b1502e6254820481270044016867d07c60db40bf86f680c3018440d873d005a0184089408184c21baa030c011005a19f4105821101ea0c2a008c081018200b403080110096024c71380b90de9044624383c3005e06e407888ed08da353207ec03b0b9603f407840df8b9622546a6825f079903060168061002202e416980810502012c20085f901261da4163873481730c3c1e4409384060042040c011005a012c33e897f0425004605c809305a6012c06080b901260184016804b05a619f44bf840101021ea4115830f038623ac26882a9055a19ac0a98065019e1f1c226805900220f0c4058a1900d102062fc897f0cfa1e3c331800d053a08dc401833304ea020429b83f3058218f4119815b0c3a12dc34486a70f060bcc286862b0a821a840888792818324f440d4081846e19f414e8333001a16ec40185f910160304408849301010306405803b05c209d4404878f099a02545ef834106921c8c409840b138a12bc06f8195018108de22d847308f62044040880a8173024c05c881b05a6180c0308663005a1004100822b011607fa100c175040108560b48780840300341388805076e0c2419682530c7e18742c180a10bc502e6016807b0171024e04982d30332080415d87c30c060ba420089e88403024c1698199005a10042fc89f702260ba44ed4113801a179a049c321040200b44bf867d01a60b9c20082d303320184331804b0bf2022415b845709ea027c0498a710862160429b856b0e0e08dc0ad8113096a095410a4237858208da197c00d105508061008321857608b62a6822a840301ec01640fd990623b41e640f58dee05a407a40cb81521d82040c97f0cfa198c01d810f023e1bdc15486a51a9a1494032406185a608b407e80610096032c49e80278bf216d43d187c310ea11fc0af802713660fcc0c881950082277461783ad0a6e18f43218233126e213430f820101f216dc0a080808197012c169802d00c203f411685f90b6a09bc0658dfb03220c8414082951a4e1da4058808b10850c8616985b500960b1e15c8d27058b1ee4141c0b11ad509be2fc89b3032236ac14a42458416099c47686f702d20cc2105c32f04160cda116c97f005a03f433e804b042702b46b684aa841705e437b40fd80c200b402582d301fa334440d893d1bf62014115808b86120edc327808a829b334416940fd805a018405cc0d50455018616985b5041603f40308373009617e405c83f313660644528864304a606740d98a4b07da24f4456814d116d02e602582d30bf2082c07e8061110a24f405c82d2829b012c32a8487138635a429586fb07960532105c0fd005a19f44bf86cb0bd6012c16980b9095626cc0558d2081fb0184016804b05a603f42fc8cd11016206c1d28271127a0586129880502ea04fa07ec2d30b6a0184016804b0cfa25fc2fc8cd10b9e202c1f989b30322190c12981d703ba06cc01a8a4b0dee03f44094151805e0f0c0ee413f86120cb207ac67d0661018610182d300963344016806101ea389c40d40fd8caa00b416985670d121a9430e852f0a0223b40d9819c81eb00b400682d30096334440185b30bf2018401d85670cfa25fc14e833304ea03d4408849301fa0dd42bf8341071a0fac31e861d023e1bdc203868909f229aa08fc00d02fe319208bc65512fe19f413388ed0dee054207accd110121e3c33985b30bf2159c2668473136606545ef842b048a02541a48cf90e3901860ba85f900f6023c03080b98b220fb2030ccd110360184408408f814a2252030ccd110121e3c2fc84cb194626cc6fd8c990d2e20141048309058e0184196407b82ea19f419887550dd500b602582d3005a04fc03d8853011e02e44f188070f5e286430088588173198c1f985f90b86)))) (q (q (q (ReplayFast.packedGroup 6 0x20140488759045501fe00f807f01920bb41718dde81930b4c0028c9b003d02fe34986b7131205dc023407f8046032405f807e8193148440540bf800a007c34982d31ca2051203fc0230096008c16985f9000a007c349807f03060b5c4ed84d905d2028e4058031892a00c203fc9890097204415b832e8047001400f869308020b4c2fc8023009609c416b89db107212ec17482ed100e02c413e8e05054e0a4a025c01f098a2162011c04b0046001400f86930d6e0b4c42989db0756024437683c900fe070c18b80df019d0246002801f0d260b4c4ed820f0f0d008e0258023000a007c34982d310a63944051404b803e00141698963100d008e002801f0d261adc20082d30bf226240c0880710b2008c1d2813105ae276c05884bb1c0a0d040f94023803e0b4c35b8181100e17e4002869313122164098885301620b5c25d894316fe216c14d8820803f008c6b682d30bf2007c01184c111120ae40254041800a100405f82d2806f001420082d30bf2092a00fc0370082007c0118091110a20d43c2805905a6159c0028623080217e44d98195194a15fc31f863d12da06ec1a482570eb502460118041006e007c20080050ce20b4c2fc86f9040603ec0f481190f22208c5ec804305e6049423c809b103e1a7c17081df03ca129c2a8834901f21c7406482788083214c01b88210082008c13d800501220f240e1868d1672037e2e585ab0b5a15d412786368123008c16985f9170a26ca01bc01f00820ae408c402788020b4c2fc85850682037a00fc02305a600dc00f8863110a20d43c2800d004e09ba00fc0370046024400f804b9ab6010e6b6882a803f00141698043003e1e443cb8a470f09010e16985f90802080c02180ef00962f6413d894f032226cc26e404380861eac0a4865d03dd03be10180ef0096356c5ec404b88e6100416985f9000a19c46dc80710a6e012c59a84cd0c9a1944207898f0b02312c0ca871d03721762077c0430d1e1eaa048c037036a008a01bc0370122221439a8023000a0a6c45b817701fa08340bd884c80ef197c03b40bf8c4e25b2048c041000a0a6c05f809105721eea05fc2b90f15024616985f9080200146dc8041006e0a6c011806b0d1601de15c80428083080c0114037852e1b9c011c0370046201c40d804101de00dc011881b100e0a5c115878f1012010403b881109de1be4002818309220a742ae88050a1a211a03bc6f906ee0014200867105a617e423b834717be12ec2a884050afe02340be864b026604b403b855f0a1a053c36f88ed15950106404878f06ee0014200867105a617e423d83f3188a14dc11986430c7a094c30e8621012220440878803001a070c346875902de201417d811100820d1427e837d017e10fc393411196422d1462b8544821f001414b829b102608ac3c788090122204420982d30bf2001462280d181520442048c00508020fcc16985f90c7a188429b847b1ace01c402583471a2e06541ef871d07061c640488024804703440a682b701a20b4c0cc8b19021e003406882b705a6066458c810f065e12440c18377080217e441a86f9004613bc2b186c5030a30145e784f4821f0ddc00282d310c6216441080a9024613bc24880eb087e29245fd8983037e0dc4346859f11d5034616980050ce2066420085f908f60fcc4fb8db908622d3c29b8233068a0adc15d83f308ae2c846178b630e1232442db4059800a0b4c20085f90c46159c31f810f0c7900de06888071036016401b80ef81f6200a01bc0d11036016414b80370455037e2e5848906de00cc1c84037852e201c37c880b007612540c1829d01de20140bd85cb006e20a2068c059056e037c0688853039a2092068c2d301a204ec0e6c00d029b0aec08c413b85a6218c42c84ef091e278c054879d08790346410883510561be4277848f19a2034456640df80b20adc15d811901be0a6442940df8576046406f814d001a278c2e581c3000a19c40918965092a00ec2308a5503b60d9466b893081bf0b4c20085f9104220d456686f90332060c14e84cf05ba04ea02cc1cd05a617e40e78059101622144128199136600341054059839e073400284010ce20b4c2fc80df0f1e202440d8803016a003440287a900e61a7c17d8b5d0a6e0f7439c81e3032a06ec6528059109e204c337867a83c7001400687a908020b4c2fc89b30b02172c02c868d0aca1944234881283bf0014169856903bd037e20082d30bf206644d981e303ce037c0f6820b00b222da105c2bb023507b641583531059037e00b80de83cf0b4c2fc8005033226cc20086710a26119c4fb88e10c4e262c2c085370ca2110c1c2884e81bf0cbc0cc89b3106a008c09d80de83c70b4c2fc81991366078c566868d057612b20f1c2d3080206642fc800508e610c41a08db91366034c22b80710a6a1d5c1b58cb3002e166a0e7c1cf056e202a0e7c1cd000a0a6c14b840105a617e46dc82b70f1e204c035822b01fb1c8c246801301f90736403885305a617e40cc89b310c6172c15b88210d1a070c0e7885913c6124c05481cd09fa25f20e7c00508020b4c2fc89f70b0215940f685ab10b506e60f181e70e95067e26b83ef078105ee00282f702f5043e2bf82570ed503460c1810f0592067c068417b965e00120aec7e104a216ac1268636828b05d4047413185da2b3c002410985c2) (ReplayFast.packedGroup 6 0xaf44ce8853016e00ec05588390a1e0e1a055c6ab062a02840b380e88053008c004804b000a00a43e1811b000602d434780a38f5a01e628787ba80530034011c0230052013663087ae8053001400480230ed20a6c03c867105a6013434f8b5d05f62e0442e884705ee2b243108511014600a40a540a3800a002414d809d0f1e025c39f808585a6002423985bf003e0d1c06e814306f90136011804d11421ea2026c023003e10243c7801f004610241308175100a0ca43ba8035009202141f580050ce20b4c00484730b7e0bcc066837b0ed201345b78d85169a136c38b8097068e00941c14097800a002414d82d30b7e01ac02ac81301fa202a026c023000a00243b4829b00f202340ba801f001235ac402881304c20ca41828775009a06844db805519ca086c1c4840280531a2c3dd402392aa001433882d3001211cc048801f00521a7c5ae82fb170201c404b8191032e0adc3d5817506520bcc59780cd0dbe024c6a38022812f001433882d3001211cc2df809100521a7c5c08097003e0adc50b87ab06820d1c0ba83290a420bcc5978b330b35025e004847305a616fc00280710d3e19c404b8287169e10742ac82768053024400f80790052028c0c882b7103e09841cb821b166e13ac08287ab02ea0ca4370877481470b4c00484730b7e2d346c28b6f0096007c5a783df098e09cc3a382f1051500a6048828700522b32048c2b708ad00a60ba82d3001211cc2df8a71012e023400f8277056e0d1c1948825103e1dd402480291a023504094407980961f0c41a82b7014501a636684eb0635012e00480050d26328c16940098012024442c806900f21ee4027804a80f300240488859003e01a40be80bf115a219c00282bb0572204441580ab1a1201e2055c01f06b5028e00f840910350246034801f0122028c23280910146201c034801f10c613dc4f185890eb9028e048806902fa02ac05180050d26007c006832903fa0bcc404878f159203640c780ce814702ac034817d003e024411581fd10121e3c05180d985a617d400f84770da902ae034817d003e0244055800d04ba046437c872a815702fc2f3409180d202b203cc01f04c206941948869061a012408586e080d301e406c800900d2204415d82b7065e1ee2034c00500f2002403488ad0d26007c16989db05ca0d6c421406981b2002403c86f901f6254403440798156036400f80ff01e2046415c80790df2153c048825d034613cc59b40918df2024207fc0ab01b203c408c82bb19ce03ec40d40f181e203e600f840881e302ac06c801f01f2007c06c800d056e03c207cc183017e206a078c183017e20d2049c261012503be26c8afd100d03660328203000a019400488590ce20b4c00f880712aa185404f846118ea214c01d81eb03a102ae0028e4905a5019606c839a80bf02ac0d58294802f088c3d44009803e00141698009091e019402f80ef0bea03c400b82cd100d03c601d848f003e03c405481eb01d503c602f895481df017c43184ef085d017e0c180a9099d005e4da868703a62f144024009803e0b4c03284910716002402f85f5002e02ac37d802f1b8a03c46418c350f9a098c0e485670381005e40382d300be001434986b709220a044298d3f002e02a452480eb0d1a276c6768ae480bf31844aa800510c613bc24880ef1b06214c169801701522924075843716121a340e1805d00be039c1138c4302dd03be00f8da1082a2fc2004c06505a60314248800901de17d40c1801f000a26d417582e5065220143ba80a9005103be00f81830193044c05fc6f907c5021e37c84ef1b2501960328087017e180440340bf80ca278c043c01f029a35b4043409187462432043c81b0df213bc6088b8d0da101966b682d30bea007c115806513c60aec21c86fd0f59019616980050bea1a4c00f880708720b5c4ed88050976019203fc2d3000a19c42df85f50d26007c2b38623197609045a840658f52007c17282b902fa200c194886906c61b6a02cc5890935010654a87dc804f01940d882d080472f44002869f003e0b4c07f8d850e39007e0118005003e1a4c1698059004d00260068cf7001202ac3358cde804f008c013801f05a617e413884c1006f0a244214023804e008c002801f0d260b4c020827113b600dc17482ed100a1d6411580270046007c35b800505a617e40ba863302ee0e9412981e08083009c0118005003e1a4c200867105a617e413882d713b600dc174878f101220444028a1d1a2e2ee4020834709861d640ca82090b822f34401871d0c86194c26d808707ee1cdc31c81bd0541009e0488027000a007c34982d300b3276c1768282804f024403f8023004e21ec3dc80590f0a1f4202cc027000a0b4c2fc801f017e0162013c00505a617e400f80bf0d26009c3d984e113b605f417180ef107a1d6415c8824804f0a0400f80c905da05f407787850ed20ae4169801f000a19c420080c905da0b8c0be80ef01f217e416b84df00821a4c3c587ad04fa009c3dd810f065a099c476825f02060b2c16886b3042e0a32087c2f30eea033436f8067079d009e273802681f3172c0be845b08f22c143d6868b06de09f407c832d05561dd207cc26711da097c2938be5059503be002801f01bf1a4c56482f3065a094c3c340cf86ba202a048c005003e1a4c16989db003e01fc01182e905c6)) (q (ReplayFast.packedGroup 6 0x272400040538c160002002c00500a5079e15a800083cb0fe400041e386ae00020efc56d0001076e2d2800083a70f6400040f781ee00020e7c21f000107361cc8000839307c400041c5800a0d3a0e1c3fb000106f61fe80008377112400040e3800a038a0dcc505000106d625f80008363236400041ab88b20002041c083000106a60028440834f11f400041a386be00020cec2db000106663fc8000832f0ef4000419587ae00020c7c8770001062e72f8000830b27bc0004181913e00020bdc5c9000105be45a800082cf25a400041518ae200020a7cddd0001052e49c800082930f6c0004145876600020a1c597000104ee674800082672a3400041319ba20002094c61b00010496591800082372b1c00041199aba0002088c6190001043e1f28000821723cc00040ff94f2000207ec8f50001036e06d800081f7332c00040f98e760002078cce300010376638800081b3300c00040d1967e0002066c9cf000102fe15980008163182400040ab8b26000204bc1a90001024e1328000810b183c000407f8b16000203ec361000101e62c6800080d7165400040618ae6000202fc3550001013e2e68000807b069c000402b87fe0002014c0010b9211bc13081dd0dfe0cd200fc2711071005e441800080172014004c309049100162bc8001800a21440048001001a1ec2000c005000221ac004822305762022004c0051046007c00487b1000221ac02f82b71011002600282b9104500160008017000a21641978005002e0adc000801f08122042002c01700120014014829700561474403800b009e00f441c850f0245002e015801700521e5414b8009000a19c4005801f0d1a048c0e18387087e119c42988c90e59013e002800b158a0022015c029001a005a014c0290056255201ec009003e1cbc002402b8052005c004800505a6007c04482b704c2013c00286710012007c2008791001600f4412872d005620b2027cca5036606840ce403d8342024a014c017005203e44034029802e007c34888030052098401e8005002e002414d8813090e104c3c782d300d60ddc2e780a902a100f600b8691000a002414d88130057104c068402985a6170c2da8009000a00ac02a402385761ee200bc0170046278c169800b0012001415d80290f8602d408d8003007a1a3c03c4029801200146b8800a803b291436740178002008c00b8d5b1021005e0118009000a007400b4023800208ac0218d6d0fe1006e3e887b88017000400d88590012007c0028029009e001400d88630d26008c14b80090016278c66181228017006c004800510c61a4c01182970002216400f868d038601840528123070e10fc289885311c218743a6816f0aca002a030c01b13c6013e0118001003621643068806805313f43548b168047006c01187af12aa006c04e880680470d4400dc001003621ac19f8339067a00141698671004613f4200857f0bd6360c63d883b0c1a38a44044023803621d400d801f000221ac011860d1012003401481c51075008e00286930036208c0028671000221ac19f833d003e195c63d826d101201340c5401b8046001400d801d00110136058836280970cb40b4841880530c0c0308328804700a4011876880530aec00d40238572006e00f800100120014014802300361adc02587b90006052427e868f07a61b3c3dd82c30a1e08641d8404b852e0004042832e8037007c00d80238052007c000800500461adc02587b902921eac27e83d30d9e0b0c1d8804f043227b43d4404b80520b4c01185b50012001400f800102ea02143cc882b00960a6c4088ca5065227b403581b310860ddc3ba85cf009201f437740238052008c3c5807f0f8500a6014868d009a0034001404d8052007c00d4029803e002400282d300521adc02684fd010a05243d583d30d9e0a6c16187bb07621a2c0a58218810b13f400f81750eb90136000882b04d6012e00080f90f7100a6000804f0456008e004801f000a05dc040400b85a617d400286930d7212ec21d83410b81000600480050002002c00ecd5b000d006e004800502ee0a3a005c00101a61bb4000801b00160ae43c8401b8002034c0028671001211cc20d801f18f627041ad8808801700040028671001211cc00f801b003a008c266815f0136018c52988dd131e00a440182611ad606944ee871b001500a600480050ce20b4c23985bf00e2312c36e801f16b60bf43828b4a8047007400082b90ed1007615d80008037000402586f08003007c01480011b8600a4630800d000300a402580010f861ebc0a987a8800300a46308029000a000400d801d08ae1e3c64b81868003001433882d3001211cc2df8023099a018c5da801f00e200045ae82fb0e0a12d45a5863b0bee136a000c01f005200140048473004613345da843305360004204809680030024239800505a6008c2668bb500e200a404a801f07e6021463485670c4600042804029800a19c4169800908e616fc01184cd00c62ed404a855b013e284c6c2842314a619444c78029052e115c625853d0dba2d7411c803d0eb2048c3d7402985a616fc0118009000a19c423984cd013e294c4c784290682108c3288d851426286c2ad8063176a02540488c4b0a7a1b7411c82fd0f56166c4124023804600a4026402380460a5c00282d30012012c00f8457005221443d788630246) (ReplayFast.packedGroup 6 0xae3d4809b002e0bb402b40158016076c087805f009e0364019813b07a2101c02d4009802a02740048113002900260158015001a03dc2fe849502fa02ac004876905d2049c02780970a7223b44da85290d0a1572004c0f7009a002415b82d4809b03dc0be804581be002a00ac093002900e6657800a802b02c40158015045603341748cc504850056005802b10121e3c01c80151022011414b82430d2617f43c38b5115920b5c12b825502821c3426184d5085616da022c00b0056005440880390f1e0ddc40185b90bfa07fc00486931976188c3c38bb90c7a0bf417f8257008900562bd804d002900e6005878f02fa031c01c88031976188c2dc82fd05fe0a8c2f58142805700ac04e802b001a00ac02a80690bce003400584cb08e605d402785b90bfa1b0416b80dd05d201c4100865b00f101a607b802a80ab01540c088ac80ab03dc0ba8055052e023c197405582ea17f4034818101ba0152055c1811a9101a600585b90bfa0604027803b015621ac3cc81c704a623b409a806881d3013c1ce402b812600ac058c72b0f8500ae01580cd0162132c07482e9057625843d640e98056132c06680b1100a11544b040cd8456031e02782610342075c54a81bf10d2085419440b18456022e181808b039608540bb8e3e815f094c09f402b8056024e6ad804f01e101a629f800a80571844141802a80a710ec33384150376014c04983b0805708ac01580af012e07ba015c01700560ba415d80af002a30ec349869901161eb2015c04f009a005427d84e9167a0184066401784c203e200ac097032d003e2fe828e801700ac0ab80150016003c00b402d8346021438940179242068c0a8817b029604cc05883b109c61b32007cd3f002a002c01486f9039a005c0d1815102f6052c115829d018e04cc058800f1056200c0888825166e207c04f8477040e0614016882c801f00a400b82b7102220243c7880b001e201201fc6f90f6e364c27180d080531be40d1839e804f1be40e4400f85ee042401f83430bfe067a005c157004e003c00585e7002e00541158955056e060c342882b0b4200a2013c5e7001e002c57d801712a1003e00580151036003c40386850cc6005c40884d911fa20141db83091c360aa43de820e801f002c40d8017102213646bc8017100e204426c82d70bd6003a005cd3f002a009c34280090456020400582bf0bcd015647288428017206c138800a804f34fc013822b00aa179c028810480ab206c40282710209009e00a8069004e08ac02a80510bcd02ae18285ec80ab009c0be85bb002e2044401881b101617f42e282d70976130c26a842d00aa02840968103162223b468081fa80ab005c408878f101205ec21f8055026a23b40c5405598960a9417e8628804f05f400b8261001e024c05f80270356015410940398d0a09841e380390ded01a669f8015045605f4018405582562e6a013c4e5004d005600a817b007a053a00acd3f02ae005402a80ab0cfa200c0888089002e20ac33180c7104a17141f9820900d20644266809f1962108a055c2b7015501a633e81a3034e01a2055c01500aa19f40d180170cc605444088473014e13340bd80ab018f05440c740a7834634c405340ab901604cc2e283f30bd6058c2a040a78346069c36684eb1679015600b8015014e015441588351006132c1158d4d153207f202ac055002a029c1158d4d056e179c0bd8017018e17f405584971016047c08e40ab82f6029c6a68017102211cc0a880798076031c2fe881309961b8c19186c1011a0d0406e80e9061213c419680ab00f1015615b822b002a07b400b8811014e35340bd8055018f09840d083290dfe0772055c5df03f1029e331863102dd01c60ba8309065a23b4063852f0a05015623986631036202c26585af100a0edc18485fd0b8a0fcc31e85230a81005600a8055002e2164239815102f600f409780ab10420a6c42d868b02ba079a02acd3f002b055c00a81a3002e339c11581cd00aa20ac3c888231006059c41680710a422ff425d84bd099a1b3c2f5813680e3005c115805510561e4441188030112059c416807106ee144c3388cb316ea029a0b3c0890d1607b40b3852080ab0a6c15b881300aa1a2c23d81678b8a0fcc04b820881af10a406b855482af05ec078c0f11ad504de23986710a2632cc4ce8b75014e17141f98c2f0a6e08cc09b8708814f0c1c1b586210821005600a86ed10420a6c0b94015802a055c0bd8017032a07046a683bf0362029c0c5802f092e23b406380e882af04bc2f5801700362f2437a412f807a059a00ac5e7002a005c0ab82b705d204ba0abc5e7002a1a4c00b85b11021005600a8017037a17ac04980bf04260b5c2658b9a801f0684130800f038500561d383af002a0b3c0b441078d6a105c25c816d018e14b4083815682d30414115412f97c220aa082c17b04c2062a013c105025e05e40b48775004d05760a885cb02b9003e0078228843713f436c413189de1244098421981622d0a00ac17b02a2059c00a8078842f121c209811882df07040b741ad83061a143bf81ac8427024c05f8ba0841f1a141db83090bb908360d184fd0d9d01f603e80af0775082e33e81c8841305ec0a8820883cf214c1f985c503cd08260b381e70155000611f800083e7163c00041f18ede00020f7c325000107b61ac800083d7))) (q (q (ReplayFast.packedGroup 6 0x5d400385e7056e17f4138881f015e0e92008c00b08f619cc19d83f30b721d4417584d302d6313462e8a7300c6151c325815b0b6e320461f400f8006206c115800110160fcc23d800f0bfa09c471381610749003e00384d30a76151c40281590421001e0058261034205d419486f7006a01240ea863502c9000e005800f000e19e423986230b7236cc0088003005e007400cc00b0cf2188c1ea83f3188a006432081550bfe17c412b86c30b6e2c8409c8c2e805f06e425d801d001611cc2dc862307e6192400c86410a8e145c0378705001608bc1188192803b00042904003800e003c0088001000608aa008c00b0cf2188c23983d50b7236cc000878f10160fcc6228641003a1ea40178011001a200a017c00b0c4616e4000880b07e619040dc84bb0c92151c28b815900de002c3c783290e0a0bcc1178192803b002c2f5800110160fcc3c785b908e6068c35b8475014e1b3c25d84ff09d619242a3801d167a145c06b85d1068616dc12a80e28007002c06782bb043a000a007c00b000e19e4000800f0c4616e46d9802f0bd21e8c442800d002220d2017c00b0cf2188c2dc80071b6605dc007802f00760202017c00b0cf2188c1ea85b908e6000440d880b0d262ee4314854907e6136c32089790e8608c40378258801f001c1158177001e00bc73b873c805f001c1158177001e00ec147400f88e6003a00ec3f50849001e0038297003a0cbc308801d800e0034017801d000d000e001868f0f75007600581a3009e016c10e8c450bd6083417c868f0006057c00e405b8002033a027c00b0002202c2de83f3134617ac04b80da805f002c0008007001a295c33c86230b7205dc6d983d5001e00ec14780cf0bca0fcc622825504ae00642fe85ff0be22c843b88648801f002c000881b10161ea41f98c4504d2003a003c0070456013c4a8800b0cf2000431185b900b6017c15b88250112208c3c883f307aa00ba02fc00b0002086c15b89d480b7073c0d080da809f204410b80c2805f311432081550bfe17c412b8b210b6e056c6174011801619e431183d507e6311432081550bfe17c412b80110d85001e6a48007007608ac0bb8175014a1bac19888ed005e051a026c367038900ee6b887508013014439e400780160004401880b0b7a188c1f9803902ee1904402825303c208aa000c0090002001a015c00b0b721a7c3118b510a1a06340794017807e200c01c88048013001c1018007001a001c00b8009005601ec33e804f053a00ec055809f056e207c4c68a13032220b408b85388077002c004802b0cfa0a7401d804f00f616e4105867303462044401880508e61334215805b009a1b2402f8057021a25ac1e281d880bf196c32a80ff0476204a02dc275026a0bd457a812101d1015e00583af01710136005878f101217ac06884a1122e094c12a819b0e7e2a0c19a402b801600ac07b86230b7219cc02780ab08e6013415b82e71426027c2408925030a12341a0859d06ca0152026c00b0c4616e400480c310062174402829d009a1b1c0a1404d8016002401d804f034604a43678a6d020e268c47683eb0a7201fc0ec402b801605d400480f70c4616e433981a306ee013c01d89a9038e094c05584731b660f5431f86410bd617c42ff83eb0d9e136c0ec84bb0eae0d04191842106d2306a00bc181000f002400386f9005a153c0d383b0802b2dec258400781260024003822d002e002400380150cfa068c0af822b09a2143467a8543099a030200bc009000e19f40da40158cfa0c840534007801600ac00380150cf233d41158297002e144c2dc850f16a2192c34d869d14ce354c50a89bd027a08e4386873f1b1d00ae00380150456002c14b867919ea188c2dc8a1507aa031c00b85130a1e06244df89bd17c6299c11a813d06021a6c22e878d0e91005e17c8812800f08ac004868f000e000a00ac00b0012005411580b5000e028a00ac1d3145e043a004c04d0012005c3e18015057220d40b884450cc2063a004c00b002e1f0c01588ad08f2002404d8057009e00f431180fd0a0206cc0f5402b8056015e0588017809a005a02ac04f14b1013600a800183060034005804f0002133a00bc093002d00de00584d90d262b245a882d7028217bc2fd80368067002c3498cbb16a2209c0a081a5129e00cc26c88fd17720b5c2f7803700830d6c3d64037813611e458d81f4806720ac01c8036802f005400b801b8d0a0b7c115401780361a4c00b80090066006c00b8015001210fc005869319760b5c2f785fb16a22a440a082eb0f5201cc408809903e900ce35e82eb0f52204c58d88108037005c00484d90c21005e005801706ea005424780330249005e00a848f033a002420984ed00360cac08784bb15c6005a00dc48f082613b40ce8685069a19541f083b10dee1dca00bcb3d00c2042c02781f30d2a02fa00ac015002e080c08940158012006c3e18015116e0104027803d03e20a44015808d115a1334231401b808200ac144800900361ee447e87ac80370024015803d0512253c00d402b807a00ac33489e6808302c400bc00909a6386c00b4015802a1f0c05880410de1005600a804d008309ec027803d00810136026801505120024269801b0a761eb200dc01b0572026c40f82e500ad013600a848508260caa015c03d0331005600a80090c2200ac1758af900ad) (ReplayFast.packedGroup 6 0x24005800f001a000400288070b7219cc2398779087e284c1ba801110a6125c1b383f315360e0405b8021014203b2008c14301f6020c0428406800b003c00680010016201c2dc8863000a0dfc00880510ef234fc23081df10a60abc00f40119cea003a002c009001a0004005800f10c6174c40388510ce6001400880130ef234fc23081df10a60d9c22f8c4d01c9004e0058001001a003c0028863100e19cc34987791a7e03bc23085770b12214c095825b03a10016000886300260004005800f100e132c2398a63107221442dc87791a7e271415782850009004e004800f00160034000886308e619cc2a484cb0ba6201c3ca88511972188c0fb8a910d26048c314849b131e0bf40ac8e58802300040068ae700b1003e004800110b100266b68009001a00440984009801a02a4000800d00221244403806d10c6003c42880131a7e03ac02e8009063e039c08c4013801a0314008c00d0406002c00085b90ce6201c007847b056e025c006800b0002003c00888630836048c0548367044a2a1c6ed83410352274c08d8470802335b400880a900190046008847b001d0046006800b0b72004400982e91c4e2a4c626816b18ba12ec36c800108362144007885b0a361d3c00583f300990046000800d0d6e1e54403800f0302004400781a10016000400a885b044a0d0402984fb09d205145a1806100d5005610b800c80270004403400f800200340c08852801b0004032400392420792000c0031ab60002003c00b075e114a000c0010406000a000c00f000600040038835034619f436681a71a622cdc07a8056800f000400182b902a61f0a000c00f0006001c3428013000e000c0c3800b0d0a00542dc8673000600041b980171076091403a80dd1c3617f435d8cfb09b2193402380bb0019005e1448002802b000c00d801384e201d2003c00114ae001c1f9801319fa0052009c003002a09a47138040800f001c67e801a801f004c0018001002e209400784770085005e0058003007a034c65787668027000400b8aa7001f002c001800f106a208c00088250b7200f4144890d052a207c334869f00262b240a4801905e61be40f4401b80060004144883c802f003c0018017121a01dc001401780060a2401c884c801f006c00b8183002a1a4c413800e8037005400b80031ad6000c0598032802f1a4c00186b7034a24346b581770cd2005c023801303c5005e6b68002802b02b40014007800600045eb8d6a8007000c00381ad0006001c00d400d886a2112004c00b02020052003c003000e002400b8001001a0074011846b08c22214012808710f5008e005800d0b72188c0c18673000236cc01186f9053a00941b38519171e21bc6168ddb0b4615bc179829f064e0cd439b82530aae136a012c00b104a27b441e40238016188c442883506ce2e3c616829f0b450076005881b100600fc6578804802f000c004801703060112004c007001208ac0058001087e24042bb835c8013002c3118001087e240440587a9171e02f40808802800f000c0038009003a0adc240401d802e002c2458051030600342f382b70df20a7440f869f00562814564401580161a4c31186730c522d4462d8c4d19f6005200bc1830192060c00585310651002600382f9000e000c00b8009104e0532004c0290011005e00b8003004e001c00e873d0d260bac35e84d90045007600b8003004e001c39e800305d61a4c20984830d7a12ec5f840178006001c01380170e7a09840be812b0045005e24184130af62fc200ac1410949001e001801d000e005400680170049005600586230002202c2de88131012000c03987a9004a00fc402869f035e204404c8ac911c205042158b7116d200543bb40258f1e009440d40078016000c00e8813004e206c349802f0306001c425402f8016000c013881b0d2600041b987a916a200dc28688110906357c115401d8f1e00a440d801d004b002c2fe86930f0e2b245a882d704aa095c0a084a3096e109a00ec02910361a4c0be800f80162b24003c2f30651000e003800301aa001c001800d001e00743a88e2701c233f408a401d801e0004003800d14ae000c045801d004a0aec18e87c2804b002c1f9800d0c9e0c3c000837304c20cb40ac82150a8e30bc1c981bf09761434335804b089e01f424f401d800e003402d400f8002001c0068a5700060c3c40d880b0f520fcc134808b100a09c4130832d02b228c44bc84bb00fa2042003c00b0006001c105867d0b72009401d80d300f60a7400e847b07e602440aa82b7103e10ac00783130dee019c01a817f005e133404f854702b61a0a017c0cb065d003e005847b000219cc19d867d001e20b45098367009200bc54387528093002c1f9847b0cfa16e4007882d06ce00bc0e2403b80060c8400340258016000c003867d0002202c053822b053a201406983f308f6200c3c7820b0b7219cc215815500760c4c37b831100ce00d40bf80491026319424b8225187a0d9c20d8a87004a06a438a88dd02b6112a024c00b0cfa029c0d186550196204426685410a1a1a9c102894d07520ebc357403b80160004405847b0cfa029c3c78673001e204c1128367150e00bc0d484cd012a06da017c00b07e611ec2dc83b911ba08f4321400f8cfa068c32a81170d4a0cd4286895e800f000c007822b01a6000400e80910022)) (q (ReplayFast.packedGroup 1 0x4006800f087e0dd4230857710a612546ac8054800f003c005800108c2068c27b801110a615dc490864f005a1b240038218802300342c480308013) (ReplayFast.packedGroup 0 0x8203001900060078001100e001400487791a7e001c04f80030016))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h28 h32 h56 h58 h60 h64 h66 h73 h84 h94 h122 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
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
  have good : Claims4 f s2482749 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4016,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1077,Z2055,Z2770⟩,⟨⟨(R u71 Z369 71),Z4108,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1288,(R u60 Z2243 60),(R u57 Z3014 57)⟩,⟨(R Z625 u5 5),(R Z1574 u32 32),Z2376,(R (R Z3316 u120 120) u124 124)⟩,⟨Z802,(R Z1843 u164 164),(R (R Z2563 u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨Z141,(R Z4035 u32 32),Z141,Z141⟩,(R Z1124 u94 94),(R (R Z2138 u58 58) u170 170),(R u56 Z2808 56)⟩,⟨⟨(R u66 Z477 66),Z4130,(R u66 Z477 66),(R u66 Z477 66)⟩,(R Z1367 u155 155),Z2276,(R u57 Z3123 57)⟩,⟨Z682,Z1598,Z2409,Z3385⟩,⟨(R u84 (R u66 Z902 66) 84),(R u37 Z1885 37),(R Z2618 u179 179),Z3929⟩⟩,⟨⟨⟨Z267,Z4055,Z267,Z267⟩,(R u71 Z1163 71),Z2188,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z509,Z4152,Z509,Z509⟩,(R Z1468 u157 157),Z2333,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z725 7),Z1712,(R (R Z2456 u64 64) u176 176),Z3545⟩,⟨(R u84 Z950 84),(R Z1931 u166 166),(R u56 Z2659 56),Z3955⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4074 u32 32),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1219 84),(R u60 Z2226 60),(R u121 Z2939 121)⟩,⟨Z573,Z1508,Z2356,(R (R Z3235 u64 64) u191 191)⟩,⟨Z773,(R u66 Z1758 66),Z2486,Z3663⟩,⟨Z1025,(R u37 (R u7 Z1974 7) 37),(R u101 Z2738 101),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4020,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1087,Z2064,Z2784⟩,⟨⟨(R u1 Z392 1),Z4114,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1305,Z2254,(R u121 Z3038 121)⟩,⟨(R (R Z647 u69 69) u73 73),Z1583,Z2380,Z3321⟩,⟨Z808,Z1861,Z2579,Z3868⟩⟩,⟨⟨⟨(R u66 Z178 66),Z4040,(R u66 Z178 66),(R u66 Z178 66)⟩,(R Z1128 u94 94),(R (R Z2143 u58 58) u170 170),Z2817⟩,⟨⟨(R u66 Z481 66),Z4134,(R u66 Z481 66),(R u66 Z481 66)⟩,Z1384,(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨(R Z699 u94 94),Z1642,Z2418,Z3443⟩,⟨(R u84 (R u66 Z906 66) 84),(R u101 Z1892 101),Z2643,Z3942⟩⟩,⟨⟨⟨Z287,Z4059,Z287,Z287⟩,(R u71 Z1171 71),(R Z2195 u171 171),(R u57 Z2922 57)⟩,⟨⟨Z529,Z4160,Z529,Z529⟩,(R Z1472 u157 157),Z2340,(R Z3205 u122 122)⟩,⟨(R u71 Z740 71),Z1729,Z2463,Z3608⟩,⟨(R u84 Z997 84),(R u101 Z1935 101),(R u84 Z2677 84),Z3962⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4082,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1232 u120 120),Z2230,(R u121 Z2943 121)⟩,⟨(R Z593 u92 92),Z1518,Z2362,Z3259⟩,⟨Z787,Z1787,(R u57 Z2493 57),Z3670⟩,⟨Z1032,(R u101 (R u71 Z2000 71) 101),Z2748,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4025,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1093,(R u57 Z2076 57),Z2797⟩,⟨⟨Z444,Z4118,Z444,Z444⟩,(R (R Z1338 u92 92) u122 122),Z2262,Z3105⟩,⟨Z656,Z1588,Z2385,Z3327⟩,⟨Z864,Z1868,Z2590,Z3905⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4044,(R u66 Z182 66),(R u66 Z182 66)⟩,(R u7 Z1137 7),Z2150,Z2850⟩,⟨⟨Z485,Z4140,Z485,Z485⟩,(R Z1390 u92 92),(R u101 Z2316 101),(R u121 Z3144 121)⟩,⟨(R Z703 u94 94),(R (R Z1655 u92 92) u94 94),Z2430,Z3488⟩,⟨(R u66 Z910 66),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2647,Z3946⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4065 u32 32),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1177,Z2218,(R u57 Z2926 57)⟩,⟨(R (R Z545 u67 67) u73 73),(R Z1494 u94 94),Z2344,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u71 Z748 71),Z1749,Z2475,Z3633⟩,⟨(R u84 Z1008 84),(R u101 Z1939 101),Z2700,Z3966⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4091,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1244 57),Z2234,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z598 u92 92),(R Z1524 u32 32),Z2368,Z3263⟩,⟨Z794,(R (R Z1813 u67 67) u97 97),(R u121 Z2516 121),Z3742⟩,⟨Z1051,(R u56 Z2025 56),(R u56 Z2757 56),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4029,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1105,(R (R Z2112 u73 73) u97 97),(R Z2802 u120 120)⟩,⟨⟨Z452,Z4122,Z452,Z452⟩,(R u28 Z1342 28),(R Z2272 u124 124),(R u57 Z3112 57)⟩,⟨(R Z677 u142 142),Z1592,Z2394,Z3353⟩,⟨Z882,(R u37 Z1875 37),Z2594,Z3921⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4050 u32 32),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1149 7),(R Z2167 u122 122),(R Z2857 u120 120)⟩,⟨⟨Z497,Z4146,Z497,Z497⟩,(R u60 (R u28 Z1404 28) 60),Z2325,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1666 1) 37),Z2437,Z3501⟩,⟨Z935,(R u37 Z1908 37),(R u60 (R u56 Z2652 56) 60),Z3951⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4070 u32 32),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1203 u20 20) u32 32),Z2222,(R u121 Z2935 121)⟩,⟨(R u28 Z558 28),(R Z1498 u94 94),Z2348,Z3231⟩,⟨Z758,(R u66 Z1754 66),Z2482,Z3645⟩,⟨(R (R u84 Z1020 84) u92 92),Z1958,(R Z2722 u181 181),Z3971⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4104,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1254 57),(R u60 Z2239 60),(R u57 Z3010 57)⟩,⟨Z605,Z1568,Z2372,Z3306⟩,⟨Z798,Z1819,Z2541,Z3756⟩,⟨(R (R Z1072 u69 69) u81 81),(R u56 Z2031 56),(R u56 Z2766 56),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4017,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,Z1078,(R Z2058 u120 120),Z2771⟩,⟨⟨(R u71 Z370 71),Z4109,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u28 Z1299 28),Z2250,(R u57 Z3015 57)⟩,⟨Z628,Z1580,Z2377,Z3317⟩,⟨Z803,(R Z1844 u164 164),(R (R Z2565 u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨Z159,Z4036,Z159,Z159⟩,Z1125,(R (R Z2140 u58 58) u170 170),(R u56 Z2811 56)⟩,⟨⟨Z478,Z4131,Z478,Z478⟩,Z1378,(R u37 Z2278 37),(R u57 Z3124 57)⟩,⟨Z683,Z1603,Z2411,Z3386⟩,⟨(R u84 Z903 84),(R u37 (R Z1888 u5 5) 37),(R Z2619 u179 179),Z3935⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4056,(R u66 Z284 66),(R u66 Z284 66)⟩,(R u71 Z1165 71),(R Z2191 u171 171),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,(R Z1469 u157 157),Z2335,Z3186⟩,⟨(R u71 Z733 71),Z1723,(R (R Z2458 u64 64) u176 176),Z3546⟩,⟨(R u84 Z952 84),(R u101 Z1932 101),(R u60 Z2661 60),Z3958⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4077 u32 32),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1220 84),Z2227,(R u121 Z2940 121)⟩,⟨Z576,Z1509,Z2358,(R (R Z3236 u64 64) u191 191)⟩,⟨Z776,(R Z1759 u97 97),Z2487,Z3665⟩,⟨Z1027,(R u101 (R u71 Z1988 71) 101),(R u101 Z2740 101),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4022,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1088,(R u57 Z2067 57),Z2786⟩,⟨⟨(R u1 Z398 1),Z4115,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1313 u58 58) u154 154),Z2256,(R u121 Z3039 121)⟩,⟨(R (R Z651 u69 69) u73 73),Z1584,Z2381,Z3322⟩,⟨(R u1 Z814 1),Z1865,Z2586,Z3895⟩⟩,⟨⟨⟨(R u84 (R u66 Z179 66) 84),Z4041,(R u84 (R u66 Z179 66) 84),(R u84 (R u66 Z179 66) 84)⟩,Z1129,Z2144,Z2832⟩,⟨⟨Z482,Z4135,Z482,Z482⟩,Z1387,(R u101 Z2307 101),(R u121 Z3138 121)⟩,⟨Z700,Z1652,Z2420,Z3445⟩,⟨(R u66 Z907 66),(R u101 Z1895 101),Z2644,Z3943⟩⟩,⟨⟨⟨Z289,Z4060,Z289,Z289⟩,(R u71 Z1172 71),Z2198,(R u57 Z2923 57)⟩,⟨⟨Z538,Z4161,Z538,Z538⟩,(R Z1473 u157 157),Z2341,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u71 Z742 71),(R Z1734 u2 2),Z2465,Z3610⟩,⟨(R u84 Z999 84),(R u101 Z1936 101),(R u84 Z2683 84),Z3963⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4085,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1235,(R u60 Z2231 60),(R u121 Z2944 121)⟩,⟨(R Z595 u92 92),Z1519,Z2365,Z3260⟩,⟨Z788,Z1788,(R u57 Z2497 57),Z3691⟩,⟨Z1034,Z2011,Z2753,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4026,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R Z1101 u150 150),(R u121 Z2093 121),Z2798⟩,⟨⟨Z446,Z4119,Z446,Z446⟩,(R (R Z1339 u94 94) u122 122),Z2264,(R u57 Z3106 57)⟩,⟨Z663,Z1589,Z2388,Z3328⟩,⟨Z869,Z1869,(R Z2591 u122 122),Z3907⟩⟩,⟨⟨⟨(R u84 (R u66 Z183 66) 84),Z4045,(R u84 (R u66 Z183 66) 84),(R u84 (R u66 Z183 66) 84)⟩,(R u7 Z1139 7),Z2156,(R Z2853 u120 120)⟩,⟨⟨(R u66 Z486 66),Z4141,(R u66 Z486 66),(R u66 Z486 66)⟩,(R Z1391 u92 92),(R u101 Z2317 101),(R u121 Z3149 121)⟩,⟨(R Z704 u94 94),(R Z1656 u94 94),Z2432,Z3495⟩,⟨Z917,Z1905,(R u56 Z2648 56),Z3948⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4067 u32 32),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1182,Z2219,(R u57 Z2927 57)⟩,⟨Z546,(R Z1495 u94 94),Z2345,Z3211⟩,⟨(R u71 Z749 71),(R u66 Z1751 66),Z2477,Z3635⟩,⟨(R u84 Z1012 84),(R u101 Z1940 101),(R u37 Z2706 37),Z3968⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4093,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1245 57),(R u60 Z2235 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z599,Z1553,Z2369,Z3293⟩,⟨Z795,(R (R Z1814 u67 67) u97 97),(R u121 Z2519 121),Z3746⟩,⟨Z1053,(R u56 Z2028 56),Z2758,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4032,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1112,Z2117,(R Z2803 u120 120)⟩,⟨⟨Z453,Z4123,Z453,Z453⟩,(R u28 Z1347 28),(R Z2273 u124 124),(R u57 Z3116 57)⟩,⟨(R Z678 u142 142),Z1594,Z2401,Z3359⟩,⟨(R (R Z885 u2 2) u20 20),(R u37 Z1876 37),Z2606,Z3923⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4051,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1151 u151 151),(R Z2168 u122 122),(R u56 Z2862 56)⟩,⟨⟨Z500,Z4147,Z500,Z500⟩,(R u60 (R u28 Z1410 28) 60),Z2329,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1672 1) 37),Z2439,Z3505⟩,⟨(R Z938 u20 20),(R u37 Z1910 37),(R u56 Z2653 56),Z3952⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4071 u32 32),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1209 84),Z2223,(R u121 Z2936 121)⟩,⟨(R u28 Z560 28),Z1505,Z2349,(R (R Z3232 u64 64) u191 191)⟩,⟨Z762,Z1755,Z2483,Z3649⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1962 7) 37),(R u101 Z2729 101),Z3972⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4105,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1265 121),(R u60 Z2240 60),(R u57 Z3011 57)⟩,⟨Z609,Z1569,Z2373,(R (R Z3311 u120 120) u124 124)⟩,⟨Z799,Z1822,Z2551,Z3757⟩,⟨(R (R Z1074 u69 69) u81 81),Z2033,(R u56 Z2767 56),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4018,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1082,(R Z2060 u120 120),Z2772⟩,⟨⟨Z386,Z4112,Z386,Z386⟩,(R u28 Z1300 28),Z2251,(R u121 Z3036 121)⟩,⟨Z635,Z1581,Z2378,Z3318⟩,⟨Z804,Z1846,(R (R Z2567 u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),Z4038,(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,(R Z1126 u94 94),(R (R Z2141 u58 58) u170 170),(R u56 Z2813 56)⟩,⟨⟨Z479,Z4132,Z479,Z479⟩,Z1379,(R u37 Z2291 37),(R u121 Z3132 121)⟩,⟨Z685,Z1605,Z2414,Z3388⟩,⟨(R u84 (R u66 Z904 66) 84),(R u101 Z1889 101),Z2641,Z3939⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4057,(R u66 Z285 66),(R u66 Z285 66)⟩,(R u71 Z1167 71),(R Z2193 u171 171),(R u57 Z2919 57)⟩,⟨⟨Z525,Z4156,Z525,Z525⟩,(R Z1470 u157 157),Z2336,Z3187⟩,⟨(R u71 Z736 71),Z1724,(R (R Z2460 u64 64) u176 176),Z3551⟩,⟨Z961,(R u101 Z1933 101),(R u60 (R u56 Z2664 56) 60),Z3959⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4078 u32 32),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1222,Z2228,(R u121 Z2941 121)⟩,⟨Z577,Z1510,Z2359,Z3246⟩,⟨(R Z779 u32 32),Z1765,Z2488,Z3666⟩,⟨Z1028,(R u101 (R u71 Z1997 71) 101),(R u101 Z2742 101),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4023,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1089,(R u57 Z2070 57),Z2788⟩,⟨⟨Z440,Z4116,Z440,Z440⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2258,(R u121 Z3040 121)⟩,⟨Z652,Z1585,Z2382,Z3324⟩,⟨(R u1 Z821 1),Z1866,(R Z2588 u122 122),Z3897⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4042,(R u66 Z180 66),(R u66 Z180 66)⟩,(R u7 Z1132 7),Z2145,Z2843⟩,⟨⟨(R u66 Z483 66),Z4138,(R u66 Z483 66),(R u66 Z483 66)⟩,(R Z1388 u92 92),(R u101 Z2310 101),(R u121 Z3142 121)⟩,⟨(R Z701 u94 94),(R (R Z1653 u92 92) u94 94),Z2421,Z3469⟩,⟨Z908,(R u101 Z1896 101),Z2645,Z3944⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4063,(R u66 Z290 66),(R u66 Z290 66)⟩,(R u71 Z1174 71),Z2203,(R u57 Z2924 57)⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z4167,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,Z1487,Z2342,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u71 Z745 71),(R Z1735 u2 2),Z2472,Z3613⟩,⟨(R u84 Z1002 84),(R u101 Z1937 101),(R u84 Z2689 84),Z3964⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4087,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1239 57),Z2232,(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z596 u92 92),Z1520,Z2366,Z3261⟩,⟨Z790,Z1791,(R u57 Z2499 57),Z3694⟩,⟨(R Z1044 u5 5),Z2022,(R u56 Z2754 56),(R Z4002 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4027,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R Z1102 u150 150),(R u121 Z2096 121),Z2799⟩,⟨⟨Z447,Z4120,Z447,Z447⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2267,(R u57 Z3110 57)⟩,⟨Z668,Z1590,Z2389,Z3351⟩,⟨Z871,Z1870,(R Z2592 u122 122),(R Z3909 u32 32)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4048,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u7 Z1146 7),(R Z2164 u122 122),(R Z2855 u120 120)⟩,⟨⟨(R Z489 u73 73),Z4142,(R Z489 u73 73),(R Z489 u73 73)⟩,(R Z1392 u92 92),(R u101 Z2320 101),(R u121 Z3150 121)⟩,⟨Z705,(R Z1657 u92 92),Z2434,Z3498⟩,⟨Z930,(R u37 Z1906 37),(R u60 Z2649 60),Z3949⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4068 u32 32),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u56 Z1186 56),Z2220,(R u57 Z2928 57)⟩,⟨(R u28 Z552 28),(R Z1496 u94 94),Z2346,Z3225⟩,⟨(R u71 Z751 71),Z1752,Z2478,Z3642⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 Z1941 101),(R u37 Z2712 37),Z3969⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4099,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1248 57),Z2236,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z600,Z1565,Z2370,Z3294⟩,⟨Z796,(R (R Z1817 u67 67) u97 97),(R u121 Z2525 121),Z3752⟩,⟨Z1058,Z2029,(R u56 Z2764 56),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4033,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1115,Z2126,Z2806⟩,⟨⟨Z456,Z4128,Z456,Z456⟩,Z1353,(R Z2274 u124 124),(R u57 Z3117 57)⟩,⟨Z679,Z1595,Z2404,Z3382⟩,⟨(R (R Z887 u2 2) u20 20),(R u37 Z1879 37),(R Z2615 u179 179),Z3925⟩⟩,⟨⟨⟨Z247,Z4053,Z247,Z247⟩,(R u71 Z1158 71),(R Z2169 u122 122),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z503,Z4148,Z503,Z503⟩,Z1447,Z2330,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1677 1) 37),Z2444,Z3519⟩,⟨(R Z940 u20 20),(R u37 Z1911 37),(R u60 Z2655 60),Z3953⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4072 u32 32),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1210,Z2224,(R u121 Z2937 121)⟩,⟨(R u28 Z563 28),Z1506,Z2353,(R (R Z3233 u64 64) u191 191)⟩,⟨Z765,(R u66 Z1756 66),Z2484,Z3651⟩,⟨(R (R u84 Z1022 84) u92 92),(R u37 (R u7 Z1971 7) 37),(R u101 Z2732 101),Z3973⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4106,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1268 121),Z2241,(R u57 Z3012 57)⟩,⟨(R Z620 u5 5),Z1571,Z2374,(R (R Z3312 u120 120) u124 124)⟩,⟨Z800,(R Z1839 u164 164),Z2560,Z3810⟩,⟨(R (R Z1075 u69 69) u81 81),Z2048,(R u56 Z2768 56),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z4019 u32 32),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1083,(R Z2061 u120 120),Z2778⟩,⟨⟨(R u1 Z389 1),Z4113,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u28 Z1302 28),Z2253,(R u121 Z3037 121)⟩,⟨Z641,Z1582,Z2379,Z3319⟩,⟨Z806,Z1852,Z2573,Z3866⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z4039,(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,(R Z1127 u94 94),(R (R Z2142 u58 58) u170 170),(R u56 Z2815 56)⟩,⟨⟨(R u66 Z480 66),Z4133,(R u66 Z480 66),(R u66 Z480 66)⟩,Z1381,(R Z2299 u173 173),(R u121 Z3136 121)⟩,⟨Z693,Z1641,Z2415,Z3390⟩,⟨(R u84 Z905 84),(R u101 Z1891 101),Z2642,Z3941⟩⟩,⟨⟨⟨(R u66 Z286 66),Z4058,(R u66 Z286 66),(R u66 Z286 66)⟩,(R u71 Z1169 71),(R Z2194 u171 171),(R u57 Z2921 57)⟩,⟨⟨Z526,Z4157,Z526,Z526⟩,(R Z1471 u157 157),Z2339,Z3198⟩,⟨(R u71 Z739 71),Z1726,(R (R Z2461 u64 64) u176 176),Z3604⟩,⟨(R (R Z969 u67 67) u81 81),(R u101 Z1934 101),Z2676,Z3961⟩⟩,⟨⟨⟨Z334,Z4079,Z334,Z334⟩,(R u84 Z1225 84),(R u60 Z2229 60),(R u121 Z2942 121)⟩,⟨Z579,Z1517,Z2361,Z3258⟩,⟨Z785,Z1773,(R u57 Z2490 57),Z3668⟩,⟨Z1030,(R u101 (R u71 Z1999 71) 101),(R u101 Z2745 101),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4024,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1091,(R u57 Z2074 57),Z2796⟩,⟨⟨Z441,Z4117,Z441,Z441⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2260,(R u121 Z3041 121)⟩,⟨Z653,Z1586,Z2383,Z3325⟩,⟨(R u1 Z823 1),Z1867,(R Z2589 u122 122),Z3903⟩⟩,⟨⟨⟨(R u84 (R u66 Z181 66) 84),Z4043,(R u84 (R u66 Z181 66) 84),(R u84 (R u66 Z181 66) 84)⟩,(R u7 Z1135 7),Z2147,Z2847⟩,⟨⟨(R u66 Z484 66),Z4139,(R u66 Z484 66),(R u66 Z484 66)⟩,(R Z1389 u92 92),(R u101 Z2311 101),(R u121 Z3143 121)⟩,⟨(R Z702 u94 94),(R (R Z1654 u92 92) u94 94),Z2427,Z3472⟩,⟨(R u66 Z909 66),(R u101 Z1901 101),Z2646,(R Z3945 u32 32)⟩⟩,⟨⟨⟨Z293,Z4064,Z293,Z293⟩,(R u71 Z1175 71),Z2217,(R u57 Z2925 57)⟩,⟨(R (R Z541 u67 67) u73 73),Z1493,Z2343,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u71 Z746 71),(R Z1737 u2 2),Z2473,Z3632⟩,⟨(R u84 Z1003 84),(R u101 Z1938 101),(R (R Z2694 u120 120) u124 124),(R Z3965 u32 32)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4089,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1242 57),(R u60 Z2233 60),Z2999⟩,⟨(R Z597 u92 92),(R Z1521 u32 32),Z2367,Z3262⟩,⟨Z791,Z1799,(R u57 Z2503 57),Z3696⟩,⟨(R Z1046 u5 5),(R u56 Z2023 56),(R u56 Z2755 56),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4028,(R u66 Z87 66),(R u66 Z87 66)⟩,Z1103,(R u121 Z2102 121),(R Z2800 u120 120)⟩,⟨⟨Z450,Z4121,Z450,Z450⟩,Z1341,(R Z2270 u124 124),(R u57 Z3111 57)⟩,⟨(R Z673 u142 142),Z1591,Z2392,Z3352⟩,⟨Z873,(R u37 Z1873 37),(R Z2593 u122 122),Z3915⟩⟩,⟨⟨⟨Z185,Z4049,Z185,Z185⟩,(R u7 Z1148 7),(R Z2166 u122 122),(R Z2856 u120 120)⟩,⟨⟨Z493,Z4145,Z493,Z493⟩,(R u60 (R u28 Z1398 28) 60),(R u101 Z2322 101),Z3158⟩,⟨(R u7 Z710 7),(R (R Z1658 u92 92) u94 94),Z2435,Z3500⟩,⟨Z932,(R u37 Z1907 37),Z2650,Z3950⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4069 u32 32),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u56 Z1198 56),Z2221,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z557,(R Z1497 u94 94),Z2347,Z3226⟩,⟨Z754,(R u66 Z1753 66),Z2480,Z3644⟩,⟨(R (R u84 Z1018 84) u92 92),Z1957,(R u37 Z2716 37),Z3970⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4103,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1253 57),(R u60 Z2237 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z602,Z1566,Z2371,Z3300⟩,⟨Z797,Z1818,(R (R Z2537 u81 81) u97 97),Z3754⟩,⟨Z1064,(R u56 Z2030 56),(R u56 Z2765 56),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4034,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1123 u94 94),Z2135,(R u56 Z2807 56)⟩,⟨⟨Z459,Z4129,Z459,Z459⟩,Z1358,(R Z2275 u124 124),(R u57 Z3118 57)⟩,⟨Z680,Z1597,Z2406,Z3384⟩,⟨(R u84 Z901 84),(R u37 Z1880 37),(R Z2616 u179 179),Z3927⟩⟩,⟨⟨⟨Z261,Z4054,Z261,Z261⟩,(R u71 Z1161 71),Z2170,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z506,Z4151,Z506,Z506⟩,Z1449,Z2332,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1678 1) 37),Z2450,Z3524⟩,⟨(R u84 Z948 84),(R u37 Z1913 37),(R u60 (R u56 Z2658 56) 60),Z3954⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4073 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1213 84),Z2225,(R u121 Z2938 121)⟩,⟨(R Z568 u140 140),Z1507,Z2354,(R (R Z3234 u64 64) u191 191)⟩,⟨Z771,(R u66 Z1757 66),Z2485,Z3661⟩,⟨Z1023,(R u37 (R u7 Z1973 7) 37),(R u101 Z2736 101),Z3974⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4107,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1274 121),(R u60 Z2242 60),(R u57 Z3013 57)⟩,⟨(R Z621 u5 5),Z1572,Z2375,(R (R Z3315 u120 120) u124 124)⟩,⟨Z801,(R Z1842 u164 164),(R (R Z2562 u58 58) u178 178),Z3820⟩,⟨Z1076,Z2052,(R u56 Z2769 56),Z4015⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482749 ok2482749)
