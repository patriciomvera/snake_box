import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2480146 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277079) (lf 286739) (lf 286739)) (lf 125905424130181) (lf 8412634141899923931268) (lf 15772442787)) (node (node (lf 253969) (lf 13422878792) (lf 253969) (lf 253969)) (lf 3288719403) (lf 909391) (lf 132506789159081)) (node (node (lf 47832446984211) (lf 16107536496) (lf 47832446984211) (lf 47832446984211)) (lf 1515669) (lf 4353827965996922093590) (lf 62129856946225)) (node (node (lf 10805829787) (lf 123158724870216) (lf 10805829787) (lf 10805829787)) (lf 96111964126363120197550110) (lf 6510321749) (lf 1007675))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (lf 88859811120685952352403462) (lf 114912455614661) (lf 1062975421309026468)) (node (node (lf 1187857) (lf 17046683655) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 123709085556937) (lf 16846282987)) (node (node (lf 18143619768341) (lf 105565599039546) (lf 18143619768341) (lf 18143619768341)) (lf 105015642742935) (lf 6510288983) (lf 8892402629997261095088)) (node (node (lf 2214797329) (lf 16107823216) (lf 2214797329) (lf 2214797329)) (lf 140200551833759) (lf 69825364451415) (lf 8188166236))) (node (node (node (lf 581639) (lf 3195219) (lf 581639) (lf 581639)) (lf 468400752277372964) (lf 876623) (lf 9076870068535266164902)) (node (node (lf 1812111379) (lf 126454038577176) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 102157552558725185994768402) (lf 132507057823917)) (node (node (lf 119307280490633) (lf 12885549120) (lf 119307280490633) (lf 119307280490633)) (lf 12953526425) (lf 119311441764505) (lf 2023651)) (node (node (lf 864779649745617040) (lf 131956428636256) (lf 864779649745617040) (lf 864779649745617040)) (lf 17248559281) (lf 1843297) (lf 9445881521099733975230))) (node (node (node (lf 110510650499205) (lf 10201653272) (lf 110510650499205) (lf 110510650499205)) (lf 8560118009301034107016) (lf 7315529805) (lf 7047258185)) (node (node (lf 46730922074117) (lf 126455112319016) (lf 46730922074117) (lf 46730922074117)) (lf 3959840803) (lf 119311307530389) (lf 110621361578709332567638062)) (node (node (lf 6241345557) (lf 14362001475) (lf 6241345557) (lf 6241345557)) (lf 35738356244535) (lf 14967087323) (lf 8523800663)) (node (lf 55528088969251) (lf 55530236715013) (lf 8302034753247350751392) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1204357) (lf 1204357)) (lf 15369281669) (lf 98530627489893313900199942) (lf 59930162274341)) (node (node (lf 647215) (lf 14227767303) (lf 647215) (lf 647215)) (lf 4228243499) (lf 1958095) (lf 1080992019110232232)) (node (node (lf 118207768879251) (lf 12214362166) (lf 118207768879251) (lf 118207768879251)) (lf 34638307680279) (lf 9076798002144061571270) (lf 508967238012370992)) (node (node (lf 10671579287) (lf 139651399532616) (lf 10671579287) (lf 10671579287)) (lf 140200686117051) (lf 761941) (lf 8255266875))) (node (node (node (lf 10000343173) (lf 3211591) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 128107668906181) (lf 61029808136231)) (node (node (lf 3288604689) (lf 100065759117336) (lf 3288604689) (lf 3288604689)) (lf 35737416622121) (lf 132505178579089) (lf 1941613)) (node (node (lf 396334361072549908) (lf 12482895930) (lf 396334361072549908) (lf 396334361072549908)) (lf 9076653869361651925158) (lf 5973401625) (lf 1007735)) (node (node (lf 6510092321) (lf 123159530176596) (lf 6510092321) (lf 6510092321)) (lf 35738356162593) (lf 105785658223678075989245982) (lf 572024230805094494))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (lf 92919941079177) (lf 1679555) (lf 7047274597)) (node (node (lf 12013707411) (lf 100066832859176) (lf 12013707411) (lf 12013707411)) (lf 132503030833321) (lf 14698602707) (lf 1080994218401956012)) (node (node (lf 7969822186296669536392) (lf 123158187999296) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 123709622493385) (lf 2056403)) (node (node (lf 6644080675) (lf 139653278580836) (lf 6644080675) (lf 6644080675)) (lf 581699) (lf 436900846807679008) (lf 141304358904033))) (node (node (node (lf 92919001391241) (lf 1409159) (lf 92919001391241) (lf 92919001391241)) (lf 102815948431523) (lf 14027432133) (lf 7584161833)) (node (node (lf 14295408787) (lf 12483657786) (lf 14295408787) (lf 14295408787)) (lf 1532083) (lf 121510330671253) (lf 132507192090799)) (node (node (lf 50579682525196) (lf 15301640259) (lf 50579682525196) (lf 50579682525196)) (lf 35738356211759) (lf 14967070875) (lf 7986667575)) (node (lf 1315106069256880132) (lf 97926681115943859833552900) (lf 9445746396616225063072) (lf 3178761)))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (lf 56627600613411) (lf 8486430125394151096454) (lf 486445941139210276)) (node (node (lf 1433745) (lf 15033171975) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 62128917192781) (lf 7315742819)) (node (node (lf 100615985488019) (lf 13893025846) (lf 100615985488019) (lf 100615985488019)) (lf 531458844581576742) (lf 9076798002144061472918) (lf 132507192074417)) (node (node (lf 14966579351) (lf 14362992726) (lf 14966579351) (lf 14966579351)) (lf 140200686117039) (lf 123160135155916) (lf 17114816699))) (node (node (node (lf 11074183301) (lf 3195211) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 7969930299079227113608) (lf 4353927054535982366758)) (node (node (lf 10805715081) (lf 13087473688) (lf 10805715081) (lf 10805715081)) (lf 62126769446953) (lf 132506252353681) (lf 7584194661)) (node (node (lf 88520954929301) (lf 123157785346106) (lf 88520954929301) (lf 88520954929301)) (lf 9076653868811560468630) (lf 48933972287513) (lf 1007715)) (node (node (lf 53330676293649) (lf 139652204838996) (lf 53330676293649) (lf 53330676293649)) (lf 35738289045536) (lf 140202833862871) (lf 572022031244836926))) (node (node (node (lf 40134925950981) (lf 3260783) (lf 40134925950981) (lf 40134925950981)) (lf 101716168335497) (lf 1925327) (lf 62129454243913)) (node (node (lf 14161240211) (lf 13087604776) (lf 14161240211) (lf 14161240211)) (lf 132504104607913) (lf 46734814781461) (lf 62129856929895)) (node (node (lf 3959644179) (lf 139650862661696) (lf 3959644179) (lf 3959644179)) (lf 12819325099) (lf 1008925627905638600) (lf 1728691)) (node (lf 11208532131) (lf 1630403) (lf 141302345490653) (lf 141304291786976))) (node (node (node (lf 6198790635083801870468) (lf 12483354682) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944579064430763) (lf 15906480325) (lf 128108608659657)) (node (node (lf 14295408773) (lf 13423181896) (lf 14295408773) (lf 14295408773)) (lf 12282388643) (lf 990909030104334484) (lf 140203773485287)) (node (node (lf 4228128799) (lf 16107044931) (lf 4228128799) (lf 4228128799)) (lf 69823350956063) (lf 1810525) (lf 16577781975)) (node (lf 11611185315) (lf 125908377215173) (lf 6778806307) (lf 3162383)))) (node (node (node (node (lf 873787397950718084) (lf 3326257) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540137507) (lf 3837319128084159971396) (lf 128108474179749)) (node (node (lf 1433759) (lf 15435874311) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 62128917192721) (lf 8255299691)) (node (node (lf 7895918115861830975622) (lf 125356540198966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015777091751) (lf 48934106603593) (lf 141303419314385)) (node (node (lf 4362346527) (lf 15302516836) (lf 4362346527) (lf 4362346527)) (lf 140200551866551) (lf 69825498701915) (lf 8255283293))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (lf 8486322024707295297670) (lf 8560262142083443753096) (lf 9076870068535266394310)) (node (node (lf 14027071633) (lf 116558433779736) (lf 14027071633) (lf 14027071633)) (lf 11216124835161333678096) (lf 6107603027) (lf 132507057873125)) (node (node (lf 101715631349911) (lf 139650460008506) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719529) (lf 6510288921) (lf 811059)) (node (node (lf 106113677861009) (lf 131955757547606) (lf 106113677861009) (lf 106113677861009)) (lf 17248559295) (lf 140202699579551) (lf 141304358756543))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (lf 6789194545579406164104) (lf 1053962173398220994) (lf 57731273269289)) (node (node (lf 46730922074131) (lf 116559507521576) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 396363501956268052) (lf 69826572574767)) (node (node (lf 120409073868947) (lf 1597519) (lf 120409073868947) (lf 120409073868947)) (lf 1532077) (lf 6376104027) (lf 974951)) (node (lf 12013854883) (lf 46734412161093) (lf 141302345474209) (lf 3162371))) (node (node (node (lf 95117487743109) (lf 1597447) (lf 95117487743109) (lf 95117487743109)) (lf 11879686309) (lf 1695823) (lf 128108608430249)) (node (node (lf 47830433718291) (lf 14362706006) (lf 47830433718291) (lf 47830433718291)) (lf 1515699) (lf 47834326425623) (lf 9372026984762365821102)) (node (node (lf 6375596059) (lf 13422420040) (lf 6375596059) (lf 6375596059)) (lf 69823216705583) (lf 6241869909) (lf 2056315)) (node (lf 95119098552453) (lf 117111747289221) (lf 15772459235) (lf 3293455))))) (node (node (node (node (node (lf 548899) (lf 3326235) (lf 548899) (lf 548899)) (lf 11611185285) (lf 8412670172895966150788) (lf 8634112179769926238370)) (node (node (lf 385041) (lf 1695751) (lf 385041) (lf 385041)) (lf 3288719399) (lf 1712335) (lf 1080992019110461640)) (node (node (lf 84023517438318590189256710) (lf 17047060606) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1351829) (lf 4353854988144777674774) (lf 62129722499121)) (node (node (lf 10805829783) (lf 125357748158536) (lf 10805829783) (lf 10805829783)) (lf 96114251527134608856825886) (lf 6510321741) (lf 8523833451))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1409392645) (lf 1409392645)) (lf 100616656707747) (lf 110514274869385) (lf 1062977070777794724)) (node (node (lf 3288473613) (lf 17046757502) (lf 3288473613) (lf 3288473613)) (lf 16040452263) (lf 132505178579145) (lf 16040943787)) (node (node (lf 13745439023113) (lf 12482797626) (lf 13745439023113) (lf 13745439023113)) (lf 135802505322663) (lf 53332287348761) (lf 9445818464107209818288)) (node (node (lf 4362346521) (lf 17046683727) (lf 4362346521) (lf 4362346521)) (lf 7084410014100092207262) (lf 69825364418591) (lf 884828))) (node (node (node (lf 1122439) (lf 3211615) (lf 1122439) (lf 1122439)) (lf 468396903785332744) (lf 876635) (lf 9076870067985174806694)) (node (node (lf 1812127763) (lf 131951596797976) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 14430150867) (lf 132507057627309)) (node (node (lf 6789122479188201341064) (lf 13893107776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416524441) (lf 123709622509769) (lf 2023635)) (node (node (lf 1008911880453079184) (lf 139653010145376) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 9445602264933327044768) (lf 436900847076180048) (lf 9445881521099197104318))) (node (node (node (lf 92919001325701) (lf 11274616839) (lf 92919001325701) (lf 92919001325701)) (lf 1342130966160039970) (lf 6241755205) (lf 7047258153)) (node (node (lf 5704425477) (lf 131952670539816) (lf 5704425477) (lf 5704425477)) (lf 3959840787) (lf 117112149942421) (lf 110621361574202983892762670)) (node (node (lf 6241394709) (lf 14362894422) (lf 6241394709) (lf 6241394709)) (lf 35738356244527) (lf 14832853203) (lf 8523800631)) (node (lf 55528088969221) (lf 55531042086981) (lf 9445746397716005191840) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (lf 8412490009117514285188) (lf 98531217785703672605851654) (lf 486445941139456068)) (node (node (lf 9961593105864873607174) (lf 14228185172) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468971) (lf 1712209) (lf 1080992018976014504)) (node (node (lf 100615985504407) (lf 13087719478) (lf 100615985504407) (lf 100615985504407)) (lf 30239992635415) (lf 8191327264458147414166) (lf 508966138500743216)) (node (node (lf 12819095707) (lf 14227767375) (lf 12819095707) (lf 12819095707)) (lf 106115691372719) (lf 761933) (lf 8255135803))) (node (node (node (lf 11074084997) (lf 3227975) (lf 11074084997) (lf 11074084997)) (lf 127005875314855) (lf 119311039013001) (lf 4353927054535982596166)) (node (node (lf 5436088337) (lf 102264782405656) (lf 5436088337) (lf 5436088337)) (lf 62125695688745) (lf 132506252353737) (lf 62129722712165)) (node (node (lf 396330512580509704) (lf 13893058618) (lf 396330512580509704) (lf 396330512580509704)) (lf 9076653869361651925142) (lf 53332287332425) (lf 974947)) (node (node (lf 35736342700049) (lf 125358553464916) (lf 35736342700049) (lf 35736342700049)) (lf 4362584112) (lf 123710025195735) (lf 572024230805094462))) (node (node (node (lf 1122313) (lf 3342687) (lf 1122313) (lf 1122313)) (lf 128104447402149) (lf 1794253) (lf 57731273498697)) (node (node (lf 10403111059) (lf 102265856147496) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 14430134419) (lf 1067481769849749676)) (node (node (lf 7969822190145161576584) (lf 125357211287616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 549473243359494186) (lf 123709622493337) (lf 2056371)) (node (node (lf 2886000675) (lf 131956831289446) (lf 2886000675) (lf 2886000675)) (lf 680003) (lf 436899747296051232) (lf 141304358904001))) (node (node (node (lf 110511187435657) (lf 12214255623) (lf 110511187435657) (lf 110511187435657)) (lf 129204227498147) (lf 14832771277) (lf 62129453998121)) (node (node (lf 10268876933) (lf 12886310976) (lf 10268876933) (lf 10268876933)) (lf 1466531) (lf 990910679573217476) (lf 140203907735783)) (node (node (lf 1302559) (lf 15302418532) (lf 1302559) (lf 1302559)) (lf 35738356211743) (lf 14698569883) (lf 17114783975)) (node (lf 95119098552483) (lf 117111747322053) (lf 1859683) (lf 3211529)))) (node (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 8486466157489704943750) (lf 130307766132963)) (node (node (lf 1695889) (lf 15033491552) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 62128917192777) (lf 8255283307)) (node (node (lf 118209782145171) (lf 116560447045686) (lf 118209782145171) (lf 118209782145171)) (lf 531458844581576726) (lf 9076798001593970114710) (lf 141303419363505)) (node (node (lf 14966841503) (lf 15033172047) (lf 14966841503) (lf 14966841503)) (lf 140200686117023) (lf 121510666338508) (lf 16846250171))) (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (lf 6715398561535624495238) (lf 8560226109437932765320) (lf 128108608413863)) (node (node (lf 11879456905) (lf 109961363914776) (lf 11879456905) (lf 11879456905)) (lf 62125695639569) (lf 8855378520966094717072) (lf 7584194637)) (node (node (lf 84122774184073) (lf 125356808634426) (lf 84122774184073) (lf 84122774184073)) (lf 12953526455) (lf 5973385241) (lf 1007699)) (node (node (lf 106113677910169) (lf 123159664394326) (lf 106113677910169) (lf 106113677910169)) (lf 4362469408) (lf 123710025162911) (lf 141304358985967))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (lf 128104447402121) (lf 1794243) (lf 62129454243881)) (node (node (lf 7748434236364146507923) (lf 109962437656616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030800529) (lf 51132995510293) (lf 69826572574827)) (node (node (lf 6107389979) (lf 13422362691) (lf 6107389979) (lf 6107389979)) (lf 9224227823600260169882) (lf 977398781112287384) (lf 1126035161941164210)) (node (lf 11476967587) (lf 1728707) (lf 123710025212065) (lf 141304291786944))) (node (node (node (lf 7379382255801213173892) (lf 12885426183) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064422562) (lf 13758931085) (lf 128108608659625)) (node (node (lf 954846693886673028) (lf 1409103) (lf 954846693886673028) (lf 954846693886673028)) (lf 12282388627) (lf 990910679573102740) (lf 140203773485231)) (node (node (lf 6375612447) (lf 16107724912) (lf 6375612447) (lf 6375612447)) (lf 34638576148527) (lf 53332555817045) (lf 16577781943)) (node (lf 125905692565667) (lf 117111478853765) (lf 7181492323) (lf 3211535)))) (node (node (node (node (lf 1089541) (lf 3195187) (lf 1089541) (lf 1089541)) (lf 56628540203047) (lf 3837319124235667931144) (lf 1062977070778040516)) (node (node (lf 1695903) (lf 15436144742) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 101553310987325458780586000) (lf 16040960235)) (node (node (lf 7896026205551489900678) (lf 126456051843126) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107859607) (lf 5973401685) (lf 141303419314353)) (node (node (lf 35736342749209) (lf 15435874383) (lf 35736342749209) (lf 35736342749209)) (lf 140200551866543) (lf 69825498701911) (lf 8188166236))) (node (node (node (lf 73735) (lf 3178833) (lf 73735) (lf 73735)) (lf 1384489) (lf 647245) (lf 9076870068535266394278)) (node (node (lf 7674638256168252833928) (lf 117657945423896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524526761) (lf 5704933395) (lf 132507057873069)) (node (node (lf 119307817394327) (lf 12885450816) (lf 119307817394327) (lf 119307817394327)) (lf 106115288719513) (lf 5973286937) (lf 679987)) (node (node (lf 123705863905425) (lf 139652339056726) (lf 123705863905425) (lf 123705863905425)) (lf 141300197744817) (lf 8265145767599913156766) (lf 140203773386943))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123428) (lf 1679437) (lf 7584161893)) (node (node (lf 5704425491) (lf 117659019165736) (lf 5704425491) (lf 5704425491)) (lf 3959873587) (lf 414377900465750036) (lf 69826438324327)) (node (node (lf 102265185853586) (lf 1695939) (lf 102265185853586) (lf 102265185853586)) (lf 1581229) (lf 6241869851) (lf 974935)) (node (lf 15235113123) (lf 55530505183301) (lf 123709622460577) (lf 3187075))) (node (node (node (lf 112711552868493) (lf 1105987) (lf 112711552868493) (lf 112711552868493)) (lf 15906218149) (lf 663631) (lf 132506789388489)) (node (node (lf 30238650343447) (lf 15033794656) (lf 30238650343447) (lf 30238650343447)) (lf 12416606357) (lf 52232641372183) (lf 9372022478413690945710)) (node (node (lf 4228112407) (lf 13893173320) (lf 4228112407) (lf 4228112407)) (lf 69823216705567) (lf 6241869909) (lf 1040507)) (node (lf 125905692598437) (lf 125908377182341) (lf 15369789603) (lf 3326223))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15369347237) (lf 1630279) (lf 1876069)) (node (node (lf 647185) (lf 1105999) (lf 647185) (lf 647185)) (lf 4228259887) (lf 1695943) (lf 1080992019110461608)) (node (node (lf 84023517546408279781031942) (lf 102266795671606) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101167016476820) (lf 122610110881991) (lf 508967238281003088)) (node (node (lf 12819112095) (lf 126457259802696) (lf 12819112095) (lf 12819112095)) (lf 96114251522628260181950494) (lf 794717) (lf 8523833435))) (node (node (node (lf 2483200005) (lf 3195205) (lf 2483200005) (lf 2483200005)) (lf 127004935774371) (lf 128106595147913) (lf 1892455)) (node (node (lf 3288473609) (lf 92369177608216) (lf 3288473609) (lf 3288473609)) (lf 16040583343) (lf 114912724066449) (lf 15772442795)) (node (node (lf 48929945346057) (lf 13087752250) (lf 48929945346057) (lf 48929945346057)) (lf 135801968320663) (lf 5973401673) (lf 9445818464106941382832)) (node (node (lf 6509830169) (lf 17047347326) (lf 6509830169) (lf 6509830169)) (lf 9371810785588751483038) (lf 105784551419033653416149022) (lf 2089087))) (node (node (node (lf 1237127) (lf 3244383) (lf 1237127) (lf 1237127)) (lf 468400752277372936) (lf 12175328519692063703106) (lf 1908841)) (node (node (lf 10134659219) (lf 139648178307096) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 14698586323) (lf 130307497500845)) (node (node (lf 7969714099905612644488) (lf 116561118134336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288604825) (lf 123709622509721) (lf 2023603)) (node (node (lf 1335331) (lf 126459138850916) (lf 1335331) (lf 1335331)) (lf 1597507) (lf 436900847076180000) (lf 9445881518900173848766))) (node (node (node (lf 110511187370117) (lf 11275395112) (lf 110511187370117) (lf 110511187370117)) (lf 1342130966965370923) (lf 7315497029) (lf 57731139051561)) (node (node (lf 10268876947) (lf 139649252048936) (lf 10268876947) (lf 10268876947)) (lf 11289668611578869858322) (lf 121510599237829) (lf 132507192090855)) (node (node (lf 50579682574356) (lf 15033172035) (lf 50579682574356) (lf 50579682574356)) (lf 35738356244511) (lf 14967070931) (lf 7986798679)) (node (lf 1315073083908046852) (lf 55531042021381) (lf 9445746397716005126304) (lf 3293443)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 127008023060679) (lf 486445941139456036)) (node (node (lf 1187975) (lf 14362001415) (lf 1187975) (lf 1187975)) (lf 4228243495) (lf 53331750395977) (lf 1925227)) (node (node (lf 118208171548823) (lf 109963377180726) (lf 118208171548823) (lf 118208171548823)) (lf 34638307581975) (lf 9076798002144061571222) (lf 132507192107185)) (node (node (lf 14966579355) (lf 14228774996) (lf 14966579355) (lf 14966579355)) (lf 106115691372703) (lf 123709890978005) (lf 17114816747))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (lf 100617059360931) (lf 128107668906121) (lf 4353927054535982596134)) (node (node (lf 5436219409) (lf 105563317338136) (lf 5436219409) (lf 5436219409)) (lf 62126769446959) (lf 123709085524113) (lf 7584194667)) (node (node (lf 396334361072549896) (lf 116560715481146) (lf 396334361072549896) (lf 396334361072549896)) (lf 9076626847213796245654) (lf 6510288981) (lf 974931)) (node (node (lf 53328528744465) (lf 126458065109076) (lf 53328528744465) (lf 53328528744465)) (lf 4362584096) (lf 140202833862875) (lf 572024230804963390))) (node (node (node (lf 22541666164741) (lf 3309933) (lf 22541666164741) (lf 22541666164741)) (lf 97318121824393) (lf 1925325) (lf 57731273498665)) (node (node (lf 12013723795) (lf 105564391079976) (lf 12013723795) (lf 12013723795)) (lf 132503030833297) (lf 14698569875) (lf 1080994217999302828)) (node (node (lf 7969822190145161560200) (lf 126456722931776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 549473243359494170) (lf 119311307448473) (lf 1859795)) (node (node (lf 3422904355) (lf 139653412798566) (lf 3422904355) (lf 3422904355)) (lf 811075) (lf 123710025212121) (lf 141304358772929))) (node (node (node (lf 110512261177481) (lf 12214919222) (lf 110512261177481) (lf 110512261177481)) (lf 129204361715875) (lf 15906513101) (lf 7047028777)) (node (node (lf 117108257235077) (lf 1409091) (lf 117108257235077) (lf 117108257235077)) (lf 1466515) (lf 990910679573217428) (lf 132507192058031)) (node (node (lf 2214846491) (lf 15435874371) (lf 2214846491) (lf 2214846491)) (lf 69823350956087) (lf 16846119067) (lf 17114783959)) (node (lf 11342749859) (lf 125907840344261) (lf 6913040483) (lf 3227913)))) (node (node (node (node (lf 1597587) (lf 3178801) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 1646665) (lf 128108474425541)) (node (node (lf 1302663) (lf 15301640199) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 53331750363153) (lf 7315742763)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 531454995955236886) (lf 1777753) (lf 141303419347177)) (node (node (lf 1318945) (lf 15034081376) (lf 1318945) (lf 1318945)) (lf 105015911309487) (lf 1826911) (lf 16846119099))) (node (node (node (lf 13221798021) (lf 3260747) (lf 13221798021) (lf 13221798021)) (lf 8486285992611741450374) (lf 8560262138234951729288) (lf 131407143526599)) (node (node (lf 14026940553) (lf 10201194520) (lf 14026940553) (lf 14026940553)) (lf 62126769446929) (lf 1728595) (lf 7315693645)) (node (node (lf 119307280507029) (lf 126456320278586) (lf 119307280507029) (lf 119307280507029)) (lf 12416639145) (lf 6510288969) (lf 1007667)) (node (node (lf 123705863954585) (lf 125358687682646) (lf 123705863954585) (lf 123705863954585)) (lf 12953575601) (lf 140202833862815) (lf 141304358985919))) (node (node (node (lf 40133852274697) (lf 3309935) (lf 40133852274697) (lf 40133852274697)) (lf 128104447385737) (lf 1925315) (lf 7047274569)) (node (node (lf 1220629) (lf 11274936360) (lf 1220629) (lf 1220629)) (lf 132504104607889) (lf 414379549934633028) (lf 69826572574823)) (node (node (lf 10404369013426501148690) (lf 13423370312) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1581243) (lf 1008925627905540248) (lf 2023543)) (node (lf 12013838499) (lf 1859779) (lf 123710025179345) (lf 141304291655872))) (node (node (node (lf 7379454313395251101828) (lf 12886007872) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686315) (lf 15906611405) (lf 132506789404873)) (node (node (lf 1237015) (lf 1695916) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 1761367) (lf 140203773452463)) (node (node (lf 2080595991) (lf 17046683715) (lf 2080595991) (lf 2080595991)) (lf 34638576148511) (lf 6510321755) (lf 16577650871)) (node (lf 15369281699) (lf 125907571875973) (lf 6913024035) (lf 3244303)))) (node (node (node (node (lf 1409359877) (lf 3211583) (lf 1409359877) (lf 1409359877)) (lf 88858040197222780681601030) (lf 3837319128084159971336) (lf 1062977070778040484)) (node (node (lf 1695919) (lf 16107044871) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 101553901283135817486237712) (lf 16846266603)) (node (node (lf 7896026205551422750854) (lf 131953610063926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642841255) (lf 48934106603545) (lf 9445818464107210014928)) (node (node (lf 53328528793625) (lf 15436734566) (lf 53328528793625) (lf 53328528793625)) (lf 140200551866527) (lf 53332690001951) (lf 999532))) (node (node (node (lf 188423) (lf 3211601) (lf 188423) (lf 188423)) (lf 26940786663433) (lf 745549) (lf 8781695141208057757862)) (node (node (lf 1204243) (lf 123155503644696) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 6107619411) (lf 130307900350637)) (node (node (lf 119307280507017) (lf 13087801408) (lf 119307280507017) (lf 119307280507017)) (lf 101717107875993) (lf 123709622509781) (lf 549504032302579762)) (node (node (lf 123708011454617) (lf 125359358771296) (lf 123708011454617) (lf 123708011454617)) (lf 17248559289) (lf 9371954918371161129118) (lf 9445881521099734106334))) (node (node (node (lf 84122371432581) (lf 3219847) (lf 84122371432581) (lf 84122371432581)) (lf 8560118005452542083208) (lf 5436448837) (lf 62129454227529)) (node (node (lf 1677893637) (lf 123156577386536) (lf 1677893637) (lf 1677893637)) (lf 3691405347) (lf 414379549934518292) (lf 69826438291503)) (node (node (lf 119859250970779) (lf 14227767363) (lf 119859250970779) (lf 119859250970779)) (lf 12886425772) (lf 6376087635) (lf 974903)) (node (lf 8338730055520019054755) (lf 55531042054213) (lf 141302345375905) (lf 3195139))) (node (node (node (lf 94567664820356) (lf 1597575) (lf 94567664820356) (lf 94567664820356)) (lf 8707655931444491223180) (lf 647239) (lf 132506789388457)) (node (node (lf 47830836387863) (lf 15302230116) (lf 47830836387863) (lf 47830836387863)) (lf 1466517) (lf 4353854988144777773126) (lf 1974385)) (node (node (lf 6375596055) (lf 116561655005256) (lf 6375596055) (lf 6375596055)) (lf 69823216672815) (lf 761947) (lf 1007723)) (node (lf 11342749829) (lf 8412670172896167502018) (lf 15772475619) (lf 3211543))))) (node (node (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (lf 125905692565637) (lf 56630687899719) (lf 59930162520133)) (node (node (lf 647199) (lf 1695879) (lf 647199) (lf 647199)) (lf 7449485359) (lf 1827023) (lf 1049465172316979368)) (node (node (lf 100615582834835) (lf 105565330604086) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 122610110881943) (lf 508967238281003056)) (node (node (lf 14966595743) (lf 131954818023496) (lf 14966595743) (lf 14966595743)) (lf 106115691405495) (lf 6241820749) (lf 8523833403))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 119311039013061) (lf 61029942616103)) (node (node (lf 5435957257) (lf 11543969816) (lf 5435957257) (lf 5435957257)) (lf 1450033) (lf 132506252353741) (lf 9224444023324234498218)) (node (node (lf 144128933447761928) (lf 109963645616186) (lf 144128933447761928) (lf 144128933447761928)) (lf 7010591510958326464662) (lf 48934106505241) (lf 9445818463007429755056)) (node (node (lf 4362346513) (lf 117661971955796) (lf 4362346513) (lf 4362346513)) (lf 1581121) (lf 105785658228184424664121374) (lf 69826438225983))) (node (node (node (lf 1368199) (lf 3277151) (lf 1368199) (lf 1368199)) (lf 468400752277356552) (lf 1695949) (lf 62129454243941)) (node (node (lf 10403094675) (lf 11544100904) (lf 10403094675) (lf 10403094675)) (lf 97318390276241) (lf 14295916691) (lf 1080994218402152620)) (node (node (lf 7969822190145161576596) (lf 117660629778496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 864792845495894168) (lf 119311441666201) (lf 2056419)) (node (node (lf 2617548835) (lf 131956697071716) (lf 2617548835) (lf 2617548835)) (lf 565315) (lf 436900847076114464) (lf 9408965512754617893054))) (node (node (node (lf 110512261111941) (lf 1409031) (lf 110512261111941) (lf 110512261111941)) (lf 96218878664867) (lf 7315628109) (lf 7584161865)) (node (node (lf 117108257235091) (lf 12215222326) (lf 117108257235091) (lf 117108257235091)) (lf 1499315) (lf 119311307415701) (lf 140203907735787)) (node (node (lf 50579682574348) (lf 15033983072) (lf 50579682574348) (lf 50579682574348)) (lf 69823350956091) (lf 16846151899) (lf 7986798647)) (node (lf 10773348921001831055364) (lf 97926090784102505085681668) (lf 9445746397715736690848) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 1204359) (lf 1204359)) (lf 30239321546787) (lf 7896134315035445444742) (lf 468429893160960036)) (node (node (lf 1302673) (lf 14362402902) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 62127843418185) (lf 7449976939)) (node (node (lf 118209782161559) (lf 12214460470) (lf 118209782161559) (lf 118209782161559)) (lf 279253416822489110) (lf 9076770979996205891734) (lf 141303419363561)) (node (node (lf 12819095703) (lf 14362001487) (lf 12819095703) (lf 12819095703)) (lf 140200686117047) (lf 123709890928845) (lf 17114816731))) (node (node (node (lf 13221601413) (lf 3162443) (lf 13221601413) (lf 13221601413)) (lf 127005875298467) (lf 8560262142083443769540) (lf 4353900032388126785574)) (node (node (lf 10805715085) (lf 10201096216) (lf 10805715085) (lf 10805715085)) (lf 35737416572945) (lf 132505178546321) (lf 7315742821)) (node (node (lf 396334361072533512) (lf 117660227125306) (lf 396334361072533512) (lf 396334361072533512)) (lf 9076653869361651826838) (lf 5973385289) (lf 974899)) (node (node (lf 53330676293657) (lf 131955623329876) (lf 53330676293657) (lf 53330676293657)) (lf 35738289045536) (lf 123710025195679) (lf 572024230268092478))) (node (node (node (lf 40133852209157) (lf 3211631) (lf 40133852209157) (lf 40133852209157)) (lf 128104984289447) (lf 1794255) (lf 7584161895)) (node (node (lf 12013756563) (lf 11274838056) (lf 12013756563) (lf 12013756563)) (lf 106114751733905) (lf 1744981) (lf 1957999)) (node (node (lf 3959676955) (lf 131954281152576) (lf 3959676955) (lf 3959676955)) (lf 549471593488007194) (lf 123709622395033) (lf 1859763)) (node (node (lf 3615787041520735256611) (lf 139654083887216) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1614019) (lf 123710025212113) (lf 141303419248833))) (node (node (node (lf 110512261243017) (lf 12482723847) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022243) (lf 14832738501) (lf 132506789404901)) (node (node (lf 14295441557) (lf 1597612) (lf 14295441557) (lf 14295441557)) (lf 12550856883) (lf 972894631594852500) (lf 140203907735727)) (node (node (lf 2214846487) (lf 15436636262) (lf 2214846487) (lf 2214846487)) (lf 69823350956079) (lf 9224371956933029675162) (lf 17114783927)) (node (lf 125905424130211) (lf 112713432342661) (lf 7181475939) (lf 3326221)))) (node (node (node (node (lf 1597603) (lf 3211569) (lf 1597603) (lf 1597603)) (lf 56628540153895) (lf 44535120453641) (lf 130307766132933)) (node (node (lf 1433735) (lf 15301927012) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 62127843385361) (lf 7449960547)) (node (node (lf 6715326495144419672198) (lf 123157516910646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 531458844581478422) (lf 53332287348821) (lf 132507057856721)) (node (node (lf 2214846489) (lf 15301640271) (lf 2214846489) (lf 2214846489)) (lf 105015911309471) (lf 53332690034775) (lf 1144052309766652090))) (node (node (node (lf 7231862348606289805445) (lf 3293515) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707362447494) (lf 8560262142083443769480) (lf 135805726941383)) (node (node (lf 11879587985) (lf 13892780056) (lf 11879587985) (lf 11879587985)) (lf 11216124826914795094032) (lf 5839167571) (lf 13429734148749317144652)) (node (node (lf 88520954929289) (lf 131953878499386) (lf 88520954929289) (lf 88520954929289)) (lf 12416639129) (lf 53332287234073) (lf 811091)) (node (node (lf 123708011454623) (lf 126458199326806) (lf 123708011454623) (lf 123708011454623)) (lf 12953575585) (lf 140202699612375) (lf 141304358887647))) (node (node (node (lf 40134926016521) (lf 3342703) (lf 40134926016521) (lf 40134926016521)) (lf 128105521160329) (lf 1925339) (lf 7047274537)) (node (node (lf 1677893651) (lf 13892911144) (lf 1677893651) (lf 1677893651)) (lf 8855301943827497287824) (lf 414379549934632980) (lf 62129856897071)) (node (node (lf 120407194820755) (lf 1695811) (lf 120407194820755) (lf 120407194820755)) (lf 12953542829) (lf 1794139) (lf 1040503)) (node (lf 11476983971) (lf 1613893) (lf 123710025179297) (lf 141303352131776))) (node (node (node (lf 1207006482650996740) (lf 548871) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 15906218155) (lf 8707854109071898083468) (lf 132506789404841)) (node (node (lf 30238247673875) (lf 14228488276) (lf 30238247673875) (lf 30238247673875)) (lf 12550824083) (lf 52232641470487) (lf 8855513644349823500462)) (node (node (lf 4228112411) (lf 17047249022) (lf 4228112411) (lf 4228112411)) (lf 69823216705591) (lf 6510321755) (lf 1144050110474928310)) (node (lf 11611218085) (lf 125908377247941) (lf 15504023779) (lf 3260687)))) (node (node (node (node (lf 2483101701) (lf 3277119) (lf 2483101701) (lf 2483101701)) (lf 88859811084653856798556166) (lf 3837319128084159954952) (lf 1044961022799544484)) (node (node (lf 927837191354318982) (lf 16107233392) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 101553901350691461298487312) (lf 16040943843)) (node (node (lf 1253401) (lf 139650191573046) (lf 1253401) (lf 1253401)) (lf 105015642841239) (lf 53332287348809) (lf 9445818464107210014896)) (node (node (lf 53330676293663) (lf 16107044943) (lf 53330676293663) (lf 53330676293663)) (lf 140200551833775) (lf 69825498701855) (lf 999516))) (node (node (node (lf 319495) (lf 3342673) (lf 319495) (lf 319495)) (lf 26940786647049) (lf 745551) (lf 9076843046387410583718)) (node (node (lf 1543675923) (lf 125354526933016) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 5839151123) (lf 132507057823949)) (node (node (lf 88520954912905) (lf 109964048269376) (lf 88520954912905) (lf 88520954912905)) (lf 12953526441) (lf 119311441764553) (lf 2056439)) (node (node (lf 123708011454609) (lf 126458870415456) (lf 123708011454609) (lf 123708011454609)) (lf 12953460897) (lf 9371950412022486253726) (lf 9445881521099734106302))) (node (node (node (lf 92918464454789) (lf 10200743943) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123400) (lf 6241787981) (lf 62129454227497)) (node (node (lf 5704458261) (lf 125355600674856) (lf 5704458261) (lf 5704458261)) (lf 3691405331) (lf 119311307530437) (lf 110620845065368920025317422)) (node (node (lf 6241394715) (lf 14228676692) (lf 6241394715) (lf 6241394715)) (lf 1564735) (lf 4501428942933745877018) (lf 8523800679)) (node (lf 1351717) (lf 46734143692805) (lf 9445746397716005191888) (lf 3227907))) (node (node (node (lf 112159850864772) (lf 13422362631) (lf 112159850864772) (lf 112159850864772)) (lf 1433647) (lf 778319) (lf 128108474212521)) (node (node (lf 47832447000599) (lf 15436447846) (lf 47832447000599) (lf 47832447000599)) (lf 1515685) (lf 4353854988144777773078) (lf 62129856946257)) (node (node (lf 6375858207) (lf 117661166649416) (lf 6375858207) (lf 6375858207)) (lf 69823216672799) (lf 6510321749) (lf 1007707)) (node (lf 15369314469) (lf 7822338331541218279556) (lf 15504007331) (lf 3227927))))))
set_option maxRecDepth 524288 in
private def p2480146 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10342884b8b841a085c56988fe97130aac159838387062b16562808a8fef214c3fb4b87861a14025c2c4fb0c5d2aa63758aa916992bfe3ab8afe97071d6c3ae891496df1b0c3914ae996de2ba2201c3cf08052e0633a86eb0e492dfe25b851b09a92df613586a696f71ac43d14b798e661e6a268c73709a2183a5bbc1090a192dd62b88b5c94ef0cac194810b14ed2dce33e862295d31c9439384750d3611622b1c5630ac214221c6c75715d10e2e1c6838b013d2dc63a487bc941f283c336865511c12dbe1e783d1085d283e50788d294a30b3c5284b6d873e0e8404f4b6b821e052a3e2c06901751f0e3e2873f0f852da624484830e492d9e3cf8b658e6613525b1c4b70a012d86249870a96bf19ec30d4ac180ce2b025aec77b0f3d2d6e2fb8b4c90e321c404f4b5981ea16542864b5784d207725aac4bd0b2e13f25a9c77b0f591f6642d87d90009209e42c882696a303fc09547ed90b21fb25a7c57f0f452d363b586eb0c712d2e3b585ff0ea5295619c8a54827f02c4014813f00e52d2627884f3098615525a3c781168b16143cf4839907211125a1c0ff02590946195825106612d06261853f09d92cfe24a841c94af0cb419582a114ad2cf61ad890296770d644814b3986c20eb2124c32704920c1259bc67d13912cd6182875109dd2cce2f985f513dd2cc639984d6965f03ec07b87e095f30f7457c4b2d8926107a595c3d716531aa43104b27841a0912592c22314512c8e07f876906252c86203862e963f14dc5824b1d81fe04a23f9c7f301152c6e2038b198bda18aa58bc21705b60d843ae8310962b0d841884b1384560ca2588c1a907652c3e2c084d6961b07c44814b0b896e135a584c66f0c392c1e1028902960b124c2e54b0383ee240a580c11306592bfe3ae891e906720cc2224afd83460eb257dc4b709a92be62f6860a95ef043c2874af58c1e1cdc26c4af38a560f7426e4af1821e0caa577c3d709b92bb62988aeb80b204ba574c75913992b9e339861c826f04dc12c4ae58d021c9a571c223065120d61fb86208fc711143f1883495c3084c1b9831095bf0a6c0eb827295bb016429d812a95b70fd430f4ad981ea04a256bcab90402097430e861f08e200b41ff4ad5821e0cb2569c5f70ee21034338863e93ff1d9c4ff4ad18ce6096a567c03d007e0c52566c60d0e621e72565c2170cb2090a564c1b9059e0d141e14ac781160e14562c7f710a6207a561c6b10f392b06100825c957f061c05b809e957b0fdc2754abb8bee0fc4338861e957308041fd861e956f042c04f4ab5832a0eb2559c36d07552ac62b8879e955f0b0404f4aad8d7217e430d4aab81da13ba554c7470f7d2a9e16a82c3013d20be05b8299013d1f6e3ed882f08892a96087840d0a1d2a8e2f6860c9543104c33c840e953f1dec3ce46978d1e1a5c305418d831a15a42de4a9d896e13fa3d8c41b014e10623d7c7b10e521eba54dc78706952a6639787350f592a5e37782c10e4917760c185dc952b1d8c1bb8312952712d42864a918e6a1e7a547c3f10c352a363ba832a951717ec30e4a8990621112543c1ff06092a163b7832a87370e6c1ce809e950716c43b687c095030ddc4a84a7f8b361eb253ec399065529ee3a684ec87270e441c9809e94f3097c0e8826094ef089c04f4a75859207ec1304a7383de0972538c1f705920982537c76f07420caa1a9c79106a529b620687710a1d29ae26384ee94d31e043cf45dd8bba070a533c3f10c3d299652f894a94c7088c178832c94c3088c12c4a5f8bda19243074a5d80320f3c1e8843494ab089c52a838b14b71d141974a5984460bc41934297852e295e0c2809e94ab0e2c1934a53857e089c12f4a51857e027a527c4c509d929361f8862094731d342fd8a3909dd292e28d84b709b129263b6850c948f03a451b4a4581ca0522162ca45058a0b244a74a4591d60b444804a438a9a039c0a4481190ba2042520c1f711f9257e4af8018947f1d342754a3d9116263404f4a3b895617a251cc0e7003128de26380d293cb255444089e4924b24944388018946b153c0de814a946703bc2a6814894630d041a188cc945f19fc1a181ff04b928b61bb87ac9457022c22287f310ba20c2514c329065a063c08c4a278986143a512c58103521712511c1890196045a510c1a30765287e2ca87a8943b130c2864a1b842e18b250cc52912fd285e2618508942b1aa43ce4a1381ce131c2764a118b121e7a0afc34d0f3e057c1d64a0f8cae2612386c2a70e221c3412081df0c3928363b3862d0e720c52505c93f06b623c2504c6a90ae21e8a503c92706b223c23fdc82d0fcf022c3f387fa940b16142e24a0383ae08e2500c2c911e127fe10b831093fb1b04102861c93bf1d9c4ef49fb835e0eb24fcc4b10bc927de1b089f583520eb24f9c4cd0ea527c6004801304151f86002808b0fba21743f947df800a1f843ef49ef800a11143ef8859106527b63c0879c93d7022c15b87f110b620524f4c5850b85279e0fb82050d0d27960f681fd0031278e33b822b04bd27861ee84d488ab115400c49df842e18b439c83108a471da407f85230a01277610d86d70c59276e27f873b062515de2bb85970b8927664ec85210a6a25fa4ecc9b30a4a26024ebc5210a7222ea4eac3f11301274e1f884ea93a327444e2864f138d274632d86491395) (q (ReplayFast.packedGroup 6 0x157e25c81530af631142af4c53988a1692628c9bd040a23ea627c3cb078e1362626c2b10765312e0cd83650759312615483630755311e3c38c43187204a2622c4b90ab2135a61cc78702fa30e2621c17102e61eb2620c48108fe1ea25e5c3cb179530fe3c383790db21eaa61ec6cf0c7530961b38c2498771b543af87a88d571aac2f7860c8ae712e42b984d698730dec3d64b5f87da2d7a61bc3ed0ce2186a4adc00d12b530d61b38afc986703d41984c1592863052614cc290a1d30c624e87db107530be06a80f5025530b634d86f69857031408c4c29822a16f42844c27854208d253fc78714fd30963c38bce98470f743074a7f8ec229fa5e7c75f179d30863b382170c9a307e2f6862e981b00346064c1d8b32167c5154c1b80a606b40974c1980b219ac1234c11801a304260bc4bb09ad305600b8015001a21e2401c80310951ede285850f0f6e1d3431c4c138a16143402484c90996005c1e94c11802a005c4244c0f85620ec2606c017002a24924adc01712b5301e1098c069817211c2d24c098b2a1f02603c20f165d301630f861d08e20ffa601c763062130063b586f10c712ffe2c281a902c92ff63a484ec97f725944c988910fc12fe615686ad14552fde3bd8b53075a0eac3cf81730ab2169405487e710952fd637885fd0d4d2fce177826903d6088c0ee8741065a0ca40858395013e01a4163825897132e244ca4bf192f614d44ca4bef916214a442e4bed91a214e445849d793ae26cc29488bc97d71e542b74b898a422642550c90d0a7622a2544c8c50a76262250cca89143222ca544c5250a7622ea501ca03117a14ec4c04a038a7214d445949778a1614343b8841092e717e43a9435385de0e641a940bb80d612bc05d425784a6095c194496f8eae0e34117885292d717c439e49678f461e742be858b0efa20ca4b1c74909dd257e3a884f08c7b18f43a0864082b30564229495b802a21924acc75105ea25561e784f0927b00bc03f41e78fb21f7c40288330d6a079a477c5351609006644f801891a3224c47748b190c222c244bc86d11a121e643a887890cb222c4af485d911e217242dc89b10b5216644b885890a7228c429485190ca2142424c869109121064408840921712145504459910e1162415c8851055208601c882087a301241e843c590f60f1243ec0471405104e2428412881f12142074411890a104241bc887106d102e23e840a881311f4204440b8792102a204c3c90811116643e8458802f005c22c400d801a116200ac01508b100664b9801891df259c00c48b191620062468c90b003121e649e801890bb258c00c485b92de006242cc96b0031214e4bb801890a3234400c484991de0062420c955003120de4ad80189057256400c482190f20062229c45300310f461e88018878b0f1400c43d387a60062224c44900310f3e1e7801887ab0f5400c481990422062407c821101d202641088089007208440147ef90421fba222c8490889022e424808a800b2124002482590a621423ffc8590ffd206e42c882a85cb217417244c190ba1302405c85d15111f7642e87dc8ff3217441247f190b61fc23fac85b1015130642084c0888b20dc22242e590360b92045c7f901151fc63f8808a8fcb1fd404540058fca00125b4c2b1171129de19e8a7695d32da45744b2f807a2cba56bc00d15ad1b7e24086de96670f345994be98a362c2a51cc3d5147127763b389dc954719245514aa187a22a822eec0b90bb92a5616d8a9494eb19f453a4a538672294a517c06f145d088601f8220843b00fc10e421f807e087a260c3cb09811b8624086e0893b11ec24e46e389021b8a2d4c47f0b51169623f85a48b4f11fc2d343e9878e0fa21f3c3c707cd016e01d805a8817010420544098082102224dc47b0935127e23d849e820b00f40824103807a040a5edc39917b520be244882e957f121c55f43ff879e0ffa03ac04300e901c6021807080e7010c03944b3890612ca08cc04502310476022811c822f011408b411b808a046a501c29b140508de0238236846b011c11a46f789121bda119c047046508e602382388b7b121c2de43fd879e0ff2200c3cf08011be624486f88c070f5430145bf890e16fa2ddc4870b75104e1e88412881f0f4420746fb89121bea208c3d1082104fe021813e831b121c0c64a23808a288a5e8c48709062f425f3c38f0f960f0a5f2c6d517c717b43164be196621e7a5efc58916b92f763b8840d0c711fde3fb808a97b71dbc3c887c6958b12ec39e4381958a0e025ecc0ff06292f5e3a0862097ab03fc49747dd8fba00125e9c05f04b12f462f08994979f1b543d54bcd842e090a5e5c3cd0e792f262bf879a978f0f7420c4297816e0a5a5e2c57f0f3d2f0e2fd81dc9783044c1954bbf8b1229a25dec2cd057a027a5ddc26b03b92ee62bf8a68906316543d646df888a1b7c418885d109d2ede53488e8976b2d744814bb38a3614cc45d4bb18eea04541954baf8e961f025d6c10f0a1521c6495887097572e944904ba980de05325d3c74d0e921a9a5d2c57114d12e8e37387be97431dec3cd446b88d611d43914b9f94d224825cec6c10c452e6e1c487c29733168c2d08a2a972f134426a41cf841e073a5cac6c103f6188a5c9c6cf0e3d2e4637887be971f0d7c1894511890e120c2f3450b8a161d0c2884b8d8ee2) (ReplayFast.packedGroup 6 0x10343db4ce999d21fca320c6eb15522d3432085ff054208ca6bcc3151aef1cec2804d758d5e07844f744d389a604b26b9c36b06d2090c12281e303c20abc59787f319d20c526b8c74309dd35be2ba8d6d8efe1e7a6b5c3ab076634341b48d69836228aa6b3c2af03620eca6b2c59d0b2e28aa6b1c7310c1535862038500975f060c0c38bae9abf351c3054d5d87d2107a6adc36f06e228aa6abc6ad1aad35661568bf91456355e3be879c9aab00a4018825c9aa706945024d51841a18c26a7c057092e35363288d4b880e10726a4c10f15ee142c3a887b906552f963238be496371d8436a8b1a9a8f1cc43cd4d458b3616745634d4381de2cd25d7cbaf065535062878509032234fe06281169a7b2f3c398862a9a77101c3184d398896100269bc0ef09d91e163c187849a6b12dc27e4d33898613aa3c2c785145534c607a850a9a5f012c15382589a5b1cdc3154d2b8bfa1d4a694c7850f51349e1f98aaa9a4b1c9c38e82990df5348e203862a9a4311845154d1f85d60cd45924d1d88de188a68dc1fd08a934461828b3505da0bac6884d198bee18fa68bc0f50b2a25da68ac75109d9344e29f84ee9a230fec1e74d0f8f022412686c36b033e0eb2685c2a105461efa684c7dd1a0f20a42044aaf85a62aba682c3d70861340e204881b10651fee316862b042a1fea5acc12916b217123fdc7fb081134060c1811699ff13ac67ec4ed0066100267dc58d0b5a178a67cc96308de2ff267bc04d01ba04ba67ac7350f552ade19d838b06520cac1188ab699e70b9c19b832c99e312f425f89ee99df09bc0ee4ced85e20bcc1e74ceb81fa03e43f04ce985ba0b7c3ee4b6f81fe0c5a254c2cd09522dba673c3f119c6187a672c5b1142d338e3a684ee99c31bcc3df4cc98ec2166c3d44cbd854608ca65ac205173932ce2fd89fc98ff15e43cf4b0b84122122536c113099629b228ec51d161527e616d837713fd0dce1ba83730fc906760ce86450cc6195c33489f9126624d449b85f713fa23a262dc4cd05da1d4a4fcc19d0cd2195c3318645177e26ac4d789ad0bee27f447b488b932632f2426c5f713f91e6606f86b78b122f820cec19d115624b429986b70e6621343cc80df09ad21362c487a28d6f0674508892c88871ba4391419d833a33220b6c36502da0eb20cecbbf19622efc0ce894518be26bc22185150a7631fa221c945189632ec62487810f3a1e7c4fc89ab128a312c444898b19763124045884d0d52119c3f2895d11ee1adc10284430d1e1a4434a8cb51116037406b816119661f7a445c9af1976312c6248c5b1352222c0d18a21025e08f402c862d12fa32844d64c5b931622240d783b3025e08f402c897d18b632843ad862d135927e6444898b08ce2574357857d145525ae170896a9117222c4c687570eb61d743ac89b1134e244c4fc89ac958b0b8c5624cdf851e0a1c1204cdd840a18820b6c16d0699336e14386de99b317bc3054ae185b62b82641c2db01f6320a66bc7370c5d323e3ec8c8e99ab1b9c3c687bc990f120423e85eb0bee321c4cd4cd3883225e2665c8330be21f7a4fcc6eb13f132ce170834e833b32cc0ce892986b623a2269c30d0489067665988ab125a14cc49489231242332c0ce8c5f0b121e7c5b3877d0efe1194660419d8a6632ec49489230d621abc35a893719a62d743cf8b6712721dfc3e4880b126220f40d784d30339334e65d8929124621bc2bf857912621f2449c8cd11456066c1b883ac99a30aa41b783aa999732cc4968ccb126e2a7c3d189390afe1f244984ccf8cea33363b985ff045e18ea665c921115624a4491886f05621c1c65d879d0f460ecc1d5877d0efe161c0cd8291145532ce6598cc9977e22e2663c3e503c62bd2662c57f16b932ce3c08cb3177e26bc66287cf168a26a2662c98b12ba22243c089451892312c65d879d0f3e1f9c2338cc5107215d42ac89a90f9226c43ab836716a533164a287810f3a1e7c3478cb513621f242c289a899870ddc3d54cc18d6e11144264573815204ba24ec4b909a90676299857317d2306c579880b107a210c24e85cb0b8606742d44cbf914225d45154cbd912225945154cbb855e32e60d583b2996f271c4de87c9139132d63ab83670f5532ce62f8bbf128a32c61ad88f6995f016420d4cad8a7625f2542c38f150932ae02c841c995311ec23f85c2994f0bb444b4ca587960f1c26a4acf959e21aa651c47b09021c1263ac5f118e932862fb86710c39327e479886711da28aa64ec99712d222545154c9b86be0eb264cc4c90ea5325e1b383ac992b01540974c93856a0eca648c8150571323e40281e8991b17ec31049f98b6227e45b687c2991701340f182469913066c1d64c63848e071c12244d387c60f742698c62844308841224c878eb218aa642c2150c59320e1ba83128dc7213c3714c818ede0b9c199838f065131fe29c897d147626a24adc98d12b531f602981a1025d31ee4d08017001a005400c4a9d8eb62a7263cc1af076531de15888ea98eb07843064c7382f604a2638c36718df0ac41d54c6d85622c42635c241003e0912634c0590485319e5e582db1211319601e803b0259318e24e85ca98c311ec240870898bf068c6264c5d809a04ba62dc7f10fee20ec423849d0b52172262cc3d307aa1d4a62bc47b08fe172262ac46509b915ee26b846309b1))) (q (q (ReplayFast.packedGroup 6 0x398c3e78e609cc739544d08483091239844ca87cb1b762692730ce610e453746242848709121d543ab87590eba1d6c4d2899d122226443e18dd116e21d1c19086429cb3121c2448e589cc30b2c47a4e5f86b2303272ec6a9153d14460de85109cb7113c2288487088e12243c0877b181a2f6c4d24e59871e1f0a72bc775142d395647a86a906b227b44954e53817e0c52728c0ef1a21393e33e81ff1b2d39361f8842e9ba31dbc6e84b9b890e12245cd40f785be03dc18a4c038b0a26521cac2db18050c5e7008395013d0c3e18b872f061d392e39c872b062139263ee883d09352d5e1128b569c8f0d7c1d5483583e61b1441a4e458d7a1b1400b4cc78d62184259fc057167d300e1bb8c02982f038466340d981b2305a721c46909e539061fd895e88db1c94236871e9c5b13c45a4867b1c5938fe35c86e70e45332e33083dd0a5e332a71ec7cb0dce1f0a653c2eb194d38ee3d682910f512156029812c8117022c42a4e3980b224325d1c78d174538de35c861c96ef132c5bb4e358fee20040824e338d6a160c3d14e3198b2115422987969ae71b143104a99953227fa5abc2f50bfe07ac5ab4acb842e1d9c02c8d73159538be3b3821706292b2e10b876700b227fc18b8acb048a0b740f182af05522cba61ec20d187938b63a6861a9c07338c30d4dd9951e0fc42a68ce29b730d1403481429a070f246814cf1802233c256bc01115ad2a963ba8aa4975f1dbc5d74cef8c0233ba366c7910f1a1e3c60646c78d8e11343664d59856a3562674c03b19d135961e38e029a8b11fc6a24ceb88fe35924edc76913b51f8601f87e096df1da45b74b99807a33aa3c5c47f1731157e3c5855e9a5b1d843d44c1d88fe307268fc7651a59340e23f8d028c831dac32047b78ed61eda678c0131a3d32fe1e58cf09853268c65f4bf38eea30a256bc33d17e5295e6fa8a5695832b0456b4aa58a8e2a926cac6731b712c960088b2494a70ce45294b1b8cfe3762323c64716352ebe1d08bae95531dac5544c7f8ce236525e9c77f18fd256617b895895f30b1c5e9464b8c962be2033c67f00cd37c63b78df095ef1dd457b4b098bee2c22677c2f519dd30de2fb8c3696bf1afc5af4a9d8a362a724b7c96f15fd2c063ba8b009c0b1dd47024d998cea36625fac78d17e930062fe8c00982323d46084c0d925630326bdc2e91af524f6239893c9217012448544138092104a208c04908210a7639f8741053a0a943534e17934a003470b4e2b83ae08d2674c053009a33a234cc73d0c5a1a643704c238bda192c6114e298e823012713c0eb1c4b07f41824d9f9b3e0472711c0b500e138861f884ee9c3f124c32884189c3b124c20c4e1b842e35e270cc6a90f45385e4d28017002a214a70ac4690965384e32884071a5b34b42804e118e821872707c22b0ee634625e9c1f917a5340e2cd85991a052b0633f8ac09a3319cc68c4e0d87ae1062529ca53044e0afc706802b04b528a66fa8a28881f01242074e0d812201cc5294e0b87162ec404f4e099b7a01cc12e439585de089c1ca83289c0f1d442844b2580262c92389c22b0c7a1c4c12d4e058996044c2894495892a06c42e54b218c9617b45904e0387b60f844f74e01865a063c1944dff8f220e643df4dfd805a09626fdc4c71bf21d441824df983da07f41e94df789de13b423784009beb0114023832c9be706942c285ca9be3089c1cf83289bdf1d94398862e9bdb096c015825e9bd71a7c3a94b2585e22c926f4c2c700be379e0fc826095c70bc45714de58e9a13c26f1c4c7018a13c266bccd70a01019e03383f508653786115832c8397072c10e4ddf8ebe0dbc36e87aa9bbb08041304ddb8ef62f3a6ecc1ff14cd375e0f681fd10a5373e36a87611b9d206640c88389bab13b427580e9079d374e35885ed0c8e18325f2c75f17c9374624484870f791a6e34d86fa9b9f17b4323862c9b9b01bc1304dcb80da09826e4c5ad0f1e1f026e3c2f1045e0cb26e2c0750295370e0a380290295370601684028a3b162428e4dbf85e20f426dec25b016609726ddc77b16892c061798b009b7317dc10081ef07a218fa52dc39906b90c9e52d83269b6f08cc3b982348a6f016429b812e978b2c3c3998bc49b6b0a7415081dc99331e3c3b68c9896e3121424384890eda2dc42894db3899a031c2b74a3b8a9228ea1a3c30506b60d1a598cb310f3536c63be86af0f39332e26c87370c1517be316820d04b10cbe2f78cca859f0d1416782bf0716027c085832e9b5f041c5214dad821e1dd42a08a269b5716545024da98a5e0f742c48b669b471dac6d14d6d8afa35b255bc773156d369e41183e69b4b1ac454f4da38dea0e443df4da1867a042c0a54d9f829a060c0a44d9d8b621db42844d9b850e0a0c316484d8cde21326ccc6e50bfa2f726cbc2d1067e096a6cac5f715a632f45ee470b814a029c3854b5b8cde2d6a6b1cd630f39364e375876b0f7a064c3df4d918a9e15240ce4d8f99ae13f26c6c2170c61362e20384fc9b132de426a4929925224826c3c5710f412fe6164871e902b0da41b587f1102a2fe42ba85831ab20ada5fcc7f1102a1e7c3d1877f17f20ada5eacbd50259361604880729b070ad45fcc6b317f1360620385029aff210c2d347e18426083c3f04d7d8322045a6bcc76701fe149c2038d789af70bac17689248f6f) (ReplayFast.packedGroup 6 0x27e033809e894b15fc4f043ef8f220bd45a5406180c20fbc25284388a230fe427944878ce6121a244c4eb006613b2243c5f71b2a2b0470444858ace1d4a241c53f13a511e632f860c88a30fd41e7444f87e213ca186c2ef06590b5e1b083aa81e70f5c219409d856a32e2049c1b11925019e049899500ce250c5a3809c812703cc4c68093134a019c4a187cd05ae22dc2a5851085af024c4d2806712862e6c4958e5912220b6c24384890f860d7c6e88b230626264407a8b7081e7019c4a18bbf013b0d54495409b823a051a049c09b00ce250c34c86fd0f4a03cc3e88093037a17042a584508127024c04dcbdf1319024e18686990dfa1e9407987d1090a026c243844f012625ec23c85d905ae267404e89910986215c2858d3f09d9024e0498485090619fc72644798d321bf43d280f30fa2113c2e0845196ea2f42227c30d0d321bf43d280f30fa214f42a4899112f6027423c430d861a2662079cbdf131a03cc4c8830d1332130c3d280671286024c4438485089e1144243833f03fe0d543cb855b12221dd470282e70ea60c142fd80f107a9156e033894306aa24ac3bd869906ee2f3c23cc2d71339111e2a08e50861b369434c40f38ef61a64079899d1d120b5e3bd8093090a12242fb86730c720b5c50a8e1085af024c0fd88f481e702744bd86990daa1dec2418487199226542a48b750bbd027634c86d50c9e1d5c3bd80671286024c29284071c2618c45e780f5041a0c341af891106720c9a002c005100e0792049c09d11ad019e03389110d32255c44184791cea24ac3c082db06c21e74359834d075605b43cf855b1ab1019e2278451088e39dc34c80670ee61dbc16b899c80cf0d2439f899905ce027446b833503fe0c140338223012620dc0788bbf1319024e72d80e914222632033c3a717120b9c04e88d7066a07fc182832d01ea031445b82e7013a235c19a81ff060a03541d3848509060d740d1809300ce03c44bd898d0a6204a2049c2e7013a235c19a81ff060a024c41b80f30bf6077458d827500e609625c4c2e7013a235c19a81ff060a03ac072835d106e088c2fd81dd065a09d409982588e7f396c561869885af30944d242738d661e8a04ec8f50d32398c4a182b1013a24442278451088e0eac1b08e5e813b02747318942813b113c60184511ad20d243cb809304761a6437e809d074e0b5c15887471cb63a0c241848709121e7435486b1133223d41d583b30f3e2e2430e862106be06542b887c30fae17846c886890e7e08bc41b8273005e09f26b4c69905620e9c6018e5b0dfa255c44184790906121c22386cd134a1f4c3ce86b30d5a0eac1d98cd10f3e0dc40ca85710bca26542ba8d6898071a6473189430562396c37e844f08a2120c243844709123a046068bdb0fa60ecc3cf81950ae217946014e819cc6250c34c8487091231bc638835f1d022692744cac313313a1e3598e858b161e8a741ce63002639d4495878108a2027413980090d3208ec37e8093088e0b5c47a807f0f3a1aa4358827d040a2662740c76f0f8d39fe26180ef09dd39f616d83109cf70ac45594e6d8e6630ea735c1f50412395626383d29c8f075c11949a181ea140a34cce470912120c72a89a10d321c8473588f5132a22dc15382cb18f2250a735ce551342120c24486990e421c743e789431c8e22dc1538a209c8f12242418e5513421a6438e87211c8e1f3c3e48e6b0a96263424484831caa268438e87c917be2692735c9a512860a9c241848716ba0ecc2b881950bc1399e17383370609391e47a89a10d32395424184890e4226541658e469ccb041c1964e618e6218b272bc2150489391e733894295e31dd45784bf18e8207725c4c20703e620da42bc485090e14f472b46999cc2268434c899517e22e244888957110611e442b89a50ef60db455987ad0f562a7c5ae83ad0d1e0a1c2338559188602a45154b898d32398417389a1132a2fc472a8093088e2e2446b867d0d020cd44cc897b1cca23d40fb83051b52263407780f101d201cc03f883704b2075c13e4bf18eae37443e489a49713396c4ca89a10f3e215c4d28b890b1226325c4ccd11cb61e743cf84670ae226544ab888308f22e241578bf106e21f9c4258d6d14561a3c72385a50f51391e32286910d1e1abc4cc867b0cde25ec691899c97e31e7c2338957110611e43d687ab17ee1a3c3c54b898906121c1d981950bc2152c51088b690af39544d08483090e12243e487230f860a9c7234699890e122473589a51cda191473089111cd62fc446b89f51a1a1d744d285c1090e111c244835f06c20da436687c70ed61db44ce89911712085c2c2888308f21e7c54887310e660c54317869909f6215c2e28e7983621f9a73bcc0d1ceb0d6447a4e6f89e213b430c8035085210025f8c9a1134a1704322867d0cee1a044cc899d12f62fc43ac8e6f122217b44ab888308f236c46868e750aea160c6b588391016366c421884f0fce1b840d880ad0c56172420385a89ceb34346d885ed12ae220c23c87a30f3e125435a877f1456366c6b54e738afe39c61ee8b669cdf121c2448e6d97b62d1c4954e6b8b8239841d38e551342120c24487a50faa399c3914e69842e0c3a733c2a71621399616488f48e7f121424487470e7e190a27cc73d09f218ba730ce611285398e1ad88f49cc339544d084830912)) (q (ReplayFast.packedGroup 6 0x392c5c2480186da085c4ff8a991cd2277c16e82df02fa1b7408187fd10023b143ee46478152191a768c6cf041a18f2767c3e50c1d3b3647e83dd11e13b2e66289129d9308240fa88509d8f0db41b389049d8b1fdc1578c6a9d870db41b3890506b2239a760cdf7006a13ba1a8c3511386240c1ac8ebf968e24e275ec42508213ade173833d1caa3adc75d4e5580de018c02180ef060a07b40ff8e551bed3aee0778149060a389c02281ed1bf20f3c2774eb98c5a1cc461d4eb781ca041c0a44eb581aa0c12736ce6d09fd290e52180ed07a10ebe15383ae9d6701bc1f8867f08693ac606a8be89d5f010c0a44ead8d023ab252ec06f067a19fc5398437086a0fd452e8ced020e052c05c8698861b01140238095012e267418683a49323195420389908a2f145c512499193422642756c4af086d0d461a88dbb05ce0cdc74f80ef060a2d742b884ed09e6131c01a88fb03e22342755c0e501d60f42754c17b09fd3a9e2c48be89d4b0fc433d842e9d233a444964c2f8eea043c601c149028e02c434c4b0f8cf63762323c0ad0b9115de3a88c0315ed0d461a885770c8e254461789bb13860cf428a82e71d4e15344d884b7161e191c1a8833d05ce3a92753c55101de3a9658183049d47213c3704e9d838e18ba6ebc1eb04b20aec163809e985f270c19e85150eea043c2a0854714c626c420882e7144a165470288531bae396a1a8c647067a36ec1738351020e04d4751830486a30b9c6dd8577137e191c19e8c2f00de3a7407280eb1d4623441118a5914c609741af87410d0207744e083510daa24c43c387aa9d3b36ec323833d1d263a72751c1ed03fa234274dc35911f530be173833d082230bc2a880ef060a3a4e0fb88fa985f0cf43ba8a63185e039407588d0985f0b9c6178e2511a12c3e06a8b0e9d1f0394075885c9cb703ac182499189fa1ccc39b87ad132218ba715c4ff125d25561e98954985f0bcc7474c27933a30bc1934bf7896a1ccc41885128c8f191c472895113861454450830717ee26ec0d48b47140a0eb41d98285055e35125fbc64712a2270c5c9c33705ce38aa323c6471b7625224f3cc2719e5191e6dd88dd0aee26fc19b82e70cae2fdc3ea8bdf1352153407783051302101c54f86a911f631444f382790c8e17b44e08b930c552fde6dd88dd1122264c19b82e713661dd4087832b06be33445fb4e2b8eea3a6a68dc29b1c5501ae021806a8aef1dcc17383371bea15dc1158cf3065238040878107026a04f472d8e9312160a9437c8ea303da346a751c773045633cc09a8e669d3b0b9c1824e938bfe38941ea45778aee25246dd89509a43039407588788aef15dc4e18e93066e0b9c3bd879f0b1226a41828d21020e23ec718c1f104062342690c2e7066e0c143b98df519e60cac5cb82311c6223ea2bbce9d1b7623944dd81a9134625d445085150aee161450283b30f3e1e8c2e5859d055e0aa43be8d209d43166c54e4e9d866e0b9c3b9810f06560d7c74e89f513853a763b985411d3a3a7e5ef89a89d3b0cdc1738e9b821e3a66741832a9d2b3a541824e9790a6080c4814dc781ea2a725cbc7731b8d2bce1ee8b9715e53a560478185028600ac03a4e938ee60394075813511a208bc6794e3b9c761b7c3d44e9186ce27d2747c4cb0226034c0c68e049d1b240c0f8820310a53a2e18281fd1bed390e2ff8e429453004c5144e3186b2080c1d28e31031628da744c0e901e23162741c35f13e901862a38060954b00cc30f4a6d8f1a1e3c00b45b9816a1c82030c10f081a2a94536867115a62e3460084c9008e08c411785b907a6027c030800c9d03122c20c4e778d7a188273ac33d04560c9a555c3fb155529be0858a6e859f08ac1674b918f1a2e4212fc22b059e097a103c3fb040e18820d9c1b90366027a731c02d1bed2fe633b8bf88f6f1e3c2db87bc88a319cc2a3840d00de2b4c3db8435044a04242284e5f86d20ab41d54e5b9106278a72cc6f5121539463c68b709c9b006c02d4e458f1e2dc2721c22f0c7d382e04f8807176137b66fa88070f2d29ce1118a729ba30d7c3678dbf8b2a1f0a02ec05d029901ae035809e9b23018c6e18149052e00c412c4d7d8d1e336a656c5331959242e321890b0c7535a633b86eb0c7934fe37885fd0c8534663a7822b0c7e37b46014cb98f1a25ca649c6730bee2ae43a9822b18063462617c227013d304e5b8861e98070bcc6df4bd19c8617a25dec00d002a005c42e4b9b802a003400b88d09713122c3914b7187f60fdc22c8b6d802a005c1e74b1b802a005c006885a95af17ec3a94ab787ee1b143114aaf944e30bc2774a7d85de29f2514c22f14512a9e1f984f294af1e4452b4a77802e210252bc2ef0ea529463368669130d278602280490a1d269640387c10f7e16e4377809e933b01140238326933305ec09649958bee07ec30f4991841a26361af832692f71bac31d4957825a03d451349439afa1422291c5230b5124ae2e585590b51244662f89ce89071ca45a243178986120a033c067062d23d60338a5091af019c72242cf80ce0b3a45bc0671c15221e0338ab69107019c557400d80ce003200ac0670029215e0338ad6906f019c609401780ce005a1c5c06707150a5e0338296900f019c5b6439b80ce0e6a1c9c06707251e5e0338a768e7f019c5de469980ce295a2adc067154d) (ReplayFast.packedGroup 6 0x35d4305430d83be297a0e5cbdf11723d6c7af8ed9135623dc38989af11b21e941d383431dca336c489830d03953b961a186811eb9072e38989af0ef625744c5879d16ba1aa435a86af0afa072c41c47138eae3c320e5c80f0eae1eac36789a711b207dc489897d081e1c4c4d681cb06b224b2389c71317f1072e6ef81cb16420b8410e4ed997be26ac4ae888913163d6c76c877b0f3a36c41d68cd11ada1ad40cc8a2a99b7336c76b875707560eb40d381991dca27aa24ec57909393d86007800711613d7e3ab87a5074e0d445ef88b89ebb01bc5384f5b86ce2f7c4968f5986b223da7abc2e7066e2bc2673c3f10cfe07fc30f8ce70e821d1c2fd8e889eab161c6604ac5958a1f7a7a9c3f1086a10bc05a8071005600a46734f518e9a17fc79b488b8d6a222a7a7c2db16453d362898a230add35f654f8b5d08ce15646be4f4b8f2625ca7a4cc2b14b13d1e3f8883b093d3d1635f861a9e8703c407488d09e831e545b84f3f8d1e3cf62f9862a8983169426088429e7702d42594d7781fe35da61ec76318793ce63c587a89a2f1e1c68b8a949aef35dc5914f378912375279ac0f101d2216a799c0f101d20062798c6b51ab53cbe2ac8f2d897a13f2795c20d16413b4607f8c431da20c3a71bc5f91c6d3ca62c58cc094f31a044418a78954f03b45534f2587f63c92793c2af1e2d3c9607684f299df00d41e741cb86962c846ef81ca84df03b400c405d81da017211bc26f19de1a9c15182369e4701bc0318df69e4303c407488b09dfb03ac10483049ddf32cc1ae403f808200fc3174ee786ce3bea771c0d30e861a620bac6b50c15030e0ba80c318b93786491878718cd33d619a8b128d4b0cd43b98de08c071a940ed8602951b0cd45464c438ec633d459146d9801a005c62c431383a20cb20b7c16f18861cd418942138db2084c7714d318ece34c2579c52b15e5097e3b9825e80cf0bbc033464d8ece19326f6c76f1bd928a63b98a28959719945654bc58a5a2f1274ac18f1d292fde6fa8eee8a3f1d9428f43398e5a2fda12fc33904bd0c3619b830c93e71d7c4f94d3d8ebe34f272ac3431ca90cbe1e6832e9b23001c6c84c938ee6324a4d2c76f134939ce2958e7280cf37d40334e138eca384a389c6770e2535263ba8d488c9b19347734ecb8ed23b2a6ebc0111bad37b619e8dec859f1dcc1674a2985e228a268cc7451a312f462c78bd08a331d9428c4d278a9a349a756c06d1d592c863b28b209c4f0d0c7134a578ede295a4cac673132936e60dc8db8906b17ec41a4ed38eea3bf23dbc76d0f6d29f63b78a7c97231dac5c84d3f8ed634fa721c7731c85391e2398ed285370a6c7234ca785ce329a78fc06904b1136e39b84da807700ec01f886305623c7633482449e37011408a809e9e330ad478bc1a707650aee15d809e9e2b03d45b14f0d8ef61eac786879c9e270d6447f4ef58b0e3bd256ac77515a93c46354871c94ef00540068a769a5b263c240847f1a593c3e1ac88f88443318c1104f0d8e020eaa785c05904893c26480820303e20062783c6811106372c113825a9b971a044418dcb013d3c16111825a9aab35547044eab891e1e2a57bc06902990c3617385450eea043c617830d14c63aaa186c2e70a8a1dd40878c2f15ee0c3453180eb01ca0f4a781c147020e2142780c3c9079a18aa28cc4b70a32362a3d3c9910caa101c3d386309d9307fc7644b138ee62c4a428c8511c6b07dc0f681fd10912146463820303e2214261ec395187a1eaa545c1f51515317601e8e3481c3038462e4eff8d821c9a77ec4cb0226143277dc8a706b222aa77cc0590cda091a77bc6af0f353bd635a879a9de730d44984ef183fa07b400c4eef9c02220c12c4eed85da2122774c29f0df53b56146862c87cf209c1f34d2f8bf2187265ec12f1a5e0ec2231c46319793a2e1578e8a86a30d444e1858506a21e7c3c08e9e9d771d243ca87931da93a7e59d89389d170aa46144e6b87e22aec73584ee8c670394075885286a30d444008dbb12923a7c31989b30ef6245c1b68b530f56168c2d0836d16ba2acc1d68a9f01520a1c233868f111534f636a8d3c9bd30bb407283049533198434b4633868603bc2a084c309de13b4774846f0b22158454c8eeb0e8a0ba41758e070a1a0d741e8810d1a4e070c2088af90c6637a272ac0ef1caa3aec2638e8a9dd70d0c72a8eba9533003c54c4e8b860a07fc7454ee9868603bc0a681470086018c72a81091dd133f667e8d329cf707dc47c4b198c922c626c7c52d0cc22bca66dc48108fe1eba54cc34301ca132c084814900de25da400c3511b76245c4a4811f1326259444888dd100226fc3bd836d11f639ec4e0884d137a1eac6b6879d07562d746d8846719b520061b686571532200228fc51f0cb2101c6c74d179a2e1eb25e5c77b17953ba617583ce9d73232c1ac88c693e71b5475c42f785ee27ca698c2170cae18c450684051a613b9e10b8be29dcb0a0c1438ee399ea0c42767c1e31d9d3b86635805a961707d45854edf83ea082442d4edd851e0c42703c7451c0d3b6e490835911d53b2e10b8b209d3f3b2c74f4ed9855e069c1d84ecb9d9633144a24e79833e39e2765c35113ea0db47654ed7807a00fc1874ed596e213c2769c02f08013b161f18b7f197b119c3084b858c7e18e40e88cbc9533085c32b8a991cd2)))) (q (q (q (ReplayFast.packedGroup 6 0x389c6f4885b15c6354c52d4603866e0b9c11d845913ce3b7c18280d501de2f144d6452391820d4e29189f481970cd40ff81f703da07f442d84c706ba29f452b80cb0c060d4a5e8cbbf1269279e19b82e70026041c4f3832a94770cf417882231e3e37b20afc78106c20b6c0af49c58d721afc006489991ae323232ec74d098e3dcc1e9445991fe2f440d489bf0cba26b444c82b108b122665e889c5034e066432e89ad035226fc6b68db10cc6266c4b68899075628ec2c5845914561ac47b3465d977e19725e8c9c51ada36c4331899b12da22645e889ad0b1228443d187310d6a20e43f78f2707660eb4767828500ee28ac0bb816697a331345e889bf168e19725e8c45911fd28ee3cf87810cb911664e58f271ada116432ec359126911664e28db1133625b444c878118921e7435a8a2b18960d94460823b0a961e04077896d0f3a35f435489cd075a0eac3cf87c9032a0a9c2b88bd1147633ec22c86870dce1c7a28fc6b10cba182a214c7590caa101c6e841ad835a014c2e580ad048d109e27684f1084e10a2028c66d0eb6085c203851f13322d54318859d0e7217d42f98e4b062a0a4408080509a571dac6954d199f2a1882573c51b1db1290e2fb8ae688e701bc2a0833d0eea043c6d68a6314860522017c02f08e6100a589c6771a322c4a59fc4cb0212143a028cb3f14561fcc24687dd00a210726e2cdc31b8937de6fb84ef00123e4225ec4bf097a32fc6b2817482070c54188817b020537ae3c68deb0f7d397e72f8e871a020dac7c34d019aae35b47438a2b1ab23c5a062c131018a34025b6c3f307d62db2670c78d19c1116622c8017001a00541e783d309d51d863b08e6c9f331b5c10a863080af015c7cbc2b30489345e1bb8d1699871e1c6614f958d8a1af460a4f938f021cf26ffc6eb1bfd14162ca8d808867141420740b3816610ca785c6591e15374607f87691a3e37442814f418f263d027c8c02d1b3d3e3e15982ab14553bde3be8ef69f1b0d9c6be4f8b8f261d4a7c4c301065135f63bd875716a61eac1d58a9f0e0235f279fc77109861d4c1758f36956b1dbc55a437b8f3a1e7c2338f3f198105e61bd834d02f21eb279ec6d11e793e1e6b683ab075a06646ac4de59bca1882543c2e7066a2a1a663c65b198d0a2e1bc834b05161eaa4bdc76b12f500c601880e910f207c44754eff8f521ebc14287849aa7088c6eb4c578cfa3bfa4d0c76f0f7e1d2c4d08330903f06bc29c85c502fe315c63287f7108e172c2d4875b0fee207c3d1879f08c21df43c08a2b070a03fc7c34523835e14e42c28b5d18f20a146328b471ada1e8c3cf8d530b96315c23087330efa05fc0568a2b0fee2b1c1e488470a453cc63bd8f271ada3cc43ce4f838476024a757c6771699367e6cf81489cb301147574229845239627c0c8fd14be23fa5c2c76b17093dfe0fa88489efb08247be4e4589e232e472287529efb07d41e94e2585ce0cd47124f7b887210c433a84129ec72aec0fa820907a13a160c181189a571e3469542818f1e15ba0b6c781069605b41d5828113d533960ff867d04c107560e881d5065130260dd81b306a126663ad84070caa18ba40ac2e706660ca23ebc171133102760ff876d0a7a33947bd84108127239c54187d70eba23e429480ff11e6219c3d28093191217043e48901013a397c6ab87f7108e3dfc3ce879f0d663e0464f47d79efa130c3b68a83074e219c47688f31d0a1f5c47d86fd035e14e41d989fb1f060d7c1b0881501ea23a432387910b2a2924289853f18113a163e489011912397c6ab809d11e623b443381a31ada0ecc7428c9e98131db42828f630821022e240808b0dc12a0e4738a831812024e7c4886711da23cc47d809313f53e2608f89d710ce23cc47c88fb01fe06bc7c14c8986d63222604ca83181214e447d4c098eda23ec47988ed10ce27ec63c835f06c2205447486470f2230227c3c3c907961402541ca83170617043d28f8711ce240447c80ff0a5202740d18e5f11e623b443383b3075a0dac3fb88471efe1e746b68d829f0f1bf443388f311ce23e407f852903463e0a7c2c2db06c22c8a7c1c12d07660eb4052836906d627aa7c0c4bd0ab213fa7bfc7330efe169c27f4a8391ce2bf41af836115061e444744f7d8f3223da697c6bd1a5d3a166c18e84960b16145824bc185e62f026dec6b113552e7634081fb07e22e7215dcdbd0576096a7bdcce70cfe1d3c5334f4596e23d126b4c22b1ad13de60f7825a9eef16dc5b8409398f2024c40a4ce58a7a33927bac5fb1932235a7b9c8d70c4137e607f8e6888f307dc23c8df89107220c1648479801e001c008884880bf1cc423c403780be07e401b440b9036102c5b1451d81be14727b8c4af15c93d3626485b71e991da63b48d769edf01b4219442988521c9a7aacbd30e6217b42f9879f1eaa1e727b6c17d0b4d2ad61cc8328833b2ad40ce4f6b92620d8448b4f698932172a7b3c2910e0d3d9622c8f64897312e426b4f65802a1b627b1c6eb0f8d3d7e23f8f0698e705c4639488d931e22327aec2a707653d6e3bc8a109e1b026408c4f0788fa34d44c74ed98eb634d24b0c0d5025122364b0888d14551e66299879890ef2f4c6d88a2b0b0e206635a87a284e7161c13942b793d60adc43b88189aeb36c447e4c418ef6310266dc3351e0d1c4e24e832f0c1e) (ReplayFast.packedGroup 6 0x21745f78b1c97a336745f749a18ede1db444b8f8510b912be34084af1edd263620386550daa384c07a898d1a79250e6df89a08a1f250c2874bcd800e0f441e9853d1b3a2de64298b751e6d1a6e37783910f8500e62bf86b116f200e2312c6250d352e5e3128ee893cf18944f3409d9bfe02725c8ceaf01392e165c2809c845308a404e4a43948602725c6cf3f01392e06695809c96272c4c04e4b6b9ec602725adc6251f0125ee4bd809c96af18946164b4d9ad202725a5cc3d01392cc67a8809c96373b4404e42378c4a08da352c6a501392c2667a809c95a7383c04e4ad19cd6027255dc6251d792aa65cb809c859f0b3c04e4a2994520272228c45101390186030809c951f2fe404e438d8c4a0e32523ce75013928f65c8809c945b34fc04e4a0f992602724cac9950139278e721809c84bf097c04e490b921602724f0c6251a3527465c6809c87df0fbc04e4487890e02724e6cb57013924966ca809c9147368c04e484d909a027244fc6251a49224e5ee809c8c83190404e488f95520272443cc7f013922166cc809c91032c2404e487d9b26027243dcb5b013921d6443809c90e330dc04e486d99420272434cccf01392186666809c8eef2fd404e4773980202723b8c625141d1dae5c0809c8df72d2c04e46f7969a027237acabb01391bc6568809c8ddb2b4c04e423184620272112c225013908be117809c881b103404e46eb8dda0272372c6f501391a26378809c8d0f1b9404e46358c6a02722ffc5ff013908ae115809c8d0b1dac04e46838ee2027233bc677013919ce339809c8cf319e404e46758c4a1a1a338c773013919be338809c8c8719d404e463f8c4a21f211ac625046918f631286f68473189411c463b8c86027231cc63d013918de31d809c8bfb18fc04e45f78c7202722bcc62513a114ae375809c897318dc04e44a58bfa0272209c5f701391046312841287b3189437d40978c4a1a1204ac6250d05023631284108093278c04e40478cde0272022c6250d11010e3128776807314ac252400f8af212e2003c08d012e02540038a3d145a003c430854b01de010c022814500720654449400f808e00e4007888f011a025c04a8f85139900e643488748023058c096400f811a025c04a8007147a28b4023875d00920114261853d10e22782003ca2d009201142678007111e1e6443085450a1616c452388a2800f0044003800f007221d41aa8bbf124900e64368a2d008e227c4408bd310f6221401c8e5f142216243be8b7f0f460f741ec8cc0913f1e6443080470092010c43d88850072153c72f8589113e2d9c2558d04945b28b40088007001e234443c81a91127011c04b8095011a0044003800f1125298602c8bcc946b08142fc8e76945b0044003800f11a20044003800f06aa2d1c492499d8d621c12436c86d0a2a011c3ae8097012a02340248011000e0114007899d17de289c438c50b0eda16544518b530cba0db4438835510e92676003800f0022010c022851510da03bc0a28e59068221e40ca8047012e02540468893875a21241b0835910e121b628a80470eba01240218011000e011400788650a3614b42978533111e224c44088610a1616542d888a316a60db443a83411469011e4368097145a0d24023876f012a21a41d2899d11460044007800710f20d9c19b8a6090d30d6c4344047808e21d44368007194e0ccc6fa404790da011c0088007008a2a3c7b08ca706622c161af8afc951f011c436804519e5298657e8f60948f0044003800f17be2192516c095011a025c4e6c8710022001c0078359109114460768510939701bc087893514aa06ca4dfc4e509d205324dbc57f118126b6358899b8b0a1e8a371c8551aae2a7c3d1858310161b8a4c2c53503522c124b6c1ef14c104ee0d9813b14a925362a68eb2926b151c5b5469b895e024434087250d363dc248dc0631bb923fe1118f7891c3130c2a084ec91831ac4598409d9e26027244dc67b151d032e0778dd8813b24d4065894d013a057c48d485b85da291a42ac77f0aea1e6a109c37d042519763c38a2c8c0703ec0948c7302e6276a291c1a110a9138e07d8197025111663b687be875f03d456e409d813a032e1ad88fe813b3c4c04e8bd113590276291876f129a0b9c44d809d08b2238419a8df101960c1406a80f101de03a442d88c119e2088c0d18e0b156a3804301806d1aa60d7204ec5230ede0ebc4df889b09c60cd454381ff013a33ec5928f3489c72534291876f075e26fc173889b11c2138c32e874d0e9213142638f7d060a0cdc46081a318be0eb44e588ff06be1f2436087bf0c421b9c5b8465d91c23c9c3b7899b12da32e432e85150a96152429e88c1130a26dc0d18c5f19ee01641d983ad139604b415382a906be1f2407a8b991b920cc40e28b71163608d4151846b09e1138e4a688e10a461dbc1d789bf05ce226c07880ef01d2216c4608edf0346317c1d689cb11fe0d7c3e4883509c637ac6e48b1a8cbb32e427684ef0b1a2dc2291c9cd0a462532301c8c1130a14ec09480f5064e0d7c65e44e3898a138c32e452392da3e347898934875f25342e083af0f4a1d5c1a88522875f27344a685230ede253430188e1075e07dc47f43af866e37a44a6833703521dbc30188e105ce0ebc72d885a875f1dbc5718a3b06be0eba67dc2e71bda01a404783370ede)) (q (ReplayFast.packedGroup 6 0xa9c0ef82cd07ae0fec20f848b0e461c9c36786150c5a1ce4398835701ea0c54095891701aa1dd45bc84ed0ac61d4c7288bf286af26a42618977144e16543b683518f52270a166c4c317ae2aba014c67b07e2226c21a8f531c0600a458942cb93ce1d6447d8dc713821b044d482cb1302226c2f5862e85972c1446e8415031a22f402c88fb1b8e27044f386c1140618c4785841d0d9e0a9c5c4418d811a26a414189b30986279c6e389c111f636b42a089171556063446882cb0bf607cc3608c8d0eda0b3450b86e71eed0b3641a81f3191a1edc5368b7d16e10b2e47d8b05138620041ca8356831b15042618b3f0212039c3a2876d146e06344bb428393ce181462889e709ea2c1446e86571baa260420389d9059a0a0c1eb84190f620b2a141cb0511ba0b3410b89170506279c4d488fb1b8e27043608621191a1d3c19b860c85972c1446e8217122e0854106828313ce13d43b286571baa260420389d911f6371c4e086c11326224424583510d9e1c74165872286a31d94203862b1a3e1cdc6c5817d1e8e1f9c21e846108be212c5d085a68597371c4e088fb05961cfc38883510742250a166c2830eca279c27a8b0511ba195c6ea8981080e276447d8dc713821b044cc86310bd61cdc36786211b160f5c2ca841909161c8c16582cd0e7e25241a887c3073a201c6cc428393ce13d458288dd0cae37544c0840713b226a447d8dc713821b0430284cf1326224445e855500b2107420d845d07ae0a0c0ef80270c420fa467187f901aa20f409781a1093d0a0e2458059080e195c77c8243054e0a0c05687231e8e1b3c07e8d1e9bab26a447d8dc7138232d633d83f119692c4e1f8854d112d279e4de89e71b7e252458288dd135223ec0778b131179279e4de88fb1b96279c6e8c35b117a252458288dd11f62c4e0d183b305522c4c6e6cb0511ba36c46b68f270f02222e650888b0f39279e3ac8b0511f6373419b82e713ce38c41824dcd9b7e0d426e5cb0511ba245c10b875911f60d646cc8dbc9b8f23ec6e38dbc80bf1ac402f879a9b93149c6a64dc7960a23746e38c5f1179371e4d48dc7122e0b9c74d89310f020cdc0778305158631426e3c99312ca224472f4dc596ba270a4d4c9a91b8a23ea09bc1b3044e04dc52a4dc58b121e7c3c08b1386b224c2024cb1300910d5e1ab89309b7f0d6c47d4b0591f62c146dec35b12912c1674d8b049b4724f413e4d9d820e29f26ccc931122e3dac73e4d978d0237326cac0ef0609364e56f827c960b24c45df89a9160a22f474980ef1af6364a621c2f31cc92c1658289c311f60d647794b0591f607dc3cc89a91d36310c17383350ede18345828ae29b27057c48b4d7b85ce0cd41824d7785ce0ccc1824d6983da089433b8d9692cf0bac0f6833f060918367a1830487cf196c3ce87310c1618343d18e8712ce009c2c483e69a7f08bc0ee4adb8cfe2b6a57bc2db1f2506e60dc8af69a7b153456846798f6e103a124c2e7066e29546dc81b3071609240a1425f8cf201bc12f46518ca2101c6f74d2b99322dc2692c5fb07a9346e023841312f5345e342852b0f7d34460858dc49a0b30342774cfb96d603a45684cf5991a3d0a4f3c76f13cd33be19b82e71df933b6120820d1b8e33ca673c541185d336e29587bc98873dac57e43b1855a0da41d8462981fe1d741b68d7718860c3c20286cf041a18a4667c6770c713336034814a997b0e2c3cb4cb9825e04ac0d08b2e994f17fc33882f10ea511ce239808d1b5932861b2819907592e6e2b08b9a96272c4c034838a99270e2c1e14be786762f9a1ddc345077623d463fc10b064d31ce36a864f080e35444c64c598216027a61ec0f90255272e26186830ea5001e00389ca8277001c09d4c09800e302261bc0071ef92e360038b8c96db001c5b64c2d800e345a606c00719dd0aee00382ba9803001c67346d9800e1b625fcc00719b52cc60038b3094f3001c53c4bf5800e372a5f7c0071e6d2b460038ad097db001c6fd4a5d800e29724aac00712a90b3e00382ce88a3001c2284bdd800e382a0d9c0070365269600389a484bf001c12f4bd1800e3a22223c007088d23d600388f4979b001c6ea48b7800e22da5bcc00719d921d60038874957f001c6884a39800e31620acc00702b125660038958879f001c1e743d5800e0f52229c00708a51156003845487a7001c1e94449800e11224bbc00712ed0e2e003838a852f001c14b4807800e201a1cdc00707350e4e00383928f2f001c3cb473f800e1cfa417c007105d156e003855a9343001c55f4897800e28e204fc007013d20866de89ae8d9b14fc28440938d9a2084429811f012603540d183ad02520d7c07a82fd17ba26841b0889706020caa049c0070d9a20843cc886512aa2e9404946cd800e1e64432811f07a614545bc800707a60f4428a8bd117d9024e00384550892114c606885307a60f5452b88970eba001c1ea84550892114c60683d314ae225c3cc886512aa15c43668d7b0db21db4342885d01fe2a4418a821706b2024a410c82110ba1e644328bcd06a62342410c0070f3221941e9882b10420f145ae85711e6e255406a81a306a62884094812f075a234414280fd014a1524680884100b227aa4d0c9a111612f7600388b10f32219417e80d510a60f4c1ea844908a6115460686cd03463a2452b876d112e) (ReplayFast.packedGroup 6 0x26ce29e876d0986292407a89b3116a03bc08788e1121e15c42c7858d0eba1fe43c687c115222e3a4e0c64f0cce10344bc49b3834626cc1d649bd8bc602e42ef49b391e61db429e84c3088210fc21d8089010e02141af87c10ef21e343c7879d0ff21ac42c78c9d106a2fba4d4c76d0b6233524c9c47d08f614ec20c4991896e146c27e49818caa1c3e3b2847f08fa1c3a4b2c4ab0e4d18564c786550a4a1d9423f8615109525262d8888c92871e6445a49318a5e245e23e847b0f4123ee3ab87a891bb16c45d648d188fe11f457347a78ebe1e9a1f3c6b107cd22f63af899091231d7c63944298a4e10a2145c787051505e63c3817891171e04561416f82e205ba21ec76508791d8e32c8a6084271d8c109434588963d1209bc345026d01261a2804890971d946c5466b8ca63e6202bc66b00ad06e61a281b890771d8c661465d8ec61972003c33b000d1a6e3e5869a903f024460447d58cfa2e523e8c54d154d17062e087d08bcf17043ea45518b8215420e1c5c1038516462e085908aab17042aa45bd8b8216f22ddc5c10b7500a62f380288bc3178401445e58bca00a22f1c5e30051177e2ef80288bd317a401441bb837600a20dfc1bf005106d60da8028836f06dc01445ab8b5600a22ecc5d9005116362c68028837b06f401445d78bae00a229ec53d005115162a280288a87150c014454f8a9e00a22eac5d50051176e2ed8028896312c401444ad895a00a2255c4ab0051174e2e980288b9f173c01445b38b6600a22dac5b5005116be2d780288b5b16b401445b18b6200a22e8c5d10051129e25380288b1f163c01444a1894200a23e4c7c9005117362e680288f9f1f3c014454b8a9600a23e6c7cd005115262a48028900311d468e47f9802e0054006882a8fb33b644c747b983f6290a3d0c661178d1c4623f847b13d111ae336846a8e1f13f430ac73706a1183629685078b0232a2272c2c911e512365ef898a88d714ec655443d8a4a362a1abc657090211ec158870886a311f4240862a859b06bc4fd8d6707661e7c142877f103d0b2e2e585c5015a33aa141c48d0b06172a0c6c3771695044e1af8c0e817f183c20d85eb080a18ec38785fc805336fc4a48029137a36c458288dd11f635b4793835912621e04624888a805323ec6e389c1109a02fc4d98dc7160a23744d4899312ca35b41418113031a36fc01488bd13ae252465d81a319ee0b2c06a8f43025207145cc42cb91f6371c4e089bd0d8206344d480bf13662c1446e86570eb2264c4b2835912621e043cf837b0ae2101c4ea8e2c850717b401488fb1d3624c46e68dbc831b23ec6e389c1137a1b0405f89b3160a237432b87591352264c4b280ef06b22c3c49889810f02101c1bd40298052371c58288dd0cae1d644e082151b3618b414886dd07560a0a089cd6d0e6217cc3cf8f290f3902fe4d48113011a372c6d688bd11f60d5c6e582e7017e08340898981160a23744d4808d1b5a22f402c8029031a1dd426188fb025a03d4289833106b61ee43ea40bf8226260458288dd135202346e58dad117a01640c6830709ea23ec4c98f0b06b625240d18f2705520eb4096812f0fae02fc62e428392921f2c4e141139352044c14184051b5a372a141c113160a23746ea89bd0bda195c3ac862f1842083448b8775021e33ca089cdd5137a374447d40299b8e27044d48b0511ba23ec4f38283136600a410b8917022632d40c6c08d1b5a280a089cb0511ba00a410b891713ce0a0c4d989a9022637544c0808d00b236b445e4113960a23741418029042208544d989a911f60d6c4a48f270226150445e81a3025a04bc67b83ad017e1f5c5fd41139352279c47d8b0511ba00a410b891706b6252414189b30eea130c08983f1011a36b451388bd01ea068c096411391f608144d48dc713821b0467a84ee80532c1446e89e70506195c4d989a911f6371c4e086c1005214fc2a08981117a016412181df02261d143ba8bd709ce0d1a089cb0511ba0a0c4d989a9005214fc4c08541117a01644f386570eb2145412181df1e160a9c1658405098623ec6e389c10d82044c28982cd06a218b4367818d09ce33d21a8cb0511ba0a0c4d989a9005214fc4c08541117a01644f386570a2a090c0ef8f0b11f6371c4e086c112ca22442f587310bea18841eb841f015a0d4409788bd11f60d5e1ad81a312910d4605f80250fb220ec24f846108be1e82166c9a9050626cc2618b0511ba279c32b82cb080a044c2898595005214fc4c08541117a01643ac85150486077c78582a711f6371c4e086c1025603540c686cf0c5a28342f58731122e18841fd84e516f239141a8418d93022c1446e88bd00b226a447d8dc713821b04391848b083e0f5c3108b490bf211ac5cd4113960a237414189b3135200a429f89810a8222f402c89e70cae1d6428a824303be3c2c15388fb1b8e270436080f50a0e04ac06a81130c5a1b3c391848b083e0f5c3108b490e8e15c43de8dc482270a0c4d989a9005214fc4c08b0511ba150445e805913ce195c3ac851501ea04ac06a824303be3c2c15384c311f6371c4e086c10bd61ce4310831507ae0fec2728917083e2de4089848b1c8a1d4c46887230d422e5c1ec82a3178500a658288dd13ce0a0c32b82cb080a1d644d489b3098623ec6e389c10d8200a44c0818d117a280c02c8f0b0486))) (q (q (ReplayFast.packedGroup 6 0x120423d8205088e0fd40328623086a1aa44e08704888f11040428089010e10ec21f82fb1316018428d888d16f21db428a8533116a14b42d88b77088e20ac7ba8a8a88a30bec4c580610a5a14bc4bc868708a10186387871100c211463e689b280c31c3c2b389790e2213f44cf87d300c2243c22080850112021c21d843f05f6262c468888d0b621e6445a854f09723274240847d08a2193c698863111aa083451744518eda1034228866f08261dcc2848b85110e187430f84c908e2005a030c2fb13161e6445a847f1e0e1dbc2208085011210ec21f808709723274240847d021e01843278d5119e51c3e2b3897905f6262c28386878eb211040428089010e10ec21f875b111a10343ae890f05f6262c2a189490c732eb44a1456785f6262c220843f0876022404380850e22159c3aa87590eb61d744a4888d121e0b9c3cc88b50a8a0cdc0878b77185e2aa430ac0eb1055159e38882fb1316110421f843b0112021c0428931193a13f44cf8aab090513f63e489b28907199c50142fb85f6120c27e89970ace16be25c899e8acf11040428089010e10ec21f82fb0ace148444684c30b5e14d44bc8539116a145427e899701de13b430a85638d061034442856316d91856324899c89fb13f42d7c56705f6110421f843b0112021c04285150a4214e44468e7f1169159e38882fa89fb0bec23e847b07ae0fc41fd89790a6a31044d1844708320fc44bc86670caa267c272840f10f5111e17682eb10550bee17d84470f9a2de2272c4c31702104c695444785f6270c4d187c9133e2504220843f087602240438085090211ec25c8c9d13d231843828c8705621aa446a844703fe29344bc44b9890211ec4ec42fb8e1e265c27e864513f6198c3308649133e23544bc84ab05f61a1c272872485f718e425585490c2a0bec3928883058216bc4c98b6d08710bee31c84ab0a92185425c86eb0c6a264c21c8b6d0ace15842b285af149e1d4c5f782fb14f1264e2a4861500da108c04f89d7030e1fe42c785e88c7312ac2a486151d5a10bc21b83eb0c721bac343809f0b5e1fe231cc725049a18e23dcc4ab0a9216ac206888516da10ba27ec615129228fc3dc899f0c2a2524387899708fe11f44c784fd0a2a152c2a48433116a25e44c9898111aa140c62080ff13462d3448744fd931e18544a4870f132e2a0c4bc8b0509f92c3e0de814695071ee44cf861512921c3c4cb84ab1882268c2da899d0ed61cfc479499d8bda0d424a6c4ab01de0d040de81470bd206442c6855b15d11ee6387899d132d1c3e30a87b9133e27ec4a48a8312f2279c51f898f082229844a0870f06ae14a446a894d11692a0e5418aab840a23ca541c949088210fc21d8089010e02145018525111a28fe62085b11345111e220843f08760224043808503fe280c292853b111a22d41a184469407120423e847b190e106459587048f73185450187b912f1280e2a483f10cf62ab44eb87f90b1e28fc5af49d78ac2159427547b98c2a1ee446a866d082a252462089a30b62263c20785250e1e21ea4c0c47d08f611aa4a4c441087e10ec0448087010a1d5c3ad894913451ee630a89810cfa275c3dc4981882a145429e84331302263a4ebc67d03fe38dc11d8615066a0cfc1a1890f128222d43ae8c41134616b45418b710fa91ee60ff8415090211f455f80f101de03a46aa882b041a08943ac86550c61185623e847b0f72280c55389d7167e25e45a48aab0c2a1fe4262858d0bc62fbc27584ed07ae04fc20c81f50c8a2c3c32a88d5044a097230ac7b9167e25e430a8b799386268a555c979088210fc21d8089010e0214292853b111a22d426189771556111c0848b4b83ea20aa5a4cb3f12f21ee45018aa71386268c5a487f90c2b3354342876d0c292d26262858d060213b259fc9d70f72280c55384ab07e219ec2ef8aad0b1a1fe2587c6570cda279c4bc49d7932e275c582c6490bda1d641a849d78f72280c55389d70c8612ac2ef80290b1a1fe457488850d0e0a5c4c787c30eb626ca4ebc7b914062a9c220843f08760224043808513ae1d543ab875b1346223466a852b0f6e1fe24ebc979132e280c3dc8aa7088210fc21d8089010e02144eb888d0d062abc2c687f919aa26ca557c4c319f92a9e253858f0bbd275e501866109fb149423f847d08f613f46208419096a275c4d14a038f7211fc23e847b0a2a14f42a58549131e22d44bc840f0eb626044cb86611326140c620841d01fe268c02c890f169a23524c9c6610e1d26064c0875b10f626ca3dcc99f1326280c4c789fb090211ec5308941190e1c1463086a9056223cc46a82050f721874387867f0a4a25e24ebc3d713ad279e33789e694c30d6c4794a03932e267c3588ca313f727a432d899693d3193c32289e70cce25e24f3c54919f60fc437a8ad1086a10bc0ff820901de388a4ecc6b10cb61c124c9c9930eaa27563b689b39882268a4c9c99f0a7a130c220843f087602240438085142e27044c9808d133a327418b83f10b1e163427787f901e203a42fc882b05d607d44b9869d0c412676240847b1339264e4cf89c11366250429e84c3081a25e44e189a313ae0f5c4c988b5068227524ebc4ef09d603c4074858f0b1a20ac3fc82eb170127560de80ef0bc600a40a6858f1e75270e23f8481138526ce23f84811366268c4e1c77b11f5) (ReplayFast.packedGroup 6 0x26061ac892d128622244ae89798d6632843f183630fc125961ac892d12260d6c0af8944929316c4284494386b227b44964941910a2bf2498c0ff1419245e2948b1c921f1d5c5a948f38e7e1c8a0dfc1b7037e027a46ac58513ea34346b68ef706d215aa468c41303fe19cc5178ac1180922de2558436916b12c4014416d85ae0eb4054816c91271f0c3b788070f7a3354254878f12b5223e3408964910f1db42d887c090ef119c43b48859b621f6a43bc68f0acd20e6787892e905f1d543ad882f137606ec1738337021e1a6241bc08f1a2120be3ad89bb0a8a20ba419c0ef06823b040a68e63166916f62b485bc905f2bfc173833715aa043c6178dc301ca25ba415ce3718251ee6262858d13a51b361f88317155a163c2c68e16881b130c341840d0d9a190c3dc482785ce19c43a9480b8d0a336a400c82708fd05ce5a983ab075a15640b982af0ad51fee5988b8c8ff323845098d9e87cf1f7c23e406180c20f9a3fbc06119711fce0308e5e8dc70184371405180c2014225ec06109791fc60308f8e86f701841bd47e780c23bfa3f2c061186105b6030816c8fc7018468047e180c23e1a3edc0611e611f660308f548e27018438947a180c227ba15bc061056d1e1603088768e5701847a340c380c2030a388c0611ab51c3e03089ea8ddb018462e46eb80c21e12197c061065d1a1e0308e78870301841c0467980c233a231cc061159518560308d648c1b01846ac45c380c21f822d7c0611ad5164e0308cbe870701841c1456d80c21fea1b9c06106e515ae0308a2a8acf0184660444580c211122b2c0610fb5142e03087e28a0f018440544fd80c220e2266c0610fcd128e03087f6891b01843f9448580c21fc2240c061180d11fe030883288fb01843f241e780c2079a23dc0611b0511be0308b6888db0184599444780c22cba220c061158d10fe0e882348877129c2f4442195a608ac580840e87eb2f7c47b430b8e720c2c3174357895a10c21a8c78f13490bee2b28484852b15ac2b68752841319f465941398f32229a059c0d50d6d0226687879e810f07fc520406185f6262c30680b30eb20bec4c5847f08fa01844c8898e80c302cc3ac8a3f01660bec4c5875900c225e432a8351010b1cc4508406181661d64220843f087602240438085090211f4104890f07ea32741ab89c3134602cc17d898b0f3222d446a834300de082409c854300c207fc33f8a2f04c20a5411c82eb0bf6326430f83ed0842164c2ef43578cae3632104c54305f6262c769820911aa0d5c4a143fd916e0e2c113881486af0cd43ba82e7021e30bc53186148413150c76987750166018417d898b088210fc21d8089010e021410483f5193a29844a08799091a0d5c45a89a3133e33bc08784ab19aa19ec2ef8801106d0fd658280b2841323cc0f88203105504e62a1813901661d6462089a30eda14242658479041223544cb8663133904e62a180b30eb204e44ea850882730fd42a18e070a16018417d84c9099604e401485e30942164a09cc1830272045a1fac54305f618e44c540b387ea265c05985ae827304e4062830481670fd403082fb1316110421f843b0112021c04280b30a2a146c296852f111a25e420686430956111c21b8dc108de11c42ef85e90e3a1c9c2d9882e81670fd44cb82fb131611f423d80b30f4225e2059c0b305f611b44c540b387fa02cc25184cd12f1128e1fa899705f6245c4c540b389460ff41fa899700c20bec4c5872b0eae02cc4d189790a5619841ee8f110c15128e1fa899705f6262c23e847b0c8a190c5e3897887fb11f423d83d70e220ff4322864319a50ff61fa82fb1316128c1fe8dc109fa153c4a144fd85f6262c23f847d086e10343ec44a387ea265c03082fb131611bc238871d0e4e14ac37589a30ef634b449889790a8617a44d085de88db141c25540b38c860184220843f0876022404380850eae1d6c3ae89a3111a243c295840d110a1edc44787f9100e128c059846c888f190c17d898b088210fc21d8089010e021428d852d088e2232266c7110956190c17d898b08fe120c78344b98b6a1f0a241c40d0a8610ba223c40d0a8612ac21743f588260fd44bc848311aa111c487867105ce12e44cf804709fa08242b38aad0c361afc3fc84cd0ea61e3c5bc456787ea25e424188d50cda0bec4c5852f08fa11ec70644fd85f6262c6028cef128512e633682fb131614bc23e847b0832328c1eb88f30d523372223c3f512f2120c46a866d05f6262c297841308fa11ec3ae84b91302111c4d188b50d0a3d7c20c85450b620f5c5bb82090c3e280c023899e841308245a5448387ea25e417d898b0a5e104c030867303fe301430e861f00662a1c48784b90906268c4cf852b10f619e44e244b98eba31021fac3f5116a0bec3cc898a87eb0bec4c5847f08fa0fd4573898e88a307fc6f443f585f6262c337840d0dda104c44982a307ea18342a385b3013e01ac2568436888f0bec306898a87eb151c20682fb131611fc23d89d1021a027c0358437095a15fc29685c280c3110421f843b0112021c042806107ea3272030c2fb131601842968b790f9216ba1fac2fb131601842968b790f92267c22889410a5e25e447983f50cfe19bc1ab88d487eb0bec4c580610a5a2de43e4899f088202140448087087610fc28d888d0a5e25e429988b50a2a)) (q (ReplayFast.packedGroup 6 0x80642e8841097a214a0a0c3c1067a0804130813d02820922100c2e7067a0ee4024867d059e0f5433e82e7067a0ee457883c1027614540248107021604f409a825912da08341138325040225f44d78551134e1f34328825f136108062a58201137e188422887470bf2170431e87c688a315842dd4201840225521eac67d05ce0cf41dc8af1078201243548613059e042c09e8259041a089c1928b5707aa152c2e084510ef21e72228c7530f8e13142dd43d592fa26bc4d386510f390b3e5788515150a0c9c2e0820d0a9626c44be89af134e1dec12fc7a7179d07f6197854f0129012619e825f0ce208ac167804903fa0964378813700c601a443a838b0e9e1d4417982f1148e216422a884108a6112407a810b021e04cc09e8bbd0966027c79185250452219422885bf07ba12dc26a8ea1132d07f61678049045619c419e88e101220b9c584867903da07f456a838f08aa0f5437c890a91c30b9c43a433b867a096409b8069192505162798e15011e02d40a681451426238419d811c929314f4261876d1291080610083fb1bc9268e3a68620934311942308418933f06ec0dac1b5013d267626383d2932f15c42f04993895a027a4c8c1bb095a00a24c7c76d0b62178c4de87bd030a1bcc04f4637898e0fcc1e94627841a191436786270d0618da137c0e704dd262e2a484ab0bd11fde16d837716451c762a78ba88da70db46be45c389561c7215fc2bf0365169651888ad067e229226dc48519211206339804711c50c2639d830909fd0f96037854d02990cbe3e781bd07850a262858c0a84cb0b6c64183770cba20ec59185a50da6073e2858846832f083c3fb848101ae04b40cb85c2839b3bdc4c586b5088a11fc3d08813039e0734107826505120c4216ec0e307ca136c76741cf8fbe0cbc0f082dd039d262e77b8c750f361cc43058ecf07c61e8231bc4130c6d26060298f9692f301bc4c449658cfe299a4adc6910d1e22f24a1c79f0efa0b2a37fc009002603a45f784f10a921002059cb030dfe1a5c05988c50f3226c46bd80f101d2024c0d180d5066a24d429489bb0eea326c571493583460cd457e835f15b229621fec77507f91bfe59e891f0166254474f836115fa231234bcb3d12a1192e20385ed07ba14645b18b210c56192c3d8841902fa0a3c34b86ff0115246e34084ab08710b0649a810f058123460a182c1903e1a62059c0b31362240c1ac895a81672c0c05942258a0e3a8a084c4151d822d142a540b381de0d0c05989c91bd20c146bd82d905d20bac48f893910a6018c084826104ba2bfc1068b1512a20b4444589ce821303bc1a1830505d224e405989c90f02042433b8ac3139d0426059834301de0c1417489390f022fb46f482eb10a6349c0318d7b011a2d142a584ed1bee05342e98e0681670d0c0ff80b3136203bc55f83050a960ba475f40b3821a07fc1a184cf016604244e7896519de214c2fd8a7300de3012084c0b3099e089408681ff0472214c2fd861f180a0f5c2c4810916fe26ea11cc1ff0686002c031891b19de09741608238844b07fc1a186731286104c08688d1044a301472d82e91272246c153822b123e26c44b289cf05ae0b444a84965923e25d44508bbf12720d543f98950844b104c1128adb10a502ce08681ff068602cc4298e5b05d2256e5df8938816719fc4c4852f03fe0d0c17580b30609250e08681ff068603bc182874f05d62ae4429467981ca041c12444518cf232f2086c34308a104261f889b10a8e19ec037834302123394429888315160434354814b169e06d2084c06f0a8e04241a18a448cf30bc41798852861f0c3c18a836b0cf122f632a8d22913f12ac2184893925a22244d7895d12f227b230dc61b08d21c72418c77b0f3e2d142b884b110621792436c80b10fa16ea25cc55b076a12e2411c1b70b6600a2410c2e714dd17be3408a968aa71a041688ae8897b14942cd88bc894717b425e8ceb1095095e47b835b04ae25121ffc20510d9095e12b8359125a250c354888912ba0ffc4d78821040a290c46c8171989a31bc0b883630fc50ffe12b896506b224b43c089430d520ffc2958893168a16b42da88f30962129c4ad880714790ffe4ae8f8d13610d460fb8335045619dc164825a84af0d644968981135e095c1a88b4709550d4612b8981135e0d6449689650f02250c354888912ba0d4446c8b47194231247938d6d0f3e133423384fd0d1a36c44d582050cf61c9c44f8e110c3a1cfc3a383a10b6a1f021a8c2c915c9095e4c089af0eb2259417389430d520d64496897d0caa2d1c1a883ff11b207dc19a82c918ae17bc3938723135630d457e86cf0bda26c41af862d0ede095c1068bf687ff1e043cf84670ae235b4650888912ba312479384a3090a1cac2b58847104636c4347869106f618b420389a70b4a1ea44d885b10bca177c0ca85150a8a0ecc45c823d19ee35721a8c94306b224b43c0875912fa19543cf84670ae235b46508b47130226bc4b2888912ba129c25883ff11b2312479384a30ad6211c3468db10d1e256c1bd8407134e16943d4835113610ffe25882e706b224b419a83ff023e30d457e89b106be1dbc6f88bdd0656027c2a98baf0322178a1ffc8b91dca0b9c25384b11bda26c40e587d519de0ffa2f7c655059222e43ac8c570e4626ac0e586cf0bda26c46f680690bdd) (ReplayFast.packedGroup 6 0x1a419e81410316096c113809e829f2f7c4be4141820e0bcc031833d11060934700818b0e8638a407380d2826f0cf4178822303de2f0c47f829311060b240858327072e38dc138405d896217a2003c6791c6a001a024c1bd0a96053200cc1f911e1001e12f833d0402083417380490eb209cc00c805d000e2bc44c3835f0c9e09ba02ec019028204dc0dc833d0492050c06a814b0402088c4bf828b0a9e2f144d3401984e601243ac825f02820cf40dc81370492050c1008223041a017400c82e7082a19540a789b9051609bc1af83c3065607f412782528517039c076885c829f012432a827304be04dc0dc833d0492050c06a814b0a2a080410682e708e61dd42a28af106be053c3ac826f135d053e20a808d029d09ce0248141026e06e419e8249028603540a5805d04e5097e0a0813703720cf4124814301aa052c02e804904be09ce4dd84730a8a2f144d8425f867a012402e8019026e0b441e1838b071a0d7c418414f8b020ce426b4141826e06e419e82490286052c28a8201041a006402e82e7009205040d9854b04be0ed41308273029e26244e78b21166d053e139833d00920b9c00c805d026e08040dc82490286052c28a81410366152c12f8387057e24dc4c3878700920804106833d037204dc124814b0a2a0064173805d028605040d9854b04be09cc1c580a106be1d944cc87390bea17cc15f8a9b069a053c145889d091a204413142bf84920cf400c813700920b9c02e82010372050c0a58515028206cc2a5825f07160d7c3b2883084e7092419e8019026e0124173805d040206e40a1814b0a2a05040d9854b04be0ed4130864506be1d94106827304de26c2139c33d026e06e40a081b30492006402482e700ba08040a1814b0a2a152c12f83b504c219141c580a1070e0d7c3b280d5041a09bc4c48939080e12dc3b284b310963cf4318855f0af605f436b8c2884df1b547308bce84bf08341e1832b05a2093c129826f04be260c44889c884bf2c8412f426f930e2c844e342538e820b3a124c201026e006419e8069049a324a0d9c06f0a9e052a0a0c0490372006409b805d067a05040d9806f0296153412483c305a2273c66289ae84930d7c1c58387076a18944e78a7f126d06ce27a81b9026e0cf40d98249071601a42a8814a849306e4100813700320cf456483c3184e09342a88da0836706cc10041b98402089c00c81b88403006419e833b11ea0ed463f41b3803204dc02e8049067a089c11182490366018c0a181b982160c84564809e836713d40a081b3026e017400c8049067a12f41008987020e0b446dc8c92836704dc02e801900920cf44e782d106760f0c111838b064201a46dc82730295050609b805d0032012419e81b306760f0c106822307160c840a08db8836704dc02e8049067a23d41da810b14b20c9c106824d0286050632786330277166c4f94137857e04da02ec01905ce37b41c78ac880330124173813b0776089c0d98253082206e41118141003201744dd4253867a043c66683fc80bb035419e8a850f9a3524083885d178a03b44d34019828204ec1dd8227037203540d9822305ce094c2e08107003221044c480ed0f9a2f144be401982760eec11381b905ce06cc0a082530b8204cc19e810b11ea027c1928107009213d4208822314ba365c25687cd0a42006402e826f135a216200cc0d501d6216400c89b710c912b627a8411095a214a2e0c33d150a25e40a54253828201243ac813b0776089c0dc81b304460834173833d082a195429284b3007a03d4542814b1b8601a4129885307161e5c07389b11c52192c4e444b38a4a101c32a84af8eb2335a0a0c0490eb204ec1dd82270372083419e84b3028203d4085813311ea098432284af080e149466b44af8776089c0a0810b013e04ec0dc8325020e12cc111820d009212bc07685c0895f13d420883cf08aa114c2248841095e31ec52e8dcf10b1170609d83bb044e06e40a08133067a042c47a809f020e012425984f508221e9411185bb12fa21946cb84ac8b770354753414182760eec11381b304460cf40a58dc300de050433c884082830eec11381b3067a04ec0a58069071612cc3d280490372088c1738525097a1f3c0a0889104de26ba259c7a5096604ec1dd8227037206cc11182e700920cf42dd814b1b42041c087809f082225fc42e8ead095b00cc21885c1095916ee19e806f00d20ff44bf44b382760eec11381b90366088c173833d0966052c6e1806907fa2174073851997be269a259c13b0776089c0dc80d50446041c087885d01da269c29786b6837306cc19e81b918b2051a1ddc2e7067a0eec12c806907160c9c228c13306090f562cd8760859f2a9471442738aa20926076808d1b5a0f520fec9b903fa26ea09dc2e7067a0f0409d854f1b2e17045428135060907f65f289b482770b9c19e83b915e20f0428a813b099e15443e6832f02822f7c4c44141867a2bc4024875917be2f4c4dd89cf12ea146420382731aae141c5b188431ed904ee173833d07722bc41e08049027605041248107021604f412c8261041a089c11181fd012a027c5f387190f8a080403c82cf11e22c8425e89c8859f36ec4dd424985ce0cf41dc8af1078201241248551065e0b3a124c2e7067a2a141dc8a5915e201242a5824901da0f56073820084bf261c4c18be51311))))) (q (q (q (ReplayFast.packedGroup 6 0x145a05ec8e50cc6002419b83a703be05044c480bd0a9e151c4dd875b01da2a8c354811302ae04f20a7c05b0fd61fa428384850d1e321209ec3370302053c0a14113809601ac215842d027a091c12182a7056208344e78327054a1c82076c9890a8e26ec2a78515066e0b9c33880ed022601ac09e82310659044e338875b1312077c4ba833705ce044c4e7864311a21d6c07a810716c610144f18e96822719c43318ec50eb60cdc17382b10d56044c67681430b2e03d4205847e817b055c05e41138ce2065440f809f0462044c19441498c0a297c04b83d7113d02f600488e5028226240ef86630c0a25d445083370302004c0a48671009601ac2f6827f1d1a091c1218ecf017a27c415782110fba0d642468ca1127106065868632829f207c0e1414187ba077c331852f15ea0354611833705ce05040a78157820e3a320a7c671065a08341188243013e012c0dd81428283198c2bf8af281db0cdc1738135062618ca072c33705ce37a472d830510a604d41968f2b1551004e19b82e718050026085808f01320cdc173811f00260024193832b01d61d043388db7060a278407781cb17be23647ac8bdf04ae24b463889af07ea27f4360871b1b463232004c39706be004c3ab811f001203bc0e5860517be257446c892d0f0e31c454f8d6d16ba21dc3d54009830a004c004810b066e0b9c08f83051d2a050c0a380650a9a2f7c0e581f510c9004e19b8821021602641738013136203bc18280eb06be061474a80e5028d03ae193832b087e19c2009c3371042042c04c82e700263d5c193832b137619c421f80d38b760c12009c33710420e5c49c8bb9066e20841cb8939030a042c173882f00262b5467989bb0ce2034c2a785bb028d034e28d84b712ea22840b589891d2a10f406a8633188a03b42d384d9038a1e242f9884507be2b12009c33710420614009800902160b9c0698aa910a618cc6e1854f1d29034e191820d105e064c0c288e512ea042c0b5808f013208d400580d3131220dc03a852f0a8a050c4dd80d51332101c25b8d350be603b2069c54f0a1a051c0a589bb01aa012c28d84b701d5004e00483371042042c04782e70e9a12d43a18e010d320cac106835f0326004c47280d301ca370c0a3814b12de0f4c06a80ef009608bc0e889b10cae27d4075851b13762eb42028423084a187c60f89c881d7195c12284d7056215c44e784ab0bc103964fa854e81a70cdc410810b05ce1d0c1958193011e1a6470084b50e9a262441b8e950a2a035407584e10c6626c411781d109b20f5c1ee89c909ae301431085710b02011438a87170bc9004e08582e7066e1d0c195808f0d3238043a68009023e004c41b8e9501d613841e981cb045e07440eb8c05008a2f7c12b87150e36323449e827d11ed004e08582e7066e1d0c195839706be023c34c80091042047c1d380130a9e370c0a383d301de072c5ef88d918de26bc33d8eee80270e9c009814701de2f7c2f38256802715345ef8e9080130cdc085808f05ce002407281410286051c03a854f1d32004c04c87431b6e034c0c583268283023c0c08ee282770f5c7404137901e13f2076c57b188a141c6bf40958a4a224203dc58d02b9018e037854f116d00ce019807b06be27d4031403380f600cc3ba810f067a151404a857715aa089c11580ed0d32027c0d98193011a2eb2076c06901cf06ec0a540958066151403d8775021e0cf46e18d9103760c7434c407b9eae00ca031c033067a1dd40878a63000e0b9c3528a8d1a4230bc2a3808d00c6389c43c4063867a30bc2a2810f0996034c702818b0ad216f453e815c806700cc178822300c623e201bc0e7146d00ce01b80ed026e1dbc19e88f900660bcc6ce8c431bda01a4163807b03ee01e203dc009080236bc2014079889a11c403d8d92806700dc60683cf006e00cc6bd403780f226e447c8137012a0cf41738ded00d200dc42e81071b3a03940a1892f168e06ea01bc0eb006d02560f5814e80f323e409b876f067a01e41158c4300c61d3c178822910ba2be4403809f0216291a031c137067a1dbc62180631bda380457c8d5310b901e637e813b01da04dc19e809500de20846a98e8f05ce0cf40fb8304806f01e401b413b826e0cf41738ded00d223e416381f704c103b609b876f067a03b400982f10446018c7008dd711f103b6076810d10b904de003894713760cf408f82e7026e072c0778e7b060904de54380ef0a31019e2a288dc80c7018c034806710b9006600c88f1067a07dc6f44019803226244f280ed10820bc451d8ded058e23c2076c0eb1c49019e1788dec8033001c49f8141130e04dc3ac833d0f4a1b545ef897d08e625fc0ab884100c603b461289270372207c09d80670e82006412c825d054e025438383fb165104ee1068227027606d20dcc143029a03d428a83d50a95055e003893f184a249c42b88f0829f0bc451d82d31bd905064f281410cfa053c1738007127e0cf408f815701de03ac0e588410166088c3b78bf682af0b9c19e8304829f0b9c003893f067a047c03482551bda26246ca81ca82830cf450088f10282210411181eb04b505060318de6826f0cf4322864f0caa19244c38983026e29d44784137826e07ec478413780d2018c09b884105e637b44c4814f020e0bcc034833d01ce28dc0a08251184e1d040ab882a8283) (q (ReplayFast.packedGroup 6 0x1e043cf85710f3a1aa45a382e704162c24003833303660804048809914a629541fe867d023230ac47e8de31af60f5c186420b80be0e3c481838711d20e2c47b835f0eae1e1c3d685950f5602844768867076e0ee454f879f168e1a3c2b884670bca26f4258853d120223e461f878a84031f3c44741fd91da1494203895b1342159c2d08f2c83f327b447441f5953e240a0eac2f115ad06e63e5869b037e17920c0cb4711d1042620389a081fb19ec1f8854d13a61f445568897098a0d14608409d841a2f8c11540678a7a34ca032c353114d017e475805f11ee019c4788065114e027407e853b05ce231c19a8b5d0ae223b44338afd06be0dc41b781a30fc62c241d986550e1e0154056812f083e03541eb8bed09e103f603388f100ca229c475809d15fa0c1c4768867110a2bf41b7837100b214ec3ab88ed10ce068c1a98d6d18be2d7454f8cbb07662bac096858b10ee035c39587e70dda13ec235409d80ce23c403288a70a7623ac02f88f7060e219c481876f0346027447e835d06920e643c88109118e0ecc07e8afc82130b9c19a8a8715c62f4207ec28500b20abc3eb8440813b23ac03288a700be23dc1a981a300ce0ecc57e828506ba0d7c481876f11e21e4404e88f9098614f42d88a570f8e14240468634813b0d241af8d6d0c0a35d429d82e7060e23b43ad809d0f3a1e8c399858b01fa141c584881d118e0e1402c87d6813b0d2433089030ede0c1c47686b50d62141c480881d109e1f241c286e1013a05ec2038d1e80cb23ac03388f100be23dc17388ed10ce0cdc0778ce7060a23e40ef852500ca240c1ae83991b3a1e4455a88511616083433688fd164209041548c77120235d45668d6d0a56345c35a84fd17b61f243438daa80cb23dc173833701de0c1403288fd16162d742b88a131b76152a032c8f70c0a0cdc17380ef19ce23e43ad8d75060a077c330877b0f3e118c4768867021201943a488c702e7130c263874305ce0cd423c830501de2c945e8414f8c6e13ca0a4c4ab0bbd044e2fd896480cf23ac02f88f700ce229c20a82e711da044c19a835d06a6152460088fd0292035407880e90606024c11189350a5223e43ba80611c022fe4480414985ce152460083351af62fb40ef84ed09de16341eb8b6d16b619c40fa4113918e23ac02f88f700ce229c173835306ba152408988f909861dd40a487b9062e3d2c2c78c108293105447e81a306a623b44338061075a24041af894112061e4409ac7c9110d044e1a483530a92068c463830711da219c27a85291442313415482af120212ac57e80e711fa250448184410ede1f243eb809d009608fc2088149086d039e255854913ce10447524067882a0b9c08f833701de153467383051d6e23e4463875b037207ac474806707e229ac0894067918e35b479381df11da219c47e8d75159a1ad423f87ed00ca240c55a820d03a2090c726820a80cb2d744428cd102e5017e0338bdf1206296c5ef89030ede04e419b882105ce0ca4195810700be0194035822d1091017e09c82e711d62f7c481876f066e0cac073818103f204d4182857f1eae23e43ad82e717be240c3b783370656041c07a8329041a10543cc88ed10ce077c0ea8851022621246b388fd16ce006c5a78a9d0f3e017c33183e30c0e16542ce85970ef2240412187c7029e14aa0fcc1810afe04e47ab88f9096e1d6c1738bdf12061dbc19b832b01ea039c5b38be107ae2a74280879f01aa16542028779029a1f042ee8430830304e47ab88f905ce2f7c481876f066e0cac07a83291042039c1ae85890f22153c3ad8b6707ae2a740c0859505461f1a073c52d01cd034e3e48d1680cf23c4297806717be240c09c83370b120d745b38d9d02263b32033c8eb17be240c09c833705ce396c6f4884901a623e40878af115520d7c04689f500cd039e1738139066e23ac28a851b0a5e23e401988f115e22b5400480e683eb12947c540fd8a4e101c79785011096141c07e8d7e83d70e9c1a4835c8373198c32b8ad111f906d62a58b0e83271f340c941b38f9e064e0df83c283171d443a184c709863a1419541898a7a289a0c2c1890add055e29e87fa806b00d46fe4141852a15ba031c68100c504ce4fb8936822733bc1028f7e81db25ec2958643017b103c31d4097866e0b9c4728097136203bc18280bd03be25d44508903040a0d644e489391b622b346b68f2718923284072c6b50ad502f607786630cda195c4e48d3d1311025e004833705ce0e9c04b89c919de2c1c6f488530bf6034c4dd8f571b6a2cec1d2409791ca025c74183071eae03b204bc00911ca02f40728605066e0b9c41781411312055c4dd851b02260f5c0c08185012e0c9c116818a812f146c417833705ce03d40838b63080a04cc1948231045a214c032809682670cdc1738671060a04cc04bc435086212ac04b4185905e055c19b82e706be039c0c2819308a20cb20c9c7411b6a062e3198304830b31bc4e784ab1ef5060604f806b03760d5c0a584051e29039e19082a1013e01ac0734157866e0b9c3ba8f5715aa0b04150806a82830cdc173852f07ba044c4dd8c2f01aa04f62c484dc82270cdc1738eb51495039633188a10a2a044c09e882f0a8a26ec325867101c904f60898415099e2e4c2a84113860e26242a7854701db26ec58888a105520abc5a389f51a8a) (ReplayFast.packedGroup 6 0x18ac4638bed09e20f5c307860b08361ec454c86b5003e128a076c0ef081e096c0768b910e8e1d343a7886d09e2389c69c40ed8d0a03bc47e8007118e1904130825f0e9e1d2c175820b01d9098634289f104c221b43a3874901da13c40e88c0c84c3112c2628e6e84bf001c47388ed10ce0c141a088eb010f38cc043425b8d0a03bc47e840f000e239c47688670f9623ac0af88e90f220ba412d844b098a13c43a983d7080217ac713860b118e1ad4043425b800e239c47688670f9623ac0af88e905d21e4447e868501de096c5c086fb09e21d4c60883d70bd6116c1fc860f1092077c6f48343010e231a12dc7cb11d61a1429588fd000e239c47688670e9a2e4437b80ed118e1c5414d8ba71822116c043cd6711a90176077825311f2105400388e70a961f245fe84ed14f61d443a18e55118e3b2c43e80ed1a16267c02e809e80a31bf420a8253081e23e409880ef04b6240c43d805111d21e04043854b0f9213b42798a4f096a1d0c1fb8c1119aa08de2ca843c810f101c32a8605000e239c3ae88ed16aa0dea028c41504a6103c09888f904b6240c43d80ef0c0a001c47388ed10ce1e4417482370a960974182808700a1097600388e711da219c1a1805180a2231a11bc2e901de001c7928a1314f613cc5278e5510922c2c1fb8c110d7208da12dc0ef000e239c6dd854b1e4a284c5fe84ed14f613cc527884916161d441fb8c111056395435c8047118e27e411b88e884ab03bc27942538a82130c69b424f9b76240a098c24f026209465ba8902849f149447c84c30a76229c28a8d36826308fc47b852511f214ec45385350a2a105400388e711da219c2d8876d142e0234123890102621f340b541318b6204c43728689133e178c126c58f04931634608413189861db42d8850d0f6e1ef43c68c110b1e33e409885e2848f1db42d887c919aa14ac55387b7182108fe2978192846b10a447c4233800e239c29e854b11f210a445342298eda0622105cd0b046507f63be877f08fd05d639b84bb02ea1c4a00ec01d004a090a0d9c2df1ca5064e2c4819311d606cc463800711ce1d7435b88ed10ce1fcc07180db0b1228445df8d6d0f462d9c3be84650ace198c0e641b3800e239c476886701d623ac09c87f30b1228444808d6d0f462d9c3be846507ae159c3028ecd00de06cc2a7891a8367142c4238bdf13ea28945888d0d03520da416585a883270d545db418b86aa23a20b5c7f311d504463ae8657143503ae1aa8bbf11d1017e0438a428093021c5b9402b8b0e3152003c05f06aa23a45df805f11da219c47b82e70666082c075802b1902205419389030e821d543ba80f511f2001c6bb835501aa03bc07880e9185623a44538e85109202640b585290786077454f8b4716ba04a43e7827108ce15f40d089010d1a30fc2b5400780be082c01588150eea23e400388c70ce2195c3aa87431902240c199832701d623dc024811101d227c43028a9f16ba15c427883f111e226340fe411183be2c2c47e877b1ba62d14480832f1e1a06ca024c1df00be082c01588150eea23e43388333064e03ac2948521114e0cbc08389011616374c47e402b841623dc02f83330092145408881d10606062c47c85290a4200ac453418b89861dd45e08d048223012402f835511d21e04075820b11ee0ccc4768d7701de03c407488a7109214ec29c822d11e206cc48080610f3a23f435483f11919012602f835511d21e040758007118e082c47b833311da219c08888f1009235dc06a80ef01e203a44538849045e08b43ac8b450366064c48089031d0e355c61d8c3f15ba35b463e817d0ad5012600388c7022223c4336820d03be07440248c69114d0126181805f06aa23a43c088f706660122088c05f06aa23a43c088f70666044445380ef1aee0744024cb45005701240da802b020e2122088c05f06aa23a43c088f702222404561879f11fa15c42c283f10a9208a43ce89d316161aa44d1411180be044408cc3550301044608f80eb041623dc02f833303661f3c2a484ab045a0a8c1e183550e46062c47486a917de1e046c340eb800e231c105805f11ee0ccc17382a7023224042ad82d5176203ac6bb835501de03c407483c1077e23a4453884900e21e045148411168a04441068f0b11e21524255898b09d210c2088c05f01d623dc199835511d21e041058119120235dc07788a7000e231c5a283bf078203546408327120603d45ae8add0ae2262c47840eb84160b9c02f8333023224042ad8bb111f205ac16182a7000e231c43381df01d603d40858111114e2c2c29488fd0cc6090410688150ce2148c77c8c8b14be2a8c10a8465090a369a08cc2a7023223f402f8355111623a208cc8f700be046447883f104522c2c6bb835501e223a44248781142a3232114c4c701d213c4100c3550ae22eda08cc007118e017c47b83330232077c58580e906aa23a43c08c19114e041c5a281b48233001c4638669041623dc02f83331aee035407788a715ba016407a8b27064d001e10588f700be0ccc17383a7000e2c24453835511d21e0408c88f5058a2ec456188f911fa021c2948a8701e203a4424811315c6088c478876f131a240a08cc05f11ee0d544748781000e082c199811912022b0c47e8087150e03c4074884902262b8c52c896d0eea30ac04780728233017c47b835511d2))) (q (q (ReplayFast.packedGroup 6 0x1244788131008615c43cf87a30efa06a41418566809313140e88197120207ac47487950c0a226c33d83f10e821d3c2fd80cb00922f4445388c709e2017c2b882cc83a3115c0e8819311ee163402188f103b315243dc41d18a2a065c480845703a223dc2c687b9008623c20e8c51503d623a43ca823f02722f7c28d88f1120623e43e485ad0343221c4c8839a832f001c47388ed10ce1fca0c6c3691db906060d88f6882df3b8478e416b81de0d0c1f241598f32072a095c65b0c9e03b64f388fc81cb3c9c3d18db11ada039205fc6a30c7501d634487c680bb0464027c00711ce007c4538131017e23e407f804f025a068402188fd00ea1ac400f88a70d5e02fc098800711ce23e407f875d009e04b409580d5034623ac35a805d11da03b4463818b028b04ac16d8ae1062a03740cb404f817e23e402188fd00ea1ac448086b50d5e017400388e7003e229c098805900aa231c02780ed0c523e0c48140ed9202001c473875d11da219c47582c50f9e0cfc4b38bed17de03b40df85d70bb609fc34d872312061b3c3bd8f3881db001c47383c306aa0d7c064cf4f11d1013e02c88c7009e001c47380ff0eba04c443380d501e203a409488490346071447585931ac235a205fc04311fa01d435889010d6a1abc00388e7003e229c098841511da219c261853d00ce2fbc2768aaf08d2071406a84e3017e23ac57e8369034635b464a856a817f1f3c2f48195037e04a4097827f009e01542234075800e239c00f88a70eba010c47e8661026223b46ba8a9f0f3a1cd439887330efe182c1eb83db00ce141c47c884301fe2c8c27f817f0b4d017600f88a700861aa4363805d0d9611c403381f9000e239c47c80ff02622a7c48187910852202c68b859506be276a02fc00700a2239a02ec7c903e9010e00388e7003e229c021807511d20b6c02f890306ee017447c8b4700cd017e03a88e90f02010c00f88a702622d1403388f900be285406a84f10e9a131c61b862080bf1e04302800711ce03fc50a8b47025601644638f8500be23ac3e6842880eb010c00388e711da219c05f890300ea1d3426384c5182230dc31086bf12021fcc0674075803e105427584f1019223e42aa800711ce007c45380e901e221241f78e1b118e01d421440c989e21e443b680c905d22f42064c5fb05ea1d4a05fc01f114e001c473835511d601461b68afc8087001c473801f114e10545b88051120602fc064890100861a0c02388f9081e2c6c1bb836d11d2033e1aa88ea8087001c481804301da033c47440ed9202001c473839513f2057c10688c71c9e23aa067c007003e105412784c50a7a16ac4bb8a2317d5032600388e7003e229c0988b7100a2240c3bd80bf098a0fdc1eb84150dfa1b2406480430daa30ec41d859511d22fac51189770a7a06942c28b1e8193001c47385570c0a1a0c47c80ff153e1ab435980c900be231a064c667000e239c3ae8059042604b420f816f092e327a05fc3d707f6131402889030136155c302800711ce1d74476877b017e23a47a08753082617ec0ac8beb0b2a1e7c3ce87a9187621da05fc00711ce007c45381310ef6105416d8377072a2a5441d865d00ba03d42ca88f90a1a144c313853d080a023420d84190826063402c84930901026e1758eec80bb001c59188e680a313141fd83d7003e229c098878f00a20354273805d01361d4c06482eb1091026e262800711ce007c4538131082a1d7420985fb011a21246a08db311f2165407f8d8080bb001c473875d11da219c342876d0caa23e407f84071af2086410d86030a0204ac3d884bf009e0f9a028c3fb000e239c00f88a7149e014429e88f900ba1a1470d88c7046601d63e68f8311d5017600388e7003e229c527853d11f21e3c26285ad0ade01d40ac88e905b6017203ac01f114e17ec72282d912b223a402ec00711ce2c8c7c2835f11d61f343e040518f1e13141fd83d7000e007c09884150aaa16dc3b6856f1e9a101404684e5019e21240ec8d1b1202199c70e401f803e2404077805111fa1ac456187a30e62147c1eb84f30b0a152a028c01f120204c433380ef04a623e402883d707f601745b884c5149e152c6dd84931206106420384130d0a39144ac818080bb014400f890101de1054129840f11f204c4003805d017e01d4276854b1b76240c3b98777145a19cc14d407587f603bc20784c709be2c2c4248a4300ea36ec481877703ae28b203ac00701da1fe403a808f0376026a076c90101da0ef40de81450bd103b600388e711da219c0b540bf8262094c47c8415081e007c480805100ba17e41eb80ef080e387c2a58a1309da2c2c3a8861d1caa011202ec3d7000e239c3ae86671aae23b443386a90c2e2a7c3d1879d12061cc4399877f0ee62774203884b08321ec4280817d08be15aa028c01f120204c43338d5701de094c47c88ed10ce13cc278854b0e9a12d426384931616188435487a316c21c142c182870dc6212c6a6870b19d5007e02888fd0cc2094c47c8131082a001c47388ed01de007c4818dbb0a9613b43a88e55118e3b2c02e83410da623aa02ec54b082a03bc27687511caa13cc1eb874314261fe4182804b005a077c606841f00ea074424581bb017e17a200fc0ef00a223f4330825311f204c420a800711ce1d74476886700ba03b42f68b21080e3b2c12e821b0432) (ReplayFast.packedGroup 6 0x152c0de81b50b1e16340148c110322156c03e84ef10662afc35c86190e4d01f626384c30239017e02488eb000e239c02f890100fa04643e784ab0136229c1a080ef037a06d41aa871d005203d447488c7129a0b6c71786428137017c48081190956012447587cf00fa001c473875d013623e429480ff019e15c42c7858d0aa630444638b5d12061e3437380651a2e1f0c10b8e690b2a0322067c901000e239c47c80ff0a5212ac02488eb0f9e262c2ef8195036e06fc2ca855b019e16fc4b08a4e819f001c47380ff0a522404255804911d61f3c3ae85ef0ed6231c10b8b6f01930c2418a409b80be240408c84ab009223ac3e7807d00c6208c481855b0136262c69985df037e0fac2d58c110dd23974391409b80be240403e81190956018c128407d8232152202fc05f120601f46dd854880fb017c4818dbb025601f400388e70136229c02f890311da219c3bd879d0d621ab435988fd13ce30045ae8bcf1876231c1be837f0ab2085c4c0856a8137017c4818415009223ac00388e711da0d04077835511d2026c0de871d118e27e403080ec8137017c127407d8ea204d404d406f8092033a02fc04911d6062c02488eb00be2d1c3e64065800e239c02488eb06be0e24064405f809223ac032838911d21e045a2804911d601941c488e90f020e442a48ab100bd019603287490f1e1e346088b6d00de15242c784ea80df1de45a24065809223ac037876d0a7e116403287c10d3e16dc5b682011a6501be02488eb00de046403e820101f904d61f980f109dd03f62a4805f19c21bcc3a087430d4e09b45f7407d8a92012447580fd00fa112c26285ad0b1a1bfc2f18281036e0d540ad407d8a9201244758c1116da163c250805f09e611dc04880f100f903f602488eb03b230442c784a101f90466024811911d503f61f8854913ce13ac02f84f308221d4404880ef01e210c4600807080df1aa402488eb06aa07e2032c76d09861d4c04d83f301e2344a02fc1bf0bc617a42da8992809f1ac432d8d628093012400388e711da219c6b68d75009e240c1b6877b15662d746be83ad1bbe162c05481990ad5013e00388e700ca017c0278867009223f447687f3120207ac47487910eda01bc47880fd13ea14f412385b1011a285a07ec7f306be0dac1b481350b0a2c4424a80fc80df012400388e700ca35d46b6805f009e219c47687f31202105403785850352172c3d183b308c2032e05687e480df14fc255806280cb017c433800711ce012447e88ed0fe60e9c09888f100ca16140d48353114e0eb41d9836b06d2039407e88c7014201bc0b583431466060c0e1406580be04c44788515009e219c00388e711da1fcc48084ab00c6240c1b6806516b9018e3e485b1035e2a9c12485de80bf013c433800711ce23b43f9890103d623a447b823f032604e40658bdf11e2145448187910f9216c40d0404f91f2013c47b851b0325013e0f588e900be1d243c987910f2a240c6088dbb0b1e013c4788b6d0a9213aa02fc8f900be23c4433800711ce012447687f3120207ac47483a700c615c42c2858b0afa1524255806506da0dac1b489030f92262c2ef8195030e0ecc6ba856b01420abc17481c1118e284c775406590ce001c47388ed0fe624042c284ab0a9215c43ae83ad032a262c2f087c90b2a2d4c481406391f2017c4788867000e239c02488fd11da1fcc032806307560eb457e81950152066445380fd055205ac46340fd81ca1c3a031c867000e239c02488fd11da1fcc480835f06da0dac1b4890301ca1f244638d171f06104403188a680cb06a4290899b13ea0ecc35a806480bf001c47388ed10ce04c402f858503522c444fa828300cb0da44a1405f800e239c02488fd10ce23b402f890303d623a417484150fe62404032835f07562bf41d688a70332152c00f8e550ae2231c15480e480bf017c5ae88a70ae2007a032c415000e239c3e48d171d9608cc21488c71caa229a024c1eb11d2001c47388ed10ce019402488a701fa23c43f98afd12020d7c1b689030f221f244438197846a345a084c4c30a7a13b207ec049027223dc1f880650a92229c00388e701fa068c18b84f311f2035448b40498092065c4804049821223dc0c9851b11f2145411f88f100ca012400388e70cf612ac0e88c1107da1afc21c86230906012c03781df118e195c5c5824283a3042447b81930a3623e403281af17be240a0d7c7c91351042603280490c0a001c47388ed10ce06bc4788131003e15c42c7879f16ba30443be877f12061fcc3d189010ace1f244d488f9081e042443d41af80ca152c1f8825501fb0194024800711ce23b4433858f182217e4504889b035d019606588f700ca145429a85390a4223c445388f907e239fa032c0cb11ee03f447881d1003e01920e8c00711ce23b443385711a1a1e8c3cf81d10d261dfc480847b0d6616ba0e8c6fd0ae2012430288ed0f461e7c349877f0ace116c2c841098caa042207ec0cb11ee012430288ed07e203f42b88197120219ec5568c1108b635b45a287a30efa159a07ec00711ce23b443380fd035f1fcc48040fd800e239c06588f7062e23e46dd890307e21d7402488ed0cf603f455688a718223e0c0d780ff0d7e21c44638e69025a085c1b4830e8093074406588f700921aa44cd40cb8a5a064a024c1d1032e155c22b860511da)) (q (ReplayFast.packedGroup 6 0x6e449940fb81d603ec0e1894e81f703ac07d8233007a04ac2a7812282571d7432b82171a7624fc0af8a06824703ac07d8411046612ac33d80e7085e0f5c0918257128a1f2404d836d1361048e10b86570eba0c1c28d84b70222136400e8739159e06cc26a849d0b0e11b207dc9b901f608cc32b89df02461f3c3e4894706da26ea091c123128e057c41c41258e7e001a091c657042e00f411989df06be04442f581bd06820f0c1aa892f13f226ec38684b8824312ac33d872682331d346938b1281f719344da40a99132001a04dc65713bd01c63f6847c809b24ac2e4403d842e195c506809b0eba3c0408c80710a7218c407b803d01f604442fa89df02460a1412484090ec601641238605009a02a459680270255046610b8657126101c604d8119048e181410b865704761d7407b8a0d1e02044431889df007a03d407d85eb0e6217d42028123050a013428a853b024a10241218829105a077c3ee84cd003602840038071024208a41f88d73047d08a628a8a19098625dc11485950f522a2211fc3f103b208fc51a8c7a824314cc28a8cad135e12ac33d8436809b195c10b803d02460a1407d8121081220a441687dd099a013400e857282430a1407d803d042e195c3b180a90242136c1d48aea815302a4575801d191d046610b86570eba283478081111302046401e80fb0e6217cc29d80591e161d8c155812b004e107c24787030ad615f43cd41198cae085c4c0875d01ee3c040888631141a17d40208123081203ec1558118849320a441687dd099a007460d42478136085c32b875d01ee3c04088864d141a18c439885f50be6225407f80fb080a1e7c3ce89b50246091c23385f30e621f642b389ab0aea15644a487a91391091e23388951ada1fc2091cf0b18d63422090c123024200742698285088d08fe33d8f528137026c11ac8ad02be3bea04dc2170cae08ec3ae864d117e044439c873113fe0c54318817b080a08cc11a88b9047e22cc20388bb013625246988a1f118908fe2f5885f082a15241f88f530cf6230c0fc8d470e0a1c1c22f80ad050a126c266883e846b0d545df88aa846704442c287310f3d08763bd8a1f1a61086606888ac84272a7404e8c3282db0b6c1b0816c8417101c0e742038d86001a100c6bf0c3507ee254800683f31aa40db862083eb080c00341f387c62d9477a40d1915e03440d3c77b1bbe0dbc6be40d181a23b9c1d640d18ef61e7c2be8a9f08ce217c4578199034e15ac34780d083df28d400341eb8eea02fa089c4c3098e26742078925022503463ab8ee70f55031e06880c709e107463608006839f1d6458c4175895605d20c9c8f3000d01f632986d509261264248807d039e27cc3d787a9042a1cc439987830dd618ac28381931a0d073e32986d509261264248859b0b3e15b42f98c1d1a0619aa0e1c15f037f24dc0dcc359000d06de1028006836b0ffc00341b183e6001a0d7ce21089e1d4426384c508ea1b620d6c017001a00541e841a191761e644d3419f83f6001a0cbce391191064e2ce8ea88317101c292875d0e621ccc5c3899882eb267c014416b89de13b41eb85711abd056e00781cf18a504e6210822b090d04c6332853107ba305c0ba84d48257085c3b38a1b141a17d4223411d9b6215aa03bc0770fde13f208cc81b08f903f60d687e481db12ac321848281d70d6c003405f8986017a067c3c710020fa2064c055083a02ac09640bf8a7a285a04dc8b90a7a22ea03ec5991a5101be0cf81b1091901961488ed480c70a3410e405f8a7a30b202ec7fd02050126173874d0e86130c26384c5186e18743108b7107e20fec22a840f008a08bc05f8bc2808717fc117867110d202f200fc1ef0225001e00388f7009203ac475400780de23a43c08b45009223ac100804911d6017c47880431202026c00f88a700c6017448187cd000e019447c853d131d001e02488eb0f9a001c4738a3d110e08d202ec05f11e2010c480804911d6007c453800711ce1d744768b5d153e1acc02e818a80c7001c473875d11da1de43c687930f3e1e7448188e90d66017632e855904c9010e02f88f1009223ac02e80430962017c478807d003e229c06488f1000e239c00f88a7009223ac481875d00c623e4261853d185a062a031c00711ce0124475890301fe018a064c04911d61f3c478800711ce06bc3c68393032d01f602184b1009223ac2b885cf16ba240c1c98e3c8087017c478804911d61f3c021809b00fa00a42ef81bf0ae21a6c5da409b809223ac02ec24d00b901f602f88f100fa229c29e88f9009223ac3e7800711ce03fc021809b0ae22d74481878d0466032204dc04911d6001c47381b91206018e54a818a8087001c473805f00fa229c47880430a7a173421988f901fe23e42ca8131009223ac00388e70eba276c2818309080e0c54106805d009223ac00388e7145a240c1bb818a8087001c473805f00fa229c02488eb0f9e23c4021809b0bd215c42c7858d18222d7448180630f1a23e421480c980ca345a04dc07d114e23c402488eb0f9e06dc0df85d300ba0124475855b000e239c478844d08ae1ba4557872311f216fc34e84291145010e02488eb0f9e017c478809b0bd2010c0db81bf0d72156c221409b809223ac3e785710b1e16345ae8c11120616d42ad8e3e80fb012447587cf11e2001c1a080ef003e) (ReplayFast.packedGroup 6 0x233c292852911a6229400380ef11be01840b688c905ce00247338851020e284c03d8036823306e45df88ca82273b2418240e5888a204a059cad30ce608ac2098671141e2ae40894097845a07a45e1404d81662394075895101ca247c04b88c5009a2442072c0eb01c903f63ae811881cb03944a840f985d62b5a076ccf10125038654f877b0f56243c2ac887681b30744440409381de03a407880931e41030e095888e809b013434b40ab81ae30f2026c1a3009902a60d880a8810302ac24f404d8102013406185390b06172c23087a281031df45a280c2809b1bf40618539016623944ba88a101da0134070857f0b9603643d080810ace1e8a040c57f0a72198c09881e101f9013637e80c301da25d4026856713350136061853901da0134502859d0d2e02cc4728e8b18f1013605988e5136225d437e80c30a7203b42858847009a03540408059025a28140be85a8810326ec26189750dfa262429f8b4109de15c42b185cb0b8a02043f2404d8a16211c60d853702521f94026817d0b9103b66b780c281cf03e406b8128818703ac4a880c301cb057c74f40c3816623941d982a9197635b4061811f01ce2a2413d80e481cf247c05988e507660aa465d8d6d0186039c4dd877502ca03964e48db101da03920b2c0c30a7a02cc472827b04962624046805912ad039e05988e5055232ec6b68afd12ea228437e84f50eb603b422084cd0f02009c3cf879d0b1613f435786911392039c12588bd131103b66258e9e81cb25d445080e50b1630a2061c9b10166239429980df0b123a9c5768c7d025e04a426b84dd13762624025872d0e6e0f5c2a184ab01da10e421886570cf610144e4862f18420854061816484f71524255867b07e23a940ec86cd155a385c20886bf10e109e632c8d2284ef22cc3cc897c84eb01a44714265802e09920e6c601039a1a9a139c67d1c6d09c6324865b04b60212137c4bb01b6135a136c1b9125109ae07588cc84d301fc0d7426783ea050c4ce4265802a0034130c0931161097e12f890c832f01640cb825f9f0a25fa0a7c14f09d909762c78c14840b081430e402182863032003c021000d01e603c8006840f081c003425b86a2001a128c347000d08261048006849f2654003424d939a001a125c84d000d09265478006848f3e5400340fb81f6001a122cc57000d090615d8006847f34bc00342338faa001a114cb9d000d08967728006843b2adc003420591ae001a0ffc835000d07de53a800683e329c400341e984ce001a0efc275000d073e15e8006839b09ac00341c984ee001a0dec6bd000d06ce1348006835f09f4003418d8d8a001a0a5c6bb000d051e13d8006828707c4003413384f2001a095c2c9000d021604289ae823300744ff818d06d6022a042c007177e0212088c2dd0d6e036c5e981cc820314bc7384069837203ac03440a783fe2afa034c94f014e01a4080813312390406080810381de03ce6bd80b983ee001a034c103138e253c05389af0f3216045ef88c3139e04cc1a1891d05ce1dbc0198ded09ea01a40888d7b03be3bc46c781071886261c3528143049610442bc85ed017203cc30741118f3204444614103929e029c49b8103135e1e64461858103522ce448e8a8702233ac40194103929e029c49b810313ee2472081c1ff1af603bc080c3531185029e0538335123a253c49b823b113a05b2053c0a7135e2efc49b40a7929e24dc11d889d014e230c1ae81f702da24746bd8f3315fa0d7c1b38ae30ede273a07dc6011775029e4a78937047622742a58eb702da247204dc53d149102161ac8936810707fc17483048103020c04085a9108a211c40d882508121b840e740719bae001a02bc3cf09dd01064838033119900f636a801c8043081407783f10232258c51a8d71035e1882000cb4705b61d741838217062a0e54570801d0cae1e046338021023e35b40138ac30f3a355c74387010a0e13f41208c6b0ffa20240f48001039213e40814021977e1d74183878118ce0b6c4ff8375042e0e54570801d0cae00844628d6d004e355c4c08e8718510086183878118ce085c16d831513fe0dd41af8acf072a2b8458b8021004f1e046b6879d0f3e1a3c2c5822480431e0436782170da2008445688b90f9a1f0c6b68e870b622b0c3cf87f10ad622ec45f857118d6015c08087a1116607142a48f21089d00864c08d6d1d0e15aa00ec2170eba00f4119801d0a8a026c0108071062a009c07a8395008206f41a0814701de2efc4d840718e720442013c027046601c42e88021013600f400e80a701f6021408840fb925a26c41b683551289029e077810880e300f411980710039008601e8233003a151401040278466007401385b1007a01c62a28d30804f00f4119801d0a8a1d7410e8e9f004e0b6c4ff804186c22a02013c03d068208cc0de801d0a8a085c32b809b06be0f0c15382450096052c07a8a0c804316c4698401d800e0d6c32b8217007a047c07d809b0eba18c4506817b00e2010408885f50e6217ac780864d0466251c4a58d3b020213ec49f87a90042090c12281df056631dc23783730fbe0074013812a804324fc01087070e1231ac35980a71c9100861598c7708de0dcc3ef801d00420814095ca4b128a0fc40ec8d1880e301041b482b10e120914053841700e205ba07dc0eb01f619344a5815f0247)))) (q (q (q (ReplayFast.packedGroup 6 0xf5c49b82f907660eb464481f106a60da438786770a7a0294191892e806b0e9c3cc827f023e0bac1768261012639041738035032f057c48c403585da0bac1d3879904fe024c4af8c0d023e098472083f31c8e1d4424482e705b20be401a823b03461e0428a83a70f3209fc1a9879f076614f42c5857d055e0aa45c1819718ce0eb43eb8acf023900d63c0802d006e2b0c13a812b03e200d433b879d0c7e1aa40d7433f82be247219ecdb11c66141c2b588430c8e02945a185a8816f0b0c16f82bf016e18ea03bc3d70cda016403b433b8bee0ccc20742ff81aa068c14641ed83da3c12164ca0900521c8c2b082ff0591034606883398f320382199c18f057a013205fc18f057a02fa190c2bb06410c36656852f1165015e29e86830a1d00562c6854b01de003400b801507a6015a178c16d1df507a60778bed1d82350a0edc1d503b507761328c1483b70aec02641d78826209a0c8c2c30e8e0b0415f81ad0bed06160c8818483a7076c0e981d7065238046da830c811f0bc4111800b01de00c449f808f129e0cd40dc8e0912421e1c561894b178619cc04a81df128e1dd40ee408f806203bc095808f03bb0bc4111800b066a06e412c83291c0201cc0d9c0910619023e095822300620bc400580ef0e821dd40ee81b303d20cd412c8073011e0c347a4433195861e04136432f92960f7402742a3898614f415e818f054625da193c6430b850c965ef827e8647101c293841a833f1aa40cf861c86430b1c17b431f8a4e2d4218ec4a505be013431d818f081d0c5e2e783158296064a189c5490baa1c8c189872684171b3c10582ca862719d4165430f8d9e09e44a3430d8f4a0e92185c7a50fa50c263d283d886071e9437c42ff8f4a16fa026c7bd00990bf63e0804c85ef1efc02642f58f860132179c5b500990b7e344804c85bb1bcc02642d5873a0132169c39f00990b461d0804c859f1bbc02642cd8dce0132165c52b00990b263dd804c858f0e6402642c58f6a0132161c68500990b063c7804c857f1e3402642bd8eda013215dc76f00990aae3c8804c854714fc50e415b989e056a0b7c66902dd01f63af807c84c71d9432541f38b0e07ca09cc26302710a6e3ad895a84f31d9445e42058eca09e2003c54d000d05d62a78174836306c410242398cfa08e2149c77b0f550a46397830a851b14ec575428b8f2a0bda04bc1b1012d09160958244850f26745e640c58bf20312141c0f11c4905ce3a4817280a314ec028415982b20382140cbdf01c109fe070894484fb057c465427b8826279c05e42558a960952135c7431a6d098e0198ad309ea103a0d3c79901c2047c0d3820684af163c13241cb8b5a013208ac775022a16cc28641ab8b1a09920d3c18d037a09920cec7870eae337c1bc87aa833711341a240e181c206e45a3892c81c306e4070804d04ae1f244494077880a14ec20d402397fe059c0118d6d1b6238cc03b40e1837224b41b387870f3e15c4070811f033a03841d382570f4a1f4c37e892d06ce257444483ad034e06ac0cd870f075503861d38257125a1e1c3cf87a50fa61bf41b3875712ba072c30280e083ab1f24026411783b215241f884ab0cf63a9455681ad068a1d3408b418f8b6201320c1c4c50a96163427641579b6a0e8a066c10f155103160de8206816f0a6c353409b8026399c08380798042099c27740758ef63322028c539195a014403c858d14ee047c50c84c3016e01343b685b11292026c3c6808d094a01d40668752816f2dd4028c11f016e2a84062804d01d6014449f405f8eba017a062c11f016e01e450c8cad098614e42d8894901360234511828114ee1e340ab40b780f2047c50c8cad0a7202dc062804d129229b40468156818b32b408f8a19098614542758079155e1dd405b81d51e82249c61a8a0a816f047c50c8cad098614545f74079823e286465684c30a2a03ac49f818f12ee14e408b858f00f225240468bef02ae13ac23485df0bc21f243d987b5018a0bac4308b090d1501e6075893f023e286465684c30a2a063c4bb8539022e260c2c7804d0ef62b0c4c384a70bc2060c0e080af040611dc05b80910306163c2618bef0372042406282eb02860e943ba80791f11063e29c811f143216c402681b9186a249a08bc58f157903360c7831f019a045a116c5f51d3908ae48989150a3a22a2072c34b069a098c0a980e48237178c4de81c0818b060c0628109023505961bc856a8233037c26e40d38f32236201bc26b1d722d1c08c88d910c6233c01b8afd075a22940ca80ef0a96034c46487f302d9034e19b8f031ccd00de1b088c90f022d1c08c88d90f3e15c401b88a501de152c50988511ccd00de1b3804d168e218c467836506c600dc0b288db0fc609d43e4835f06c223243b78ba313da1aa43c0879f0ae20b9c1a4811911b2068c51082a70e1e0284052812d025e03d406a832b06620bfc1068adf035e24f427884f30e9a1d242a4862101a6234c59088de82cb0d844648367009a0d7c5a38037023223642618f570b62026c45280f5034625840b2417d898614fc7104037968e046446c8863119e00dc46d816501de0c0417e8093114a14ec0d188d30152237c030816d11921dd41d683b306be0d941b1870f06560ca4050822d1e3502a61f881d90151059608c88d900f72e9408440378692145408c88d910c6) (ReplayFast.packedGroup 6 0x1e0405b83ad0f3a0d943578d6d0ad5047600488af10be06e405b88ab1e4e32846248d6d0239046e0dc80b71e4e35b46d8811b03462bf41d982a9024621ac484890506ca15aa091c06b06c2036a08dc8a902be22aa088c00918be06e444588aa81770b0415f826480b71524255805b154e06ac2ef409b85a60b4404f84b10246072c093405b8396095c0104013805e152c006800901de016c0ea809b0386247415d80131cce041c78440af837200b204dc0ef0a96026c057405b8a9602ec057805b020b242443580b71e4e35b46d881b9120a3284624856a80b703bc7938d6d1b6206e401680f700b60aa405b806b02be036e491886f0ad502de2c5881880b7198c6d88d6d1e4e0b5c1d983ab124621bc0cc836900b615ac3a486b502d502be05780b6817703bc04dc2bb013502de56181b91a1d02be35883070eba1e740278735078e2b3c3f9409994d2162c2b5406b83320dac1d6405b9e4e0ecc1d5819906be0da417b808b003a0b0a00ac58f002900be006800904fe1e6401780311186075402d800d04fe1e6401780090062230c2c4810104ee12ac0ea82bd031e150c0148195075a0d7c7ad82fc80b7198c2c481010f32217c45781a117661d6c5f48b7f0f3e1e8c06d80e307c618243bf87810efa07f43d088ab0fda0444793805b0456090c0ba8211059500be13f802f03aa00240188084805f002413f85890cc600c404280af0a9e12ac04c80b70eb217b43d186a9024a064c36782cf133e18ac035809f080a10c401780ba816f0b2c70c8326815f1624080879f0f02281a018c58916f50036004800d03aa02da010c98b0956061c0e081cb015e048c16681dd16da080c23b400d80120034456802104fe0414018810f831e0a8c261853d154e02c40ee82c10b1a061408d40b1857e0b341994031820a002400688ad004209fc4a3810f00621524255898b0bbe061c0e581c10162048c16682cb16da10442184123862a07ec0ee403180120034456802104fe04144a38123021e24fc20780310086082c0ed812705820afc25381dc824f076c17a82c1057e0b44094404385e6072c09283130296049a018c93f00b214a401885950bbe178c245819508d613ec0964031927e0b9c09880d5006203a4078828d10f2065421d804319fe12d421e413185760b9c5fe84ed14f612d4133843d060a0b2c31d831905ed048e08788ad0a52241c07f80f70a46048c49f85490956262c2ef818703960c54094c193024f080c0ee412381fe14a43ad893b00b2051476d410f915a163c2c681dd057e0b34085804d03b60bd4161890706be37e2085c2cd05e60c5a082c009016f0cc44a740218b12037c29988c1129e07545f48947031e0af449d8873026224fc2a185331182253c5f48947127621cc098893f095600a40ca812909ae03d4549400d8012069c00681d5129e048c2b8825507ae013a006c1a701de152c05b84ed001a099c733400d8012152c13580ef17fa09541eb804f129e241c07b82f706be01341798a1314f634540c180210372055c13683a3050e0b6c15087d10a2200344ff8196816f00240d3810f01de152c2b8858f002a0afc091894f14120b3405b82bb0026399c0ed82f7021604cc2e785d3020902de16680b70956026418a40b7920e251c49f840f1d96129405b412396f60022087c0ef0306043c12980bf120e163c0d682bf02460cca04cc099024d069e13f8bbf04d9010e0ea82cb008608bc0c7833301f6179416084a7002d065e16182bf063900961ee8661199618443058cd9004a17c42b2880503c905d6155832082c30a9416a809e82bb28242ef4149839e0494093c2f302e9043e08782a282471b3c00e82de80130024075894a820b0b242f440f78d9e007416540e18eba2f62052c11517f1015e16983288013002405c8057037224cc0cb82e7066a35ec06a80ef012622fc11181a31eba096402580a5065a03d409340a5992e0aea03dc0b905ce0cd46bd8093044607b412081df17e23802004c009032e048a004c123001222fc1a98057014a26d429e88df00f629a42b88c5f186a0bfc4e3818f196e05244c140a58f020d4c0d188df00ae25a444a875b0a52288457e8c4d0f3e0a9c15482af06ce0d944e38cb70ae2162c2be847d0ad61e7467b86910d2a039c35487df038a0b84049873d069e12d40b08427051a260a004c2e700ae03bc0048e67037207d40a1893310b21e040838a3702ba2d140c1405781c206e42c48a69126500d608287df080e08441168242805b0cfc49b4005874e1e6413f811f05d60bb413080050e9e00b40d383530b1900b600281a30ea20e9c3cc827f023e0bac1768261005a15c417382e90e961d1416c8afd06be3b1c1d98285006a2b3c3cf87a30efe343c3c08c891266248c19e847b0b1a163c49b800d03aa0b3417b40358e521e7a016c515026a0142002c2eb074e1e6413f8093023e0bb41308e4112be0fcc0d183d70ea2122428a82e705d200d4493893310de248c4828661000a016431c812d083603fc202835300ae24ba002c3a70f3209fc08f82eb05da098417482e701263904499895f07e6249c482875d124621bc0d183d7003600b41d8851f198e17b42f8800503ca03dc40287f5043d00b617488cb074e1e6413f811f05d60bb4130875109120b9c0498e411266257c1f989270cc2241443781a3005a)) (q (ReplayFast.packedGroup 6 0x34075827504320154031804d00da00344a389070fee3b6a026c00d04320134036cec315f901360068009081a17b427a84cf120e3b6c3ab877b06ee0b6c026406384ea0154340807b04ea03ac02a806d060e1a042a484ab025624ec4a3825b001a1d5c3bd80090bda1924208842f07ae297c30586a90d5e1ad439086cf052618b43d481c70b4204dc031406d8a92130c05c80a480ab03ac02a800d00cf0864030c1b900bd00e60dc803880bf00e402ecec715f900e6483803912410156075827504b606e4004800d043201443bd80b91af603543cf8d6d1b62162c02e8ddf034630d457e837101b604bc02a892680bb02e46bd80e905060034047887880b7251c61a892e809f024c43c404d8e7a05e41a687ad02a2054c260404396ba003201cc7f700be251a018c0ef17da3c8a017c0f515510036075800c80531e04455401985d60f3a006c029001a0d4c0148019001a0024018802f00d208ec01c899b0d5e1ad402688b30d02010c03d88a8809b01a401c899b0d6a1abc11d8043017203bc1128e671219010e0d483b313ea0a142c28b471a1a35bc15b80ad0146172c2e3816902ce14840608155100616a201cc23b13361abc35a85350b0a06a458889f5140a12546b7828502fe0ada017c27f005e1abc35a8e730a5a15fc65281a91622172c6b780ca806300a40068031001100ce5a38efa80632614019402f969e09fa011c585173d006600c802906a6003200cc019006d00863a684c301790066014800d00120064457885f0041006601182bb003200a400680ef1cce0cdc17381f5028627d41af832b020e1124229859112a9008e014800d001206e42c28a69120a21bc4918086804316140d489f51ada3bdc1d98d671c660aa42b581770045006613f800d003206e45dc88ca803300a413f800d001200640104029801a00965a3826c804315fc29681f3194a3bdc0d485cb020235bc6b387e480330ac432f857f00721ac429681f30076329477b8bc910aa060438381fd0a0e1fb40b7828f0ad601bc2e2817f181d0036075800c802703bc2a582bf002a2ff2008c0ff063e149c008400d8042004c01480090032003408f803100d20754087802f023e02e402081b90049010615d80ed1af500960d1805107662bf41428c651212245448689050cc227b409186a900aa02b46a58024806300c429d80328063068c56183b30e521ccc3bf87810efa0ab415a8b7b009e02dc1d6857107ae0f1c2838c6500ce12340dc817f02f638aa010c0130052002400c800d023e00c420a8549006601a409581d50162016c08580208067013c1e380608063047c11d805103462bf464483b318ca0da41b081b9124e248c3f980690e1e0754087805517a900a600c8013001a00c401988a9057602e419a82e702e601ec6bd80410126088c5718a6319e238040c780bf0a7a3c6c038806d027e02d455d8029058a329a019c0130062217c457800d04761fcc17840318032152c006834301de2fb479184ed029a00544cf85d90ba60afc16e82f5009a0a5c150829d028e0962017c05b0296030a00cc01304fe00340048019006600bc018806901720b9c19a804300822fd46d48276806309fc0188008805f09fc3cc885f115e063c15e823b11521d7402e806902da075445582ab005e0ccc17e80a10d9e0b2c1af86490bda18b410d83ad03321e12019c009001a004c00c827f013613d40198545031e09fc11d809d00d204ac05880bb005e1624080890d10fe05b449340bb837622d2058c4ab02ba223a04ec03104fd006613f801901370754018806880bb1e6442f88af0fe622a200cc27f0f32006442f81a100ba0aec3ad851b013601a409580b905ce0cd4138825b04c609dc5fc86810956380439286cf0139026e3ad82bb0f32196c35889ed11560aac16382ef02ea0bf436785950425017613f879910be22bc45485890fe604043d1806904ee1aa4061401984fe01742c4810116f601a470c80c30032009202ec23b0b1204040188069044a21fc486816d140d010e1688bb080830aec020402f831e0af4155833302c20bf2009c00d0172004c0048043115a0cc44a781d5021e015c483802f127e152425580c3141200842ef4057850635ec15d8cf101d221e2017c415081e251c105875b0a5203fc13682db164600bc0704043801a08ec004854b146203bc75b8d431bd20c145f683d71a2a3c8c0278015137e367c4a785d9016101061138056805f0d7c10682f50a0a333a009c27f001a004c0ea802f00d1004e13f8589001a0024021894f002624fc25580c3044a28240a58203115a305406f81cb17d2177c2a189468027162411d83dd0a5e004c08c88ac802719842c4852f07ba2bec49d8873023e01043ae801309aa137424e826f0d5e1ad439d80e309a2079c28381c700b9010e13f802f927600241978060804b0b2c124401387ba127401285871b11003601b800d00260024088802f03aa230c0d1889d12e20ecc15482af024606fa017c009001a004c088811b05760474093802f0eb20b2c04d8042805f003401780130012198c088811b023a068c09383b3055e0aa415d80b7075a0d7c6b68db100861b3c16682cb00b617b401f8f010c5a01442b5823d0fad010e009802f001a0bdc17a80bb05e6010c2c7843b03f60702093c1a3001225c444e81b9126e288415482af0247) (ReplayFast.packedGroup 6 0x3b40108143045e014a02ec671066a033a029c0fb002d013e07682c1098a209a010c04901e60b9c005805f004200dc42f88c3115a06e40b888aa809303c4027402185ce017c33880ed024e017406e8053002e028415f80490155005e05881dd013601da005c2e70062013400580ef01f20cdc6738e67081e050c4ce81370272021c5ba84f0801700c4005822f02860864026830b05ce19c407680af012e03ec06e8303002e04cc010858d05f614f408a89bd013d002e10c8031009a1dec07680dd00162854092400b824e0b9c027800b0609013e074804e801708640498a5100a21d5c3bd830703721e745ae8d6d0d5215c42c589550212103c047868d015a317c4398921127e0164005408f824e03b403b808f05ce19c40ee829510b60c6c31d8303053e024414c82688127024c059803681bb013402a40938ce204fc19a88cd1f1a024c4658b7501b904fe0678036827319c407685fd0bee08c4350830280073494001413783ae000a062c0c50005045e08b8002826709ec001413184e6000a089c113000502ce0598002825305f400140a98152000a04bc0970005029e0538002800f001c0014127836e000a090c1210005049610380028247087400140838106000a08ec1b10005046e0f78002819f04e4001401f803e000a017c02f019d0126024800281b3036400141198402000a088c239000504360ec8002821725940014107805e21da082c10d0005040e0da80028203082400140f999de000a07ac673000503b6209800281cb19bc00140e38dea000a070c44f0005011e023800281bb3aec00140cb805e0dea061c245000503066468002817b08fc00140bb8466000a05bc229000502d6792800281632dc400140af83fe000a056c02f0acd02ae4b98002814b2ae400140a383ee000a050c1bd0005027630f800281370634001408f87ee000a043c619000502061fd800280ff187400140778c42000a038c623000501be0e8800280d719f4001406387da000a009c3f10005004633f8002801730fc53489ed1ada162c356806f0a0e058c0058c39025900260018009002203ac031806b01de092c0dc80710026152c0c18077120e21ac464891d02e2241203bc003049601dc016807980761fca03bc003036e104c1238921040e18845b882df14d207342b8828680e301c448388c918da2472038c077168e248463689368013000c07587570ef60044031824b037201ac03880770da6253c4908ae1072a355c74382db06ee002203bc27d119901c648388c9123a31c4482406b800606dc07784130ce62ae41a1824f021a00641824063846a22a202fc0030586104c02382cb033606442fb89cb0ea6103c2638b6a80a70b040e5858d098a0502008c0eb00a6000c08f824b036e017401b81b90022068c62680ae8023000c37a80550826241c49f892100b21e043ce879f03f200444a38077017d01561a98055129d017600181b70586104c3398ab9049e087411f81dd0582131462d80f9079d01561a981a50b0a23bc49f405381d6000c0db86f5037236ec02f404d800606dc37a40438006104c339819f153d00c61258002805f1814001400d996209fa001c0030b0a010a005c80d091a014c15982208013083c072400381d600340018159034d000e006803101d6002c28a853d0a960864017800d0eae002461a81a315fa32ec66880b71b6235b4632836d06e22234388848d01ce000c1728bca805f00c4075800d0016152c10c87570012198c28a85490a7a01343bd893b10e6251c49f8059015600bc13680b71b6235b42838e3b102e01543d081e118c625ac0ce82b909ee148a02ac00d0eae002433181e301ba0674037402f80b20024331800d0bda09e459083230db608441f0861507b6164c2d0843c8017013401880eb001600bc2b88042805f0034004875701de284c03c81b91cce2a7c05b86af1bc235b402a81051d8e3344793806b1dae15aa005c00d16ea00c4075800d043200240dc8db1001630d457e892310de1f6a005c03101d6003410c8009005e01b40e28d6d016e36c402e804d127621cc136800b00c6035c06e87a080db0a1c078814e801700242f6803101d600343ab826d10e624ec6b680b71b621dec0e2800b09e613b41eb84b514ca1cf40f182e30f41002e01880eb001a08643ab80090286002c136806d0bda35b433180b71b6224ec2838829009a253c4398a9f0d5206e4017841500ba0b9c06a830100de14a44a384090986045469987750c5e04941f581d3041a06bc19481b300fd01be63e8c470ad501b63ab83790dba0a4a031c94f10e624ec3bd8757081a21a471d89470d9e14a42d1829318fa0592017c03101d6003410c8009037236c405b8d6d005e32ec6688c3515fa0dc406d402f801a00243ab803101d635b433180b71b6208640dc805100ba01343bd893b10e624fc490805900c603540178c7d188e17b42b58d9b1cad018e49d8507107a01644398663021213cc276894707ae12d4055841f12d61e840408cf6805f0354078830115ba00bc143405d806203ac026800d043200240dc80b71ada017402ac00d0eae00246d8893b120e09b44fc8ae10dbe20ea018c031009b00246d2800c806300dc0268031044a09d2018c055009a152c13a812b01de02e41a181e900622fb42768e4703e2096450481af0c7e19da02ac103009b))) (q (q (ReplayFast.packedGroup 6 0x1df413c8999042a022a00ec009000a006c0058759002622cc32a8011114a003c04680bf1176101c6b688af189a032c0dc80288023002400988b3001e023405f88bb080e049c005885f115e010445487f31186075400840058012003c00d8013011a02fc03881270016068c002875907662bf46328285003a1dc40dc80270056013467b8059055e0a3417f812d0fae11f406b82510ffe0c1c01a402b801235b446788cb11b6328453489ed0fc6162c017402780121dc400581a30eb20ecc57e82851ada3194007895311a6249c4bf8c5f19ee0abc6508a6901ce009c23e858b0fbe11b4108862c803b002400587590036003c009807115fa35b40d18c650766023405f8127008206e400e802b0f0232845348c6702be27b42c5860d122a00be14d80ac8057002432a8d6d0eb2248c49789050fe6101c0c580ca803b097c493401b80660d4c005401780121cc43c080650881004605d813b0185002e07588ad005603ac0048127004a004432786fd0eb222b400784cf00162334009808d00a224fc02280bf00b202f409189470646353460a840707ae11742ab82c1098a072c2c680771e7a027401780c70036000a009c0eb024e004c08685490152046c0248ce3002d002e00480eb0eb200443278025115a003c005808d00a224fc05f8947080e3cf4018801d120d00c60758009080e1d64439893b01fe35e43b480c90a02140c10d855d02fe02641c1400b81d6002c009810d0236305200ec0eb001e02e402b401181d6069c00480eb002223344a7806f115a003c01281d5022e043c0468051127e251c70d8407120e010c1eb812700ce03040dc8bab00610046075894f115a02ec1eb801104fe14cc06f813c802303ac004894f025602e4027806f001e02dc03f808d127e17ac01281d5017e0c3c38f400f81d6003c0088219034600e400e83b3056200da01cc3ad06ce06fa00ec0eb043200440d1800f00d200243bd8ddb07660d9c1b783710f3a0ad435686b31ada06e406d401181d6003c10c893b10e6253c00888cd003a09fc004853300a601f46f9401d801203ac4a7877b003a30ec2ca8039002604342a480a9023609740364039801203ac01e89070c9e21cc3af808d00a224fc0f58063128d0046075800f04320044015c79904fd004600480eb129e1b5449d801d04da20ec4838335002201ac49f401d801203ac4a786d500ea01540258946801f03ac00482190ebe1bf401c827f01a214cc49d88730ef6016c023865701be16245df8c7d001e2e8426b802b015a1cdc36d801d11f618b4149817f042a0e0202dc0eb0072086413f858901be14cc57780ba807303ac01c821900f2045c028805d034630d402d80d5025e06e44658059124d016e075800900a22d742c58d6d153e068c6328afd186a2dd40dc8109006e016c49389231e4e0a6c388405d81d61bf40278219007201e408b807b00c100e600480eb0072233403c8219022e24fc49d808d0dfa01741368b5d153e35b45d2858b015a017c14d894680cf002407580590caa012406083d709d20c8c02f894680bb03ac033403981d601e410c811700ba0cd401c407981d608641a9802480bf1dd40c4805f0211017637e804f017604ac05180b70102361402e40778b1a15ba039c0090caa1d642038525095e0a44188899906be1cdc11b82f480e300240468a19017e01c2035c009012a01aa031c00900b21b5478084071b92018c6a78f3d0cd63aaa026c04d115d01ae004877b0daa1d641498c3b1ada355c743806a80e3014418688b880d705fc14440638012212c39b820480bf03541d7405d801202e405d80a300de04c40408073061216e2029c0090b121dec5e78c3b174205fc35686b301be14cc28e815a803f119405640118172007c00887410e8e1d3c5e88304809704a407480d50a7e130c09a80130b0a069429c85cb09162d6409782bd00962e8421881270d5203041e840118172042a005c0b90022026c005403189e21d0c278895f0e9a1d24262899d024a031404d8f64801300c402980eb00ba002413f80f9066e049c7338de901aa017c297851b108203344bf405f80121adc13f405d81ca03e419b82e701da049c0818de9013a072469f83ce80a700c402e800901d609fc02f830d177e014c35b405f801209fc2c480e5001209fc0768127017a040c04e809b07ae07745bf82c10342132409b404781a62292018c03100ba03ac004827f008e02140dc858901122efc490892310de1fca02ec0eb00120c92029c0df1df5011e023805305960754037832680a7014c07682cb03aa04640c84053858603b416581d5067500c6029800901d6017448388c903523134018808480bb0024075827f0b02014c2968031010a329403c802480a703ac07a80b9001209fc076809d00fe0f5c354852d0afe2d945e4400b80c601c2004c00b001224240dc875d12461e04633400b8042002a026c3c70792254c028804280170024457800b01d600c449d8971009a068c02e8c4d119d010e3368cae8017010c1618009121222bc093875d079a0f1c1e583c901da038c06c895300a225c43338af71246106c02c88cf01ea093400580a505160f12021c009115e049c1e383c901c603644a9805112e2199c20d80590086233a027c06b00d1002e04e80bd0161002600480eb0016008607781271ccd002e005804f05ce) (ReplayFast.packedGroup 4 0xa00dcb67000500662968002802f1d64004401586860012009c52f000500463278008801f1624001400d989a066400b400b800a075403781490241001e000828080070034000c009000a000c00086fd01de002c0038127001e011405e801480070014077800b0a960042000c0050012006c0058007011a02fc0dc80210006006432b8759005a07546b68001121a343c00940018012085c00080f7124e01cc497401b800a006401081b91d8e002400281b90eb200846f08293153e2d746b681068033000c00280eb001200840dc890700022482001c00501de000c01b40138012242448a84070195003e00280090016060c2a5800f016a13b453d8045023a2672008c343014d003e002854d01c1002e007800b18da0092005c005001e002c0d48007037216145a388ef124d002e002800b01d603bc2d288cd0106008a007c00500121d640078657004a16145a38b5d15221e7c6b387310efa00840dc803f01fa2412007c00501de000c5a38eb8800700240028275020a044405c804f0686000c08980190139002e08f8005800a03ac005833904fe2efc77d4005801e006c002801300e10016004800b0eb2006c002885f115e003c009808d116635b405f86551176101c00888a51e4e00740cc80270cd61f8a013c009080e19543ac80cb0e62)) (q (ReplayFast.packedGroup 2 0x281a00acd6d003a007c00d400583720014000800900460054013800f14d20084743886f12461de43f987e1120a0d7c173802505762b8c51c40098372000c4944005804e040405d8005079d0006000808480072efc0014005800a04440044027820a0012012c0f90009008e5ef800280432844001401d994a) (ReplayFast.packedGroup 1 0x1000a00240dc803b0046004400b800300423c6474388cb12461f843f9800c80030004004800f000e1e8c00180210efa005400c80130016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480146 : (runProg 6 (evenMask 217) (s2480146,get4 s2480146 0) p2480146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h22 h26 h28 h58 h60 h62 h64 h90 h94 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u30 := (R u94 Z1500 94)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480146 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3427,(R u1 Z15 1),(R u1 Z15 1)⟩,Z906,Z1761,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z304 7),Z3916,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1132 7),(R u37 (R u7 Z1974 7) 37),Z2692⟩,⟨⟨Z509,(R Z4013 u22 22),Z509,Z509⟩,(R u94 (R u90 Z1326 90) 94),(R Z2194 u171 171),Z2863⟩,⟨⟨(R u71 Z733 71),Z4107,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1574,(R u14 Z2342 14),(R u62 (R u57 Z3112 57) 62)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,Z943,Z1845,(R Z2592 u122 122)⟩,⟨⟨Z334,Z3937,Z334,Z334⟩,(R u71 Z1172 71),Z2048,(R u101 Z2740 101)⟩,⟨⟨Z547,Z4050,Z547,Z547⟩,Z1384,(R u60 Z2229 60),Z2908⟩,⟨⟨(R u14 Z769 14),Z4125,(R u14 Z769 14),(R u14 Z769 14)⟩,Z1598,Z2394,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3699,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1880 37),Z2645⟩,⟨⟨(R u1 Z392 1),Z3955,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1215,Z2086,Z2792⟩,⟨⟨Z587,Z4068,Z587,Z587⟩,(R u90 Z1432 90),Z2253,(R u121 Z2936 121)⟩,⟨⟨(R Z805 u78 78),Z4149,(R Z805 u78 78),(R Z805 u78 78)⟩,(R u94 Z1647 94),Z2435,Z3260⟩⟩,⟨⟨⟨Z180,Z3896,Z180,Z180⟩,Z1022,(R u37 Z1908 37),(R u60 Z2661 60)⟩,⟨⟨Z455,Z3994,Z455,Z455⟩,(R u57 Z1253 57),Z2147,Z2830⟩,⟨⟨(R u14 Z659 14),Z4087,(R u14 Z659 14),(R u14 Z659 14)⟩,Z1554,(R u101 Z2304 101),(R u57 Z3011 57)⟩,⟨Z868,Z1728,Z2483,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u90 Z910 90),Z1787,Z2560⟩,⟨⟨(R u7 Z316 7),Z3921,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1143 7),(R u101 (R u71 Z2000 71) 101),(R Z2698 u124 124)⟩,⟨⟨Z523,Z4036,Z523,Z523⟩,Z1353,Z2217,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u71 Z742 71),Z4113,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1583,(R u62 (R u14 Z2348 14) 62),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R u65 Z63 65),(R u65 Z63 65)⟩,Z950,Z1858,Z2613⟩,⟨⟨(R u7 Z342 7),Z3943,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1187,Z2053,Z2753⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4054,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1389,(R u60 Z2233 60),(R u57 Z2919 57)⟩,⟨⟨(R u14 Z774 14),Z4133,(R u14 Z774 14),(R u14 Z774 14)⟩,Z1614,Z2408,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z999,(R u101 Z1890 101),(R u60 Z2649 60)⟩,⟨⟨(R u65 Z421 65),Z3982,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1221,(R u121 Z2102 121),(R Z2803 u126 126)⟩,⟨⟨Z596,Z4072,Z596,Z596⟩,Z1447,Z2260,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z821 1),Z4157,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2460 u64 64) u176 176),Z3298⟩⟩,⟨⟨⟨Z184,(R Z3902 u22 22),Z184,Z184⟩,Z1054,(R u101 Z1932 101),(R u60 Z2665 60)⟩,⟨⟨(R u90 Z476 90),(R Z4001 u22 22),(R u90 Z476 90),(R u90 Z476 90)⟩,(R u121 (R u90 Z1268 90) 121),Z2161,Z2836⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z4091,(R (R (R u14 Z678 14) u30 30) u142 142),(R (R (R u14 Z678 14) u30 30) u142 142)⟩,Z1558,(R u101 Z2317 101),(R u57 Z3015 57)⟩,⟨(R (R Z889 u22 22) u26 26),Z1737,Z2487,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,Z921,Z1814,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z321 71),Z3925,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),Z2025,(R u37 Z2706 37)⟩,⟨⟨Z531,Z4040,Z531,Z531⟩,(R (R Z1363 u28 28) u155 155),Z2221,Z2892⟩,⟨⟨(R u71 Z749 71),Z4117,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1588,(R (R Z2379 u78 78) u126 126),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R u65 Z69 65),(R u65 Z69 65)⟩,Z961,Z1866,(R Z2619 u179 179)⟩,⟨⟨(R u71 Z365 71),Z3947,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1200,Z2057,(R u62 Z2764 62)⟩,⟨⟨Z573,Z4058,Z573,Z573⟩,Z1393,Z2238,(R u57 Z2923 57)⟩,⟨⟨Z778,Z4139,Z778,Z778⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2414,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z157,Z3822,Z157,Z157⟩,Z1004,(R u101 Z1896 101),Z2653⟩,⟨⟨(R u65 Z431 65),Z3986,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1226,Z2126,Z2807⟩,⟨⟨(R u14 Z605 14),Z4078,(R u14 Z605 14),(R u14 Z605 14)⟩,(R u94 Z1475 94),(R Z2270 u124 124),(R u121 Z2944 121)⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),Z2464,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨Z188,Z3908,Z188,Z188⟩,(R Z1073 u69 69),(R u101 Z1937 101),Z2676⟩,⟨⟨(R u90 Z486 90),(R Z4005 u22 22),(R u90 Z486 90),(R u90 Z486 90)⟩,(R u121 Z1276 121),(R Z2168 u122 122),Z2843⟩,⟨⟨(R u7 Z713 7),Z4095,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1563,Z2329,(R u121 Z3039 121)⟩,⟨(R u90 Z895 90),Z1752,(R u57 Z2497 57),Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3551,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z932,(R Z1839 u164 164),Z2583⟩,⟨⟨(R u71 Z330 71),Z3929,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1165 71),Z2031,(R u37 Z2714 37)⟩,⟨⟨Z541,Z4044,Z541,Z541⟩,Z1372,Z2225,Z2902⟩,⟨⟨(R u14 Z761 14),Z4121,(R u14 Z761 14),(R u14 Z761 14)⟩,Z1592,Z2385,(R u62 Z3166 62)⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,Z969,Z1870,Z2641⟩,⟨⟨(R u71 Z369 71),Z3951,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1206 u22 22),(R u57 Z2070 57),Z2780⟩,⟨⟨Z578,Z4064,Z578,Z578⟩,Z1425,(R u60 Z2242 60),(R u57 Z2927 57)⟩,⟨⟨Z801,Z4143,Z801,Z801⟩,(R u94 Z1636 94),Z2427,Z3247⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,Z1017,(R u101 (R Z1904 u69 69) 101),Z2657⟩,⟨⟨Z444,Z3990,Z444,Z444⟩,Z1235,(R (R Z2141 u58 58) u170 170),Z2815⟩,⟨⟨Z644,Z4083,Z644,Z644⟩,(R u94 (R u90 Z1531 90) 94),(R u37 Z2278 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u65 Z851 65),Z1723,Z2477,Z3317⟩⟩,⟨⟨⟨Z285,Z3912,Z285,Z285⟩,(R u94 Z1113 94),Z1958,Z2683⟩,⟨⟨Z497,(R Z4009 u22 22),Z497,Z497⟩,(R u94 (R u90 Z1315 90) 94),Z2185,Z2856⟩,⟨⟨(R u7 Z720 7),Z4103,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1568,(R u62 Z2335 62),Z3105⟩,⟨Z902,Z1756,(R u121 Z2519 121),Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3449,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u90 Z907 90),Z1763,Z2537⟩,⟨⟨(R u7 Z305 7),Z3918,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1988 71) 101),(R Z2694 u124 124)⟩,⟨⟨Z515,(R Z4016 u22 22),Z515,Z515⟩,(R u94 (R u90 Z1331 90) 94),(R Z2195 u171 171),Z2875⟩,⟨⟨(R u71 Z736 71),Z4108,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1577,(R u62 Z2343 62),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R u1 Z40 1),(R u1 Z40 1)⟩,Z945,Z1848,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z337 7),Z3938,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1174 71),Z2049,(R u101 Z2742 101)⟩,⟨⟨Z548,Z4051,Z548,Z548⟩,Z1385,Z2230,Z2909⟩,⟨⟨(R u14 Z770 14),Z4130,(R u14 Z770 14),(R u14 Z770 14)⟩,Z1600,Z2401,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3752,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1885 37),Z2646⟩,⟨⟨(R u1 Z398 1),Z3956,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1217,(R u121 Z2093 121),Z2795⟩,⟨⟨Z593,Z4069,Z593,Z593⟩,(R u90 Z1434 90),Z2254,(R u121 Z2937 121)⟩,⟨⟨(R Z808 u78 78),Z4152,(R Z808 u78 78),(R Z808 u78 78)⟩,Z1657,(R (R Z2456 u64 64) u176 176),Z3261⟩⟩,⟨⟨⟨Z181,Z3899,Z181,Z181⟩,(R (R Z1046 u5 5) u22 22),(R u37 Z1910 37),(R u60 Z2662 60)⟩,⟨⟨(R u14 Z458 14),Z3995,(R u14 Z458 14),(R u14 Z458 14)⟩,(R u57 Z1254 57),Z2152,Z2832⟩,⟨⟨(R u14 Z665 14),Z4088,(R u14 Z665 14),(R u14 Z665 14)⟩,Z1555,(R u101 Z2307 101),(R u57 Z3012 57)⟩,⟨Z880,Z1729,Z2484,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,Z913,Z1788,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3922,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1145 7),Z2011,(R Z2699 u124 124)⟩,⟨⟨Z525,Z4037,Z525,Z525⟩,Z1355,Z2218,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z745 71),Z4114,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1584,(R u62 (R u14 Z2349 14) 62),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R u65 Z64 65),(R u65 Z64 65)⟩,Z952,Z1862,(R Z2615 u179 179)⟩,⟨⟨(R u7 Z343 7),Z3944,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1189,Z2054,Z2754⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4055,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1390,Z2234,(R u57 Z2920 57)⟩,⟨⟨Z775,Z4134,Z775,Z775⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2409,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨Z141,Z3757,Z141,Z141⟩,Z1000,(R u101 Z1891 101),Z2650⟩,⟨⟨(R u65 Z424 65),Z3983,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1223,(R u121 Z2106 121),(R Z2804 u126 126)⟩,⟨⟨Z597,Z4073,Z597,Z597⟩,(R (R Z1469 u30 30) u157 157),Z2262,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z823 1),Z4158,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2461 u64 64) u176 176),Z3299⟩⟩,⟨⟨⟨Z185,Z3905,Z185,Z185⟩,Z1056,(R u101 Z1933 101),Z2666⟩,⟨⟨(R u90 Z480 90),(R Z4002 u22 22),(R u90 Z480 90),(R u90 Z480 90)⟩,(R u121 (R u90 Z1270 90) 121),(R Z2164 u122 122),Z2837⟩,⟨⟨Z705,Z4092,Z705,Z705⟩,Z1559,(R u101 Z2320 101),(R u121 Z3036 121)⟩,⟨Z891,Z1749,Z2488,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,Z1817,Z2568⟩,⟨⟨(R u71 Z322 71),Z3926,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1158 71),Z2028,(R u37 Z2708 37)⟩,⟨⟨Z535,Z4041,Z535,Z535⟩,(R (R Z1364 u28 28) u155 155),Z2222,Z2894⟩,⟨⟨(R u71 Z751 71),Z4118,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1589,(R (R Z2380 u78 78) u126 126),(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,Z964,Z1867,Z2630⟩,⟨⟨(R u71 Z366 71),Z3948,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1201,Z2060,(R u62 Z2767 62)⟩,⟨⟨Z574,Z4059,Z574,Z574⟩,(R u90 Z1421 90),(R u60 Z2239 60),(R u57 Z2924 57)⟩,⟨⟨Z790,Z4140,Z790,Z790⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2415,Z3239⟩⟩,⟨⟨⟨Z158,Z3823,Z158,Z158⟩,Z1006,(R u101 Z1898 101),Z2654⟩,⟨⟨Z436,Z3987,Z436,Z436⟩,Z1227,Z2135,Z2808⟩,⟨⟨(R u14 Z609 14),Z4079,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1499,(R Z2273 u124 124),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1703 65) 101),Z2465,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨Z189,Z3909,Z189,Z189⟩,(R Z1075 u69 69),(R u101 Z1938 101),Z2677⟩,⟨⟨(R Z488 u78 78),(R Z4006 u22 22),(R Z488 u78 78),(R Z488 u78 78)⟩,(R u121 Z1277 121),(R Z2169 u122 122),Z2847⟩,⟨⟨(R u7 Z714 7),Z4096,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1564,Z2330,(R u121 Z3040 121)⟩,⟨Z897,Z1753,(R u57 Z2499 57),Z3384⟩⟩⟩,⟨⟨⟨⟨Z35,Z3555,Z35,Z35⟩,Z935,(R Z1842 u164 164),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z331 71),Z3930,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1167 71),Z2033,(R u101 Z2729 101)⟩,⟨⟨Z544,Z4045,Z544,Z544⟩,Z1375,(R u60 Z2226 60),Z2903⟩,⟨⟨Z764,Z4122,Z764,Z764⟩,Z1594,Z2388,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3689,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z970,(R u37 Z1873 37),Z2642⟩,⟨⟨Z386,Z3952,Z386,Z386⟩,Z1209,(R u57 Z2074 57),Z2783⟩,⟨⟨Z579,Z4065,Z579,Z579⟩,Z1426,(R u60 Z2243 60),(R u57 Z2928 57)⟩,⟨⟨Z802,Z4146,Z802,Z802⟩,Z1641,Z2430,Z3257⟩⟩,⟨⟨⟨Z163,Z3866,Z163,Z163⟩,Z1018,Z1905,(R u60 Z2658 60)⟩,⟨⟨(R u14 Z447 14),Z3991,(R u14 Z447 14),(R u14 Z447 14)⟩,(R u57 Z1248 57),(R (R Z2142 u58 58) u170 170),Z2817⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4084,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,(R u94 (R u90 Z1537 90) 94),(R u37 Z2285 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u65 Z856 65),Z1724,Z2479,Z3318⟩⟩,⟨⟨⟨Z289,Z3913,Z289,Z289⟩,(R u94 Z1120 94),(R u37 (R u7 Z1962 7) 37),Z2685⟩,⟨⟨Z499,(R Z4010 u22 22),Z499,Z499⟩,(R u90 Z1317 90),Z2188,Z2858⟩,⟨⟨(R u7 Z722 7),Z4104,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1569,(R u14 Z2336 14),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z903,Z1758,(R u121 Z2523 121),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3488,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u90 Z908 90),Z1765,Z2541⟩,⟨⟨(R u7 Z306 7),Z3919,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1997 71) 101),(R Z2695 u124 124)⟩,⟨⟨Z519,Z4034,Z519,Z519⟩,(R (R u90 Z1338 90) u122 122),Z2201,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u71 Z739 71),Z4109,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1579,(R u62 (R u14 Z2345 14) 62),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R u1 Z43 1),(R u1 Z43 1)⟩,Z947,Z1854,Z2594⟩,⟨⟨(R u7 Z340 7),Z3940,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1175 71),Z2050,(R u101 Z2745 101)⟩,⟨⟨Z555,Z4052,Z555,Z555⟩,Z1387,(R u60 Z2231 60),Z2910⟩,⟨⟨(R u14 Z771 14),Z4131,(R u14 Z771 14),(R u14 Z771 14)⟩,Z1603,Z2404,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z995 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),Z2647⟩,⟨⟨(R u65 Z415 65),Z3959,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1219,(R u121 Z2096 121),Z2798⟩,⟨⟨Z594,Z4070,Z594,Z594⟩,Z1437,Z2256,(R u121 Z2938 121)⟩,⟨⟨Z811,Z4153,Z811,Z811⟩,Z1659,(R (R Z2458 u64 64) u176 176),Z3262⟩⟩,⟨⟨⟨Z182,Z3900,Z182,Z182⟩,(R (R Z1047 u5 5) u22 22),(R u37 Z1911 37),Z2663⟩,⟨⟨(R u90 Z469 90),Z3998,(R u90 Z469 90),(R u90 Z469 90)⟩,(R Z1256 u26 26),Z2154,Z2833⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z4089,(R (R (R u14 Z675 14) u30 30) u142 142),(R (R (R u14 Z675 14) u30 30) u142 142)⟩,Z1556,(R u101 Z2313 101),(R u57 Z3013 57)⟩,⟨(R (R Z885 u22 22) u26 26),Z1732,Z2485,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,Z917,Z1799,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z319 71),Z3923,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1146 7),Z2022,Z2700⟩,⟨⟨Z526,Z4038,Z526,Z526⟩,Z1358,Z2219,Z2889⟩,⟨⟨(R u71 Z746 71),Z4115,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1585,Z2356,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,Z1864,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z344 7),Z3945,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1191,Z2055,(R u62 Z2755 62)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4056,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1391,(R u60 Z2235 60),(R u57 Z2921 57)⟩,⟨⟨Z776,Z4135,Z776,Z776⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2411,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z155,Z3816,Z155,Z155⟩,Z1002,(R u101 Z1892 101),Z2651⟩,⟨⟨(R u65 Z427 65),Z3984,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1224,(R u121 Z2109 121),(R Z2805 u126 126)⟩,⟨⟨Z598,Z4074,Z598,Z598⟩,(R (R Z1470 u30 30) u157 157),Z2264,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z828 1),Z4161,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u37 (R u1 Z1678 1) 37),Z2462,Z3300⟩⟩,⟨⟨⟨Z186,Z3906,Z186,Z186⟩,Z1062,(R u101 Z1934 101),(R u60 Z2667 60)⟩,⟨⟨Z481,(R Z4003 u22 22),Z481,Z481⟩,(R u121 (R u90 Z1271 90) 121),(R Z2166 u122 122),Z2839⟩,⟨⟨(R u7 Z707 7),Z4093,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1560,(R u101 Z2322 101),(R u121 Z3037 121)⟩,⟨(R u90 Z892 90),Z1750,(R u57 Z2490 57),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3545,(R u65 Z32 65),(R u65 Z32 65)⟩,Z924,Z1818,Z2570⟩,⟨⟨(R u71 Z327 71),Z3927,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1161 71),Z2029,(R u37 Z2710 37)⟩,⟨⟨Z538,Z4042,Z538,Z538⟩,(R (R Z1365 u28 28) u155 155),Z2223,Z2896⟩,⟨⟨Z758,Z4119,Z758,Z758⟩,Z1590,Z2382,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,(R u65 Z71 65),(R u65 Z71 65)⟩,Z966,Z1868,Z2632⟩,⟨⟨(R u71 Z367 71),Z3949,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1202,Z2064,(R u62 Z2770 62)⟩,⟨⟨Z576,Z4060,Z576,Z576⟩,(R u90 Z1422 90),(R u60 Z2240 60),(R u57 Z2925 57)⟩,⟨⟨Z791,Z4141,Z791,Z791⟩,(R u94 Z1634 94),Z2418,Z3241⟩⟩,⟨⟨⟨Z159,Z3824,Z159,Z159⟩,Z1012,(R u101 Z1899 101),(R u60 Z2655 60)⟩,⟨⟨Z440,Z3988,Z440,Z440⟩,Z1228,(R (R Z2138 u58 58) u170 170),Z2811⟩,⟨⟨(R Z625 u5 5),Z4080,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u94 (R u90 Z1527 90) 94),(R Z2274 u124 124),Z2999⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1704 65) 101),Z2466,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨Z190,Z3910,Z190,Z190⟩,(R u94 Z1104 94),(R u101 Z1939 101),Z2679⟩,⟨⟨Z493,(R Z4007 u22 22),Z493,Z493⟩,(R u121 Z1279 121),Z2170,Z2850⟩,⟨⟨(R u7 Z716 7),Z4101,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1565,(R u62 Z2332 62),(R u121 Z3041 121)⟩,⟨(R u90 Z899 90),Z1754,(R u57 Z2503 57),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3608,(R u1 Z37 1),(R u1 Z37 1)⟩,Z938,(R Z1843 u164 164),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z332 71),Z3931,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1169 71),Z2034,(R u101 Z2734 101)⟩,⟨⟨Z545,Z4046,Z545,Z545⟩,Z1378,Z2227,Z2906⟩,⟨⟨Z765,Z4123,Z765,Z765⟩,Z1595,Z2389,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3690,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z976,(R u37 Z1875 37),Z2643⟩,⟨⟨Z387,Z3953,Z387,Z387⟩,Z1212,(R u57 Z2076 57),Z2786⟩,⟨⟨Z581,Z4066,Z581,Z581⟩,Z1428,Z2250,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z803,Z4147,Z803,Z803⟩,(R u94 Z1645 94),Z2432,Z3258⟩⟩,⟨⟨⟨Z178,Z3868,Z178,Z178⟩,Z1020,(R u37 Z1906 37),Z2659⟩,⟨⟨(R u14 Z451 14),Z3992,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u57 Z1250 57),(R (R Z2143 u58 58) u170 170),Z2824⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4085,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,(R (R u94 (R Z1550 u78 78) 94) u126 126),(R u37 Z2287 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z859,Z1726,Z2481,Z3319⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z3914,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1125,(R u37 (R u7 Z1971 7) 37),Z2686⟩,⟨⟨Z500,(R Z4011 u22 22),Z500,Z500⟩,(R u94 (R u90 Z1320 90) 94),(R Z2191 u171 171),Z2859⟩,⟨⟨(R u7 Z723 7),Z4105,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1571,(R u62 (R u14 Z2339 14) 62),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u90 Z904 90),Z1759,(R u121 Z2525 121),Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R u65 Z19 65),(R u65 Z19 65)⟩,Z909,Z1773,Z2547⟩,⟨⟨(R u7 Z315 7),Z3920,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1999 71) 101),(R Z2697 u124 124)⟩,⟨⟨Z522,Z4035,Z522,Z522⟩,Z1341,Z2203,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z740 71),Z4110,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1580,(R u62 Z2346 62),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,Z948,Z1855,Z2601⟩,⟨⟨(R u7 Z341 7),(R Z3941 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1182,Z2051,Z2748⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4053,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1388,Z2232,Z2911⟩,⟨⟨(R u14 Z772 14),Z4132,(R u14 Z772 14),(R u14 Z772 14)⟩,Z1606,Z2406,Z3231⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1889 101),Z2648⟩,⟨⟨(R u65 Z418 65),(R Z3980 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1220,(R u121 Z2100 121),(R Z2801 u126 126)⟩,⟨⟨Z595,Z4071,Z595,Z595⟩,(R Z1445 u124 124),Z2258,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z814 1),Z4154,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2459 u64 64) u176 176),Z3263⟩⟩,⟨⟨⟨Z183,(R Z3901 u22 22),Z183,Z183⟩,Z1050,(R u37 Z1913 37),(R u60 Z2664 60)⟩,⟨⟨Z470,(R Z4000 u22 22),Z470,Z470⟩,(R u121 (R u90 Z1265 90) 121),Z2158,Z2834⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z4090,(R (R (R u14 Z676 14) u30 30) u142 142),(R (R (R u14 Z676 14) u30 30) u142 142)⟩,Z1557,(R u101 Z2316 101),(R u57 Z3014 57)⟩,⟨(R Z887 u22 22),Z1734,Z2486,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R u65 Z25 65),(R u65 Z25 65)⟩,Z919,Z1813,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z320 71),Z3924,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),Z2023,(R u37 Z2703 37)⟩,⟨⟨Z529,Z4039,Z529,Z529⟩,(R (R Z1362 u28 28) u155 155),Z2220,Z2890⟩,⟨⟨(R u71 Z748 71),Z4116,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1586,Z2366,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R u65 Z68 65),(R u65 Z68 65)⟩,Z958,Z1865,(R Z2618 u179 179)⟩,⟨⟨(R u71 Z362 71),Z3946,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1199,Z2056,(R u62 Z2758 62)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4057,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1392,(R u60 Z2237 60),(R u57 Z2922 57)⟩,⟨⟨Z777,Z4136,Z777,Z777⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2412,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨Z156,Z3820,Z156,Z156⟩,Z1003,(R u101 Z1895 101),(R u60 Z2652 60)⟩,⟨⟨(R u65 Z430 65),Z3985,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1225,Z2117,Z2806⟩,⟨⟨(R u14 Z602 14),Z4075,(R u14 Z602 14),(R u14 Z602 14)⟩,(R (R Z1472 u30 30) u157 157),Z2267,(R u121 Z2943 121)⟩,⟨⟨(R Z833 u145 145),Z4164,(R Z833 u145 145),(R Z833 u145 145)⟩,(R u101 (R u65 Z1692 65) 101),Z2463,Z3310⟩⟩,⟨⟨⟨Z187,Z3907,Z187,Z187⟩,Z1067,(R u101 Z1936 101),Z2674⟩,⟨⟨(R u90 Z482 90),(R Z4004 u22 22),(R u90 Z482 90),(R u90 Z482 90)⟩,(R u121 Z1274 121),(R Z2167 u122 122),Z2841⟩,⟨⟨(R u7 Z710 7),Z4094,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1562,Z2325,(R u121 Z3038 121)⟩,⟨Z894,Z1751,(R u57 Z2493 57),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3546,(R u65 Z33 65),(R u65 Z33 65)⟩,Z926,Z1825,Z2579⟩,⟨⟨(R u71 Z328 71),Z3928,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1163 71),Z2030,(R u37 Z2712 37)⟩,⟨⟨Z540,Z4043,Z540,Z540⟩,(R (R Z1366 u28 28) u155 155),Z2224,Z2897⟩,⟨⟨(R u14 Z759 14),Z4120,(R u14 Z759 14),(R u14 Z759 14)⟩,Z1591,Z2383,(R Z3155 u126 126)⟩⟩,⟨⟨⟨Z87,Z3668,Z87,Z87⟩,Z968,Z1869,Z2637⟩,⟨⟨(R u71 Z368 71),Z3950,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1205 u22 22),(R u57 Z2067 57),(R Z2776 u22 22)⟩,⟨⟨Z577,Z4061,Z577,Z577⟩,(R u90 Z1423 90),Z2241,(R u57 Z2926 57)⟩,⟨⟨Z794,Z4142,Z794,Z794⟩,(R u94 Z1635 94),Z2420,Z3245⟩⟩,⟨⟨⟨Z160,Z3825,Z160,Z160⟩,Z1016,(R u101 Z1901 101),(R u60 Z2656 60)⟩,⟨⟨(R u14 Z441 14),Z3989,(R u14 Z441 14),(R u14 Z441 14)⟩,Z1233,(R (R Z2140 u58 58) u170 170),Z2813⟩,⟨⟨Z638,Z4082,Z638,Z638⟩,(R u94 Z1528 94),Z2276,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u65 Z849 65),Z1712,Z2468,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3911,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u94 Z1111 94),Z1957,Z2680⟩,⟨⟨Z496,(R Z4008 u22 22),Z496,Z496⟩,(R u121 Z1280 121),Z2183,Z2855⟩,⟨⟨(R u7 Z719 7),Z4102,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1566,(R u14 Z2333 14),(R Z3050 u124 124)⟩,⟨(R u90 Z901 90),Z1755,(R u121 Z2516 121),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3610,(R u1 Z38 1),(R u1 Z38 1)⟩,Z940,(R Z1844 u164 164),(R Z2591 u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3932,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1171 71),Z2035,(R u101 Z2738 101)⟩,⟨⟨Z546,Z4049,Z546,Z546⟩,Z1379,Z2228,Z2907⟩,⟨⟨Z768,Z4124,Z768,Z768⟩,Z1597,Z2392,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z982,(R u37 Z1879 37),Z2644⟩,⟨⟨(R u1 Z389 1),Z3954,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1213,(R u57 Z2080 57),Z2791⟩,⟨⟨Z583,Z4067,Z583,Z583⟩,(R u90 Z1431 90),Z2251,(R u121 Z2935 121)⟩,⟨⟨Z804,Z4148,Z804,Z804⟩,(R u94 Z1646 94),Z2434,Z3259⟩⟩,⟨⟨⟨Z179,Z3895,Z179,Z179⟩,Z1021,(R u37 Z1907 37),Z2660⟩,⟨⟨(R u14 Z453 14),Z3993,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u57 Z1251 57),Z2145,Z2829⟩,⟨⟨(R u14 Z656 14),Z4086,(R u14 Z656 14),(R u14 Z656 14)⟩,Z1553,(R Z2299 u173 173),(R u57 Z3010 57)⟩,⟨Z864,Z1727,Z2482,Z3321⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z3915,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1129,(R u37 (R u7 Z1973 7) 37),Z2689⟩,⟨⟨Z503,(R Z4012 u22 22),Z503,Z503⟩,(R u94 (R u90 Z1325 90) 94),(R Z2193 u171 171),Z2862⟩,⟨⟨(R u7 Z725 7),Z4106,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1572,(R u62 Z2341 62),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u90 Z905 90),Z1760,(R u121 Z2529 121),Z3425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480146 ok2480146)
